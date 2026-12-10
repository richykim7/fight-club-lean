import FightClub

/-!
# simulate

    lake exe simulate [nights] [seed]

Generates random nights and runs them through the verified checker
(`FightClub.checkNight_iff`).

1. Honest nights: a well-meaning organiser runs the club. These should pass,
   with one class of exceptions the organiser can't see coming.
2. Mutations: take an honest night that passed and break exactly one rule.
   The checker must flag that rule. The table also shows which other rules
   the change broke as a side effect.
3. Chaos: uniformly random events.
-/

open FightClub

abbrev Gen := StateM StdGen

def rand (lo hi : Nat) : Gen Nat := modifyGet fun g => randNat g lo hi

def pick {α} [Inhabited α] (xs : List α) : Gen α := do
  let i ← rand 0 (xs.length - 1)
  pure xs[i]!

def shuffle {α} [Inhabited α] (xs : List α) : Gen (List α) := do
  let mut rest := xs
  let mut out := []
  for _ in [0:xs.length] do
    let i ← rand 0 (rest.length - 1)
    out := rest[i]! :: out
    rest := rest.eraseIdx i
  pure out

def insertAt {α} (l : List α) (i : Nat) (x : α) : List α := l.take i ++ [x] ++ l.drop i

def regulars : List Name :=
  [.narrator, .tyler, .marla, .bob, .angelFace, .ricky, .lou, .mechanic]

def smallTalk : List Topic := [.projectMayhem, .soap, .ikeaFurniture, .theWeather]
def signals : List Signal := [.yellStop, .goLimp, .tapOut]

structure Scenario where
  people : List Name
  newcomers : List Name
  events : List Event

def Scenario.nc (s : Scenario) : Name → Bool := fun p => s.newcomers.contains p
def Scenario.violations (s : Scenario) : List Nat := FightClub.violations s.nc s.events

/-- A well-meaning organiser: everyone strips, every newcomer fights someone
with a different name, fights run one at a time and end on a signal. -/
def honestNight : Gen Scenario := do
  let k ← rand 2 6
  let people := (← shuffle regulars).take k
  let nNew ← rand 0 (k - 1)
  let newcomers := people.take nNew
  let mut evs : List Event := people.map .arrive
  let chat ← rand 0 3
  for _ in [0:chat] do
    evs := evs ++ [.mention (← pick people) (← pick smallTalk)]
  evs := evs ++ people.map .strip
  let mut fights : List (Name × Name) := []
  for p in newcomers do
    fights := fights ++ [(p, ← pick (people.filter (· != p)))]
  let extra ← rand 0 3
  for _ in [0:extra] do
    let a ← pick people
    fights := fights ++ [(a, ← pick (people.filter (· != a)))]
  for (a, b) in fights do
    evs := evs ++ [.start a b]
    let beats ← rand 0 2
    for _ in [0:beats] do evs := evs ++ [.idle]
    evs := evs ++ [.signal (← pick [a, b]) (← pick signals), .finish]
  pure ⟨people, newcomers, evs⟩

def allNames : List Name := regulars ++ [.you]
def allTopics : List Topic := .fightClub :: smallTalk

def indicesWhere (l : List Event) (p : Event → Bool) : List Nat :=
  (List.range l.length).filter fun i => p l[i]!

/-- A mutation aims at one rule. It returns `none` if it can't apply here. -/
structure Mutation where
  name : String
  target : Nat
  run : Scenario → Gen (Option Scenario)

def mutations : List Mutation := [
  ⟨"someone talks about Fight Club", 1, fun s => do
    let i ← rand 0 s.events.length
    let p ← pick s.people
    pure (some { s with events := insertAt s.events i (.mention p .fightClub) })⟩,
  ⟨"a finish goes missing", 3, fun s => do
    let is := indicesWhere s.events (·.isFinish)
    if is.isEmpty then return none
    pure (some { s with events := s.events.eraseIdx (← pick is) })⟩,
  ⟨"a spectator taps out", 3, fun s => do
    let is := indicesWhere s.events (·.isStart)
    if is.isEmpty then return none
    let i ← pick is
    match s.events[i]! with
    | .start a b =>
      let crowd := allNames.filter fun c => c != a && c != b
      let sig ← pick signals
      pure (some { s with events := insertAt s.events (i + 1) (.signal (← pick crowd) sig) })
    | _ => pure none⟩,
  ⟨"a fight is called twice", 3, fun s => do
    let is := indicesWhere s.events (·.isFinish)
    if is.isEmpty then return none
    pure (some { s with events := insertAt s.events ((← pick is) + 1) .finish })⟩,
  ⟨"someone fights himself", 4, fun s => do
    let is := indicesWhere s.events (·.isStart)
    if is.isEmpty then return none
    let i ← pick is
    match s.events[i]! with
    | .start a _ => pure (some { s with events := s.events.set i (.start a a) })
    | _ => pure none⟩,
  ⟨"a second fight starts mid-fight", 5, fun s => do
    let is := indicesWhere s.events (·.isStart)
    if is.isEmpty then return none
    let i ← pick is
    let c ← pick s.people
    let others := s.people.filter fun d => body d != body c
    if others.isEmpty then return none
    let d ← pick others
    pure (some { s with events := insertAt s.events (i + 1) (.start c d) })⟩,
  ⟨"a fighter keeps his shirt on", 6, fun s => do
    let fighters := s.people.filter fun p => s.events.any (·.involves p)
    if fighters.isEmpty then return none
    let p ← pick fighters
    pure (some { s with events := s.events.filter (· != .strip p) })⟩,
  ⟨"a fight ends with no signal", 7, fun s => do
    let is := indicesWhere s.events (·.isSignal)
    if is.isEmpty then return none
    pure (some { s with events := s.events.eraseIdx (← pick is) })⟩,
  ⟨"a newcomer only watches", 8, fun s => do
    let outsiders := regulars.filter fun p => !s.people.contains p
    if outsiders.isEmpty then return none
    let q ← pick outsiders
    pure (some { s with people := s.people ++ [q], newcomers := s.newcomers ++ [q],
                        events := .arrive q :: s.events })⟩
]

def randomEvent : Gen Event := do
  match ← rand 0 6 with
  | 0 => pure .idle
  | 1 => pure (.arrive (← pick allNames))
  | 2 => pure (.strip (← pick allNames))
  | 3 => pure (.start (← pick allNames) (← pick allNames))
  | 4 => pure (.signal (← pick allNames) (← pick signals))
  | 5 => pure .finish
  | _ => pure (.mention (← pick allNames) (← pick allTopics))

def chaosNight : Gen Scenario := do
  let n ← rand 1 25
  let mut evs := []
  for _ in [0:n] do evs := evs ++ [← randomEvent]
  let newcomers := (← shuffle regulars).take (← rand 0 2)
  pure ⟨regulars, newcomers, evs⟩

def bump (m : List (String × Nat)) (k : String) : List (String × Nat) :=
  if m.any (·.1 == k) then m.map fun (a, n) => if a == k then (a, n + 1) else (a, n)
  else m ++ [(k, 1)]

def showRules (vs : List Nat) : String :=
  if vs.isEmpty then "none" else ", ".intercalate (vs.map toString)

def pct (a b : Nat) : String :=
  if b == 0 then "-" else
    let x := (a * 1000 + b / 2) / b
    s!"{x / 10}.{x % 10}%"

def fightsTyler (s : Scenario) : Bool :=
  s.events.any fun e => e == .start .narrator .tyler || e == .start .tyler .narrator

def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 2000
  let seed := (args[1]? >>= String.toNat?).getD 1999
  let mut g := mkStdGen seed
  let mut ok := true
  IO.println s!"Fight Club simulator: {n} nights per test, seed {seed}\n"

  -- 1. honest nights
  let mut passed : List Scenario := []
  let mut failReasons : List (String × Nat) := []
  let mut unexplained := 0
  for _ in [0:n] do
    let (s, g') := honestNight.run g; g := g'
    let vs := s.violations
    if vs.isEmpty then passed := s :: passed
    else
      failReasons := bump failReasons s!"broke rule(s) {showRules vs}"
      if !(vs == [4] && fightsTyler s) then unexplained := unexplained + 1
  IO.println s!"1. HONEST NIGHTS: {passed.length}/{n} passed ({pct passed.length n})"
  for (r, c) in failReasons do IO.println s!"     {c} {r}"
  if failReasons.isEmpty then pure ()
  else if unexplained == 0 then
    IO.println "     every failure is the narrator fighting Tyler. See Reel.lean."
  else
    ok := false
    IO.println s!"     !! {unexplained} failures not explained by the narrator fighting Tyler"

  -- 2. mutations
  IO.println "\n2. MUTATIONS (applied to honest nights that passed)"
  for m in mutations do
    let mut applied := 0
    let mut caught := 0
    let mut collateral : List (String × Nat) := []
    for s in passed do
      let (r, g') := (m.run s).run g; g := g'
      if let some s' := r then
        applied := applied + 1
        let vs := s'.violations
        if vs.contains m.target then caught := caught + 1
        let other := vs.filter fun v => v != m.target && !(m.target == 1 && v == 2)
        collateral := bump collateral (showRules other)
    let mark := if caught == applied then "ok" else "MISSED"
    if caught != applied then ok := false
    IO.println s!"   rule {m.target} | {m.name}: caught {caught}/{applied} [{mark}]"
    let shown := collateral.filter (·.1 != "none")
    if !shown.isEmpty then
      let desc := ", ".intercalate (shown.map fun (r, c) => s!"{r} ({pct c applied})")
      IO.println s!"            also broke: {desc}"

  -- 3. chaos
  let mut chaosPass := 0
  let mut perRule := List.replicate 9 0
  for _ in [0:n] do
    let (s, g') := chaosNight.run g; g := g'
    let vs := s.violations
    if vs.isEmpty then chaosPass := chaosPass + 1
    for v in vs do perRule := perRule.set v (perRule[v]! + 1)
  IO.println s!"\n3. CHAOS (random events): {chaosPass}/{n} happened to keep every rule ({pct chaosPass n})"
  for r in [1, 3, 4, 5, 6, 7, 8] do
    IO.println s!"     rule {r} broken in {pct perRule[r]! n} of nights"

  IO.println (if ok then "\nALL CHECKS PASSED" else "\nSOMETHING IS WRONG")
  pure (if ok then 0 else 1)
