import FightClub.LTL

/-!
# The basement

Who is there, and what can happen on a night at Fight Club.
-/

namespace FightClub

/-- The names people go by. -/
inductive Name
  | narrator | tyler | marla | bob | angelFace | ricky | lou | mechanic
  /-- Whoever is reading this file. -/
  | you
  deriving DecidableEq, Repr, Inhabited

/-- Bodies are numbered in the order they first walked into the basement. -/
abbrev Body := Nat

/-- Which body answers to which name. Routine bookkeeping. -/
def body : Name → Body
  | .narrator  => 1
  | .marla     => 2
  | .bob       => 3
  | .angelFace => 4
  | .ricky     => 5
  | .lou       => 6
  | .mechanic  => 7
  | .tyler     => Nat.succ Nat.zero
  | .you       => 8

/-- Things people talk about. -/
inductive Topic
  | fightClub | projectMayhem | soap | ikeaFurniture | theWeather
  deriving DecidableEq, Repr, Inhabited

/-- The three ways a fight ends (rule 3). -/
inductive Signal
  | yellStop | goLimp | tapOut
  deriving DecidableEq, Repr, Inhabited

/-- One thing that happens at one moment of the night. -/
inductive Event
  | idle
  | arrive  (p : Name)
  /-- Shirt and shoes off. -/
  | strip   (p : Name)
  | start   (a b : Name)
  | signal  (p : Name) (s : Signal)
  | finish
  | mention (speaker : Name) (topic : Topic)
  deriving DecidableEq, Repr, Inhabited

namespace Event

def isStart : Event → Bool
  | start _ _ => true
  | _ => false

def isFinish : Event → Bool
  | finish => true
  | _ => false

def isSignal : Event → Bool
  | signal _ _ => true
  | _ => false

/-- Something that is part of a fight: a start, a stop signal or a finish.
Everything else (arriving, stripping, talking, silence) is crowd noise. -/
def isFightAction : Event → Bool
  | start _ _ | signal _ _ | finish => true
  | _ => false

/-- A call about a fight: a stop signal or a finish. -/
def isCall : Event → Bool
  | signal _ _ | finish => true
  | _ => false

/-- The fight between `a` and `b` (in that order) starts now. -/
def isStartOf (a b : Name) : Event → Bool
  | start x y => x == a && y == b
  | _ => false

/-- Someone other than `a` and `b` signals. -/
def isSignalByOther (a b : Name) : Event → Bool
  | signal p _ => p != a && p != b
  | _ => false

def isArrive (p : Name) : Event → Bool
  | arrive q => q == p
  | _ => false

def isStrip (p : Name) : Event → Bool
  | strip q => q == p
  | _ => false

/-- `p` is one of the two fighters in a fight that starts now. -/
def involves (p : Name) : Event → Bool
  | start a b => a == p || b == p
  | _ => false

def mentionsFightClub : Event → Bool
  | mention _ .fightClub => true
  | _ => false

/-- A fight, if one starts now, is between two different people. -/
def twoGuys : Event → Bool
  | start a b => body a != body b
  | _ => true

theorem involves_start {p : Name} {e : Event} (h : e.involves p = true) :
    ∃ a b, e = start a b ∧ (a = p ∨ b = p) := by
  cases e <;> simp_all [involves]
  next a b => exact ⟨a, b, ⟨rfl, rfl⟩, h⟩

end Event

open LTL

/-- A night at Fight Club, as an infinite trace of events. -/
abbrev Night := Trace Event

/-- Lift a Boolean test on the current event to a formula. -/
abbrev ev (p : Event → Bool) : Formula Event := atom (fun e => p e = true)

end FightClub
