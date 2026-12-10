import FightClub.Theorems

/-!
# Concrete nights

A finite list of events, padded with `idle` forever, is a night. For such
nights each rule reduces to a finite check that `decide` can run. That gives
an explicit night keeping all eight rules (so the rules are consistent) and a
night where one fight lasts forever.
-/

namespace FightClub
open LTL Event

/-- A finite script of events, followed by silence forever. -/
def padded (l : List Event) : Night := fun n => l.getD n .idle

theorem padded_tail {l : List Event} {n : Nat} (h : l.length ≤ n) :
    padded l n = .idle := by
  simp [padded, List.getElem?_eq_none h]

/-- To check something at every moment, check the script and the silence. -/
theorem padded_all {l : List Event} {P : Event → Prop}
    (h : ∀ i, i < l.length → P (padded l i)) (hidle : P .idle) :
    ∀ n, P (padded l n) := by
  intro n
  by_cases hn : n < l.length
  · exact h n hn
  · rw [padded_tail (by omega)]; exact hidle

/-! ## One finite check per rule -/

theorem rule1_of_check {l : List Event}
    (h : ∀ i, i < l.length → (padded l i).mentionsFightClub = false) :
    rule1 (padded l) := by
  intro n hn
  have := padded_all (P := fun e => e.mentionsFightClub = false) h rfl n
  change (padded l n).mentionsFightClub = true at hn
  simp_all

theorem rule4_of_check {l : List Event}
    (h : ∀ i, i < l.length → (padded l i).twoGuys = true) :
    rule4 (padded l) :=
  fun n => padded_all (P := fun e => e.twoGuys = true) h rfl n

theorem rule6_of_check {l : List Event}
    (h : ∀ p, (∀ i, i < l.length → (padded l i).involves p = false) ∨
      ∃ k, k < l.length ∧ (padded l k).isStrip p = true ∧
        ∀ j, j < k → (padded l j).involves p = false) :
    rule6 (padded l) := by
  intro p
  rcases h p with h | ⟨k, -, hk, hj⟩
  · refine Or.inl fun n hn => ?_
    have := padded_all (P := fun e => e.involves p = false) h rfl n
    change (padded l n).involves p = true at hn
    simp_all
  · refine Or.inr ⟨k, hk, fun j hjk hinv => ?_⟩
    change (padded l j).involves p = true at hinv
    simp [hj j hjk] at hinv

theorem rule8_of_check {l : List Event} {newcomer : Name → Bool}
    (h : ∀ p, newcomer p = true → ∀ i, i < l.length →
      (padded l i).isArrive p = true →
      ∃ k, k < l.length ∧ (padded l (i + k)).involves p = true) :
    rule8 newcomer (padded l) := by
  intro p hp n ha
  change (padded l n).isArrive p = true at ha
  by_cases hn : n < l.length
  · obtain ⟨k, -, hk⟩ := h p hp n hn ha
    exact ⟨k, hk⟩
  · rw [padded_tail (by omega)] at ha; cases ha

def Name.all : List Name :=
  [.narrator, .tyler, .marla, .bob, .angelFace, .ricky, .lou, .mechanic, .you]

theorem Name.mem_all (p : Name) : p ∈ Name.all := by
  cases p <;> simp [Name.all]

instance Name.decForall {P : Name → Prop} [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff (∀ p, p ∈ Name.all → P p)
    ⟨fun h p => h p (Name.mem_all p), fun h p _ => h p⟩

/-! ## Until-shaped rules (3, 5 and 7)

Rules 3, 5 and 7 all have the shape `□(P ⟹ ○((∼Q) 𝓤 R))` or
`□(P ⟹ ○((∼Q) 𝓦 R))`. One lemma for each shape turns it into a finite check.
-/

/-- Finite check for `□(P ⟹ ○((∼Q) 𝓤 R))`. -/
def CheckU (P Q R : Event → Bool) (l : List Event) : Prop :=
  ∀ i, i < l.length → P (padded l i) = true →
    ∃ k, k < l.length ∧ R (padded l (i + (1 + k))) = true ∧
      ∀ j, j < k → Q (padded l (i + (1 + j))) = false

/-- Finite check for `□(P ⟹ ○((∼Q) 𝓦 R))`. -/
def CheckWU (P Q R : Event → Bool) (l : List Event) : Prop :=
  ∀ i, i < l.length → P (padded l i) = true →
    (∃ k, k < l.length ∧ R (padded l (i + (1 + k))) = true ∧
      ∀ j, j < k → Q (padded l (i + (1 + j))) = false) ∨
    (∀ j, j < l.length → Q (padded l (i + (1 + j))) = false)

instance (P Q R l) : Decidable (CheckU P Q R l) := by unfold CheckU; infer_instance
instance (P Q R l) : Decidable (CheckWU P Q R l) := by unfold CheckWU; infer_instance

theorem until_iff {P Q R : Event → Bool} (hP : P .idle = false) (hR : R .idle = false)
    (l : List Event) :
    □(ev P ⟹ ○((∼(ev Q)) 𝓤 ev R)) (padded l) ↔ CheckU P Q R l := by
  constructor
  · intro h i _ hp
    obtain ⟨k, hk, hj⟩ := h i hp
    change R (padded l (i + (1 + k))) = true at hk
    refine ⟨k, ?_, hk, fun j hjk => ?_⟩
    · by_cases hc : k < l.length
      · exact hc
      · rw [padded_tail (by omega), hR] at hk; cases hk
    · have := hj j hjk
      change ¬ Q (padded l (i + (1 + j))) = true at this
      simpa using this
  · intro h n hp
    change P (padded l n) = true at hp
    by_cases hn : n < l.length
    · obtain ⟨k, -, hk, hj⟩ := h n hn hp
      refine ⟨k, hk, fun j hjk hq => ?_⟩
      change Q (padded l (n + (1 + j))) = true at hq
      simp [hj j hjk] at hq
    · rw [padded_tail (by omega), hP] at hp; cases hp

theorem wuntil_iff {P Q R : Event → Bool} (hP : P .idle = false) (hQ : Q .idle = false)
    (hR : R .idle = false) (l : List Event) :
    □(ev P ⟹ ○((∼(ev Q)) 𝓦 ev R)) (padded l) ↔ CheckWU P Q R l := by
  constructor
  · intro h i _ hp
    rcases h i hp with hall | ⟨k, hk, hj⟩
    · refine Or.inr fun j _ => ?_
      have := hall j
      change ¬ Q (padded l (i + (1 + j))) = true at this
      simpa using this
    · change R (padded l (i + (1 + k))) = true at hk
      refine Or.inl ⟨k, ?_, hk, fun j hjk => ?_⟩
      · by_cases hc : k < l.length
        · exact hc
        · rw [padded_tail (by omega), hR] at hk; cases hk
      · have := hj j hjk
        change ¬ Q (padded l (i + (1 + j))) = true at this
        simpa using this
  · intro h n hp
    change P (padded l n) = true at hp
    by_cases hn : n < l.length
    · rcases h n hn hp with ⟨k, -, hk, hj⟩ | hall
      · refine Or.inr ⟨k, hk, fun j hjk hq => ?_⟩
        change Q (padded l (n + (1 + j))) = true at hq
        simp [hj j hjk] at hq
      · refine Or.inl fun j hq => ?_
        change Q (padded l (n + (1 + j))) = true at hq
        by_cases hj : j < l.length
        · simp [hall j hj] at hq
        · rw [padded_tail (by omega), hQ] at hq; cases hq
    · rw [padded_tail (by omega), hP] at hp; cases hp

/-- Finite check for a plain `(∼Q) 𝓦 R` at the start of the night. -/
def CheckW0 (Q R : Event → Bool) (l : List Event) : Prop :=
  (∃ k, k < l.length ∧ R (padded l k) = true ∧ ∀ j, j < k → Q (padded l j) = false) ∨
  (∀ j, j < l.length → Q (padded l j) = false)

instance (Q R l) : Decidable (CheckW0 Q R l) := by unfold CheckW0; infer_instance

theorem wuntil0_iff {Q R : Event → Bool} (hQ : Q .idle = false) (hR : R .idle = false)
    (l : List Event) :
    ((∼(ev Q)) 𝓦 ev R) (padded l) ↔ CheckW0 Q R l := by
  constructor
  · rintro (hall | ⟨k, hk, hj⟩)
    · refine Or.inr fun j _ => ?_
      have := hall j
      change ¬ Q (padded l j) = true at this
      simpa using this
    · change R (padded l k) = true at hk
      refine Or.inl ⟨k, ?_, hk, fun j hjk => ?_⟩
      · by_cases hc : k < l.length
        · exact hc
        · rw [padded_tail (by omega), hR] at hk; cases hk
      · have := hj j hjk
        change ¬ Q (padded l j) = true at this
        simpa using this
  · rintro (⟨k, -, hk, hj⟩ | hall)
    · refine Or.inr ⟨k, hk, fun j hjk hq => ?_⟩
      change Q (padded l j) = true at hq
      simp [hj j hjk] at hq
    · refine Or.inl fun j hq => ?_
      change Q (padded l j) = true at hq
      by_cases hj : j < l.length
      · simp [hall j hj] at hq
      · rw [padded_tail (by omega), hQ] at hq; cases hq

/-- The finite check for rule 3, one conjunct per part. -/
def Check3 (l : List Event) : Prop :=
  CheckU isSignal isFightAction isFinish l ∧
  CheckW0 isCall isStart l ∧
  CheckWU isFinish isCall isStart l ∧
  ∀ a b, CheckWU (isStartOf a b) (isSignalByOther a b) isFinish l

instance (l) : Decidable (Check3 l) := by unfold Check3; infer_instance

theorem rule3_iff (l : List Event) : rule3 (padded l) ↔ Check3 l := by
  have e1 := until_iff (P := isSignal) (Q := isFightAction) (R := isFinish) rfl rfl l
  have e2 := wuntil0_iff (Q := isCall) (R := isStart) rfl rfl l
  have e3 := wuntil_iff (P := isFinish) (Q := isCall) (R := isStart) rfl rfl rfl l
  have e4 := fun a b =>
    wuntil_iff (P := isStartOf a b) (Q := isSignalByOther a b) (R := isFinish) rfl rfl rfl l
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨e1.1 h1, e2.1 h2, e3.1 h3, fun a b => (e4 a b).1 (h4 a b)⟩
  · rintro ⟨c1, c2, c3, c4⟩
    exact ⟨e1.2 c1, ⟨e2.2 c2, e3.2 c3⟩, fun a b => (e4 a b).2 (c4 a b)⟩

theorem rule5_iff (l : List Event) :
    rule5 (padded l) ↔ CheckWU isStart isStart isFinish l :=
  wuntil_iff (P := isStart) (Q := isStart) (R := isFinish) rfl rfl rfl l

theorem rule7_iff (l : List Event) :
    rule7 (padded l) ↔ CheckWU isStart isFinish isSignal l :=
  wuntil_iff (P := isStart) (Q := isFinish) (R := isSignal) rfl rfl rfl l

/-! ## A good night at Lou's -/

/-- Ricky is new. -/
def tonight : List Event :=
  [ .arrive .bob, .arrive .angelFace, .arrive .ricky,
    .mention .bob .theWeather,
    .strip .bob, .strip .angelFace, .strip .ricky,
    .start .bob .angelFace, .signal .angelFace .tapOut, .finish,
    .start .ricky .bob, .signal .ricky .goLimp, .finish ]

def tonightsNewcomers : Name → Bool
  | .ricky => true
  | _ => false

/-- The eight rules are consistent: here is a night that keeps all of them. -/
theorem the_rules_are_consistent : Valid tonightsNewcomers (padded tonight) := by
  have r1 : rule1 (padded tonight) := rule1_of_check (by decide)
  refine ⟨r1, r1, (rule3_iff _).2 (by decide), rule4_of_check (by decide),
    (rule5_iff _).2 (by decide), rule6_of_check ?_, (rule7_iff _).2 (by decide),
    rule8_of_check ?_⟩
  · intro p; cases p <;> decide
  · intro p; cases p <;> decide

/-! ## A fight that never ends -/

def eternal : List Event := [ .strip .bob, .strip .angelFace, .start .bob .angelFace ]

/-- Rule 7 means it: a fight may legally go on forever. The rules do not
force any fight to end. -/
theorem rule7_permits_eternity :
    Valid (fun _ => false) (padded eternal) ∧
    ◇(ev isStart) (padded eternal) ∧ ¬ ◇(ev isFinish) (padded eternal) := by
  have r1 : rule1 (padded eternal) := rule1_of_check (by decide)
  refine ⟨⟨r1, r1, (rule3_iff _).2 (by decide), rule4_of_check (by decide),
    (rule5_iff _).2 (by decide), rule6_of_check ?_, (rule7_iff _).2 (by decide),
    fun _ hp => by cases hp⟩, ⟨2, rfl⟩, ?_⟩
  · intro p; cases p <;> decide
  · rintro ⟨n, hn⟩
    have := padded_all (l := eternal) (P := fun e => e.isFinish = false)
      (by decide) rfl n
    change (padded eternal n).isFinish = true at hn
    simp_all

end FightClub
