import FightClub.Nights

/-!
# A verified rule checker

`checkNight newcomer l` runs the rules on a finite script `l`, padded with
silence forever. `checkNight_iff` proves it returns `true` exactly when the
night keeps all eight LTL rules. A test result is therefore a fact about the
rules themselves, not about some separate implementation of them.
-/

namespace FightClub
open LTL Event

/-! ## The finite checks, one per rule (rule 2 is rule 1) -/

abbrev Check5 (l : List Event) : Prop := CheckWU isStart isStart isFinish l
abbrev Check7 (l : List Event) : Prop := CheckWU isStart isFinish isSignal l

def Check1 (l : List Event) : Prop :=
  ∀ i, i < l.length → (padded l i).mentionsFightClub = false

def Check4 (l : List Event) : Prop :=
  ∀ i, i < l.length → (padded l i).twoGuys = true

def Check6 (l : List Event) : Prop :=
  ∀ p, (∀ i, i < l.length → (padded l i).involves p = false) ∨
    ∃ k, k < l.length ∧ (padded l k).isStrip p = true ∧
      ∀ j, j < k → (padded l j).involves p = false

def Check8 (newcomer : Name → Bool) (l : List Event) : Prop :=
  ∀ p, newcomer p = true → ∀ i, i < l.length → (padded l i).isArrive p = true →
    ∃ k, k < l.length ∧ (padded l (i + k)).involves p = true

instance (l) : Decidable (Check1 l) := by unfold Check1; infer_instance
instance (l) : Decidable (Check4 l) := by unfold Check4; infer_instance
instance (l) : Decidable (Check6 l) := by unfold Check6; infer_instance
instance (nc l) : Decidable (Check8 nc l) := by unfold Check8; infer_instance

/-! ## Each check is equivalent to its rule -/

theorem rule1_iff (l : List Event) : rule1 (padded l) ↔ Check1 l := by
  refine ⟨fun h i _ => ?_, rule1_of_check⟩
  have := h i
  change ¬ (padded l i).mentionsFightClub = true at this
  simpa using this

theorem rule4_iff (l : List Event) : rule4 (padded l) ↔ Check4 l :=
  ⟨fun h i _ => h i, rule4_of_check⟩

theorem rule6_iff (l : List Event) : rule6 (padded l) ↔ Check6 l := by
  refine ⟨fun h p => ?_, rule6_of_check⟩
  rcases h p with hall | ⟨k, hk, hj⟩
  · refine Or.inl fun i _ => ?_
    have := hall i
    change ¬ (padded l i).involves p = true at this
    simpa using this
  · change (padded l k).isStrip p = true at hk
    refine Or.inr ⟨k, ?_, hk, fun j hjk => ?_⟩
    · by_cases hc : k < l.length
      · exact hc
      · rw [padded_tail (by omega)] at hk; cases hk
    · have := hj j hjk
      change ¬ (padded l j).involves p = true at this
      simpa using this

theorem rule8_iff (nc : Name → Bool) (l : List Event) :
    rule8 nc (padded l) ↔ Check8 nc l := by
  refine ⟨fun h p hp i _ ha => ?_, rule8_of_check⟩
  obtain ⟨k, hk⟩ := h p hp i ha
  change (padded l (i + k)).involves p = true at hk
  refine ⟨k, ?_, hk⟩
  by_cases hc : k < l.length
  · exact hc
  · rw [padded_tail (by omega)] at hk; cases hk

/-! ## The whole checker -/

def Check (nc : Name → Bool) (l : List Event) : Prop :=
  Check1 l ∧ Check3 l ∧ Check4 l ∧ Check5 l ∧ Check6 l ∧ Check7 l ∧ Check8 nc l

instance (nc l) : Decidable (Check nc l) := by unfold Check; infer_instance

theorem valid_iff_check (nc : Name → Bool) (l : List Event) :
    Valid nc (padded l) ↔ Check nc l := by
  constructor
  · rintro ⟨h1, -, h3, h4, h5, h6, h7, h8⟩
    exact ⟨(rule1_iff l).1 h1, (rule3_iff l).1 h3, (rule4_iff l).1 h4,
      (rule5_iff l).1 h5, (rule6_iff l).1 h6, (rule7_iff l).1 h7, (rule8_iff nc l).1 h8⟩
  · rintro ⟨c1, c3, c4, c5, c6, c7, c8⟩
    have r1 := (rule1_iff l).2 c1
    exact ⟨r1, r1, (rule3_iff l).2 c3, (rule4_iff l).2 c4, (rule5_iff l).2 c5,
      (rule6_iff l).2 c6, (rule7_iff l).2 c7, (rule8_iff nc l).2 c8⟩

/-- Run all eight rules on a night. -/
def checkNight (nc : Name → Bool) (l : List Event) : Bool := decide (Check nc l)

/-- The checker is correct: it says yes exactly on valid nights. -/
theorem checkNight_iff (nc : Name → Bool) (l : List Event) :
    checkNight nc l = true ↔ Valid nc (padded l) := by
  simp [checkNight, valid_iff_check]

/-- Which rules a night breaks. Rule `n` is listed exactly when
`ruleN_iff` says that rule fails. -/
def violations (nc : Name → Bool) (l : List Event) : List Nat :=
  [ (1, decide (Check1 l)), (2, decide (Check1 l)), (3, decide (Check3 l)),
    (4, decide (Check4 l)), (5, decide (Check5 l)), (6, decide (Check6 l)),
    (7, decide (Check7 l)), (8, decide (Check8 nc l)) ].filterMap
    fun (n, ok) => if ok then none else some n

theorem violations_nil_iff (nc : Name → Bool) (l : List Event) :
    violations nc l = [] ↔ Valid nc (padded l) := by
  rw [valid_iff_check]
  simp only [violations, Check, List.filterMap_cons, List.filterMap_nil]
  by_cases h1 : Check1 l <;> by_cases h3 : Check3 l <;> by_cases h4 : Check4 l <;>
    by_cases h5 : Check5 l <;> by_cases h6 : Check6 l <;> by_cases h7 : Check7 l <;>
    by_cases h8 : Check8 nc l <;> simp_all

end FightClub
