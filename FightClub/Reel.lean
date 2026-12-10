import FightClub.Nights

/-!
# Reel changeover

Projector housekeeping: cue marks for the changeover between reels. Nothing
of interest in this file.
-/

namespace FightClub
open LTL Event

/-- Changeover cue. -/
theorem a_very_strange_time : body .narrator = body .tyler := rfl

/-- The first fight, in the parking lot outside Lou's:
"I want you to hit me as hard as you can." -/
def parkingLot : List Event :=
  [ .strip .narrator, .strip .tyler, .start .narrator .tyler,
    .signal .narrator .tapOut, .finish ]

/-- The founding fight of Fight Club broke rule 4. Only two guys to a fight,
and there was only ever one guy. -/
theorem the_first_fight_broke_rule_four : ¬ rule4 (padded parkingLot) :=
  fun h => absurd (h 2) (by decide)

/-- Under the rules, the narrator can never fight Tyler Durden. -/
theorem you_cannot_fight_tyler {σ : Night} (h4 : rule4 σ) (n : Nat) :
    σ n ≠ .start .narrator .tyler := by
  intro he
  have h := h4 n
  change (σ n).twoGuys = true at h
  rw [he] at h
  simp [twoGuys, a_very_strange_time] at h

/-- The narrator told us the whole story. -/
def theBook : Night := fun _ => .mention .narrator .fightClub

/-- So Tyler broke his own first rule. -/
theorem tyler_broke_his_own_rule :
    ¬ rule1 theBook ∧ ∃ p, body p = body .tyler ∧ theBook 0 = .mention p .fightClub :=
  ⟨fun h => h 0 rfl, .narrator, a_very_strange_time, rfl⟩

end FightClub
