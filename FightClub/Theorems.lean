import FightClub.Rules

/-!
# What the rules imply
-/

namespace FightClub
open LTL Event

/-- Shouting rule 1 does not make it a different rule. -/
theorem rule2_eq_rule1 : rule2 = rule1 := rfl

/-- Rule 3 as liveness: once someone signals, a finish follows. -/
theorem tapping_out_works {σ : Night} (h3 : rule3 σ) :
    ◇(ev isSignal) σ → ◇(ev isFinish) σ := by
  rintro ⟨n, hn⟩
  obtain ⟨k, hk, -⟩ := h3.1 n hn
  exact ⟨n + (1 + k), hk⟩

/-- Rule 7: if nobody ever signals, a fight that starts never finishes.
Fights go on as long as they have to, which may be forever (see
`rule7_permits_eternity`). -/
theorem no_signal_no_finish {σ : Night} (h7 : rule7 σ) (hs : □(∼(ev isSignal)) σ) :
    □(ev isStart ⟹ ○(□(∼(ev isFinish)))) σ := by
  intro n hst
  rcases h7 n hst with hall | ⟨k, hk, -⟩
  · exact hall
  · exact absurd hk (hs (n + (1 + k)))

/-- Rules 3 and 7 together: once a fight starts, a finish follows if and
only if someone yells stop, goes limp or taps out. -/
theorem a_fight_ends_iff_someone_signals {σ : Night} (h3 : rule3 σ) (h7 : rule7 σ) :
    □(ev isStart ⟹ ○(◇(ev isSignal) ⟺ ◇(ev isFinish))) σ := by
  intro n hst
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm, -⟩ := h3.1 (n + (1 + k)) hk
    refine ⟨k + (1 + m), ?_⟩
    change isFinish (σ (n + (1 + (k + (1 + m))))) = true
    change isFinish (σ (n + (1 + k) + (1 + m))) = true at hm
    rwa [show n + (1 + (k + (1 + m))) = n + (1 + k) + (1 + m) by omega]
  · rintro ⟨k, hk⟩
    rcases h7 n hst with hall | ⟨j, hj, -⟩
    · exact absurd hk (hall k)
    · exact ⟨j, hj⟩

/-- Rules 4 and 8: a newcomer who only has himself to fight cannot keep the
rules. He has to fight, and there is nobody to fight. -/
theorem lonely_newcomer {σ : Night} {newcomer : Name → Bool} {p : Name}
    (h4 : rule4 σ) (h8 : rule8 newcomer σ) (hnew : newcomer p = true)
    (harrives : ◇(ev (isArrive p)) σ)
    (alone : ∀ n a b, σ n = .start a b → body a = body p ∧ body b = body p) :
    False := by
  obtain ⟨n, hn⟩ := harrives
  obtain ⟨m, hm⟩ := h8 p hnew n hn
  obtain ⟨a, b, he, -⟩ := involves_start hm
  have he' : σ (n + m) = .start a b := he
  have h := h4 (n + m)
  change (σ (n + m)).twoGuys = true at h
  have ⟨ha, hb⟩ := alone _ _ _ he'
  rw [he'] at h
  simp [twoGuys, ha, hb] at h

/-- Tyler's speech. "The first rule of Fight Club is..." is itself a sentence
about Fight Club. -/
def theSpeech : Event := .mention .tyler .fightClub

/-- The rules cannot be taught without breaking the first one. -/
theorem announcing_the_rules_breaks_rule_one {σ : Night} :
    (∃ n, σ n = theSpeech) → ¬ rule1 σ := by
  rintro ⟨n, hn⟩ h1
  apply h1 n
  change (σ n).mentionsFightClub = true
  rw [hn]; rfl

/-! ## The meta joke -/

/-- You, reading this file, at every moment you spend reading it. -/
def readingThisFile : Night := fun _ => .mention .you .fightClub

/-- You are breaking rule 1 right now. -/
theorem you_are_breaking_rule_one : ¬ rule1 readingThisFile :=
  fun h => h 0 rfl

/-- And so is Lean: this theorem's own name is about Fight Club. -/
theorem this_theorem_talks_about_fight_club : (decl_name%).getRoot = `FightClub := rfl

end FightClub
