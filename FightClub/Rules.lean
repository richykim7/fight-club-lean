import FightClub.Model

/-!
# The rules

"Gentlemen, welcome to Fight Club."

Each rule is a temporal formula over a night. `newcomer p` says that tonight is
`p`'s first night.
-/

namespace FightClub
open LTL Event

/-- 1. You do not talk about Fight Club. -/
def rule1 : Formula Event := □(∼(ev mentionsFightClub))

/-- 2. YOU DO NOT TALK ABOUT FIGHT CLUB. -/
def rule2 : Formula Event := □(∼(ev mentionsFightClub))

/-- After a signal the fight finishes, and nothing fight-related happens
first. Crowd noise in between is fine. -/
def signalEndsFight : Formula Event :=
  □(ev isSignal ⟹ ○((∼(ev isFightAction)) 𝓤 ev isFinish))

/-- Nothing is called between fights: from the start of the night, and after
each finish, nobody signals and nothing finishes until the next fight starts. -/
def noCallsBetweenFights : Formula Event :=
  ((∼(ev isCall)) 𝓦 ev isStart) ⋀ □(ev isFinish ⟹ ○((∼(ev isCall)) 𝓦 ev isStart))

/-- Only the two fighters can stop their fight: spectators can't tap out. -/
def onlyFightersSignal : Formula Event :=
  ∀ₗ a, ∀ₗ b, □(ev (isStartOf a b) ⟹ ○((∼(ev (isSignalByOther a b))) 𝓦 ev isFinish))

/-- 3. Someone yells "Stop!", goes limp, taps out: the fight is over.
"Someone" is one of the two fighters, and "the fight" is the one in progress. -/
def rule3 : Formula Event := signalEndsFight ⋀ noCallsBetweenFights ⋀ onlyFightersSignal

/-- 4. Only two guys to a fight. -/
def rule4 : Formula Event := □(ev twoGuys)

/-- 5. One fight at a time, fellas: once a fight starts, no other fight starts
until it finishes. -/
def rule5 : Formula Event := □(ev isStart ⟹ ○((∼(ev isStart)) 𝓦 ev isFinish))

/-- 6. No shirts, no shoes: nobody fights before stripping. -/
def rule6 : Formula Event := ∀ₗ p, (∼(ev (involves p))) 𝓦 ev (isStrip p)

/-- 7. Fights will go on as long as they have to: once a fight starts, it
does not finish until someone signals. -/
def rule7 : Formula Event := □(ev isStart ⟹ ○((∼(ev isFinish)) 𝓦 ev isSignal))

/-- 8. If this is your first night at Fight Club, you have to fight. -/
def rule8 (newcomer : Name → Bool) : Formula Event :=
  ∀ₗ p, lift (newcomer p = true) ⟹ □(ev (isArrive p) ⟹ ◇(ev (involves p)))

/-- A night that keeps all eight rules. -/
def Valid (newcomer : Name → Bool) : Formula Event :=
  rule1 ⋀ rule2 ⋀ rule3 ⋀ rule4 ⋀ rule5 ⋀ rule6 ⋀ rule7 ⋀ rule8 newcomer

end FightClub
