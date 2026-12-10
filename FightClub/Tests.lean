import FightClub.Check
import FightClub.Reel

/-!
# Unit tests

Every `#guard` runs during `lake build`. A failing one fails the build.
Each night breaks exactly the rules listed next to it.
-/

namespace FightClub.Tests
open FightClub

def nobodyNew : Name → Bool := fun _ => false
def rickyNew : Name → Bool := fun p => p == .ricky

-- the two example nights keep every rule
#guard violations tonightsNewcomers tonight == []
#guard violations nobodyNew eternal == []

-- talking about other things is fine
#guard violations nobodyNew [.mention .bob .soap, .mention .lou .theWeather] == []

-- 1 and 2: the speech itself
#guard violations nobodyNew [theSpeech] == [1, 2]

-- crowd noise between a tap-out and the finish is fine
#guard violations nobodyNew
  [.strip .bob, .strip .lou, .start .bob .lou, .signal .bob .tapOut,
   .mention .lou .theWeather, .idle, .finish] == []

-- ... unless the crowd is talking about Fight Club
#guard violations nobodyNew
  [.strip .bob, .strip .lou, .start .bob .lou, .signal .bob .tapOut,
   .mention .lou .fightClub, .finish] == [1, 2]

-- 3: a tap-out, and the fight is never called
#guard violations nobodyNew
  [.strip .bob, .strip .lou, .start .bob .lou, .signal .bob .tapOut] == [3]

-- 3: a tap-out, then the next fight starts before this one is called (also 5)
#guard violations nobodyNew
  [.strip .bob, .strip .lou, .strip .ricky, .strip .mechanic,
   .start .bob .lou, .signal .bob .tapOut, .start .ricky .mechanic,
   .signal .ricky .goLimp, .finish] == [3, 5]

-- 4: one guy
#guard violations rickyNew
  [.arrive .ricky, .strip .ricky, .start .ricky .ricky, .signal .ricky .tapOut, .finish]
  == [4]

-- 5: two fights at once (also 3: Bob taps out of Ricky's fight)
#guard violations nobodyNew
  [.strip .bob, .strip .lou, .strip .ricky, .strip .mechanic,
   .start .bob .lou, .start .ricky .mechanic, .signal .bob .tapOut, .finish]
  == [3, 5]

-- 3: Marla yells stop from the crowd
#guard violations nobodyNew
  [.strip .bob, .strip .lou, .start .bob .lou, .signal .marla .yellStop, .finish] == [3]

-- 3: a finish with no fight on (first thing in the night, or twice in a row)
#guard violations nobodyNew [.finish] == [3]
#guard violations tonightsNewcomers (tonight ++ [.finish]) == [3]

-- 3: a tap-out with no fight on
#guard violations nobodyNew [.strip .bob, .signal .bob .tapOut, .finish] == [3]

-- 6: Lou kept his shirt on
#guard violations nobodyNew
  [.strip .bob, .start .bob .lou, .signal .lou .tapOut, .finish] == [6]

-- 7: a fight that just stops
#guard violations nobodyNew [.strip .bob, .strip .lou, .start .bob .lou, .finish] == [7]

-- 8: a newcomer who only watched
#guard violations rickyNew [.arrive .ricky, .mention .ricky .ikeaFurniture] == [8]

-- the twist
#guard violations nobodyNew parkingLot == [4]

-- the same results as theorems, through the verified checker
example : Valid tonightsNewcomers (padded tonight) :=
  (checkNight_iff _ _).1 (by decide)

example : ¬ Valid nobodyNew (padded parkingLot) := by
  rw [← checkNight_iff]; decide

end FightClub.Tests
