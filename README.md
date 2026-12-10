# Fight Club, formalised

The eight rules of Fight Club (1999 film wording) as linear temporal logic in
Lean 4. No dependencies: core Lean only, toolchain `v4.35.0`.

    lake build

| File | What's in it |
|---|---|
| `FightClub/LTL.lean` | A small shallow-embedded LTL: □ ◇ ○ 𝓤 𝓦 over traces `Nat → α` |
| `FightClub/Model.lean` | Names, bodies, events (arrive, strip, start, signal, finish, mention) |
| `FightClub/Rules.lean` | `rule1` … `rule8` and `Valid` |
| `FightClub/Theorems.lean` | What follows from the rules |
| `FightClub/Nights.lean` | Finite nights, a decision procedure, and two concrete nights |
| `FightClub/Reel.lean` | Projector housekeeping |

Headline results:

- `rule2_eq_rule1`: shouting it adds nothing (`rfl`).
- `a_fight_ends_iff_someone_signals`: once a fight starts, it ends exactly when someone yells stop, goes limp or taps out. Crowd noise in between is fine.
- Rule 3 also covers who may stop a fight: only the two fighters can signal, and nothing is called between fights.
- `rule7_permits_eternity`: a legal night with a fight that never ends.
- `lonely_newcomer`: a newcomer with nobody else to fight cannot keep rules 4 and 8.
- `announcing_the_rules_breaks_rule_one`: the rules cannot be taught.
- `the_rules_are_consistent`: an explicit night at Lou's that keeps all eight.
- `you_are_breaking_rule_one`: so are you, reading this.

## Testing

- `FightClub/Check.lean`: `checkNight` runs the rules on a finite night, and
  `checkNight_iff` proves it agrees exactly with the LTL rules. `violations`
  lists which rules a night breaks.
- `FightClub/Tests.lean`: `#guard` unit tests, one per rule. They run during
  `lake build`.
- `lake exe simulate [nights] [seed]`: random honest nights, single-rule
  mutations (each must be caught by its target rule) and chaos nights. It
  exits 1 if anything is off.
