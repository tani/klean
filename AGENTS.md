# Repository policy

- Use safe Koka in project code and tests. Do not import `std/core/unsafe` or use unsafe primitives, unchecked casts, pointer identity, or effect-masking escape hatches. Do not implement these operations through FFI.
- Express kernel judgments as the fallback rules. Put acceleration algorithms in the shortcut module and attach them with the strategy DSL. Direct execution must evaluate only the rule. A missed or exhausted optional proof must fall through to that rule.

## Kernel rules and shortcuts

Keep the NbE evaluator in `src/nbe.kk` and the typing and conversion rules in `src/kernel.kk` functional. Write each rule so that removing its shortcut annotations leaves the complete derivation. The rule may recurse indefinitely. Keep fuel, retry order, and cutoff handling in `src/strategy.kk`, where the `search` handler can interpret the same computation in either mode.

Implement kernel shortcuts in `src/shortcuts.kk`. At the point of use, write `with … { candidate }` above the ordinary rule. Keep work needed only by the candidate inside that delayed block so the internal `Direct` test strategy can skip it entirely. Choose the combinator by what the candidate establishes:

- `with proven` supplies a sufficient proof. A false test leaves the judgment open.
- `with known` supplies a definitive result. `Just(False)` settles a Boolean judgment, while `Nothing` runs the rule.
- `with first-step` supplies one valid reduction. A miss tries the ordinary reduction rule.
- `with implementation` supplies a complete alternative that preserves the judgment for every input covered by the rule.

Check new shortcuts against `Direct` on small terminating examples, including a near miss. Both modes must agree on acceptance and rejection. Exhausting a search budget may trigger fallback or retry and must never determine a judgment.

Give the most weight to end-to-end build times and verification on large inputs such as the complete `Init` export. Prefer optimizations that simplify shared work across inputs. When only one benchmark benefits, favor the clearer rule over adding a special case to meet a timing target.
