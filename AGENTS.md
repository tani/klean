# Repository policy

- Use safe Koka in project code and tests. Do not import `std/core/unsafe` or use unsafe primitives, unchecked casts, pointer identity, or effect-masking escape hatches. Do not implement these operations through FFI.
- Express kernel judgments as the fallback rules. Put acceleration algorithms in the shortcut module and attach them with the strategy DSL. Direct execution must evaluate only the rule. A missed or exhausted optional proof must fall through to that rule.
