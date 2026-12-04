import Blaster

namespace Tests.Issue513

-- Issues:
--  - https://github.com/input-output-hk/Lean-blaster/issues/513
-- Diagnosis:
--   - #blaster can stall while reading a Z3 counterexample when a constructor argument contains the string "(".
--     The response reader counts the opening parenthesis inside the string and waits for
--     another line after Z3 has finished writing the value.
-- Modifications:
--   Instead of counting parentheses, we let Z3 output a marker line after the counterexample and wait for that marker.

/--
info: ✅ Expected Falsified
---
info: Counterexample:
---
info:  - x: (Option.some "(")
-/
#guard_msgs (whitespace := lax) in
#blaster (gen-cex: 1) (solve-result: 1)
  [∀ (x : Option String), x ≠ some "("]

end Tests.Issue513
