/-!
Editing only the proof of a theorem should not re-elaborate the commands below it
(`Elab.reuseBelowProofEdit`). Commands below print with `dbg_trace` whenever they are elaborated,
so `b`/`c` should be printed once here, not again after the edit.
-/

theorem a : True := by
  trivial
--^ sync
--^ insert: " "

example : True := by
  dbg_trace "b"; trivial

example : True := by
  dbg_trace "c"; trivial
--^ collectDiagnostics

/-! With the option off, everything below the edit is re-elaborated as before: `b`/`c` twice. -/
-- RESET
set_option Elab.reuseBelowProofEdit false

theorem a : True := by
  trivial
--^ sync
--^ insert: " "

example : True := by
  dbg_trace "b"; trivial

example : True := by
  dbg_trace "c"; trivial
--^ collectDiagnostics

/-! Editing the statement is not a proof-only edit: `b`/`c` twice. -/
-- RESET
theorem a : True := by
          --^ sync
          --^ change: "True" "(True)"
  trivial

example : True := by
  dbg_trace "b"; trivial

example : True := by
  dbg_trace "c"; trivial
--^ collectDiagnostics

/-! `#print axioms` observes proofs, so nothing below is reused: `b` twice. -/
-- RESET
theorem a : True := by
  trivial
--^ sync
--^ insert: " "

example : True := by
  dbg_trace "b"; trivial

#print axioms a
--^ collectDiagnostics

/-!
Positions of reused results move with the edit: the error below must be reported one line further
down after inserting a line break into the proof above, and `b` must not be printed again.
-/
-- RESET
theorem a : True := by
  trivial
--^ sync
--^ insert: "\n "

example : False := by
  dbg_trace "b"; trivial
--^ collectDiagnostics

/-! Whitespace-only edit after a non-theorem command: `b` is not printed again. -/
-- RESET
def d (n : Nat) : Nat := n + 1
                            --^ sync
                            --^ insert: "\n"

example : d 1 = 2 := by
  dbg_trace "b"; rfl
--^ collectDiagnostics

/-! Whitespace inside a non-theorem command is not covered: `b` twice. -/
-- RESET
def d (n : Nat) : Nat := n + 1
                       --^ sync
                       --^ insert: " "

example : d 1 = 2 := by
  dbg_trace "b"; rfl
--^ collectDiagnostics

/-!
Goals of reused commands are still found at the right place after the edit moved them (same line,
different byte offset).
-/
-- RESET
theorem a : True := by
  trivial
--^ sync
--^ insert: "  "

example (n : Nat) : n = n := by
  dbg_trace "b"; rfl
               --^ goals

/-!
A half-typed proof line is a parse error that ends the theorem right before the next command, which
still parses the same: `b` (which uses `a`) is not printed again.
-/
-- RESET
theorem a : True := by
  trivial
       --^ sync
       --^ insert: "\n  exact ("

example : True := by
  dbg_trace "b"; exact a
--^ collectDiagnostics

/-!
A half-typed tactic in the middle of a proof: the theorem ends at the parse error and the rest of
the proof is skipped, but the next command still lines up with the old one, so `b` is not printed
again.
-/
-- RESET
theorem a : True := by
                    --^ sync
                    --^ insert: "\n  gri"
  trivial

example : True := by
  dbg_trace "b"; exact a
--^ collectDiagnostics

/-!
A keyword typed into a proof ends the theorem; its parse error is reported while parsing the next
command, so it must still show up when that command is reused (`b` is not printed again).
-/
-- RESET
theorem a : True := by
                    --^ sync
                    --^ insert: "\n  at"
  trivial

example : True := by
  dbg_trace "b"; exact a
--^ collectDiagnostics

/-!
Editing text that belongs to no command (the rest of a proof that the parser skipped after a parse
error): the next command did not change, it only moved, so `b` is not printed again.
-/
-- RESET
theorem a : True := by
  trivial x]
        --^ sync
        --^ change: "x" ""

example : True := by
  dbg_trace "b"; exact a
--^ collectDiagnostics
