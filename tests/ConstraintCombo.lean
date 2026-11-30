import Init.Omega.Constraint

open Lean.Omega
namespace ConstraintCombo

theorem signs : Constraint.combo (-2) ⟨some 1, some 3⟩ 3 ⟨some (-2), some 4⟩ =
    ⟨some (-12), some 10⟩ := rfl

theorem unbounded : Constraint.combo 2 ⟨none, some 3⟩ 1 ⟨some (-1), none⟩ =
    ⟨none, none⟩ := rfl

theorem zeroImpossible : Constraint.combo 0 ⟨some 5, some 1⟩ 1 ⟨some 0, some 0⟩ =
    ⟨some 5, some 1⟩ := rfl

theorem zeroNonempty : Constraint.combo 0 ⟨none, some 7⟩ 0 ⟨some 1, some 2⟩ =
    ⟨some 0, some 0⟩ := rfl

theorem openBound (x : Int) : Constraint.combo 1 ⟨some x, none⟩ 0 ⟨none, none⟩ =
    ⟨some (1 * x + 0), none⟩ := rfl

theorem offByOne :
    (Constraint.combo (-2) ⟨some 1, some 3⟩ 3 ⟨some (-2), some 4⟩).lowerBound ≠
    some (-11) := by decide

end ConstraintCombo
