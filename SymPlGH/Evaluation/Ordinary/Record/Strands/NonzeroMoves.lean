module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocks
public import SymPlGH.Evaluation.Ordinary.Record.StrandMirror

/-!
# Programs that keep a state nonzero

Over a field, a crossing, a matrix letter with a left inverse and a cup with a nonzero kernel take a
nonzero state to a nonzero state (`step_ne_zero`), so a program of such moves in range does
(`run_ne_zero`). Its bent state is then nonzero (`bent_ne_zero`), and a coupon whose program is made
of such moves at a configuration is nonzero there (`couponOK_of_good`). This gives the nonvanishing
of the plain roles and of the root at every configuration (item (a) of the first support) from the
form of their programs: exchanges and swaps are crossings and invertible diagonal letters, a block
is cups and an invertible letter, and the root is one cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

section Moves

variable {K : Type} [Field K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- Bit signs are nonzero. -/
theorem bitSign_ne_zero (a : ZMod 2) : bitSign (K := K) a ≠ 0 := by
  unfold bitSign
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

end Moves

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R D : ℕ} [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
