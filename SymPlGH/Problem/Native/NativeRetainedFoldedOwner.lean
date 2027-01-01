module

public import SymPlGH.Problem.Native.NativeBodyInverseCup
public import SymPlGH.Problem.Native.NativeRootedBody

/-!
# Keep the opposite vacuum of the new folded owner

The assigned current receives its genuine inverse-bank cup. Its
dual stays an old output to the new decoder. The opposite occupied
slot remains an input of the new natural owner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Port" => NativeBodyPort R embed I

section

attribute [local irreducible] Paid.identity Paid.tensor Paid.series Paid.inputAlong Paid.outputAlong
  Reindex.rightUnit Reindex.assocRight

set_option maxRecDepth 1650 in
/-- Curry the last occupied slot of the original body and expose
its actual mate. Every new factor is a paid operation on that cut. -/
def Paid.foldLastInput {B N Nd Y : Port}
    (body : (B.tensor N).Paid Y) (cup : (empty : Port).Paid (N.tensor Nd)) : B.Paid (Y.tensor Nd) := by
  let opened := Paid.tensor (A := B) (B := B) (C := empty) (D := N.tensor Nd) (Paid.identity B) cup
  let born := (opened.inputAlong (Reindex.rightUnit B)).outputAlong (Reindex.assocRight B N Nd).symm
  let finish := Paid.tensor (A := B.tensor N) (B := Y) (C := Nd) (D := Nd) body (Paid.identity Nd)
  exact born.series finish

end

set_option maxRecDepth 1750 in
/-- The two marked current indices are read directly on the
occupied cup. The opposite owner's input is unchanged. -/
theorem Paid.foldLastInput_entry {B N Nd Y : Port}
    (body : (B.tensor N).Paid Y) (cup : (empty : Port).Paid (N.tensor Nd))
    (x : B.Index) (y : Y.Index) (d : Nd.Index) :
    (body.foldLastInput cup).matrix (y,d) x =
      ∑ a : N.Index, body.matrix y (x,a) * cup.matrix (a,d) () := by
  change (∑ q : (B.Index × N.Index) × Nd.Index,
    (body.matrix y q.1 * (1 : Matrix Nd.Index Nd.Index ℂ) d q.2) *
      ((1 : Matrix B.Index B.Index ℂ) q.1.1 x * cup.matrix (q.1.2,q.2) ())) = _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq']

variable {U : Type} [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  {ell : left.Label} (T : left.InverseBankVacuum right.control ell (source one))

local notation "LeftSlot[" x "]" => leftBankPort (sources := source) (one := one) left right x
local notation "RightSlot[" x "]" => rightBankPort (sources := source) (one := one) left right x
local notation "Pairing" => (left.inverseEvaluationRow T.inverse ell)ᴴ

end SymPlGH.TwoSorted.NativeBodyPort
