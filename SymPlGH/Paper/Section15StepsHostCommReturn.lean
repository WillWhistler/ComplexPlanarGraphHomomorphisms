module

public import SymPlGH.Paper.Section15StepsHostCommCorner
public import SymPlGH.Paper.Section15StepsHostCommMate
public import SymPlGH.Paper.Section15StepsHostCommSlot
public import SymPlGH.Paper.Section15StepsHostCommRight
public import SymPlGH.Paper.Section15StepsHostCommProj
public import SymPlGH.Paper.Section15StepsHostCommProd

/-! Columns of maps of a wire with the list algebra adjoined. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Paper.Section15Steps.Corner
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {k : ℕ} (sort : Fin k → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)


variable (Pv : F.Carrier Y) (r : Fin k) (a : F.X (sort r))
  (hmate : ∀ b, passageBlock (Pv.pass (sort r)) a b = (passageBlock (P.pass (sort r)) b a)ᵀ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "pₐ" => placeOne F sort r a

include hmate in
/-- Evaluating the two-sided compression amounts to projecting to the returning string. -/
theorem listColumns_compress {X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ} (h : ListRightLinear sort P X) :
    listColumns F sort (adjLeft F sort pₐ * (X * adjLeft F sort pₐ)) =
      returnProj F sort (P.tensor Pv) pₐ *ᵥ listColumns F sort X := by
  rw [listColumns_left, returnProj, ← Matrix.mulVec_mulVec]
  congr 1
  funext ⟨n,x,y⟩
  exact (listColumns_mul_adjLeft_placeOne sort P h r a n x y).trans
    (adjRight_tensor_mate sort P Pv r a hmate _ n x y).symm

include hmate in
/-- Exact support test, in both directions. -/
theorem mem_listRightCorner_iff {X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
    (h : ListRightLinear sort P X) :
    X ∈ listRightCorner sort P pₐ ↔
      returnProj F sort (P.tensor Pv) pₐ *ᵥ listColumns F sort X = listColumns F sort X := by
  have hi : F.frameProd sort pₐ pₐ = pₐ := by
    simpa only [ite_true, placeOne] using listGamma_mul F sort r a a
  rw [listRightCorner_iff sort P pₐ hi h, ← listColumns_compress sort P Pv r a hmate h]
  refine ⟨fun hx => congrArg (listColumns F sort) hx, fun hx => ?_⟩
  have h' : (⟨_,listRightLinear_sandwich sort P pₐ h⟩ :
      { W : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ // ListRightLinear sort P W }) = ⟨X,h⟩ :=
    (listColumns_right_linear_bijective sort P).1 hx
  exact congrArg Subtype.val h'

/-- The returning string is precisely the algebra of operators on the corner wire
commuting with its right action. The bijection sends an operator to its unit columns. -/
def returningColumnsEquiv
    (D : Matrix (F.Tup sort × (Y × Y)) (F.Tup sort × (Y × Y)) ℂ)
    (hD : returnProj F sort (P.tensor Pv) pₐ = D)
    (hm : ∀ b, passageBlock (Pv.pass (sort r)) a b = (passageBlock (P.pass (sort r)) b a)ᵀ) :
    listRightCorner sort P pₐ ≃ₗ[ℂ] listFixed D := by
  let L : listRightCorner sort P pₐ →ₗ[ℂ] listFixed D :=
    (cornerColumns sort P pₐ).codRestrict (listFixed D) fun X => by
      rw [← hD]
      exact (mem_listRightCorner_iff sort P Pv r a hm X.property.1).mp X.property
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro X W h
    have h' : (⟨X.1,X.2.1⟩ :
        { T : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ // ListRightLinear sort P T }) = ⟨W.1,W.2.1⟩ :=
      (listColumns_right_linear_bijective sort P).1 (congrArg Subtype.val h)
    have he := congrArg Subtype.val h'
    exact Subtype.ext he
  · intro t
    obtain ⟨⟨X,hX⟩,ht⟩ := (listColumns_right_linear_bijective sort P).2 t.1
    change listColumns F sort X = t.1 at ht
    refine ⟨⟨X,(mem_listRightCorner_iff sort P Pv r a hm hX).mpr ?_⟩, Subtype.ext ht⟩
    rw [hD,ht]
    exact t.2

end SymPlGH.Paper.Section15Steps.Corner

