module

public import SymPlGH.Problem.Marked.MarkedBoundaryUnitPadding
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.NativeRight.NativeRightClassProjection
public import SymPlGH.Problem.Marked.MarkedNeutralClassProduct
public import SymPlGH.Problem.Native.NativeCodeHostCup
public import SymPlGH.Problem.Native.NativeCodeSiteInclusions

/-!
# The original one-site neutral class generators

The fine projector supplies the actual equality product and its
reflected COPY at the original class chart. The original isolated
vertex gives the uniform code unit at its exact fixed length.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J C : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart true R colour emb d J C)
  (control : CheckerboardEncoderControl R true colour emb)

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append site site
local notation "pin" => singleHostNumbering colour
local notation "H" => physicalPinChart pin
local notation "D" => (H * T.neutralChart)
local notation "Δ" => coordinateCopy (C := J)
local notation "α" => balancedCopyScale T.fineWidth

include control in
/-- Use the original fine projection at both COPY inputs, with
one fixed field price after normalizing the class vectors. -/
theorem exists_paidRightFineClassProduct
    (root : P.field.K) (rootRead : emb root = α) :
    ∃ G : MarkedRectangularOperator R two site 0 0,
      ∃ price : P.field.K, price ≠ 0 ∧ G.table.map emb = emb price • (D * Δᴴ * (orderedProductChart D D)ᴴ) := by
  have z : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
    funext i; fin_cases i <;> rfl
  let Q := T.fineProj
  let G := (Q.decoderProduct Q).castWordsAndCurrents rfl rfl z rfl
  let price := T.fineScale*T.fineScale / root
  have live : root ≠ 0 := (map_ne_zero emb).mp (rootRead.symm ▸ balancedCopyScale_ne_zero _ T.finePositive)
  refine ⟨G,price,div_ne_zero (mul_ne_zero T.fineLive T.fineLive) live,?_⟩
  have read := table_map_neutralClassProduct Q pin (singleHostNumbering_complete _ control.complete) emb
    T.fineScale T.fine T.fineWidth T.fineRead
  have priceRead : emb price = emb (T.fineScale*T.fineScale) * α⁻¹ := by
    change emb (T.fineScale*T.fineScale / root) = _
    rw [map_div₀,rootRead,div_eq_mul_inv]
  rw [table_castWordsAndCurrents,priceRead]
  simpa only [Matrix.mul_smul,Matrix.smul_mul,smul_smul] using read

include control in
/-- The reflected product is the genuine paid COPY for the
one-site original class chart. -/
theorem exists_paidRightFineClassCopy
    (root : P.field.K) (rootRead : emb root = α) :
    ∃ G : MarkedRectangularOperator R site two 0 0,
      ∃ price : P.field.K, price ≠ 0 ∧ G.table.map emb = emb price • (orderedProductChart D D * Δ * Dᴴ) := by
  obtain ⟨G,price,live,read⟩ := T.exists_paidRightFineClassProduct control root rootRead
  refine ⟨G.adjoint control.mirror,control.conjugate price,(map_ne_zero _).mpr live,?_⟩
  rw [G.table_map_adjoint control.mirror emb control.edge control.left control.right,read,
    Matrix.conjTranspose_smul, ← control.compatible]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] in
private def uniformRightSite : MarkedRectangularOperator R Fin.elim0 site 0 0 where
  gadget := ResidueBoundaryGadget.unitBoundary R (operatorContour Fin.elim0 site)
  entry i := i.elim0
  exit i := by
    rw [ResidueBoundaryGadget.unitBoundary_portCurrent]
    simp [ResiduePalette.CurrentNeutral]

include control in
/-- The original isolated vertex supplies the uniform class
unit in the actual physical cut, including its chart length. -/
theorem exists_paidRightFineClassUnit
    (typed : ∀ i, shoreSide (colour i) = true)
    (root : P.field.K) (rootRead : emb root = α) :
    ∃ G : MarkedRectangularOperator R Fin.elim0 site 0 0,
      root ≠ 0 ∧ G.table.map emb = emb root • (Matrix.of fun x (_ : Fin 0 → Colour) => (D *ᵥ 1) x) := by
  let U := uniformRightSite (R := R)
  have live : α ≠ 0 := balancedCopyScale_ne_zero _ T.finePositive
  let f := T.neutralChart *ᵥ (1 : J → ℂ)
  have norm : f = α⁻¹ • (1 : I → ℂ) := phasedClassChart_neutral_uniform T.fine T.fineWidth
  have atPin (i : I) : emb (U.table (pin i) Fin.elim0) = emb root * f i := by
    have literal : U.table (pin i) Fin.elim0 = 1 := by
      change (ResidueBoundaryGadget.unitBoundary R (operatorContour Fin.elim0 site)).tensor
        (operatorContour Fin.elim0 (pin i)) = 1
      rw [ResidueBoundaryGadget.unitBoundary_tensor]
      intro j
      fin_cases j
      exact typed i
    rw [literal,map_one,rootRead,norm,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,mul_inv_cancel₀ live]
  refine ⟨U,(map_ne_zero emb).mp (rootRead.symm ▸ live),?_⟩
  ext y x
  have full := U.table_map_nullaryNumberedSupport pin
    (singleHostNumbering_complete _ control.complete) emb root f atPin y x
  change emb (U.table y x) = emb root * (D *ᵥ (1 : J → ℂ)) y
  rw [← Matrix.mulVec_mulVec]
  exact full

end SymPlGH.TwoSorted.NativeCarryChart
