module

public import SymPlGH.Paper.Section15StepsHostCommReturn
public import SymPlGH.Paper.Section15StepsStringsTransferIota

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


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
local instance leftSupport_nonempty35 : Nonempty pair.leftSupport :=
  pair.left.swapShores.rightSupport_nonempty.to_subtype

set_option quotPrecheck false in
set_option hygiene false in
local notation "F₀" => outerCodeFamily _ _ M.hL M.hR

set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => listR k

set_option quotPrecheck false in
set_option hygiene false in
local notation "N₀" => (F₀).Tup (L₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "p₀" => placeOne (F₀) (L₀) r (refC M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "J₀" => hostZChart charts

set_option quotPrecheck false in
set_option hygiene false in
local notation "H₀" => listRightCorner (L₀) M.L1 (p₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => pair.rightSupport × Fin q

set_option quotPrecheck false in
set_option hygiene false in
local notation "R₀₀" => listFixed (listLeft (F₀) (L₀) (p₀) ⊗ₖ (1 : Matrix (Z₀) (Z₀) ℂ))

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => ((1 : Matrix (N₀) (N₀) ℂ) ⊗ₖ (J₀))

/-- Evaluation on the unit identifies the right commutant on the cut wire with the
returning string. The host chart gives its coordinates in the tensor product p𝒩 ⊗ Z. -/
def hostCommEquiv : (H₀) ≃ₗ[ℂ] (R₀₀) :=
  (returningColumnsEquiv (L₀) M.L1 M.Lv r (refC M) _ (host_returnProj M k r)
    (M.Lv_mate true (refC M))).trans (listFixedChart _ (J₀) (host_algebra_core M k r).1)

/-- The host coordinates of a right-linear corner map, in the physical matrices. -/
theorem hostCommEquiv_columns (X : H₀) :
    (G₀) *ᵥ (hostCommEquiv M k r X).1 = listColumns (F₀) (L₀) X.1 := by
  let A := returningColumnsEquiv (L₀) M.L1 M.Lv r (refC M) _ (host_returnProj M k r)
    (M.Lv_mate true (refC M))
  let B := listFixedChart (listLeft (F₀) (L₀) (p₀)) (J₀) (host_algebra_core M k r).1
  have eq := congrArg Subtype.val (B.symm_apply_apply (A X))
  exact eq

/-- The columns in the physical chart multiply by the right extension of the
left factor and contain the unit on the corner. -/
theorem hostCommEquiv_mul (X W : H₀) :
    (G₀) *ᵥ (hostCommEquiv M k r ⟨X.1 * W.1,
      listRightCorner_mul (L₀) M.L1 (p₀) X.2 W.2⟩).1 =
      listColumnProd (L₀) M.L1 ((G₀) *ᵥ (hostCommEquiv M k r X).1) ((G₀) *ᵥ (hostCommEquiv M k r W).1) := by
  rw [hostCommEquiv_columns, hostCommEquiv_columns, hostCommEquiv_columns]
  exact listColumns_mul (L₀) M.L1 X.2.1 W.1

/-- The identity of the cut has unit columns p ⊗ id. -/
theorem hostCommEquiv_unit :
    ∃ U : H₀, U.val = adjLeft (F₀) (L₀) (p₀) ∧
      (G₀) *ᵥ (hostCommEquiv M k r U).val = fun t =>
        (p₀) t.1 * (1 : Matrix (Fin q) (Fin q) ℂ) t.2.1 t.2.2 := by
  have hp : (F₀).frameProd (L₀) (p₀) (p₀) = (p₀) := by
    simpa only [ite_true, placeOne] using listGamma_mul (F₀) (L₀) r (refC M) (refC M)
  refine ⟨⟨_,listRightCorner_unit (L₀) M.L1 hp⟩,rfl,?_⟩
  rw [hostCommEquiv_columns]
  have he : listLeft (F₀) (L₀) (p₀) *ᵥ (F₀).frameUnit (L₀) = (p₀) := by
    funext n
    simp only [Matrix.mulVec, dotProduct, listLeft, leftMulM, Matrix.of_apply, frameUnit, mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (F₀).frame_mul_unit (L₀), ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  funext ⟨n,x,y⟩
  change listColumns (F₀) (L₀) (adjLeft (F₀) (L₀) (p₀)) (n,x,y) = _
  simp only [listColumns, adjLeft, Matrix.kroneckerMap_apply]
  conv_rhs => rw [← he, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


/-- Lemma 15.35. In the coordinates of the host the returning string is p𝒩 ⊗ Z.
Evaluation at the unit is an isomorphism from the right commutant on the cut wire
to this space, with product given by right extension and unit p ⊗ id. -/
theorem lemma_15_35_host_full :
    type_of% (host_algebra_core M k r) ∧ type_of% (hostPass_mul M) ∧ type_of% (hostPass_unit M) ∧
    returnProj (F₀) (L₀) (M.L1.tensor M.Lv) (p₀) = listLeft (F₀) (L₀) (p₀) ⊗ₖ ((J₀) * (J₀)ᴴ) ∧
    ∃ E : (H₀) ≃ₗ[ℂ] (R₀₀),
      (∀ X, (G₀) *ᵥ (E X).1 = listColumns (F₀) (L₀) X.1) ∧
      (∀ X W : H₀, (G₀) *ᵥ (E ⟨X.1 * W.1, listRightCorner_mul (L₀) M.L1 (p₀) X.2 W.2⟩).1 =
        listColumnProd (L₀) M.L1 ((G₀) *ᵥ (E X).1) ((G₀) *ᵥ (E W).1)) ∧
      ∃ U : H₀, U.val = adjLeft (F₀) (L₀) (p₀) ∧ (G₀) *ᵥ (E U).1 = fun t =>
        (p₀) t.1 * (1 : Matrix (Fin q) (Fin q) ℂ) t.2.1 t.2.2 :=
  ⟨host_algebra_core M k r, hostPass_mul M, hostPass_unit M, host_returnProj M k r,
    hostCommEquiv M k r, hostCommEquiv_columns M k r, hostCommEquiv_mul M k r, hostCommEquiv_unit M k r⟩


end SymPlGH.Paper.Section15Steps.Corner

