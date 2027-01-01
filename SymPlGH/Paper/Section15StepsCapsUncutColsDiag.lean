module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPhiPasses

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the diagonal of the host

The host `(V Vᵛ)^p = p𝒩 ⊗ Z'` of the mirror leg is read through the chart `H = L_p ⊗ G'`, `Z' = D_R ⊗ A_L`. The
passage `c_{Z'} = (1 ⊗ S')(σ' ⊗ 1)` carries the vector `𝟙` of `A_L` across its second factor (the unit law of the
four-cycle), so the insertion `d ↦ d ⊗ 𝟙` of the fine classes into `Z'`, read through `H`, commutes with the passages:
the algebra `A^p = p𝒩 ⊗ D_R` of the fine classes at the place, passed by `σ'`, sits in the host. Its adjoint, the
diagonal of the host, commutes with the passages as well.

* `transitR_ones`: `𝟙` of `A_L` is transparent for the four-cycle part `S'`;
* `hostZPassR_eq_successive`: `c_{Z'}` is `σ'` followed by `S'`;
* `diagIns`, `diagIns_commutes`: the insertion of `A^p` into the host;
* `hostDiag`, `hostDiag_commutes`: the diagonal of the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "T'" => pair.leftSupport

/-- **The vector `𝟙` of `A_L` is transparent for the four-cycle part of the passage of the host.** -/
theorem transitR_ones : Transparent M.rightSide.sm (fun _ : Fin q => (1 : ℂ)) := by
  have hs := M.rightSide.laws.s_unitThrough
  have es : ∀ (a e : T') (y : Fin q), ∑ z, M.rightSide.sm (y, a) (e, z) = if a = e then 1 else 0 := by
    intro a e y
    have := congrFun (congrFun hs (y, a)) e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      onesCol, Matrix.of_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
      Fintype.univ_punit, Finset.sum_singleton] at this
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using this
  intro a e
  funext y
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock]
  rw [es a e y]
  split_ifs <;> rfl

/-- **The passage of the host is the self-passage of the fine classes followed by the four-cycle part.** -/
theorem hostZPassR_eq_successive : hostZPassR M = successiveCarrierPassage (fineSelfR M) M.rightSide.sm :=
  sideHostPass_eq_successive M.rightSide

/-- **The insertion of the fine classes at the place into the host**: `η ⊗ d ↦ H (η ⊗ d ⊗ 𝟙)`. -/
def diagIns : Matrix (ListTupC M k × strType q [true, false]) (ListTupC M k × T') ℂ :=
  hostStrChartC M k r * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ vecInsR (X := T') (fun _ : Fin q => (1 : ℂ)))

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

include hfin in
/-- **The insertion of `A^p` into the host commutes with the passages**, `A^p` being passed by `σ'` beside the lists. -/
theorem diagIns_commutes (hk : 0 < k) :
    CommutesPass (listPass (OF) (listL k) (fineSelfR M)) (stringPassColumn M k r [true, false]) (diagIns M k r) := by
  have h1 : CommutesPass (listPass (OF) (listL k) (fineSelfR M)) (listPass (OF) (listL k) (hostZPassR M))
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ vecInsR (X := T') (fun _ : Fin q => (1 : ℂ))) := by
    rw [hostZPassR_eq_successive]
    exact (CommutesPass.passOne).passKron (commutesPass_vecInsR (transitR_ones M))
  have h2 : CommutesPass (listPass (OF) (listL k) (hostZPassR M)) (stringPassColumn M k r [true, false])
      (hostStrChartC M k r) := stringPass_hostColumn M k r hfin hk
  exact h1.passComp h2

include hfin in
/-- **The diagonal of the host**, the adjoint of the insertion of `A^p`, commutes with the passages. -/
theorem hostDiag_commutes (hk : 0 < k) :
    CommutesPass (stringPassColumn M k r [true, false]) (listPass (OF) (listL k) (fineSelfR M)) (diagIns M k r)ᴴ := by
  refine commutesPass_adjoint_of_herm ?_ ?_ (diagIns_commutes M k r hfin hk)
  · intro a b
    rw [passageBlock_listPass, conjTranspose_kronecker, conjTranspose_one, ((fineSelfR_magic M).hermitian a b).eq]
  · intro a b
    exact (stringPass_onRangeColumn M k r hfin hk [true, false]).block_herm a b

end SymPlGH.Paper.Section15Steps.Corner
