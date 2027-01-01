module

public import SymPlGH.Paper.Section15StepsStringsMaps
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsHostCoords
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43(i): the product of the host in the coordinates `M ⊗ H`, for charts with either leg

The declarations of `Section15StepsLiftsHostCoords` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (L : LegPlaceLaws K sort pc)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning K sort pc (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl

variable {sort pc} in
include L in
theorem capFT_homGen :
    Carrier.Hom (K.strCarrier [false, true]) (K.strCarrier []) (capFT q) :=
  L.legCap_hom

/-- The cap of `Vᵛ V` after the concatenation is the cap of the leg. -/
theorem capFT_concatGen (y : Gh → ℂ) (x : Gm → ℂ) :
    ((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ (strConcatTo K sort [false] [true] [false, true] rfl *ᵥ
      fun r => (Qh *ᵥ y) r.1 * (Pm *ᵥ x) r.2) =
      fun p => (legCap K sort pc *ᵥ fun r => y r.1 * x r.2) p.1 := by
  have hk : (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * (Pm *ᵥ x) r.2) = (Qh ⊗ₖ Pm) *ᵥ fun r => y r.1 * x r.2 :=
    (kron_mulVec_prodVec _ _ _ _).symm
  rw [hk, legCap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hcap : ((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) = (cupMap (shoreFamily M) (q := q) sort)ᴴ.submatrix Prod.fst id :=
    (cap_eq M sort).symm
  rw [hcap]
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]

include L in
/-- **The product of the host in the coordinates `M ⊗ H`**: `m_E (ε(x₁ ⊗ y₁) ⊗ ε(x₂ ⊗ y₂)) =
E ε((P x₁) · ev(y₁ ⊗ x₂) ⊗ Q y₂)`, the cap of the leg on the middle, its list acting on `M` from the
right. -/
theorem hostMul_concatGen (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) :
    hostMulGen (K := K) M sort pc *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2) =
      E *ᵥ (εE *ᵥ fun r =>
        (adjRight (shoreFamily M) sort (K.strCarrier [true])
            (legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) *ᵥ (Pm *ᵥ x₁)) r.1 *
          (Qh *ᵥ y₂) r.2) := by
  -- the host cuts the two legs
  have h1 : ∀ (x : Gm → ℂ) (y : Gh → ℂ), E *ᵥ (εE *ᵥ fun r => x r.1 * y r.2) =
      εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concatGen (K := K), ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  -- the first associativity
  have h2 : ∀ (a : Gm → ℂ) (b : Gh → ℂ) (z : Gs × strType q (padded []) → ℂ),
      strConcatTo K sort (padded []) (padded []) [true, false, true, false] rfl *ᵥ
          (fun p => (εE *ᵥ fun r => a r.1 * b r.2) p.1 * z p.2) =
        strConcatTo K sort [true] [false, true, false] [true, false, true, false] rfl *ᵥ
          (fun p => a p.1 * (strConcatTo K sort [false] (padded []) [false, true, false] rfl *ᵥ
            fun r => b r.1 * z r.2) p.2) := fun a b z =>
    (strConcat_assoc_mulVec K sort [true] [false] (padded []) [true, false, true, false] rfl rfl
      a b z).symm
  -- the cap of the middle letters
  have h3 : ∀ (a : Gm → ℂ) (w : Gs × strType q [false, true, false] → ℂ),
      hostCapMid M sort *ᵥ (strConcatTo K sort [true] [false, true, false]
          [true, false, true, false] rfl *ᵥ fun p => a p.1 * w p.2) =
        εE *ᵥ fun p => a p.1 * (((1 : Matrix Gs Gs ℂ) ⊗ₖ capRest q) *ᵥ w) p.2 := by
    intro a w
    have hm := congrArg (fun A => A *ᵥ fun p : Gm × (Gs × strType q [false, true, false]) => a p.1 * w p.2)
      (strConcat_mapSecond K sort [true] (capRest q))
    simp only at hm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec] at hm
    rw [hostCapMid_eq]
    exact hm
  -- the second associativity and the cap of `Vᵛ V`
  have h4 : ∀ (b : Gh → ℂ) (c : Gm → ℂ) (d : Gh → ℂ),
      ((1 : Matrix Gs Gs ℂ) ⊗ₖ capRest q) *ᵥ
          (strConcatTo K sort [false] (padded []) [false, true, false] rfl *ᵥ
            fun r => b r.1 * (εE *ᵥ fun u => c u.1 * d u.2) r.2) =
        strConcatTo K sort [] [false] [false] rfl *ᵥ fun r =>
          (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ
            (strConcatTo K sort [false] [true] [false, true] rfl *ᵥ fun u => b u.1 * c u.2)) r.1 *
            d r.2 := by
    intro b c d
    have ha := strConcat_assoc_mulVec K sort [false] [true] [false] [false, true, false] rfl rfl b c d
    have hm := congrArg (fun A => A *ᵥ fun p : (Gs × strType q [false, true]) × Gh =>
        (strConcatTo K sort [false] [true] [false, true] rfl *ᵥ fun u => b u.1 * c u.2) p.1 * d p.2)
      (strConcat_mapFirst K sort [false] (capFT q) (capFT_homGen (K := K) (L := L) M))
    simp only at hm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec] at hm
    rw [capRest_eq]
    exact (congrArg (fun v => ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap [false] (capFT q)) *ᵥ v) ha).trans hm
  unfold hostMulGen
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, h1, h1, h2, h3, h4,
    capFT_concatGen (K := K)]
  beta_reduce
  set lam := legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2
  have h5 := strConcat_nil_mulVec K sort [false] lam (Qh *ᵥ y₂)
  have h5' : (strConcatTo K sort [] [false] [false] rfl *ᵥ fun r => lam r.1.1 * (Qh *ᵥ y₂) r.2) =
      adjLeft (Y := strType q [false]) (shoreFamily M) sort lam *ᵥ (Qh *ᵥ y₂) := h5
  rw [h5']
  have hb := congrArg (fun A => A *ᵥ fun p : Gm × Gh => (Pm *ᵥ x₁) p.1 * (Qh *ᵥ y₂) p.2)
    (strConcat_balance (K := K) (sort := sort) [true] [false] lam)
  simp only at hb
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, kron_mulVec_prodVec, Matrix.one_mulVec,
    Matrix.one_mulVec] at hb
  exact congrArg (fun v => E *ᵥ v) hb

end SymPlGH.Paper.Section15Steps
