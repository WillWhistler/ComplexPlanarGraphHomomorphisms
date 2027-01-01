module

public import SymPlGH.Paper.Section15StepsStringsMaps
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws

/-!
# Section 15.11, Lemma 15.43(i): the product of the host in the coordinates `M ⊗ H`

The host is `E = M ⊗_𝒩 H` by the concatenation `ε_{V,Vᵛ}`. In these coordinates its product is
`M ev H`, the cap of the leg `ev : H ⊗_𝒩 M → 𝒩` in the middle, the list carried into `M`
(`hostMul_concat`).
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

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort

theorem strAppendEquiv_single_apply (b : Bool) (T : List Bool) (t : strType q (b :: T)) :
    strAppendEquiv [b] T t = (((t.1, ()) : strType q [b]), t.2) := rfl

theorem paddedEquiv_nil_apply (t : strType q (padded [])) : paddedEquiv [] t = (t.1, ((), t.2.1)) := rfl

variable (q) in
/-- The cap of the first two letters of `Vᵛ V Vᵛ`, onto `Vᵛ`. -/
def capRest : Matrix (strType q [false]) (strType q [false, true, false]) ℂ :=
  Matrix.of fun x y => if y.1 = y.2.1 ∧ x.1 = y.2.2.1 then 1 else 0

/-- **The cap of the two middle letters** of `V Vᵛ V Vᵛ` is the cap of the first two letters of the
second string `Vᵛ V Vᵛ`. -/
theorem hostCapMid_eq :
    hostCapMid M sort = (1 : Matrix Gs Gs ℂ) ⊗ₖ appendRightMap [true] (capRest q) := by
  ext ⟨g, t⟩ ⟨g', t'⟩
  show (if g = g' ∧ t.1 = t'.1 ∧ t.2.1 = t'.2.2.2.1 ∧ t'.2.1 = t'.2.2.1 then (1 : ℂ) else 0) =
    (if g = g' then 1 else 0) * ((if ((t.1, ()) : Fin q × Unit) = (t'.1, ()) then 1 else 0) *
      (if t'.2.1 = t'.2.2.1 ∧ t.2.1 = t'.2.2.2.1 then 1 else 0))
  split_ifs <;> simp_all

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

variable (q) in
/-- The cap of `Vᵛ V` onto the empty string. -/
def capFT : Matrix (strType q []) (strType q [false, true]) ℂ := legCapVec q

theorem capFT_hom :
    Carrier.Hom ((shoreKindCharts M).strCarrier [false, true]) ((shoreKindCharts M).strCarrier []) (capFT q) :=
  legCap_hom M

theorem capRest_eq : capRest q = appendLeftMap [false] (capFT q) := by
  ext x y
  show (if y.1 = y.2.1 ∧ x.1 = y.2.2.1 then (1 : ℂ) else 0) =
    (if y.1 = y.2.1 then 1 else 0) * (if (x : Fin q × Unit) = y.2.2 then 1 else 0)
  have hx : (x = y.2.2) ↔ x.1 = y.2.2.1 := ⟨fun h => h ▸ rfl, fun h => Prod.ext h rfl⟩
  by_cases h1 : y.1 = y.2.1 <;> by_cases h2 : x.1 = y.2.2.1 <;> simp [h1, h2, hx]

/-- The cap of `Vᵛ V` after the concatenation is the cap of the leg. -/
theorem capFT_concat (y : Gh → ℂ) (x : Gm → ℂ) :
    ((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *ᵥ
      fun r => (Qh *ᵥ y) r.1 * (Pm *ᵥ x) r.2) =
      fun p => (legCap (shoreKindCharts M) sort pc *ᵥ fun r => y r.1 * x r.2) p.1 := by
  have hk : (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * (Pm *ᵥ x) r.2) = (Qh ⊗ₖ Pm) *ᵥ fun r => y r.1 * x r.2 :=
    (kron_mulVec_prodVec _ _ _ _).symm
  rw [hk, legCap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hcap : ((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) = (cupMap (shoreFamily M) (q := q) sort)ᴴ.submatrix Prod.fst id :=
    (cap_eq M sort).symm
  rw [hcap]
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]

/-- **The product of the host in the coordinates `M ⊗ H`**: `m_E (ε(x₁ ⊗ y₁) ⊗ ε(x₂ ⊗ y₂)) =
E ε((P x₁) · ev(y₁ ⊗ x₂) ⊗ Q y₂)`, the cap of the leg on the middle, its list acting on `M` from the
right. -/
theorem hostMul_concat (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) :
    hostMul M sort pc *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2) =
      E *ᵥ (εE *ᵥ fun r =>
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])
            (legCap (shoreKindCharts M) sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) *ᵥ (Pm *ᵥ x₁)) r.1 *
          (Qh *ᵥ y₂) r.2) := by
  -- the host cuts the two legs
  have h1 : ∀ (x : Gm → ℂ) (y : Gh → ℂ), E *ᵥ (εE *ᵥ fun r => x r.1 * y r.2) =
      εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concat, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  -- the first associativity
  have h2 : ∀ (a : Gm → ℂ) (b : Gh → ℂ) (z : Gs × strType q (padded []) → ℂ),
      strConcatTo (shoreKindCharts M) sort (padded []) (padded []) [true, false, true, false] rfl *ᵥ
          (fun p => (εE *ᵥ fun r => a r.1 * b r.2) p.1 * z p.2) =
        strConcatTo (shoreKindCharts M) sort [true] [false, true, false] [true, false, true, false] rfl *ᵥ
          (fun p => a p.1 * (strConcatTo (shoreKindCharts M) sort [false] (padded []) [false, true, false] rfl *ᵥ
            fun r => b r.1 * z r.2) p.2) := fun a b z =>
    (strConcat_assoc_mulVec (shoreKindCharts M) sort [true] [false] (padded []) [true, false, true, false] rfl rfl
      a b z).symm
  -- the cap of the middle letters
  have h3 : ∀ (a : Gm → ℂ) (w : Gs × strType q [false, true, false] → ℂ),
      hostCapMid M sort *ᵥ (strConcatTo (shoreKindCharts M) sort [true] [false, true, false]
          [true, false, true, false] rfl *ᵥ fun p => a p.1 * w p.2) =
        εE *ᵥ fun p => a p.1 * (((1 : Matrix Gs Gs ℂ) ⊗ₖ capRest q) *ᵥ w) p.2 := by
    intro a w
    have hm := congrArg (fun A => A *ᵥ fun p : Gm × (Gs × strType q [false, true, false]) => a p.1 * w p.2)
      (strConcat_mapSecond (shoreKindCharts M) sort [true] (capRest q))
    simp only at hm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec] at hm
    rw [hostCapMid_eq]
    exact hm
  -- the second associativity and the cap of `Vᵛ V`
  have h4 : ∀ (b : Gh → ℂ) (c : Gm → ℂ) (d : Gh → ℂ),
      ((1 : Matrix Gs Gs ℂ) ⊗ₖ capRest q) *ᵥ
          (strConcatTo (shoreKindCharts M) sort [false] (padded []) [false, true, false] rfl *ᵥ
            fun r => b r.1 * (εE *ᵥ fun u => c u.1 * d u.2) r.2) =
        strConcatTo (shoreKindCharts M) sort [] [false] [false] rfl *ᵥ fun r =>
          (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ
            (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *ᵥ fun u => b u.1 * c u.2)) r.1 *
            d r.2 := by
    intro b c d
    have ha := strConcat_assoc_mulVec (shoreKindCharts M) sort [false] [true] [false] [false, true, false] rfl rfl b c d
    have hm := congrArg (fun A => A *ᵥ fun p : (Gs × strType q [false, true]) × Gh =>
        (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *ᵥ fun u => b u.1 * c u.2) p.1 * d p.2)
      (strConcat_mapFirst (shoreKindCharts M) sort [false] (capFT q) (capFT_hom M))
    simp only at hm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec] at hm
    rw [capRest_eq]
    exact (congrArg (fun v => ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap [false] (capFT q)) *ᵥ v) ha).trans hm
  unfold hostMul
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, h1, h1, h2, h3, h4,
    capFT_concat]
  beta_reduce
  set lam := legCap (shoreKindCharts M) sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2
  have h5 := strConcat_nil_mulVec (shoreKindCharts M) sort [false] lam (Qh *ᵥ y₂)
  have h5' : (strConcatTo (shoreKindCharts M) sort [] [false] [false] rfl *ᵥ fun r => lam r.1.1 * (Qh *ᵥ y₂) r.2) =
      adjLeft (Y := strType q [false]) (shoreFamily M) sort lam *ᵥ (Qh *ᵥ y₂) := h5
  rw [h5']
  have hb := congrArg (fun A => A *ᵥ fun p : Gm × Gh => (Pm *ᵥ x₁) p.1 * (Qh *ᵥ y₂) p.2)
    (strConcat_balance (K := shoreKindCharts M) (sort := sort) [true] [false] lam)
  simp only at hb
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, kron_mulVec_prodVec, Matrix.one_mulVec,
    Matrix.one_mulVec] at hb
  exact congrArg (fun v => E *ᵥ v) hb

end SymPlGH.Paper.Section15Steps
