module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyCoords
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsJunctionPaddingGen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGen
public import SymPlGH.Paper.Section15StepsLiftsHostCoordsGen

/-!
# Section 15.11, Lemma 15.43: the host in the coordinates `M ⊗ H`, for charts with any leg

For charts `K` of the shore, the host `E` cuts the two legs of the concatenation `ε_{V,Vᵛ}`:
`E ε(x ⊗ y) = ε(P x ⊗ Q y)`; and, when the legs obey the laws at the place (`LegPlaceLaws`), the two actions
`λ_T`, `ρ_T` of the host on a padded string are the cap of the leg `ev` in the middle.

* `returning_host_concat_mulVecGen`, `capFront_host_mulVecGen`, `padConc_balance_mulVecGen`.
* `hostLeft_padConc_mulVecGen`, `hostRight_padConc_mulVecGen`.

Paper: Lemma 15.43.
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

variable (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning K sort pc (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "ev" => legCap K sort pc
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl

/-- The host cuts the two legs, for charts `K` of the shore: `E ε(x ⊗ y) = ε(P x ⊗ Q y)`. -/
theorem returning_host_concat_mulVecGen (x : Gm → ℂ) (y : Gh → ℂ) :
    returning K sort pc (padded []) *ᵥ (strConcatTo K sort [true] [false] (padded []) rfl *ᵥ fun r => x r.1 * y r.2) =
      strConcatTo K sort [true] [false] (padded []) rfl *ᵥ
        fun r => (legMs (q := q) sort pc *ᵥ x) r.1 * (legHs K sort pc *ᵥ y) r.2 := by
  rw [Matrix.mulVec_mulVec, returning_host_concatGen M K sort pc, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]

/-- **The cap of the first two letters of `Vᵛ E`**, after the concatenation of `b` with `ε(c ⊗ d)`: the cap
of `b ⊗ c` followed by the concatenation onto the empty first string. -/
theorem capFront_host_mulVecGen (hcap : Carrier.Hom (K.strCarrier [false, true]) (K.strCarrier []) (capFT q))
    (b : Gh → ℂ) (c : Gm → ℂ) (d : Gh → ℂ) :
    ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap [false] (capFT q)) *ᵥ
        (strConcatTo K sort [false] (padded []) [false, true, false] rfl *ᵥ
          fun r => b r.1 * (εE *ᵥ fun u => c u.1 * d u.2) r.2) =
      strConcatTo K sort [] [false] [false] rfl *ᵥ fun r =>
        (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ
          (strConcatTo K sort [false] [true] [false, true] rfl *ᵥ fun u => b u.1 * c u.2)) r.1 * d r.2 := by
  have ha := strConcat_assoc_mulVec K sort [false] [true] [false] [false, true, false] rfl rfl b c d
  have hm := congrArg (fun A => A *ᵥ fun p : (Gs × strType q [false, true]) × Gh =>
      (strConcatTo K sort [false] [true] [false, true] rfl *ᵥ fun u => b u.1 * c u.2) p.1 * d p.2)
    (strConcat_mapFirst K sort [false] (capFT q) hcap)
  simp only at hm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec] at hm
  exact (congrArg (fun v => ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap [false] (capFT q)) *ᵥ v) ha).trans hm

/-- The padding moves a list from the string to the leg `M`:
`C_T(a ⊗ l(η) u ⊗ b) = C_T(r(η) a ⊗ u ⊗ b)`. -/
theorem padConc_balance_mulVecGen (T : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (u : Gs × strType q T → ℂ)
    (b : Gh → ℂ) :
    padConc K sort T *ᵥ (fun p => (a p.1.1 * (adjLeft (Y := strType q T) (shoreFamily M) sort η *ᵥ u) p.1.2) * b p.2) =
      padConc K sort T *ᵥ fun p =>
        ((adjRight (shoreFamily M) sort (K.strCarrier [true]) η *ᵥ a) p.1.1 * u p.1.2) * b p.2 := by
  rw [padConc_mulVecGen M K sort, padConc_mulVecGen M K sort]
  have hb := congrArg (fun A => A *ᵥ fun p : Gm × (Gs × strType q T) => a p.1 * u p.2)
    (strConcat_balance (K := K) (sort := sort) [true] T η)
  simp only at hb
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, kron_mulVec_prodVec, Matrix.one_mulVec,
    Matrix.one_mulVec] at hb
  rw [hb]

/-- **The left action of the host on a padded string in the coordinates `M ⊗ H`**:
`λ_T (ε(x₁ ⊗ y₁) ⊗ C_T(x₂ ⊗ u ⊗ y₂)) = T⁺ C_T(r(ev(y₁ ⊗ x₂)) P x₁ ⊗ u ⊗ Q y₂)`, the cap of the leg in the
middle, its list acting on `M` from the right. -/
theorem hostLeft_padConc_mulVecGen (L : LegPlaceLaws K sort pc) (T : List Bool) (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) (u : Gs × strType q T → ℂ) :
    hostLeftGen M K sort pc T *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 *
        (padConc K sort T *ᵥ fun r => (x₂ r.1.1 * u r.1.2) * y₂ r.2) p.2) =
      returning K sort pc (padded T) *ᵥ (padConc K sort T *ᵥ fun p =>
        ((adjRight (shoreFamily M) sort (K.strCarrier [true]) (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) *ᵥ (Pm *ᵥ x₁)) p.1.1 *
          u p.1.2) * (Qh *ᵥ y₂) p.2) := by
  have e3 := capFront_concat_mulVecGen M K sort L.legCap_hom T (Qh *ᵥ y₁) (Pm *ᵥ x₂) u (Qh *ᵥ y₂)
  rw [capLam_cutGen M K sort pc] at e3
  have e6 := padConc_balance_mulVecGen M K sort T (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) (Pm *ᵥ x₁) u (Qh *ᵥ y₂)
  set a := Pm *ᵥ x₁ with ha
  set b := Qh *ᵥ y₁ with hb
  set c := Pm *ᵥ x₂ with hc
  set d := Qh *ᵥ y₂ with hd
  set B := padConc K sort T *ᵥ fun r => (c r.1.1 * u r.1.2) * d r.2 with hB
  set v := adjLeft (Y := strType q T) (shoreFamily M) sort (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) *ᵥ u with hv
  have e1 := strConcat_assoc_mulVec K sort [true] [false] (padded T) ([true] ++ (false :: true :: (T ++ [false])))
    rfl rfl a b B
  have e2 := capJunction_concat_mulVecGen M K sort [true] (T ++ [false]) (padded T) rfl a
    (strConcat K sort [false] (padded T) *ᵥ fun p => b p.1 * B p.2)
  have e4 := strConcat_assoc_mulVec K sort [true] T [false] (padded T) rfl rfl a v d
  have e5 := padConc_mulVecGen M K sort T a v d
  unfold hostLeftGen
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec,
    returning_host_concat_mulVecGen M K sort pc, returning_padConc_mulVecGen M K sort pc]
  refine congrArg (fun w => returning K sort pc (padded T) *ᵥ w) ?_
  calc _ = capJunction M sort [true] (T ++ [false]) (padded T) rfl *ᵥ
          (strConcat K sort [true] (false :: true :: (T ++ [false])) *ᵥ
            fun p => a p.1 * (strConcat K sort [false] (padded T) *ᵥ fun r => b r.1 * B r.2) p.2) :=
        congrArg _ e1.symm
    _ = strConcatTo K sort [true] (T ++ [false]) (padded T) rfl *ᵥ
          fun p => a p.1 * (strConcat K sort T [false] *ᵥ fun r => v r.1 * d r.2) p.2 := by
        rw [e2]
        exact congrArg (fun z : Gs × strType q (T ++ [false]) → ℂ =>
          strConcatTo K sort [true] (T ++ [false]) (padded T) rfl *ᵥ fun p => a p.1 * z p.2) e3
    _ = padConc K sort T *ᵥ (fun p => (a p.1.1 * v p.1.2) * d p.2) := by
        rw [e5]; exact e4
    _ = _ := e6

/-- **The right action of the host on a padded string in the coordinates `M ⊗ H`**:
`ρ_T (C_T(x₁ ⊗ u ⊗ y₁) ⊗ ε(x₂ ⊗ y₂)) = T⁺ C_T(P x₁ ⊗ u ⊗ l(ev(y₁ ⊗ x₂)) Q y₂)`, the cap of the leg in the
middle, its list acting on `H` from the left. -/
theorem hostRight_padConc_mulVecGen (L : LegPlaceLaws K sort pc) (T : List Bool) (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) (u : Gs × strType q T → ℂ) :
    hostRightGen M K sort pc T *ᵥ (fun p => (padConc K sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2) =
      returning K sort pc (padded T) *ᵥ (padConc K sort T *ᵥ fun p =>
        ((Pm *ᵥ x₁) p.1.1 * u p.1.2) *
          (adjLeft (Y := strType q [false]) (shoreFamily M) sort (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) *ᵥ (Qh *ᵥ y₂)) p.2) := by
  have e3 := capFront_host_mulVecGen M K sort L.legCap_hom (Qh *ᵥ y₁) (Pm *ᵥ x₂) (Qh *ᵥ y₂)
  rw [capFT_concatGen M K sort pc y₁ x₂] at e3
  set a := Pm *ᵥ x₁ with ha
  set b := Qh *ᵥ y₁ with hb
  set c := Pm *ᵥ x₂ with hc
  set d := Qh *ᵥ y₂ with hd
  set α := strConcat K sort [true] T *ᵥ fun r => a r.1 * u r.2 with hα
  set B := εE *ᵥ fun r => c r.1 * d r.2 with hB
  set lam := ev *ᵥ fun r => y₁ r.1 * x₂ r.2 with hlam
  have e0 := padConc_mulVecGen M K sort T a u b
  have e1 := strConcat_assoc_mulVec K sort (true :: T) [false] (padded []) ((true :: T) ++ (false :: true :: [false]))
    rfl (by simp [padded]) α b B
  have e2 := capJunction_concat_mulVecGen M K sort (true :: T) [false] (padded T) (by simp [padded]) α
    (strConcat K sort [false] (padded []) *ᵥ fun p => b p.1 * B p.2)
  have e4 : (strConcatTo K sort [] [false] [false] rfl *ᵥ fun r => lam r.1.1 * d r.2) =
      adjLeft (Y := strType q [false]) (shoreFamily M) sort lam *ᵥ d :=
    strConcat_nil_mulVec K sort [false] lam d
  have e5 := padConc_mulVecGen M K sort T a u (adjLeft (Y := strType q [false]) (shoreFamily M) sort lam *ᵥ d)
  unfold hostRightGen
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec,
    returning_host_concat_mulVecGen M K sort pc, returning_padConc_mulVecGen M K sort pc, e0]
  refine congrArg (fun w => returning K sort pc (padded T) *ᵥ w) ?_
  calc _ = capJunction M sort (true :: T) [false] (padded T) (by simp [padded]) *ᵥ
          (strConcat K sort (true :: T) (false :: true :: [false]) *ᵥ
            fun p => α p.1 * (strConcat K sort [false] (padded []) *ᵥ fun r => b r.1 * B r.2) p.2) :=
        congrArg _ e1.symm
    _ = strConcatTo K sort (true :: T) [false] (padded T) (by simp [padded]) *ᵥ
          fun p => α p.1 * (adjLeft (Y := strType q [false]) (shoreFamily M) sort lam *ᵥ d) p.2 := by
        rw [e2]
        refine congrArg (fun z : Gs × strType q [false] → ℂ =>
          strConcatTo K sort (true :: T) [false] (padded T) (by simp [padded]) *ᵥ fun p => α p.1 * z p.2) ?_
        exact e3.trans e4
    _ = _ := e5.symm

end SymPlGH.Paper.Section15Steps
