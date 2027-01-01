module

public import SymPlGH.Evaluation.Odd.Structure.AlgebraBlocks
public import SymPlGH.Evaluation.Odd.Structure.WireSupportAt
public import SymPlGH.Evaluation.Odd.Fine.EndIso
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Evaluation.Odd.Structure.ShoreLeftSide

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebra `N = F(A_L)` inside `W Wᵛ` and `Wᵛ W` at a support pair (Section 44)

Theorem 44.3 (the inclusions of `N` into `W Wᵛ = End_K(W)` and `Wᵛ W` by the left actions; the right
multiplication by an own position `z^L_i` is the left action of a central projection of `N`; an opposite position
`z^R_j`
has the constant expectation `1 / h_R` on `N`, Lemma 15.16), Section 44 (the change between the realizations through
`W Wᵛ` and through `Wᵛ W`); Lemma 15.16; Theorem 15.11.

Over a side (namespace `ShoreSide`), on a joint opening of its code family, at a component passing the wire `V` and
its dual `Vᵛ`, with `W = F(V)`: `ShoreSide.endL : W Wᵛ ≅ F(V ⊗ Vᵛ)` and `endR : Wᵛ W ≅ F(Vᵛ ⊗ V)` (the genuine dual
read as `F(Vᵛ)` through the unitary `dualCarrierHom` built from the cap and the cup of the wire, then the tensor
comparison), unitary, carrying the genuine coevaluation and the adjoint evaluation to the opened cup and adjoint cap.

At the matrices `M` of the left shore, on a joint old opening of the outer code family, at a component passing
`V = V_(L,1)` and `Vᵛ = V_(L,−1)`, with `W = F(V)`:

* `ShoreMatrices.endL`, `endR`: the left shore `M.leftSide` of `ShoreSide.endL`, `endR`;
* `projL`, `projR`: the openings of `Δ Δ^*` on `V ⊗ Vᵛ` and `Vᵛ ⊗ V`, the projections onto the image of `A_L` by the
  coordinate copies `AL_diagL`, `AL_diagR`; `chgL`: the opening of `Δ Δ^*` from `V ⊗ Vᵛ` to `Vᵛ ⊗ V`;
* `algLπW = E_L^* F(Δ Δ^*) E_L` on `W Wᵛ` and `algLπD = E_R^* F(Δ Δ^*) E_R` on `Wᵛ W`, the projections onto the
  image of `N`, and `algLθ = E_L^* F(Δ Δ^*) E_R` between them: idempotent and self-adjoint (`algLπW_idem`,
  `algLπW_adj`, …), fixing the coevaluations (`algLπW_coev`, `algLπD_coev`), with `θ θ^* = π_W`, `θ^* θ = π_D` and
  `θ` carrying the coevaluation of `W Wᵛ` to that of `Wᵛ W` (`algLθ_left`, `algLθ_right`, `algLθ_coev`);
* `midLv_projL`, `midvL_projR`, `algLπW_mid`, `algLπD_mid`: the middle cut by an own position `z^L_l` commutes with
  `π` (Section 44): its right action on `V` (and on `Vᵛ`) is `Σ_x (Vᴴ R_K(γ e_x) V) ⊗ B_xᴴ` with diagonal blocks `B_x`
  (Theorem 15.11 for `O_L` on `V`; the outer class projections on `Vᵛ`);
* `projL_midLv_projL`, `projR_midvL_projR`, `algLπW_exp`, `algLπD_exp`: `π m(z^R_j) π = (|S| / q) π` for an opposite
  position (Section 44): the blocks of `O_R` into its point have the constant diagonal `|S| / q` on `V` and on `Vᵛ`
  (Section 44).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

section PairMatrices

variable {I Y ι : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype ι]

/-- A sum `Σ_x A_x ⊗ B_xᴴ` with diagonal `B_x` is diagonal in the second factor. -/
theorem sum_kron_adj_offDiag (A : ι → Matrix I I ℂ) (B : ι → Matrix Y Y ℂ)
    (hB : ∀ x a b, a ≠ b → B x a b = 0) (i : I) (y : Y) (i' : I) (y' : Y) (h : y ≠ y') :
    (∑ x, A x ⊗ₖ (B x)ᴴ) (i, y) (i', y') = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [kroneckerMap_apply, conjTranspose_apply, hB x y' y (Ne.symm h), star_zero, mul_zero]

/-- A sum `Σ_x A_x ⊗ B_xᴴ` with `Σ_x A_x = 1` and every `B_x` of constant diagonal `c` has the diagonal
`conj c · 1` in the second factor. -/
theorem sum_kron_adj_diag (A : ι → Matrix I I ℂ) (B : ι → Matrix Y Y ℂ) (c : ℂ)
    (hB : ∀ x y, B x y y = c) (hA : ∑ x, A x = 1) (i i' : I) (y : Y) :
    (∑ x, A x ⊗ₖ (B x)ᴴ) (i, y) (i', y) = if i = i' then star c else 0 := by
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply, conjTranspose_apply, hB]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hA, Matrix.one_apply]
  split_ifs <;> simp

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The COPY projection fixes the COPY. -/
theorem copyProj_mul_copy :
    coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ * coordinateCopy (C := C) =
      coordinateCopy (C := C) := by
  rw [Matrix.mul_assoc, coordinateCopy_isometry, Matrix.mul_one]

/-- The range projection of the coordinate copy is idempotent. -/
theorem copyProj_idem :
    coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ *
        (coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ) =
      coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ := by
  rw [← Matrix.mul_assoc, copyProj_mul_copy]

/-- The range projection of the coordinate copy is self-adjoint. -/
theorem copyProj_adj :
    (coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ)ᴴ =
      coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- The range projection of the coordinate copy fixes the coordinate cup. -/
theorem copyProj_mul_cup :
    coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ *
        (coordinateCopy (C := C) * (Carrier.onesRow C)ᴴ) =
      coordinateCopy (C := C) * (Carrier.onesRow C)ᴴ := by
  rw [← Matrix.mul_assoc, copyProj_mul_copy]

/-- The adjoint of the all-ones row times the adjoint COPY, `(onesRow * copyᴴ)ᴴ`, is `copy *
    onesRowᴴ`. -/
theorem copy_cap_adj :
    (Carrier.onesRow C * (coordinateCopy (C := C))ᴴ)ᴴ = coordinateCopy (C := C) * (Carrier.onesRow C)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

end PairMatrices

/-! ### `W Wᵛ ≅ F(V ⊗ Vᵛ)` and `Wᵛ W ≅ F(Vᵛ ⊗ V)` over a side -/

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- The wire `W = F(V)` of a side. -/
abbrev objW : BimCat (cornerRefFrobenius hV) := (carrierData O.res σ.W hV hp pW).letter

/-- `F(V ⊗ Vᵛ)`. -/
abbrev objLv : BimCat (cornerRefFrobenius hV) :=
  (carrierData O.res (σ.W.tensor σ.Wv) hV hp (passesCarrier_tensor O.res hV hp _ _ pW pWv)).letter

/-- `F(Vᵛ ⊗ V)`. -/
abbrev objvL : BimCat (cornerRefFrobenius hV) :=
  (carrierData O.res (σ.Wv.tensor σ.W) hV hp (passesCarrier_tensor O.res hV hp _ _ pWv pW)).letter

/-- **`W Wᵛ ≅ F(V ⊗ Vᵛ)`** (Lemma 15.16): the genuine dual read as `F(Vᵛ)` through the cap and the cup of the wire,
then the tensor comparison. -/
abbrev endL : σ.objW O hV hp pW ⊗ Chains.BimCat.dualObj (σ.objW O hV hp pW) ⟶ σ.objLv O hV hp pW pWv :=
  endIsoL O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right

/-- **`Wᵛ W ≅ F(Vᵛ ⊗ V)`**. -/
abbrev endR : Chains.BimCat.dualObj (σ.objW O hV hp pW) ⊗ σ.objW O hV hp pW ⟶ σ.objvL O hV hp pW pWv :=
  endIsoR O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right

/-- The left inclusion of the endomorphism algebra is an isometry. -/
theorem endL_iso : σ.endL O hV hp pW pWv ≫ Chains.BimCat.adj (σ.endL O hV hp pW pWv) = 𝟙 _ :=
  endIsoL_iso ..

/-- The left inclusion of the endomorphism algebra is a coisometry. -/
theorem endL_coiso : Chains.BimCat.adj (σ.endL O hV hp pW pWv) ≫ σ.endL O hV hp pW pWv = 𝟙 _ :=
  endIsoL_coiso ..

/-- The right inclusion of the endomorphism algebra is an isometry. -/
theorem endR_iso : σ.endR O hV hp pW pWv ≫ Chains.BimCat.adj (σ.endR O hV hp pW pWv) = 𝟙 _ :=
  endIsoR_iso ..

/-- The right inclusion of the endomorphism algebra is a coisometry. -/
theorem endR_coiso : Chains.BimCat.adj (σ.endR O hV hp pW pWv) ≫ σ.endR O hV hp pW pWv = 𝟙 _ :=
  endIsoR_coiso ..

/-- The genuine coevaluation of `W` goes to the opened cup `Σ_a e_a ⊗ e_a`. -/
theorem dualCoev_endL :
    (σ.objW O hV hp pW).dualCoev ≫ σ.endL O hV hp pW pWv =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp σ.cup_hom (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pW pWv) :=
  dualCoev_endIsoL (hcapG := copy_cap_gram) (hcupG := copy_cup_gram) ..

/-- The adjoint of the genuine evaluation of `W` goes to the opened adjoint cap. -/
theorem adjDualEv_endR :
    Chains.BimCat.adj (σ.objW O hV hp pW).dualEv ≫ σ.endR O hV hp pW pWv =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp σ.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pWv pW) :=
  adjDualEv_endIsoR (hcapG := copy_cap_gram) (hcupG := copy_cup_gram) ..

end ShoreSide

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **On `V` the blocks of `O_L` into its point are diagonal** (Theorem 15.11 for `O_L`): they are the transposes of the
blocks of the charged passage of the left chart out of its point. -/
theorem L1_leftBlock_out_offDiag (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (a b : Fin q)
    (h : a ≠ b) : passageBlock (M.L1.pass false) charts.left.referenceClass x a b = 0 := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  rw [M.L1_leftBlock, Matrix.transpose_apply]
  exact entL.pointBlock_offDiag x (Ne.symm h)

/-- The copied points of the two outer codes. -/
def outerPoint : ∀ s, M.outerFamily.X s
  | false => charts.left.referenceClass
  | true => charts.right.referenceClass

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)

/-! ### The right actions of the positions on `V` and `Vᵛ` -/

/-- **The right action of a left position on `V` is diagonal in the coordinates of `V`** (Section 44). -/
theorem rightW_leftPos_offDiag (l : Fin (M.outerFamily.slotCount O.sort false)) (i i' : Fin r) (y y' : Fin q)
    (h : y ≠ y') :
    (carrierData O.res M.L1 hV hp pL1).rightW
        (O.position (s := false) charts.left.referenceClass (M.outerFamily.slotAt O.sort false l) :
          Matrix (Fin O.k) (Fin O.k) ℂ) (i, y) (i', y') = 0 := by
  have e := O.rightW_position M.L1 hV hp pL1 M.outerPoint false l
  change (carrierData O.res M.L1 hV hp pL1).rightW (frobeniusLeftAction O.mul
    (M.outerFamily.compSlotImage O.sort O.res ⟨false, M.outerPoint false⟩
      (M.outerFamily.slotAt O.sort false l))) (i, y) (i', y') = 0
  rw [e]
  exact sum_kron_adj_offDiag _ _ (fun x a b hab => M.L1_leftBlock_out_offDiag x a b hab) i y i' y' h

/-- **The right action of a left position on `Vᵛ` is diagonal in the coordinates of `Vᵛ`** (Section 44). -/
theorem rightWv_leftPos_offDiag (l : Fin (M.outerFamily.slotCount O.sort false)) (i i' : Fin r) (y y' : Fin q)
    (h : y ≠ y') :
    (carrierData O.res M.Lv hV hp pLv).rightW
        (O.position (s := false) charts.left.referenceClass (M.outerFamily.slotAt O.sort false l) :
          Matrix (Fin O.k) (Fin O.k) ℂ) (i, y) (i', y') = 0 := by
  have e := O.rightW_position M.Lv hV hp pLv M.outerPoint false l
  change (carrierData O.res M.Lv hV hp pLv).rightW (frobeniusLeftAction O.mul
    (M.outerFamily.compSlotImage O.sort O.res ⟨false, M.outerPoint false⟩
      (M.outerFamily.slotAt O.sort false l))) (i, y) (i', y') = 0
  rw [e]
  exact sum_kron_adj_offDiag _ _ (fun x a b hab => M.Lv_leftBlock_out_offDiag x a b hab) i y i' y' h

/-- The scalar `|S_R| / q` is real. -/
theorem star_rightScale : star ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) =
    (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  simp

/-- **The right action of a right position on `V` has the diagonal `|S| / q` in the coordinates of `V`**
(Section 15). -/
theorem rightW_rightPos_diag (j : Fin (M.outerFamily.slotCount O.sort true)) (i i' : Fin r) (y : Fin q) :
    (carrierData O.res M.L1 hV hp pL1).rightW
        (O.position (s := true) charts.right.referenceClass (M.outerFamily.slotAt O.sort true j) :
          Matrix (Fin O.k) (Fin O.k) ℂ) (i, y) (i', y) =
      if i = i' then (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ else 0 := by
  have e := O.rightW_position M.L1 hV hp pL1 M.outerPoint true j
  change (carrierData O.res M.L1 hV hp pL1).rightW (frobeniusLeftAction O.mul
    (M.outerFamily.compSlotImage O.sort O.res ⟨true, M.outerPoint true⟩
      (M.outerFamily.slotAt O.sort true j))) (i, y) (i', y) = _
  rw [e]
  refine (sum_kron_adj_diag _ _ ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹)
    (fun x y => M.L1_rightBlock_out_diag x y)
    (O.sum_corner_rightMulM hV true _ (M.outerFamily.sort_slotAt (sort := O.sort) true j)) i i' y).trans ?_
  rw [star_rightScale]

/-- **The right action of a right position on `Vᵛ` has the diagonal `|S| / q` in the coordinates of `Vᵛ`**
(Section 15). -/
theorem rightWv_rightPos_diag (j : Fin (M.outerFamily.slotCount O.sort true)) (i i' : Fin r) (y : Fin q) :
    (carrierData O.res M.Lv hV hp pLv).rightW
        (O.position (s := true) charts.right.referenceClass (M.outerFamily.slotAt O.sort true j) :
          Matrix (Fin O.k) (Fin O.k) ℂ) (i, y) (i', y) =
      if i = i' then (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ else 0 := by
  have e := O.rightW_position M.Lv hV hp pLv M.outerPoint true j
  change (carrierData O.res M.Lv hV hp pLv).rightW (frobeniusLeftAction O.mul
    (M.outerFamily.compSlotImage O.sort O.res ⟨true, M.outerPoint true⟩
      (M.outerFamily.slotAt O.sort true j))) (i, y) (i', y) = _
  rw [e]
  refine (sum_kron_adj_diag _ _ ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹)
    (fun x y => M.Lv_rightBlock_out_diag x y)
    (O.sum_corner_rightMulM hV true _ (M.outerFamily.sort_slotAt (sort := O.sort) true j)) i i' y).trans ?_
  rw [star_rightScale]

/-! ### `W Wᵛ ≅ F(V ⊗ Vᵛ)` and `Wᵛ W ≅ F(Vᵛ ⊗ V)` -/

/-- The wire `W = F(V)`. -/
abbrev objW : BimCat (cornerRefFrobenius hV) := M.leftSide.objW O hV hp pL1

/-- `F(V ⊗ Vᵛ)`. -/
abbrev objLv : BimCat (cornerRefFrobenius hV) := M.leftSide.objLv O hV hp pL1 pLv

/-- `F(Vᵛ ⊗ V)`. -/
abbrev objvL : BimCat (cornerRefFrobenius hV) := M.leftSide.objvL O hV hp pL1 pLv

/-- **`W Wᵛ ≅ F(V ⊗ Vᵛ)`** at the support pair (Lemma 15.16). -/
abbrev endL : M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) ⟶ M.objLv O hV hp pL1 pLv :=
  M.leftSide.endL O hV hp pL1 pLv

/-- **`Wᵛ W ≅ F(Vᵛ ⊗ V)`** at the support pair. -/
abbrev endR : Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 ⟶ M.objvL O hV hp pL1 pLv :=
  M.leftSide.endR O hV hp pL1 pLv

/-- The left inclusion of `N` is an isometry. -/
theorem endL_iso : M.endL O hV hp pL1 pLv ≫ Chains.BimCat.adj (M.endL O hV hp pL1 pLv) = 𝟙 _ :=
  M.leftSide.endL_iso O hV hp pL1 pLv

/-- The left inclusion of `N` is a coisometry. -/
theorem endL_coiso : Chains.BimCat.adj (M.endL O hV hp pL1 pLv) ≫ M.endL O hV hp pL1 pLv = 𝟙 _ :=
  M.leftSide.endL_coiso O hV hp pL1 pLv

/-- The right inclusion of `N` is an isometry. -/
theorem endR_iso : M.endR O hV hp pL1 pLv ≫ Chains.BimCat.adj (M.endR O hV hp pL1 pLv) = 𝟙 _ :=
  M.leftSide.endR_iso O hV hp pL1 pLv

/-- The right inclusion of `N` is a coisometry. -/
theorem endR_coiso : Chains.BimCat.adj (M.endR O hV hp pL1 pLv) ≫ M.endR O hV hp pL1 pLv = 𝟙 _ :=
  M.leftSide.endR_coiso O hV hp pL1 pLv

/-- The genuine coevaluation of `W` goes to the opened cup `Σ_a e_a ⊗ e_a`. -/
theorem dualCoev_endL :
    (M.objW O hV hp pL1).dualCoev ≫ M.endL O hV hp pL1 pLv =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) :=
  M.leftSide.dualCoev_endL O hV hp pL1 pLv

/-- The adjoint of the genuine evaluation of `W` goes to the opened adjoint cap. -/
theorem adjDualEv_endR :
    Chains.BimCat.adj (M.objW O hV hp pL1).dualEv ≫ M.endR O hV hp pL1 pLv =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pLv pL1) :=
  M.leftSide.adjDualEv_endR O hV hp pL1 pLv

/-! ### The image of `A_L` -/

/-- The projection of `F(V ⊗ Vᵛ)` onto the image of `A_L`: the opening of `Δ Δ^*`. -/
abbrev projL : M.objLv O hV hp pL1 pLv ⟶ M.objLv O hV hp pL1 pLv :=
  carrierHom O.res hV hp (M.AL_diagL.adjoint.comp M.AL_diagL) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
    (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)

/-- The projection of `F(Vᵛ ⊗ V)` onto the image of `A_L`: the opening of `Δ Δ^*`. -/
abbrev projR : M.objvL O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv :=
  carrierHom O.res hV hp (M.AL_diagR.adjoint.comp M.AL_diagR) (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
    (passesCarrier_tensor O.res hV hp _ _ pLv pL1)

/-- The change of the image of `A_L` from `F(V ⊗ Vᵛ)` to `F(Vᵛ ⊗ V)`: the opening of `Δ Δ^*`. -/
abbrev chgL : M.objLv O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv :=
  carrierHom O.res hV hp (M.AL_diagL.adjoint.comp M.AL_diagR) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
    (passesCarrier_tensor O.res hV hp _ _ pLv pL1)

/-- The projection `projL` is idempotent. -/
theorem projL_idem : M.projL O hV hp pL1 pLv ≫ M.projL O hV hp pL1 pLv = M.projL O hV hp pL1 pLv := by
  rw [carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ copyProj_idem _ _

/-- The projection `projR` is idempotent. -/
theorem projR_idem : M.projR O hV hp pL1 pLv ≫ M.projR O hV hp pL1 pLv = M.projR O hV hp pL1 pLv := by
  rw [carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ copyProj_idem _ _

/-- The projection `projL` is self-adjoint. -/
theorem adj_projL : Chains.BimCat.adj (M.projL O hV hp pL1 pLv) = M.projL O hV hp pL1 pLv :=
  (adj_carrierHom O.res hV hp _ _ _).trans (carrierHom_congr _ _ _ _ _ copyProj_adj _ _)

/-- The projection `projR` is self-adjoint. -/
theorem adj_projR : Chains.BimCat.adj (M.projR O hV hp pL1 pLv) = M.projR O hV hp pL1 pLv :=
  (adj_carrierHom O.res hV hp _ _ _).trans (carrierHom_congr _ _ _ _ _ copyProj_adj _ _)

/-- The opened cup is fixed by the left projection. -/
theorem cup_projL :
    carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) ≫ M.projL O hV hp pL1 pLv =
      carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) := by
  rw [carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ copyProj_mul_cup _ _

/-- The opened adjoint cap is fixed by the right projection. -/
theorem capAdj_projR :
    carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1) ≫ M.projR O hV hp pL1 pLv =
      carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1) := by
  rw [carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [copy_cap_adj, copyProj_mul_cup]

/-- The change of chart `chgL` is a partial isometry with initial projection `projL`. -/
theorem chgL_adj : M.chgL O hV hp pL1 pLv ≫ Chains.BimCat.adj (M.chgL O hV hp pL1 pLv) =
    M.projL O hV hp pL1 pLv := by
  rw [show Chains.BimCat.adj (M.chgL O hV hp pL1 pLv) = carrierHom O.res hV hp
      (M.AL_diagL.adjoint.comp M.AL_diagR).adjoint (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) from adj_carrierHom O.res hV hp _ _ _, carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [copyProj_adj, copyProj_idem]

/-- The change of chart `chgL` is a partial isometry with final projection `projR`. -/
theorem adj_chgL : Chains.BimCat.adj (M.chgL O hV hp pL1 pLv) ≫ M.chgL O hV hp pL1 pLv =
    M.projR O hV hp pL1 pLv := by
  rw [show Chains.BimCat.adj (M.chgL O hV hp pL1 pLv) = carrierHom O.res hV hp
      (M.AL_diagL.adjoint.comp M.AL_diagR).adjoint (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) from adj_carrierHom O.res hV hp _ _ _, carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [copyProj_adj, copyProj_idem]

/-- The change of chart `chgL` carries the cup of `W Wᵛ` to the adjoint cap of `Wᵛ W`. -/
theorem cup_chgL :
    carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) ≫ M.chgL O hV hp pL1 pLv =
      carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1) := by
  rw [carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [copy_cap_adj, copyProj_mul_cup]

/-! ### The projections `π`, the change `θ` and their laws -/

/-- **The projection of `W Wᵛ` onto the image of `N = F(A_L)`**: `E_L^* F(Δ Δ^*) E_L`. -/
abbrev algLπW : M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) ⟶
    M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) :=
  Chains.BimCat.conjBy (M.endL O hV hp pL1 pLv) (M.projL O hV hp pL1 pLv)

/-- **The projection of `Wᵛ W` onto the image of `N = F(A_L)`**: `E_R^* F(Δ Δ^*) E_R`. -/
abbrev algLπD : Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 ⟶
    Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 :=
  Chains.BimCat.conjBy (M.endR O hV hp pL1 pLv) (M.projR O hV hp pL1 pLv)

/-- **The change of realization of `N`** from `W Wᵛ` to `Wᵛ W` (Section 44). -/
def algLθ : M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) ⟶
    Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 :=
  M.endL O hV hp pL1 pLv ≫ M.chgL O hV hp pL1 pLv ≫ Chains.BimCat.adj (M.endR O hV hp pL1 pLv)

/-- The projection of `W Wᵛ` onto `N` is idempotent. -/
theorem algLπW_idem : M.algLπW O hV hp pL1 pLv ≫ M.algLπW O hV hp pL1 pLv = M.algLπW O hV hp pL1 pLv :=
  Chains.BimCat.conjBy_idem _ (M.endL_coiso O hV hp pL1 pLv) (M.projL_idem O hV hp pL1 pLv)

/-- The projection of `Wᵛ W` onto `N` is idempotent. -/
theorem algLπD_idem : M.algLπD O hV hp pL1 pLv ≫ M.algLπD O hV hp pL1 pLv = M.algLπD O hV hp pL1 pLv :=
  Chains.BimCat.conjBy_idem _ (M.endR_coiso O hV hp pL1 pLv) (M.projR_idem O hV hp pL1 pLv)

/-- The projection of `W Wᵛ` onto `N` is self-adjoint. -/
theorem algLπW_adj : Chains.BimCat.adj (M.algLπW O hV hp pL1 pLv) = M.algLπW O hV hp pL1 pLv :=
  Chains.BimCat.conjBy_adj _ (M.adj_projL O hV hp pL1 pLv)

/-- The projection of `Wᵛ W` onto `N` is self-adjoint. -/
theorem algLπD_adj : Chains.BimCat.adj (M.algLπD O hV hp pL1 pLv) = M.algLπD O hV hp pL1 pLv :=
  Chains.BimCat.conjBy_adj _ (M.adj_projR O hV hp pL1 pLv)

/-- The coevaluation of `W` lies in `N`. -/
theorem algLπW_coev :
    (M.objW O hV hp pL1).dualCoev ≫ M.algLπW O hV hp pL1 pLv = (M.objW O hV hp pL1).dualCoev :=
  Chains.BimCat.conjBy_fix _ (M.endL_iso O hV hp pL1 pLv) (M.dualCoev_endL O hV hp pL1 pLv)
    (by rw [Category.assoc, M.cup_projL O hV hp pL1 pLv])

/-- The adjoint evaluation of `W` lies in `N`. -/
theorem algLπD_coev :
    Chains.BimCat.adj (M.objW O hV hp pL1).dualEv ≫ M.algLπD O hV hp pL1 pLv =
      Chains.BimCat.adj (M.objW O hV hp pL1).dualEv :=
  Chains.BimCat.conjBy_fix _ (M.endR_iso O hV hp pL1 pLv) (M.adjDualEv_endR O hV hp pL1 pLv)
    (by rw [Category.assoc, M.capAdj_projR O hV hp pL1 pLv])

/-- The chart `θ` of `N` has range projection the projection of `W Wᵛ`. -/
theorem algLθ_left : M.algLθ O hV hp pL1 pLv ≫ Chains.BimCat.adj (M.algLθ O hV hp pL1 pLv) =
    M.algLπW O hV hp pL1 pLv := by
  unfold algLθ
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', Chains.BimCat.adj_adj_bim]
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (M.endR O hV hp pL1 pLv)) (M.endR O hV hp pL1 pLv),
    M.endR_coiso O hV hp pL1 pLv, Category.id_comp, ← Category.assoc (M.chgL O hV hp pL1 pLv),
    M.chgL_adj O hV hp pL1 pLv]

/-- The chart `θ` of `N` has source projection the projection of `Wᵛ W`. -/
theorem algLθ_right : Chains.BimCat.adj (M.algLθ O hV hp pL1 pLv) ≫ M.algLθ O hV hp pL1 pLv =
    M.algLπD O hV hp pL1 pLv := by
  unfold algLθ
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', Chains.BimCat.adj_adj_bim]
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (M.endL O hV hp pL1 pLv)) (M.endL O hV hp pL1 pLv),
    M.endL_coiso O hV hp pL1 pLv, Category.id_comp,
    ← Category.assoc (Chains.BimCat.adj (M.chgL O hV hp pL1 pLv)), M.adj_chgL O hV hp pL1 pLv]

/-- The chart `θ` carries the coevaluation to the adjoint evaluation. -/
theorem algLθ_coev :
    (M.objW O hV hp pL1).dualCoev ≫ M.algLθ O hV hp pL1 pLv = Chains.BimCat.adj (M.objW O hV hp pL1).dualEv := by
  unfold algLθ
  rw [← Category.assoc, M.dualCoev_endL O hV hp pL1 pLv, Category.assoc,
    ← Category.assoc (carrierHom _ _ _ _ _ _), M.cup_chgL O hV hp pL1 pLv, ← Category.assoc,
    ← M.adjDualEv_endR O hV hp pL1 pLv, Category.assoc, M.endR_iso O hV hp pL1 pLv, Category.comp_id]

/-! ### The right multiplications and the rank fractions on the image of `A_L` (Theorem 44.3, Lemma 15.16) -/

/-- The middle action of `z` on `F(V ⊗ Vᵛ)`: the right action on `W`, read through the tensor comparison. -/
abbrev midLv (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    M.objLv O hV hp pL1 pLv ⟶ M.objLv O hV hp pL1 pLv :=
  (carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).inv ≫
    (unitRight z (M.objW O hV hp pL1) ▷ (carrierData O.res M.Lv hV hp pLv).letter) ≫
    (carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom

/-- The middle action of `z` on `F(Vᵛ ⊗ V)`: the right action on `F(Vᵛ)`, read through the tensor comparison. -/
abbrev midvL (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    M.objvL O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv :=
  (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).inv ≫
    (unitRight z (carrierData O.res M.Lv hV hp pLv).letter ▷ M.objW O hV hp pL1) ≫
    (carrierTensorIso O.res M.Lv M.L1 hV hp pLv pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1)).hom

/-- **Middle cuts on `F(V ⊗ Vᵛ)`** (Section 44): the middle action of a left position commutes with the projection
onto the image of `A_L`. -/
theorem midLv_projL (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.midLv O hV hp pL1 pLv (M.leftPosS O hV l) ≫ M.projL O hV hp pL1 pLv =
      M.projL O hV hp pL1 pLv ≫ M.midLv O hV hp pL1 pLv (M.leftPosS O hV l) := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp _ (M.projL O hV hp pL1 pLv), Chains.BimCat.mat_comp (M.projL O hV hp pL1 pLv) _,
    OuterOpening.position_middle O M.L1 M.Lv hV hp pL1 pLv _ M.flipsL (M.outerFamily.slotAt O.sort false l),
    mat_carrierHom, coordinateCopy_mul_adjoint]
  exact reassocKron_comm_pair _ (fun i y i' y' h => M.rightW_leftPos_offDiag O hV hp pL1 l i i' y y' h)

/-- **Middle cuts on `F(Vᵛ ⊗ V)`** (Section 44): the middle action of a left position commutes with the projection
onto the image of `A_L`. -/
theorem midvL_projR (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.midvL O hV hp pL1 pLv (M.leftPosS O hV l) ≫ M.projR O hV hp pL1 pLv =
      M.projR O hV hp pL1 pLv ≫ M.midvL O hV hp pL1 pLv (M.leftPosS O hV l) := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp _ (M.projR O hV hp pL1 pLv), Chains.BimCat.mat_comp (M.projR O hV hp pL1 pLv) _,
    OuterOpening.position_middle O M.Lv M.L1 hV hp pLv pL1 _ M.flipsL (M.outerFamily.slotAt O.sort false l),
    mat_carrierHom, coordinateCopy_mul_adjoint]
  exact reassocKron_comm_pair _ (fun i y i' y' h => M.rightWv_leftPos_offDiag O hV hp pLv l i i' y y' h)

/-- **The expectation of a right position on `F(V ⊗ Vᵛ)`** (Lemma 15.16): a right position has the expectation
`|S| / q` on the image of `A_L`. -/
theorem projL_midLv_projL (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.projL O hV hp pL1 pLv ≫ M.midLv O hV hp pL1 pLv (M.rightPosS O hV j) ≫ M.projL O hV hp pL1 pLv =
      ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) • M.projL O hV hp pL1 pLv := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp (M.projL O hV hp pL1 pLv) _, Chains.BimCat.mat_comp _ (M.projL O hV hp pL1 pLv),
    OuterOpening.position_middle O M.L1 M.Lv hV hp pL1 pLv _ M.flipsR (M.outerFamily.slotAt O.sort true j),
    Chains.BimCat.mat_smul, mat_carrierHom, coordinateCopy_mul_adjoint]
  exact reassocKron_exp_pair _ _ (fun i i' y => M.rightW_rightPos_diag O hV hp pL1 j i i' y)

/-- **The expectation of a right position on `F(Vᵛ ⊗ V)`** (Lemma 15.16): a right position has the expectation
`|S| / q` on the image of `A_L`. -/
theorem projR_midvL_projR (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.projR O hV hp pL1 pLv ≫ M.midvL O hV hp pL1 pLv (M.rightPosS O hV j) ≫ M.projR O hV hp pL1 pLv =
      ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) • M.projR O hV hp pL1 pLv := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp (M.projR O hV hp pL1 pLv) _, Chains.BimCat.mat_comp _ (M.projR O hV hp pL1 pLv),
    OuterOpening.position_middle O M.Lv M.L1 hV hp pLv pL1 _ M.flipsR (M.outerFamily.slotAt O.sort true j),
    Chains.BimCat.mat_smul, mat_carrierHom, coordinateCopy_mul_adjoint]
  exact reassocKron_exp_pair _ _ (fun i i' y => M.rightWv_rightPos_diag O hV hp pLv j i i' y)

/-- **Middle cuts on `W Wᵛ`** (Section 44): the middle cut by a left position commutes with the projection onto the
image of `N`. -/
theorem algLπW_mid (l : Fin (M.outerFamily.slotCount O.sort false)) :
    (unitRight (M.leftPosS O hV l) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
        M.algLπW O hV hp pL1 pLv =
      M.algLπW O hV hp pL1 pLv ≫
        (unitRight (M.leftPosS O hV l) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) :=
  Chains.BimCat.conjBy_comm _ (M.endL_iso O hV hp pL1 pLv) (M.endL_coiso O hV hp pL1 pLv)
    (endIsoL_mid ..) (M.midLv_projL O hV hp pL1 pLv l)

/-- **Middle cuts on `Wᵛ W`** (Section 44): the middle cut by a left position commutes with the projection onto the
image of `N`. -/
theorem algLπD_mid (l : Fin (M.outerFamily.slotCount O.sort false)) :
    (unitRight (M.leftPosS O hV l) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
        M.algLπD O hV hp pL1 pLv =
      M.algLπD O hV hp pL1 pLv ≫
        (unitRight (M.leftPosS O hV l) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) :=
  Chains.BimCat.conjBy_comm _ (M.endR_iso O hV hp pL1 pLv) (M.endR_coiso O hV hp pL1 pLv)
    (endIsoR_mid ..) (M.midvL_projR O hV hp pL1 pLv l)

/-- **The expectation of the middle cut by a right position on `W Wᵛ`** (Lemma 15.16): the middle cut by a right
position has the expectation `|S| / q` on the image of
`N`. -/
theorem algLπW_exp (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.algLπW O hV hp pL1 pLv ≫
        (unitRight (M.rightPosS O hV j) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
        M.algLπW O hV hp pL1 pLv =
      ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) • M.algLπW O hV hp pL1 pLv :=
  Chains.BimCat.conjBy_exp _ (M.endL_coiso O hV hp pL1 pLv) (endIsoL_mid ..)
    (M.projL_midLv_projL O hV hp pL1 pLv j)

/-- **The expectation of the middle cut by a right position on `Wᵛ W`** (Lemma 15.16): the middle cut by a right
position has the expectation `|S| / q` on the image of
`N`. -/
theorem algLπD_exp (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.algLπD O hV hp pL1 pLv ≫
        (unitRight (M.rightPosS O hV j) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
        M.algLπD O hV hp pL1 pLv =
      ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) • M.algLπD O hV hp pL1 pLv :=
  Chains.BimCat.conjBy_exp _ (M.endR_coiso O hV hp pL1 pLv) (endIsoR_mid ..)
    (M.projR_midvL_projR O hV hp pL1 pLv j)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
