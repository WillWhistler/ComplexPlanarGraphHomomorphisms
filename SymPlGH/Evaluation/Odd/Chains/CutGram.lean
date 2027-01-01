module

public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual
public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
public import SymPlGH.Evaluation.Odd.Fine.LetterFree

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Grams of the cut wire and the split dual at one shore (Lemma 15.16, Proof Steps 1, 4)

See Lemma 15.16 and its proof (`W` is free of rank `q` on each side over `K`, and its right
`K`-multiplicity at a block of size `d_α` is `a d_α`; the unscaled contraction is the partial trace of `p` on `W`,
`a I_K`; and `Wᵛ = Mᵛ ⊗_A pN`).

* `card_cutObj`, `trace_cutObj_left`: the dimension of the cut wire `M = zW` is `Tr_W(z)`, and its left
  trace is `Tr_W(z ·)`;
* `mat_dualCoev_gram`: the Gram `coev^* coev` of the genuine dual is the trace form of the left
  action; `cut_coev_gram`, `cutEnd_unit_gram`: for `W` of left trace `q τ` it is `q z`, so the unit of
  `E = M Mᵛ` has Gram `|c|² q z`;
* `card_dual_tensor_cut`: `dim (N ⊗ M) = q_N Tr_W(z)` for `N` of right trace `q_N τ`;
* `ShorePackages.exists_splitDual_shore`: the split dual of the wire at one shore (the fields of
  `ShoreSquares` used by `chain_mate_unitary`), from these traces, the norm of the unit of `N` and a
  rescaling balancing the Grams.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker
open SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)

/-- The dimension of the cut wire is the trace of `z` on `W`. -/
theorem card_cutObj :
    (Fintype.card (cutObj z hz W hidem hstar).bim.ι : ℂ) = (W.bim.left z).trace := by
  have spec := range_spec (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)
  rw [← mat_unitLeft z hz W, ← spec.2, Matrix.trace_mul_comm, spec.1, Matrix.trace_one]
  rfl

/-- The trace of the left action on the cut wire. -/
theorem trace_cutObj_left (k : K) :
    ((cutObj z hz W hidem hstar).bim.left k).trace = (W.bim.left z * W.bim.left k).trace := by
  have spec := range_spec (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)
  change ((isoMat (mat (cutProj z hz W)))ᴴ * W.bim.left k * isoMat (mat (cutProj z hz W))).trace = _
  rw [Matrix.trace_mul_cycle, spec.2, mat_unitLeft]

omit z hz W hidem hstar in
/-- **The Gram of the genuine coevaluation**: the matrix of `coev^* coev` on the reference is the
trace form of the left action, `(j, j') ↦ Tr l(b_j b_j')`. -/
theorem mat_dualCoev_gram (M : BimCat F) :
    mat (M.dualCoev ≫ adj M.dualCoev) =
      Matrix.of fun j j' => (M.bim.left (F.b j * F.b j')).trace := by
  have hc := coevFlatD_eq M
  have hiso := (bc M (dualObj M)).iso
  have hran := (bc M (dualObj M)).range
  have hm : matCoev M = (bc M (dualObj M)).Eᴴ * coevFlatD M := by
    rw [hc, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have hbal : M.bim.balancing (dualObj M).bim F.toSeparability * coevFlatD M = coevFlatD M := by
    have := M.dualCoevFlat_balanced
    exact this
  rw [mat_comp, mat_adj]
  change (matCoev M)ᴴ * matCoev M = _
  rw [hm, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (coevFlatD M),
    hran, hbal]
  change (M.dualCoevFlatᴴ * M.dualCoevFlat : Matrix (Fin F.k) (Fin F.k) ℂ) = _
  have e : ∀ j (s t : M.bim.ι), star (M.bim.left (F.b j) s t) = M.bim.left (F.b j) t s := by
    intro j s t
    have := congrFun (congrFun (M.bim.left_star (F.b j)) t) s
    rw [F.sa, conjTranspose_apply] at this
    exact this.symm
  ext j j'
  rw [Matrix.mul_apply, of_apply, map_mul, Matrix.trace]
  simp only [dualCoevFlat, famCols_apply, conjTranspose_apply, Fintype.sum_prod_type, e, Matrix.diag,
    Matrix.mul_apply]
  exact Finset.sum_comm

/-- **The Gram of the coevaluation of the cut wire** is `q z` when `W` has left trace `q τ`. -/
theorem cut_coev_gram {q : ℂ} (hW : ∀ x, (W.bim.left x).trace = q * F.τ x) :
    (cutObj z hz W hidem hstar).dualCoev ≫ adj (cutObj z hz W hidem hstar).dualCoev =
      q • centralUnit z hz := by
  apply mat_injective
  rw [mat_dualCoev_gram, mat_smul_bim, mat_centralUnit]
  ext j j'
  rw [of_apply, trace_cutObj_left, ← map_mul, hW, Matrix.smul_apply, smul_eq_mul]
  change q * F.τ (z * (F.b j * F.b j')) = q * F.τ (F.b j * (z * F.b j'))
  rw [← mul_assoc, hz (F.b j), mul_assoc]

/-- The Gram of the unit of the cut endomorphism algebra. -/
theorem cutEnd_unit_gram {q c : ℂ} (hW : ∀ x, (W.bim.left x).trace = q * F.τ x) :
    (cutEnd z hz W hidem hstar c).unit ≫ adj (cutEnd z hz W hidem hstar c).unit =
      (c * star c * q) • centralUnit z hz := by
  change (c • (cutObj z hz W hidem hstar).dualCoev) ≫ adj (c • (cutObj z hz W hidem hstar).dualCoev) = _
  have hs : adj (c • (cutObj z hz W hidem hstar).dualCoev) =
      star c • adj (cutObj z hz W hidem hstar).dualCoev := by
    apply mat_injective
    rw [mat_adj, mat_smul_bim, mat_smul_bim, mat_adj, conjTranspose_smul]
  rw [hs, Linear.smul_comp, Linear.comp_smul, cut_coev_gram z hz W hidem hstar hW, smul_smul,
    smul_smul]

omit z hz W hidem hstar in
/-- The dimension of `N ⊗ M` for `N` with right trace `q_N τ`. -/
theorem card_dual_tensor (N M : BimCat F) {qN : ℂ}
    (hN : ∀ x, (N.bim.right (op x)).trace = qN * F.τ x) :
    (Fintype.card (dualObj (N ⊗ M)).bim.ι : ℂ) = qN * Fintype.card M.bim.ι := by
  have h0 : ∀ X : BimCat F, Fintype.card (dualObj X).bim.ι = Fintype.card X.bim.ι := fun _ => rfl
  have h1 : (N ⊗ M) = tensorObj N M := rfl
  rw [h0, h1, card_tensorObj, RefBimodule.trace_balancing_of_free _ _ F qN hN]

/-- The dimension of `N ⊗ M` for the cut wire `M = zW`. -/
theorem card_dual_tensor_cut (N : BimCat F) {qN : ℂ}
    (hN : ∀ x, (N.bim.right (op x)).trace = qN * F.τ x) :
    (Fintype.card (dualObj (N ⊗ cutObj z hz W hidem hstar)).bim.ι : ℂ) =
      qN * (W.bim.left z).trace := by
  rw [card_dual_tensor N _ hN, card_cutObj]

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)

/-- **The split dual of the wire at one shore** (the fields `ιd`, `ιd_iso`, `s`, `hc₁`, `hc₂` of
`ShoreSquares`), from the traces of the actions (`W` free of rank `q` on the left, `N` of rank `q_N`
on the right), the norm `q'` of the unit of `N`, and a rescaling `t` balancing the Grams of the split
pairing and matching the dimension of `N ⊗ M`. -/
theorem exists_splitDual_shore {q qN q' cv t : ℂ} (hW : ∀ x, (W.bim.left x).trace = q * F.τ x)
    (hN : ∀ x, (S.N.obj.bim.right (op x)).trace = qN * F.τ x)
    (hη : S.N.unit ≫ adj S.N.unit = q' • 𝟙 _) (hh : S.h' ≠ 0) (ht : t ≠ 0)
    (hc₁ : star t * t * q' = cv) (hc₂ : t⁻¹ * star t⁻¹ * (c * star c * q * S.h'⁻¹ * q') = cv)
    (hdim : qN * (W.bim.left z).trace = cv * F.k) :
    ∃ ιd : dualObj W ⟶ S.A.Md ⊗ S.N.obj, ιd ≫ adj ιd = 𝟙 _ ∧
      (wireDataOf W seed S.hseed).cup ≫ (ιd ▷ W) =
        (star t • splitCup (S.N.unit ≫ adj S.N.mul) (adj S.A.ev)) ≫
          ((S.A.Md ⊗ S.N.obj) ◁ adj S.wireSplit) ∧
      (star t • splitCup (S.N.unit ≫ adj S.N.mul) (adj S.A.ev)) ≫ (adj ιd ▷ (S.N.obj ⊗ S.A.M)) =
        (wireDataOf W seed S.hseed).cup ≫ (dualObj W ◁ S.wireSplit) := by
  have full : S.h' • (adj S.N.mul ≫ (unitRight (centralUnit z hz) S.N.obj ▷ S.N.obj) ≫ S.N.mul) =
      𝟙 S.N.obj := by
    rw [← S.hpH]; exact S.full
  exact exists_splitDual S.N S.A (cutEnd_snake S.hc) (cutEnd_snakeDual S.hc)
    (cutEnd_evNorm S.htr S.hca S.hc) S.wireSplit
    (MoritaWire.wireSplit_iso S.la S.lu S.ld S.cut_range S.full S.hcW) hh ht (centralUnit z hz) hη
    (cutEnd_unit_gram z hz W hidem hstar hW) full hc₁ hc₂
    ((card_dual_tensor_cut z hz W hidem hstar S.N.obj hN).trans hdim)

end ShorePackages

end SymPlGH.Evaluation.Odd.Chains.BimCat
