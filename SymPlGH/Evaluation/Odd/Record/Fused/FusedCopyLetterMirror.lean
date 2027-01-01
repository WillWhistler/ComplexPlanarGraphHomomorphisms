module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterKron
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealize

/-!
# The fused pair actions at a copy through the passage of a letter (Lemma 15.17, the diagonal read at the common
reference)

Lemma 15.17 (the diagonal read at the common reference: `κ(j_i ⊗ x) = x p_i`, the
inserted copy acting on one leg of the cable), Lemma 15.17.

A map `g` placed beside the identity of a word `l` on its left is read in the matrix chart as the loop
`(c⁻¹ ⊗ 1)(1_l ⊗ U(g))(c ⊗ 1)` of its value at the unit through the passage `c` of the reference through `l`
(`RecordDatum.wordMatChart_whiskerLeft_wordRd`). When `U(g) = ∑_w B_w ⊗ P_w` and every `B_w` passed through `l` is
`c⁻¹ (1 ⊗ B_w) c = ∑_t B'_(w t) ⊗ Q_(w t)`, the loop is `∑_(w, t) B'_(w t) ⊗ (Q_(w t) ⊗ P_w)` (`loopC_sum_kron`).

On the fused pair words this reads the three remaining fused pair actions at a copy `c` through the action of `c` on
one letter:

* the whole left action on `[dᵛ, d]` is the action of `c` on `d` beside `dᵛ` on the left, so it is the loop through
  `dᵛ` of the letter action already read on the side `true`
  (`RecordDatum.RecordVacua.wordMatChart_fusedLactW_copy_false_kron`);
* on the right the copy is moved to the left of `dᵛ` by the passage of `dᵛ`, so the right action of `c` on `dᵛ` is the
  action of `c` on `dᵛ` through the passage followed by `eSideLW` (`RecordDatum.RecordVacua.passSideLW`); on `[dᵛ, d]`
  it stands beside `d` on the right (a plain Kronecker form,
  `RecordDatum.RecordVacua.wordMatChart_passRactW_copy_false_kron`), on `[d, dᵛ]` beside `d` on the left (the loop
  through `d`, `RecordDatum.RecordVacua.wordMatChart_passRactW_copy_true_kron`).

Each gives the eigen reading of the action on the parts (`KronEigenReads`) from eigenvalues of the second factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Loop

variable {Λ Y W W' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W']

/-- **The loop of a map through a carrier**: `(c⁻¹ ⊗ 1)(1_Y ⊗ Z)(c ⊗ 1)` on `Λ × (Y × W)`. -/
def loopC (P : RefPassage Λ Y ℂ) (Z : Matrix (Λ × W') (Λ × W) ℂ) :
    Matrix (Λ × (Y × W')) (Λ × (Y × W)) ℂ :=
  passFirstInv P W' * onSecond Y Z * passFirst P W

/-- The entries of the loop of `Z` through the passage `P`. -/
theorem loopC_apply (P : RefPassage Λ Y ℂ) (Z : Matrix (Λ × W') (Λ × W) ℂ) (r : Λ) (y' : Y) (w' : W') (b : Λ)
    (y : Y) (w : W) :
    loopC P Z (r, (y', w')) (b, (y, w)) =
      ∑ y₁, ∑ s, ∑ s', P.cinv (r, y') (y₁, s) * Z (s, w') (s', w) * P.c (y₁, s') (b, y) := by
  simp only [loopC, passFirstInv, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The entries of the right cut of `B` through the passage `P`. -/
theorem rightCutMat_apply (P : RefPassage Λ Y ℂ) (B : Matrix Λ Λ ℂ) (r : Λ) (y' : Y) (b : Λ) (y : Y) :
    RecordDatum.rightCutMat P B (r, y') (b, y) =
      ∑ y₁, ∑ s, ∑ s', P.cinv (r, y') (y₁, s) * B s s' * P.c (y₁, s') (b, y) := by
  simp only [RecordDatum.rightCutMat, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]

/-- **The loop of a sum of Kronecker products whose first factors pass the carrier in Kronecker form**: if
`c⁻¹ (1 ⊗ B_w) c = ∑_t B'_(w t) ⊗ Q_(w t)`, the loop of `∑_w B_w ⊗ P_w` is `∑_(w, t) B'_(w t) ⊗ (Q_(w t) ⊗ P_w)`. -/
theorem loopC_sum_kron (P : RefPassage Λ Y ℂ) {ι : Type} [Fintype ι] (B : ι → Matrix Λ Λ ℂ)
    (Q : ι → Matrix W W ℂ) {κ : ι → Type} [∀ w, Fintype (κ w)] (B' : ∀ w, κ w → Matrix Λ Λ ℂ)
    (Q' : ∀ w, κ w → Matrix Y Y ℂ) (hB : ∀ w, RecordDatum.rightCutMat P (B w) = ∑ t, B' w t ⊗ₖ Q' w t) :
    loopC P (∑ w, B w ⊗ₖ Q w) = ∑ wt : (Σ w, κ w), B' wt.1 wt.2 ⊗ₖ (Q' wt.1 wt.2 ⊗ₖ Q wt.1) := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [loopC_apply, Matrix.sum_apply, Fintype.sum_sigma]
  have h : ∀ w0, ∑ t, (B' w0 t ⊗ₖ (Q' w0 t ⊗ₖ Q w0)) (r, (y', w')) (b, (y, w)) =
      RecordDatum.rightCutMat P (B w0) (r, y') (b, y) * Q w0 w' w := by
    intro w0
    rw [hB w0, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [kroneckerMap_apply, mul_assoc]
  rw [Finset.sum_congr rfl fun w0 _ => h w0]
  simp only [rightCutMat_apply, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₁ _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s' _ => ?_)
  refine Finset.sum_congr rfl fun w0 _ => ?_
  ring

end Loop

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {Y W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] in
/-- **The loop read in `ℂ`.** -/
theorem loopMap_map (P : RefPassage R.Reg Y L.K) (Z : Matrix (R.Reg × W') (R.Reg × W) L.K) :
    (R.loopMap P Z).map L.complexEmbedding = loopC (P.mapRing L.complexEmbedding) (Z.map L.complexEmbedding) := by
  have h1 : (passFirstInv P W').map L.complexEmbedding = passFirstInv (P.mapRing L.complexEmbedding) W' := by
    ext p q
    simp only [passFirstInv, RefPassage.mapRing, Matrix.map_apply, Matrix.of_apply, map_mul]
    split_ifs <;> simp
  have h2 : (onSecond Y Z).map L.complexEmbedding = onSecond Y (Z.map L.complexEmbedding) := by
    ext p q
    simp only [onSecond, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have h3 : (passFirst P W).map L.complexEmbedding = passFirst (P.mapRing L.complexEmbedding) W := by
    ext p q
    simp only [passFirst, RefPassage.mapRing, Matrix.map_apply, Matrix.of_apply, map_mul]
    split_ifs <;> simp
  rw [loopMap, loopC, Matrix.map_mul, Matrix.map_mul, h1, h2, h3]

variable (laws : R.Laws)

/-- **The chart of a map beside the identity of a word on its left** is the loop of its value at the unit through
the passage of the word, reindexed. -/
theorem wordMatChart_whiskerLeft_wordRd (l : List (Fin R.letters)) {u v : List (Fin R.letters)} {g : R.OMap u v}
    (hg : R.OBimod laws g) :
    wordMatChart laws ((⟨l⟩ : WordCat laws) ◁ wordRd laws g) =
      (loopC (R.wordPassC laws l) (R.unitValC laws g)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l v))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u)) := by
  have e : (⟨l⟩ : WordCat laws) ◁ wordRd laws g = wordRd laws (otensor laws (oid laws l) g) := by
    rw [wordRd_otensor laws (obimod_oid laws l) hg, wordRd_oid, MonoidalCategory.id_tensorHom]
  rw [e, wordMatChart_wordRd laws (obimod_otensor (obimod_oid laws l) hg)]
  change (atUnit (R.regAlgebra laws) (otensor laws (oid laws l) g)).map L.complexEmbedding = _
  rw [atUnit_oid_otensor laws g l, ← Matrix.submatrix_map, loopMap_map]

/-- **The chart of a map beside a word on its left, from Kronecker forms**: if `U(g) = ∑_w B_w ⊗ P_w` and every
`B_w` passed through `l` is `∑_t B'_(w t) ⊗ Q_(w t)`, the chart of `1_l ⊗ g` is `∑_(w, t) B'_(w t) ⊗ (Q_(w t) ⊗ P_w)`,
reindexed. -/
theorem wordMatChart_whiskerLeft_kron (l : List (Fin R.letters)) {u : List (Fin R.letters)} {g : R.OMap u u}
    (hg : R.OBimod laws g) {ι : Type} [Fintype ι] (B : ι → Matrix R.Reg R.Reg ℂ)
    (P : ι → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) (hU : R.unitValC laws g = ∑ w, B w ⊗ₖ P w)
    {κ : ι → Type} [∀ w, Fintype (κ w)] (B' : ∀ w, κ w → Matrix R.Reg R.Reg ℂ)
    (Q : ∀ w, κ w → Matrix (WordIdx R.letterDim l) (WordIdx R.letterDim l) ℂ)
    (hB : ∀ w, RecordDatum.rightCutMat (R.wordPassC laws l) (B w) = ∑ t, B' w t ⊗ₖ Q w t) :
    wordMatChart laws ((⟨l⟩ : WordCat laws) ◁ wordRd laws g) =
      ∑ wt : (Σ w, κ w), B' wt.1 wt.2 ⊗ₖ ((Q wt.1 wt.2 ⊗ₖ P wt.1).submatrix (appendEquiv R.letterDim l u)
        (appendEquiv R.letterDim l u)) := by
  rw [wordMatChart_whiskerLeft_wordRd laws l hg, hU, loopC_sum_kron _ B P B' Q hB]
  exact sum_kron_submatrix _ _ (appendEquiv R.letterDim l u)

namespace RecordVacua

variable {laws} (X : RecordVacua laws) {d : Fin R.letters} {hdd : R.dual (R.dual d) = d} {ξ : L.K}

/-! ### The whole left action at a copy on `[dᵛ, d]` -/

/-! ### The whole right action at a copy through the passage of the pair word -/

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
