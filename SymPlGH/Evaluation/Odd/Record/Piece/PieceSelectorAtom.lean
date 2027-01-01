module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceOrbitParts
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

/-!
# A cut piece fixed by one block and killed by the others, for any block action through selectors (Lemma 15.17)

Lemma 15.17 (each selected piece has its own block; the lifted cut carries the
transported index; the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`).

For a faithful chart `Φ` reading a cut piece as a sum of parts `R(c₀ z_l) ⊗ N_l` at an atom `c₀`, and any family of
block actions `T_k` acting on the piece in the chart as the right multiplications `R(g_k) ⊗ 1` by self-adjoint
idempotents `g_k` of the algebra of the atom summing to the unit under the atom, one block fixes the piece and the
others kill it (`RecordDatum.comp_eq_ite_of_selectors`): a central selector acts on each part as the identity or as
zero (`RecordDatum.rightMul_selector_part_eq_ite`). The form of the block actions is not used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **A central selector acts on a part of a cut piece as the identity or as zero** (Lemma 15.17): with `g` central,
`c₀ g = c₀` when `p` and `c₀ g = 0` when not `p`, the right multiplication `R(g) ⊗ 1` multiplies the part
`R(c₀ z) ⊗ N` to itself when `p` and to zero when not. -/
theorem rightMul_selector_part_eq_ite {c₀ g : R.Reg → L.K} (hgc : R.IsCentral g) (z : R.Reg → L.K) {W : Type}
    [Fintype W] [DecidableEq W] (N : Matrix W W ℂ) (p : Prop) [Decidable p] (hp : p → R.prod c₀ g = c₀)
    (hnp : ¬p → R.prod c₀ g = 0) :
    ((R.rightMul g).map L.complexEmbedding ⊗ₖ (1 : Matrix W W ℂ)) *
        ((R.rightMul (R.prod c₀ z)).map L.complexEmbedding ⊗ₖ N) =
      if p then (R.rightMul (R.prod c₀ z)).map L.complexEmbedding ⊗ₖ N else 0 := by
  have e1 : R.prod (R.prod c₀ z) g = R.prod (R.prod c₀ g) z := by
    rw [R.prod_assoc laws, ← prod_comm_of_central hgc z, ← R.prod_assoc laws]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.map_mul, rightMul_mul_rightMul laws, e1]
  split_ifs with hpp
  · rw [hp hpp]
  · rw [hnp hpp, R.prod_zero_left']
    have h0 : R.rightMul (0 : R.Reg → L.K) = 0 := by
      ext i a
      simp [rightMul]
    rw [h0, Matrix.map_zero _ (map_zero _), Matrix.zero_kronecker]

include laws in
/-- **One block fixes a cut piece and the others kill it, through selectors** (Lemma 15.17): for a faithful chart
`Φ`, zero at zero, with `Φ P = ∑_l R(c₀ z_l) ⊗ N_l` at an atom `c₀` of a letter algebra, and block actions `T_k` with
`Φ (P ≫ T_k) = (R(g_k) ⊗ 1) Φ P` for self-adjoint idempotents `g_k` of the algebra with `c₀ ∑_k g_k = c₀`, some
block `k₀` has `P ≫ T_k = [k = k₀] P`. -/
theorem comp_eq_ite_of_selectors {ls : Set (Fin R.letters)} {Pa : R.LetterAlgebra laws ls} {c₀ : R.Reg → L.K}
    (hc : Pa.IsAtom c₀) {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {V : C} {W : Type} [Fintype W]
    [DecidableEq W] (Φ : (V ⟶ V) → Matrix (R.Reg × W) (R.Reg × W) ℂ) (hinj : Function.Injective Φ)
    (hzero : Φ 0 = 0) {Λ : Type} [Fintype Λ] (z : Λ → R.Reg → L.K) (N : Λ → Matrix W W ℂ) {P : V ⟶ V}
    (hP : Φ P = ∑ l, (R.rightMul (R.prod c₀ (z l))).map L.complexEmbedding ⊗ₖ N l) {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : ι → (V ⟶ V)) (g : ι → R.Reg → L.K)
    (hT : ∀ k, Φ (P ≫ T k) = ((R.rightMul (g k)).map L.complexEmbedding ⊗ₖ (1 : Matrix W W ℂ)) * Φ P)
    (hmem : ∀ k, Pa.mem (g k)) (hs : ∀ k, R.star (g k) = g k) (hi : ∀ k, R.prod (g k) (g k) = g k)
    (hsum : R.prod c₀ (∑ k, g k) = c₀) :
    ∃ k₀, ∀ k, P ≫ T k = if k = k₀ then P else 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_orbit_block_of_atom laws hc g hmem hs hi hsum
  refine ⟨k₀, fun k => comp_eq_ite_of_parts Φ hinj hzero _
    (fun _ => (R.rightMul (g k)).map L.complexEmbedding ⊗ₖ (1 : Matrix W W ℂ)) hP
    ((hT k).trans (by rw [hP, Matrix.mul_sum])) (k = k₀) fun l => ?_⟩
  exact rightMul_selector_part_eq_ite laws (Pa.letterCentral (hmem k)).1 (z l) (N l) (k = k₀)
    (fun hk => (hk₀ k).trans (ite_eq_left hk)) (fun hk => (hk₀ k).trans (ite_eq_right hk))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
