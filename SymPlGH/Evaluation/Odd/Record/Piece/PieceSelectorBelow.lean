module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelectorAtom

/-!
# One block fixes a piece cut below an atom, through selectors (Section 15)

Lemma 15.17 (each selected piece has its own block; the
corner element `e = h c_*` below the atom `c_*`).

`RecordDatum.comp_eq_ite_of_selectors_below`: the selection of one block by central selectors
(`comp_eq_ite_of_selectors`) for a piece cut by an element `e` below an atom `c₀` of the algebra of the selectors
(`e c₀ = e`), such as the cut `h c₀` of a reading atom by the root: the selectors cut the atom to `c₀` or `0`, so they
cut `e` to `e` or `0`.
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
/-- **One block fixes a cut piece and the others kill it, for a cut below an atom** (Lemma 15.17): as
`comp_eq_ite_of_selectors`, with the parts `R(e z_l) ⊗ N_l` cut by an element `e` below the atom `c₀`. -/
theorem comp_eq_ite_of_selectors_below {ls : Set (Fin R.letters)} {Pa : R.LetterAlgebra laws ls}
    {c₀ e : R.Reg → L.K} (hc : Pa.IsAtom c₀) (he : R.prod e c₀ = e) {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {V : C} {W : Type} [Fintype W] [DecidableEq W]
    (Φ : (V ⟶ V) → Matrix (R.Reg × W) (R.Reg × W) ℂ) (hinj : Function.Injective Φ) (hzero : Φ 0 = 0)
    {Λ : Type} [Fintype Λ] (z : Λ → R.Reg → L.K) (N : Λ → Matrix W W ℂ) {P : V ⟶ V}
    (hP : Φ P = ∑ l, (R.rightMul (R.prod e (z l))).map L.complexEmbedding ⊗ₖ N l) {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : ι → (V ⟶ V)) (g : ι → R.Reg → L.K)
    (hT : ∀ k, Φ (P ≫ T k) = ((R.rightMul (g k)).map L.complexEmbedding ⊗ₖ (1 : Matrix W W ℂ)) * Φ P)
    (hmem : ∀ k, Pa.mem (g k)) (hs : ∀ k, R.star (g k) = g k) (hi : ∀ k, R.prod (g k) (g k) = g k)
    (hsum : R.prod c₀ (∑ k, g k) = c₀) :
    ∃ k₀, ∀ k, P ≫ T k = if k = k₀ then P else 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_orbit_block_of_atom laws hc g hmem hs hi hsum
  have heg : ∀ k, R.prod e (g k) = R.prod e (R.prod c₀ (g k)) := fun k => by
    conv_lhs => rw [← he]
    exact R.prod_assoc laws _ _ _
  refine ⟨k₀, fun k => comp_eq_ite_of_parts Φ hinj hzero _
    (fun _ => (R.rightMul (g k)).map L.complexEmbedding ⊗ₖ (1 : Matrix W W ℂ)) hP
    ((hT k).trans (by rw [hP, Matrix.mul_sum])) (k = k₀) fun l => ?_⟩
  refine rightMul_selector_part_eq_ite laws (Pa.letterCentral (hmem k)).1 (z l) (N l) (k = k₀)
    (fun hk => ?_) (fun hk => ?_)
  · rw [heg k, hk₀ k, ite_eq_left hk, he]
  · rw [heg k, hk₀ k, ite_eq_right hk, R.prod_zero_right']

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
