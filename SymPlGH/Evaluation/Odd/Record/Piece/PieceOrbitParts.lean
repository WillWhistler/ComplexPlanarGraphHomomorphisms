module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPointSelect
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra

/-!
# The block of a cut piece selected by an atom through the passage orbit of its points (Lemma 15.17)

Lemma 15.17 (the reader of a slot is `Θ = ∑_x R(h_x) ⊗ ρ_x`, the projections of the distinct points summing to
the identity; an old passage can move points, and the transported index is used at the far end of a passage; at the
common reference the block unit acts on the reader of a point through the position of the point), Section 15 (the
slot images are labels moved by the passages).

An atom `c₀` of an algebra of central elements passing letters need not fix the point `x` of a slot: a passage can move
the points, and `c₀ h_x` is in general neither `0` nor `c₀`. What passes the letters is the relation between the point
of the slot and the centre point at a block: `g_k = ∑_x h_x e_(k, x)`, with `e_(k, x)` the image at the block `k` of
the position of `x`. With the `h_x` orthogonal self-adjoint idempotents summing to `c₀` under `c₀` and the `e_(k, x)`
self-adjoint idempotents commuting with them and summing to `c₀` over the blocks under `c₀`, the `g_k` are
self-adjoint idempotents summing to `c₀` under `c₀` (`RecordDatum.star_orbitSel`, `RecordDatum.orbitSel_idem`,
`RecordDatum.sum_orbitSel`); when they lie in the algebra, the atom selects one block `k₀`
(`RecordDatum.exists_orbit_block_of_atom`), and on every part `R(c₀ h_x) ⊗ M_x` of the cut
piece the block `k` acts as the identity at `k₀` and as zero at the others (`RecordDatum.rightMul_part_eq_ite`). So
a map whose chart is the sum of the parts, acted on part by part, is fixed by the block `k₀` and killed by the others
(`comp_eq_ite_of_parts`). The data of such a reading are bundled as `RecordDatum.PieceOrbitDatum`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Parts

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {V : C} {I J : Type}

/-- **A map read as a sum of parts, each fixed or killed together, is fixed or killed**: for a faithful chart `Φ`, zero
at zero, with `Φ P = ∑_x F_x`, `Φ (P ≫ T) = ∑_x B_x F_x` and `B_x F_x = [p] F_x` for every `x`, we have
`P ≫ T = [p] P`. -/
theorem comp_eq_ite_of_parts [Fintype I] (Φ : (V ⟶ V) → Matrix I J ℂ) (hinj : Function.Injective Φ) (hzero : Φ 0 = 0)
    {χ : Type} [Fintype χ] (F : χ → Matrix I J ℂ) (B : χ → Matrix I I ℂ) {P T : V ⟶ V} (hP : Φ P = ∑ x, F x)
    (hT : Φ (P ≫ T) = ∑ x, B x * F x) (p : Prop) [Decidable p] (h : ∀ x, B x * F x = if p then F x else 0) :
    P ≫ T = if p then P else 0 := by
  apply hinj
  rw [hT, Finset.sum_congr rfl fun x _ => h x]
  split_ifs
  · exact hP.symm
  · rw [Finset.sum_const_zero, hzero]

end Parts

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The reading of a cut piece by the passage orbit of its points** (Lemma 15.17): the points `χ` of the
reader, the matrices `M_x` of the points on the coordinates `Y` of the pair word, the images `h_x` of the points at the
slot, and the images `eL k x`, `eR k x` at the block `k` of the positions of `x` on the first and the second letter. -/
structure PieceOrbitDatum (R : RecordDatum L) (Y ι : Type) where
  /-- The points of the reader. -/
  χ : Type
  [hχ : Fintype χ]
  [hdχ : DecidableEq χ]
  /-- The matrix of a point on the coordinates of the pair word. -/
  M : χ → Matrix Y Y ℂ
  /-- The image of a point at the slot. -/
  h : χ → R.Reg → L.K
  /-- The image at a block of the position of a point on the first letter. -/
  eL : ι → χ → R.Reg → L.K
  /-- The image at a block of the position of a point on the second letter. -/
  eR : ι → χ → R.Reg → L.K

attribute [instance] PieceOrbitDatum.hχ PieceOrbitDatum.hdχ

include laws in
/-- **An atom selects one block through the passage orbit of the points** (Lemma 15.17, the transported index): for
self-adjoint idempotents `g_k` of the algebra of an atom `c₀` with `c₀ ∑_k g_k = c₀`, one block `k₀` has
`c₀ g_(k₀) = c₀`, and `c₀ g_k = 0` at every other block. -/
theorem exists_orbit_block_of_atom {ls : Set (Fin R.letters)} {P : R.LetterAlgebra laws ls} {c₀ : R.Reg → L.K}
    (hc : P.IsAtom c₀) {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → R.Reg → L.K) (hmem : ∀ k, P.mem (g k))
    (hs : ∀ k, R.star (g k) = g k) (hi : ∀ k, R.prod (g k) (g k) = g k) (hsum : R.prod c₀ (∑ k, g k) = c₀) :
    ∃ k₀, ∀ k, R.prod c₀ (g k) = if k = k₀ then c₀ else 0 := by
  classical
  have : CharZero L.K := algebraRat.charZero L.K
  have hd : ∀ k, R.prod c₀ (g k) = 0 ∨ R.prod c₀ (g k) = c₀ := fun k =>
    LetterAlgebra.prod_atom_zero_or_self laws hc (hmem k) (hs k) (hi k)
  set T := Finset.univ.filter fun k => R.prod c₀ (g k) = c₀ with hT
  have hcount : (T.card : L.K) • c₀ = c₀ := by
    have e : ∑ k, R.prod c₀ (g k) = c₀ := by rw [← R.prod_sum_right, hsum]
    rw [Finset.sum_congr rfl fun k _ => (show R.prod c₀ (g k) = if R.prod c₀ (g k) = c₀ then c₀ else 0 from by
      rcases hd k with h0 | h1
      · rw [h0, ite_eq_right (fun h => hc.2.2.2.1 h.symm)]
      · rw [ite_eq_left h1, h1]), Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul L.K] at e
    exact e
  have h1 : T.card = 1 := by
    have e : ((T.card : L.K) - 1) • c₀ = 0 := by rw [sub_smul, hcount, one_smul, sub_self]
    rcases smul_eq_zero.mp e with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · exact absurd h hc.2.2.2.1
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
  refine ⟨k₀, fun k => ?_⟩
  have hmem' : k ∈ T ↔ k = k₀ := by rw [hk₀, Finset.mem_singleton]
  rw [hT, Finset.mem_filter] at hmem'
  split_ifs with hk
  · exact (hmem'.mpr hk).2
  · exact (hd k).resolve_right fun h => hk (hmem'.mp ⟨Finset.mem_univ k, h⟩)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
