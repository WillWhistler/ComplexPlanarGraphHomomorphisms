module

public import SymPlGH.Evaluation.Odd.Typed.PaletteBank

/-!
# Palette maps are bank members with no zero alternative

Lemma 15.6 (every generated map is a multiple of one marked operator), Lemma 13.25 and Theorem 15.22.

With at least one colour, every coordinate space of a typed word is nonempty, so the structural maps (wires,
associators, unitors) are nonzero and their scalars against marked operators are nonzero. Hence every reading of a
typed diagram is a NONZERO multiple of the matrix of one marked operator
(`exists_read_eq_smul_readTable_live`), also when the reading vanishes: the operator then has zero table. So a
palette map, zero or not, is a nonzero multiple of a bank member at charts reading the typed coordinates
identically (`mem_bank_of_isPaletteMap_live`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd OrderedCoordinateMatrix
open scoped BigOperators Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- With at least one colour every coordinate space of a word is nonempty. -/
theorem index_nonempty_of_pos {R' : ResiduePalette P} (positive : 0 < q) :
    ∀ W : Word (Letter R'), Nonempty (Index (fun _ => q) W)
  | .empty => ⟨()⟩
  | .letter _ => ⟨(⟨0, positive⟩ : Fin q)⟩
  | .tensor X Y => by
    obtain ⟨x⟩ := index_nonempty_of_pos positive X
    obtain ⟨y⟩ := index_nonempty_of_pos positive Y
    exact ⟨((x, y) : Index (fun _ => q) X × Index (fun _ => q) Y)⟩

/-- A reindexing matrix on a nonempty space is not a zero multiple. -/
theorem ne_zero_of_ofEquiv_eq_smul {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (hX : Nonempty X)
    (e : X ≃ Y) {c : ℂ} {N : Matrix Y X ℂ} (h : ofEquiv e = c • N) : c ≠ 0 := by
  rintro rfl
  obtain ⟨x⟩ := hX
  have := congrFun (congrFun h (e x)) x
  simp [ofEquiv_apply] at this

variable (emb : P.field.K →+* ℂ)

/-- **Every reading of a typed diagram is a nonzero multiple of the matrix of one marked operator**, with at least
one colour. -/
theorem exists_read_eq_smul_readTable_live (T : ThetaData R emb) (M : ComplexMirror R emb)
    {X Y : Word (Letter R)} (D : Diagram (typedAlphabet R emb).Gen X Y) :
    ∃ (G : Op X Y) (c : ℂ), c ≠ 0 ∧ (typedAlphabet R emb).read' D = c • readTable emb G := by
  have positive : 0 < q := T.colours
  induction D with
  | gen g => exact ⟨g, 1, one_ne_zero, (one_smul _ _).symm⟩
  | id X =>
    obtain ⟨G, κ, κne, read⟩ := exists_wireOp emb T X
    refine ⟨G, κ⁻¹, inv_ne_zero κne, ?_⟩
    change (1 : Mat (fun _ => q) X X) = _
    rw [read, smul_smul, inv_mul_cancel₀ κne, one_smul]
  | assoc X Y Z =>
    obtain ⟨G, c, h⟩ := exists_assocOp emb T X Y Z
    exact ⟨G, c, ne_zero_of_ofEquiv_eq_smul (index_nonempty_of_pos (R' := R) positive (.tensor (.tensor X Y) Z)) _ h, h⟩
  | unitL X =>
    obtain ⟨G, c, h⟩ := exists_unitLeftOp emb T X
    exact ⟨G, c, ne_zero_of_ofEquiv_eq_smul (index_nonempty_of_pos (R' := R) positive (.tensor .empty X)) _ h, h⟩
  | unitR X =>
    obtain ⟨G, c, h⟩ := exists_unitRightOp emb T X
    exact ⟨G, c, ne_zero_of_ofEquiv_eq_smul (index_nonempty_of_pos (R' := R) positive (.tensor X .empty)) _ h, h⟩
  | comp g h ihg ihh =>
    obtain ⟨G, c, hc, eg⟩ := ihg
    obtain ⟨H, d, hd, eh⟩ := ihh
    refine ⟨G.series H, d * c, mul_ne_zero hd hc, ?_⟩
    change (typedAlphabet R emb).read' h * (typedAlphabet R emb).read' g = _
    rw [eg, eh, readTable_series, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | tensor g h ihg ihh =>
    obtain ⟨G, c, hc, eg⟩ := ihg
    obtain ⟨H, d, hd, eh⟩ := ihh
    refine ⟨tensorOp G H, c * d, mul_ne_zero hc hd, ?_⟩
    change (typedAlphabet R emb).read' g ⊗ₖ (typedAlphabet R emb).read' h = _
    rw [eg, eh, readTable_tensorOp, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  | adjoint g ih =>
    obtain ⟨G, c, hc, eg⟩ := ih
    refine ⟨G.adjoint M.placement, star c, star_ne_zero.mpr hc, ?_⟩
    change ((typedAlphabet R emb).read' g)ᴴ = _
    rw [eg, readTable_adjoint emb G M.placement M.edge M.left M.right, Matrix.conjTranspose_smul]

/-- **A palette map is a nonzero multiple of a bank member** at charts reading the typed coordinates identically
and vanishing off the typed colour tuples, with at least one colour; a zero palette map included. -/
theorem mem_bank_of_isPaletteMap_live (T : ThetaData R P.field.complexEmbedding)
    (Mi : ComplexMirror R P.field.complexEmbedding) {X Y : Word (Letter R)}
    {A : Matrix (Fin (len X) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) X) ℂ}
    {B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) Y) ℂ}
    (hA : typedChart X A = 1) (hB : typedChart Y B = 1)
    (hAt : ∀ z, ¬ (∀ j, shoreSide (z j) = shores X j) → ∀ i, A z i = 0)
    (hBt : ∀ z, ¬ (∀ j, shoreSide (z j) = shores Y j) → ∀ i, B z i = 0)
    {M : Mat (fun _ : Letter R => q) X Y} (hM : IsPaletteMap P.field.complexEmbedding M) :
    ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ R.currentCodeMapBank (shores X) (shores Y) (currents X) (currents Y) A B := by
  obtain ⟨F, κ, hκ, hF⟩ := hM
  obtain ⟨G, c', hc, hG⟩ := exists_read_eq_smul_readTable_live P.field.complexEmbedding T Mi F
  refine ⟨κ / c', div_ne_zero hκ hc, mem_bank_of_readTable G hA hB hAt hBt ?_⟩
  have e := hG.symm.trans hF
  calc readTable P.field.complexEmbedding G
      = c'⁻¹ • (c' • readTable P.field.complexEmbedding G) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (κ / c') • M := by rw [e, smul_smul, div_eq_inv_mul]

end SymPlGH.Evaluation.Odd.Typed
