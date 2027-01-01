module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRangeReading
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTLWholePositions

@[expose] public section

attribute [local simp] Function.swap

/-!
# A block reads on a piece as the identity at its point and as zero elsewhere (Lemma 15.17)

Lemma 15.17 (the reading `∑_l R(c₀ h_l) ⊗ N_l` of a piece by its parts), Lemma 15.17
(the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`; on an opened copy the matrix on the centre
points is a scalar magic matrix, hence a permutation).

At a central `c₀` with `c₀ γ = [σ = p] c₀`, the right multiplication by `γ` acts on a reference part `R(c₀ h)` as
`[σ = p]` (`RecordDatum.rightMul_mul_rightMul_atom`). So a block action that reads on a piece as `E ⊗ 1`, with `E`
acting on every reference part of the piece as `R(γ)`, reads on the piece as `[σ = p]` times the identity
(`RecordDatum.kron_one_mul_eq_indicator_of_parts`). On side `true` and side `false` this turns the readings of the
cut unit on the range of the piece (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_true_of_range`,
`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_false_of_range`) into the place readings of the block:
`Φ(P ≫ T_k) = [σ_k = p] Φ(P)`, `σ_k` the point of the block `k` at the atom and `p` the position of the piece.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

omit laws in
/-- The right multiplication by zero is zero. -/
theorem rightMul_zero_map : (R.rightMul 0).map L.complexEmbedding = 0 := by
  have h : R.rightMul 0 = 0 := by
    ext i a
    simp only [RecordDatum.rightMul, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      Matrix.zero_apply]
  rw [h]
  exact Matrix.map_zero _ (map_zero _)

include laws in
/-- **The right multiplication by the reading of a block on a reference part at an atom** (Lemma 15.17): for a central
`c₀` with `c₀ γ = [σ = p] c₀`, `R(γ) R(c₀ h) = [σ = p] R(c₀ h)`. -/
theorem rightMul_mul_rightMul_atom {κ : Type} [DecidableEq κ] (c₀ h γ : R.Reg → L.K) (σ p : κ)
    (hc : R.IsCentral c₀) (hγ : R.prod c₀ γ = if σ = p then c₀ else 0) :
    (R.rightMul γ).map L.complexEmbedding * (R.rightMul (R.prod c₀ h)).map L.complexEmbedding =
      (if σ = p then (1 : ℂ) else 0) • (R.rightMul (R.prod c₀ h)).map L.complexEmbedding := by
  have e : R.prod (R.prod c₀ h) γ = R.prod h (R.prod c₀ γ) := by
    rw [prod_comm_of_central hc h, R.prod_assoc laws]
  rw [← Matrix.map_mul, rightMul_mul_rightMul laws, e, hγ]
  by_cases hs : σ = p
  · simp only [hs, ↓reduceIte, one_smul]
    rw [prod_comm_of_central hc h]
  · simp only [hs, ↓reduceIte, zero_smul, R.prod_zero_right']
    exact rightMul_zero_map

include laws in
/-- **A block action reading on a piece as `E ⊗ 1` reads as the indicator of the place** (Lemma 15.17):
for `Z = (E ⊗ 1) Y`, `Y = ∑_l R(c₀ h_l) ⊗ N_l`, `E R(c₀ h_l) = R(γ) R(c₀ h_l)` on every part, `c₀` central and
`c₀ γ = [σ = p] c₀`, `Z = [σ = p] Y`. -/
theorem kron_one_mul_eq_indicator_of_parts {m : Type} [Fintype m] [DecidableEq m] {κ : Type} [DecidableEq κ]
    {χ : Type} [Fintype χ] (c₀ : R.Reg → L.K) (h : χ → R.Reg → L.K) (N : χ → Matrix m m ℂ)
    (Y Z : Matrix (R.Reg × m) (R.Reg × m) ℂ)
    (hY : Y = ∑ l, (R.rightMul (R.prod c₀ (h l))).map L.complexEmbedding ⊗ₖ N l)
    (E : Matrix R.Reg R.Reg ℂ) (hZ : Z = (E ⊗ₖ (1 : Matrix m m ℂ)) * Y) (γ : R.Reg → L.K)
    (hE : ∀ l, E * (R.rightMul (R.prod c₀ (h l))).map L.complexEmbedding =
      (R.rightMul γ).map L.complexEmbedding * (R.rightMul (R.prod c₀ (h l))).map L.complexEmbedding)
    (σ p : κ) (hc : R.IsCentral c₀) (hγ : R.prod c₀ γ = if σ = p then c₀ else 0) :
    Z = (if σ = p then (1 : ℂ) else 0) • Y := by
  have hG := kron_one_mul_of_parts _ N Y hY E ((if σ = p then (1 : ℂ) else 0) • (1 : Matrix R.Reg R.Reg ℂ))
    (fun l => by
      rw [hE l, rightMul_mul_rightMul_atom laws c₀ (h l) γ σ p hc hγ, Matrix.smul_mul, Matrix.one_mul])
  rw [hZ, hG, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul]

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
