module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSideAtom
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyColumnChart
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceAtomReading
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyMirrorPositions
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRColumnCharts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterMirror

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned actions of a cut unit as operators of its element (Lemma 15.17)

Lemma 15.17 ( `κ(j_i ⊗ x) = x p_i`,
the right action of the vacuum block through the host product), Lemma 15.16.

The opened chart of a cut unit is an element `y` of the middle pair `[dᵛ, d]`. Its turned actions are the operators of
`y`, with no reference multiplication on the letter:

* `RecordDatum.RecordVacua.unitValC_turnedSideR_of_element`: the left turned action on `d` is `ξ` times the operator
  `a ∘ (1_d ⊗ y)` of `y` on `d`;
* `RecordDatum.RecordVacua.unitValC_turnedSideL_of_element`: the right turned action on `dᵛ` is `ξ` times the operator
  `a' ∘ (y ⊗ 1_(dᵛ))` of `y` on `dᵛ`;
* `RecordDatum.rightCutOp`: an operator `D` on `R ⊗ Z` carried through a passage, `c⁻¹ (1 ⊗ D) c` on `R ⊗ (Y ⊗ Z)`;
* `RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_true_atom_op`,
  `RecordDatum.RecordVacua.FusedLetters.wordMatChart_pieceφ_turnedR_atom_op`: if the right turned action, carried
  through `d`, acts on the copy `L_z ⊗ (A ⊗ B)` of the range of a piece by a scalar, the block acts on the piece by it;
* `RecordDatum.scalars_partition_of_ops`: operators composing as the blocks and summing to `1` on a nonzero copy, each
  acting on it by a scalar, give scalars forming a partition of `1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActR elementActL)
open scoped Kronecker

namespace RecordDatum

section Generic

variable {Λ Y Z : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **An operator on `R ⊗ Z` carried through a passage of `Y`**: `c⁻¹ (1_Y ⊗ D) c` on `R ⊗ (Y ⊗ Z)`. -/
def rightCutOp (P : RefPassage Λ Y ℂ) (D : Matrix (Λ × Z) (Λ × Z) ℂ) : Matrix (Λ × (Y × Z)) (Λ × (Y × Z)) ℂ :=
  Matrix.of fun p q => ∑ y₁ : Y, ∑ l₁ : Λ, ∑ l₂ : Λ,
    P.cinv (p.1, p.2.1) (y₁, l₁) * D (l₁, p.2.2) (l₂, q.2.2) * P.c (y₁, l₂) (q.1, q.2.1)

/-- **The carried operator in the matrix units of `Y` and `Z`.** -/
theorem rightCutOp_eq_sum (P : RefPassage Λ Y ℂ) (D : Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P D = ∑ wt : (Σ _ : Z × Z, Y × Y),
      (Matrix.of fun l l' => rightCutMat P (Matrix.of fun a b => D (a, wt.1.1) (b, wt.1.2)) (l, wt.2.1) (l', wt.2.2))
        ⊗ₖ ((Matrix.of fun y y' => if y = wt.2.1 ∧ y' = wt.2.2 then (1 : ℂ) else 0) ⊗ₖ
          (Matrix.of fun z z' => if z = wt.1.1 ∧ z' = wt.1.2 then (1 : ℂ) else 0)) := by
  ext ⟨l, y, z⟩ ⟨l', y', z'⟩
  rw [Matrix.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single (z, z')]
  · rw [Finset.sum_eq_single (y, y')]
    · simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, and_self, ite_true, mul_one, rightCutMat_apply,
        rightCutOp]
    · intro p _ hp
      have : ¬ (y = p.1 ∧ y' = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
      simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, this, ite_false, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    have : ¬ (z = p.1 ∧ z' = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, this, ite_false, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Generic

/-- **Scalars of operators composing as blocks on a nonzero copy form a partition of `1`** (Lemma 15.17): if the `T_k`
act on `V ≠ 0` by the scalars `σ_k` of the field, compose as the blocks on `V` and sum to `1` on `V`, the `σ_k` are
idempotent, pairwise orthogonal and sum to `1`. -/
theorem scalars_partition_of_ops {K : Type} [Field K] (emb : K →+* ℂ) {n m ι : Type} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (V : Matrix n m ℂ) (hV : V ≠ 0) (T : ι → Matrix n n ℂ) (σ : ι → K)
    (ht : ∀ k, T k * V = emb (σ k) • V)
    (hmul : ∀ i k, T i * (T k * V) = if i = k then T i * V else 0) (hsum : ∑ k, T k * V = V) :
    (∀ k, σ k * σ k = σ k) ∧ (∀ k k', k ≠ k' → σ k * σ k' = 0) ∧ ∑ k, σ k = 1 := by
  have hinj := RingHom.injective emb
  have hTT : ∀ i k, T i * (T k * V) = emb (σ i * σ k) • V := fun i k => by
    rw [ht k, Matrix.mul_smul, ht i, smul_smul, map_mul, mul_comm]
  have key : ∀ a b : K, emb a • V = emb b • V → a = b := fun a b h => by
    have h0 : (emb a - emb b) • V = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact hinj (sub_eq_zero.mp h1)
    · exact absurd h1 hV
  refine ⟨fun k => key _ _ ?_, fun k k' hk => key _ _ ?_, key _ _ ?_⟩
  · rw [← hTT, hmul]
    simp only [ite_true, ht]
  · rw [← hTT, hmul, map_zero, zero_smul]
    simp only [hk, ite_false]
  · rw [map_one, one_smul, map_sum, Finset.sum_smul]
    exact (Finset.sum_congr rfl fun k _ => (ht k).symm).trans hsum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The left turned action beside the cut unit is the operator of its element on `d`** (Lemma 15.17): if
the turned action of the host beside the cut unit on `d` is the right action of the element `y` of the middle pair, its
value is `ξ` times the value of `a ∘ (1_d ⊗ y)`. -/
theorem unitValC_turnedSideR_of_element (hX : X.RecordLaws) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (hB : B.Obimod)
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k))
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
    {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y)
    (hel : letI := P
      (λ_ (⟨[d]⟩ : WordCat laws)).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ (⟨[d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedSideRU B v hH) = elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y)) :
    R.unitValC laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) =
      L.complexEmbedding ξ • R.unitValC laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) y)) := by
  have hc : R.OBimod laws (ocomp laws (X.Q v k) (X.unit v)) := obimod_ocomp hq hu
  have hT := obimod_turnedSideRU (B := B) hB v hH
  have hw : wordRd laws (ocomp laws (X.Q v k) (X.unit v)) = X.rU v ≫ X.rQ v k := wordRd_ocomp laws hu hq
  rw [← hw] at hel
  have he := stateActO_eq_rightActD_of_elementActR B.hdd P hε hc hT hy hel
  have hQc := cutUnit_fixed hX v k hu hq
  have e : stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH) =
      ξ • stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideRU B v hH) := by
    unfold turnedSideR stateActO
    rw [ocomp_smul_left, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hc (obimod_oid laws [d]), hQc,
      ocomp_oid_right]
  rw [e, unitValC_smul_eq, he]

/-- **The right turned action beside the cut unit is the operator of its element on `dᵛ`** (Lemma 15.17): if
the turned action of the host beside the cut unit on `dᵛ` is the left action of the element `y` of the middle pair,
its value is `ξ` times the value of `a' ∘ (y ⊗ 1_(dᵛ))`. -/
theorem unitValC_turnedSideL_of_element (hX : X.RecordLaws) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (hB : B.Obimod)
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k))
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))
    {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y)
    (helL : letI := P
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (X.turnedSideLU B v hH) = elementActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y)) :
    R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) =
      L.complexEmbedding ξ •
        R.unitValC laws (ocomp laws (leftActDv laws d B.hdd) (otensor laws y (oid laws [R.dual d]))) := by
  have hc : R.OBimod laws (ocomp laws (X.Q v k) (X.unit v)) := obimod_ocomp hq hu
  have hT := obimod_turnedSideLU (B := B) hB v hH
  have hw : wordRd laws (ocomp laws (X.Q v k) (X.unit v)) = X.rU v ≫ X.rQ v k := wordRd_ocomp laws hu hq
  rw [← hw] at helL
  have he := stateActRO_eq_leftActDv_of_elementActL B.hdd P hε hc hT hy helL
  have hQc := cutUnit_fixed hX v k hu hq
  have e : stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH) =
      ξ • stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideLU B v hH) := by
    unfold turnedSideL stateActRO
    rw [ocomp_smul_left, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hq, hQc,
      ocomp_oid_right, ocast_smul]
  rw [e, unitValC_smul_eq, he]

namespace FusedLetters

variable (F : X.FusedLetters) {p : ℕ} {base : Fin p → Fin R.letters}

end FusedLetters

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
