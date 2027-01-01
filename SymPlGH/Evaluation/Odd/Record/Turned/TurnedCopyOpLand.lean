module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpLaws

/-!
# The turned actions of the cut units on a copy lying under one block (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by
multiplication by its own lifted block unit `p̂_i`; the product and unit squares carry the block at `i` to the
block at the permuted index).

If operators `M_k` compose as the blocks, `M_k M_i = [i = k] M_i`, and a copy `V` lies under one of them,
`M_(k₀) V = V`, then every `M_k` acts on `V` as the scalar `[k = k₀]`, and on `V` the `M_k` are idempotent, pairwise
orthogonal and complete (`RecordDatum.scalarLaws_of_land`). No sum law of the `M_k` is used. The turned actions of
the host beside the cut units compose as the blocks when the actions of the cut units through the scaled turned
actions do, on `d` and, carried through `d`, on `dᵛ` (`RecordDatum.RecordVacua.turnedSideR_scalarLaws`,
`RecordDatum.RecordVacua.turnedSideL_scalarLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

/-- **Operators composing as the blocks act on a copy under one of them as the indicator of that block**, and are
idempotent, pairwise orthogonal and complete there. -/
theorem scalarLaws_of_land {n m ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix n n ℂ) (hM : ∀ i k, M k * M i = if i = k then M i else 0) (V : Matrix n m ℂ) (k₀ : ι)
    (hV : M k₀ * V = V) :
    (∀ k, M k * V = (if k = k₀ then (1 : ℂ) else 0) • V) ∧ (∀ k, M k * (M k * V) = M k * V) ∧
      (∀ i k, i ≠ k → M i * (M k * V) = 0) ∧ ∑ k, M k * V = V := by
  have h1 : ∀ k, M k * V = (if k = k₀ then (1 : ℂ) else 0) • V := by
    intro k
    conv_lhs => rw [← hV]
    rw [← Matrix.mul_assoc, hM k₀ k]
    by_cases h : k = k₀
    · subst h
      simp only [ite_true, one_smul, hV]
    · simp only [Ne.symm h, h, ite_false, Matrix.zero_mul, zero_smul]
  refine ⟨h1, fun k => ?_, fun i k hik => ?_, ?_⟩
  · rw [h1 k, Matrix.mul_smul, h1 k, smul_smul]
    by_cases h : k = k₀ <;> simp [h]
  · rw [h1 k, Matrix.mul_smul, h1 i, smul_smul]
    by_cases h : k = k₀
    · subst h
      simp [hik]
    · simp [h]
  · simp only [h1, ← Finset.sum_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_smul]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The carried right turned actions beside the cut units on a copy under one block** (Lemma 15.17): if
the right actions of the cut units through `ξ G'` compose as the blocks and the carried value at the block `k₀`
fixes the copy `V`, every carried value acts on `V` as `[k = k₀]`, and they are idempotent, pairwise orthogonal and
complete on `V`. -/
theorem turnedSideL_scalarLaws (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    [DecidableEq (X.ι v)] (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : ∀ k, R.OBimod laws (X.Q v k))
    (hblk : ∀ i k, ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) ≫
        ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
          wordRd laws (ξ • X.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (ξ • X.turnedSideLU B v hH) else 0)
    {m : Type} (V : Matrix (R.Reg × (WordIdx R.letterDim [d] × WordIdx R.letterDim [R.dual d])) m ℂ)
    (k₀ : X.ι v)
    (hV : rightCutOp (R.wordPassC laws [d])
      (R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k₀) (X.unit v)) (X.turnedSideL B ξ v k₀ hH))) * V = V) :
    let M := fun k => rightCutOp (R.wordPassC laws [d])
      (R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)))
    (∀ k, M k * V = (if k = k₀ then (1 : ℂ) else 0) • V) ∧ (∀ k, M k * (M k * V) = M k * V) ∧
      (∀ i k, i ≠ k → M i * (M k * V) = 0) ∧ ∑ k, M k * V = V := by
  intro M
  have hA : ∀ k, R.OBimod laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) :=
    fun k => obimod_stateActRO (obimod_ocomp (hq k) hu) (obimod_turnedSideL hB ξ v k hH)
  have hw := fun k => wordRd_stateActRO_turnedSideL hX hB ξ v k hH hu (hq k)
  have hL := matLaws_of_blocks (laws := laws)
    (fun k => stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) hA
    (fun i k => by rw [hw i, hw k, hblk])
  have hL' : ∀ i k, M k * M i = if i = k then M i else 0 := fun i k => by
    simp only [M]
    rw [rightCutOp_mul, hL]
    by_cases h : i = k
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      ext p q
      simp [rightCutOp]
  exact scalarLaws_of_land M hL' V k₀ hV

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
