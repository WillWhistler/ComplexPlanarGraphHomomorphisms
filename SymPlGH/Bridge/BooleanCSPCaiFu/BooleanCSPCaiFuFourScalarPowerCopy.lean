module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairedSupport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution

/-!
# Right EQ₄ from a scalar four-port power

A positive scalar power of the nonsingular active block gives one
fixed actual chain. The scalar is nonzero, and its single-label
query pays it at every occurrence of right EQ₄.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

/-- If a power of the active block is scalar, the corresponding
actual four-port chain is exactly scaled right EQ₄. -/
theorem caiFuFourPowerBoundary_eq_scaledRightCopyFour
    {K : Type} [Field K] {palette : Palette K 2}
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (support : CaiFuFourPairedOnly source.sourceValue)
    (n : ℕ) (scale : K)
    (hpower : caiFuFourOuterBlock source.sourceValue ^ (n + 1) =
      scale • (1 : Matrix (Fin 2) (Fin 2) K))
    (word : Fin 4 → Fin 2) :
    (caiFuFourPowerBoundary caps source n).sourceValue word =
      scale * (caiFuCopySignature (F := K) 4).table word := by
  rw [caiFuFourPowerBoundary_completeTable caps source support, hpower]
  have ends :
      ∀ bits : Fin 4 → Fin 2, (bits 0 = bits 1 ∧ bits 2 = bits 3) ∧ bits 0 = bits 2 ↔
        bits = (fun _ => 0) ∨ bits = (fun _ => 1) := by decide
  by_cases zero : word = (fun _ => 0)
  · subst word
    simp [caiFuCopySignature,
      show (fun _ : Fin 4 => (0 : Fin 2)) ≠ (fun _ => 1) by decide]
  by_cases one : word = (fun _ => 1)
  · subst word
    simp [caiFuCopySignature,
      show (fun _ : Fin 4 => (1 : Fin 2)) ≠ (fun _ => 0) by decide]
  have notAll : ¬ ((word 0 = word 1 ∧ word 2 = word 3) ∧ word 0 = word 2) :=
    fun h => ((ends word).mp h).elim zero one
  by_cases paired : word 0 = word 1 ∧ word 2 = word 3
  · have different : word 1 ≠ word 3 := fun same =>
      notAll ⟨paired, paired.1.trans (same.trans paired.2.symm)⟩
    simp [caiFuCopySignature, zero, one, paired, different]
  · simp [caiFuCopySignature, zero, one, paired]

/-- The finite projective-order branch of Lemma 2.38 gives a fixed
actual nonzero-scaled copy boundary in the original palette. -/
theorem caiFuFourFiniteProjectiveOrder_exists_rightCopyFour
    (P : Presentation 2)
    (caps : ActualEqualityCaps P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (support : CaiFuFourPairedOnly source.sourceValue)
    (nonsingular : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (finite : ∃ k : ℕ, 0 < k ∧ ∃ scale : P.K, caiFuFourOuterBlock source.sourceValue ^ k =
      scale • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    ∃ (copy : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) (scale : P.K),
      scale ≠ 0 ∧ ∀ word, copy.sourceValue word = scale * (caiFuCopySignature (F := P.K) 4).table word := by
  obtain ⟨k, positive, scale, hpower⟩ := finite
  have scaleNZ : scale ≠ 0 := by
    intro zero
    have determinant : (caiFuFourOuterBlock source.sourceValue ^ k).det ≠ 0 := by
      rw [Matrix.det_pow]
      exact pow_ne_zero _ nonsingular
    rw [hpower, zero, zero_smul] at determinant
    exact determinant (by simp)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact ⟨caiFuFourPowerBoundary caps source n, scale, scaleNZ,
    caiFuFourPowerBoundary_eq_scaledRightCopyFour caps source support n scale hpower⟩

/-- The fixed physical scalar-power chain pays the appended right
EQ₄ with the original palette's value and query encodings. -/
theorem caiFuFourFiniteProjectiveOrder_rightCopyFourFiniteQuery
    (P : Presentation 2)
    (caps : ActualEqualityCaps P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (support : CaiFuFourPairedOnly source.sourceValue)
    (nonsingular : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (finite : ∃ k : ℕ, 0 < k ∧ ∃ scale : P.K, caiFuFourOuterBlock source.sourceValue ^ k =
      scale • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    let Q := P.extend [] [caiFuCopySignature (F := P.K) 4]
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  obtain ⟨copy, scale, scaleNZ, exactTable⟩ :=
    caiFuFourFiniteProjectiveOrder_exists_rightCopyFour P caps source support nonsingular finite
  exact ⟨caiFuRightSignatureStructuredFiniteQuery P (caiFuCopySignature 4) copy scale scaleNZ exactTable⟩

end SymPlGH.Bridge
