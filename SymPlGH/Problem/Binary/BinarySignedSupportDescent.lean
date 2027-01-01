module

public import SymPlGH.Problem.Binary.BinaryIndicatorDescent
public import SymPlGH.Problem.Binary.BinarySignedXorMerge

/-!
# The nonaffine-support case of Cai–Fu Lemma 4.8

An affine zero cap supplies the XOR closure for the signed and
unsigned merge comparison. The reduction only needs equal norms at
nonzero source entries and applies to real signs and fourth roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement SymPlGH.Core.CaiFu

/-- Choose a cyclic cut where a zero cap, an unsigned XOR merge, or a
signed XOR merge is nonaffine. Every output loses one source port. -/
theorem caiFuSignedSupport_zeroCap_or_merge {n : ℕ}
    (f : (Fin (n + 2) → Fin 2) → ℂ) (unit : ∀ x, f x ≠ 0 → ‖f x‖ = 1)
    (vacuum : f (fun _ => 0) ≠ 0)
    (nonaffineSupport : ¬ IsBinaryAffineSupport ⟨n + 2, f⟩) :
    ∃ shift : Fin (n + 2),
      let rotated := fun x : Fin (n + 2) → Fin 2 => f (x ∘ finCycle shift)
      (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => rotated (Fin.cons 0 x)⟩) ∨
        (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuXorMergeValue rotated⟩) ∨
          (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuSignedXorMergeValue rotated⟩) := by
  have obstruction : ∃ a b, f a ≠ 0 ∧ f b ≠ 0 ∧ f (binaryXor a b) = 0 := by
    by_contra! closed
    exact nonaffineSupport (IsBinaryAffineSupport.of_vacuum_xor ⟨n + 2, f⟩ vacuum closed)
  obtain ⟨shift, a, b, aBit, bBit, aIn, bIn, hole⟩ := caiFuXorObstruction_cyclicCut f vacuum obstruction
  let rotated := fun x : Fin (n + 2) → Fin 2 => f (x ∘ finCycle shift)
  have rotVacuum : rotated (fun _ => 0) ≠ 0 := vacuum
  refine ⟨shift, ?_⟩
  change (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => rotated (Fin.cons 0 x)⟩) ∨ _
  by_cases pinAffine : IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => rotated (Fin.cons 0 x)⟩
  · exact Or.inr (caiFuXorMerge_or_signed_nonaffine rotated (fun x => unit (x ∘ finCycle shift))
      rotVacuum a b aBit bBit aIn bIn hole (caiFuAffineZeroSlice_xor_nonzero rotated rotVacuum pinAffine))
  · exact Or.inl pinAffine

/-- A sign on the first input preserves parity through the merge. -/
theorem caiFuSignedXorMergeValue_parity {n : ℕ} {K : Type} [AddGroup K]
    (f : (Fin (n + 2) → Fin 2) → K) (parity : ℕ)
    (supported : ∀ x, booleanHammingWeight x % 2 ≠ parity → f x = 0)
    (x : Fin (n + 1) → Fin 2) (odd : booleanHammingWeight x % 2 ≠ parity) :
    caiFuSignedXorMergeValue f x = 0 := by
  rw [caiFuSignedXorMergeValue_eq_mergeSign]
  refine caiFuXorMergeValue_parity (caiFuSignFirst f) parity (fun y opposite => ?_) x odd
  simp [caiFuSignFirst, supported y opposite]

end SymPlGH.Bridge
