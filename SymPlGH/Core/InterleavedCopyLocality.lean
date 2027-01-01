module

public import SymPlGH.Core.CopiedCablePorts

/-!
# Local operators through interleaved COPY

A rectangular COPY is the graph of its duplicated word. Evaluating
at that graph gives an entrywise proof that a local intertwining
law for COPY remains true after placement on a larger cable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The entry at `(i, x)` of `M` times the interleaved cable copy is the entry of `M` at row `i`
    and the interleaved copy row of `x`. -/
theorem mul_interleavedCableCopy_apply {n : ℕ} {U : Type*}
    (M : Matrix U (Fin (n + n) → C) ℂ) (i : U) (x : Fin n → C) :
    (M * interleavedCableCopy (C := C) n) i x = M i (Core.interleavedCableCopyRow n x) := by
  simp [Matrix.mul_apply, interleavedCableCopy_apply, mul_ite]

/-- The interleaved copy times `M` at `(y, i)` is `M` at the read cable of `y` when `y` is the
    interleaved copy of that cable, and `0` otherwise. -/
theorem interleavedCableCopy_mul_apply {n : ℕ} {U : Type*}
    (M : Matrix (Fin n → C) U ℂ) (y : Fin (n + n) → C) (i : U) :
    (interleavedCableCopy (C := C) n * M) y i =
      if y = Core.interleavedCableCopyRow n (readCopiedCable y) then M (readCopiedCable y) i else 0 := by
  have point (x : Fin n → C) :
      y = Core.interleavedCableCopyRow n x ↔
        y = Core.interleavedCableCopyRow n (readCopiedCable y) ∧ readCopiedCable y = x := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨dup, read⟩
      rwa [read] at dup
  by_cases copy : y = Core.interleavedCableCopyRow n (readCopiedCable y)
  · rw [Matrix.mul_apply, ite_eq_left copy, Finset.sum_eq_single (readCopiedCable y)]
    · rw [interleavedCableCopy_apply, ite_eq_left copy, one_mul]
    · intro z _ different
      have zero : ¬ y = Core.interleavedCableCopyRow n z :=
        fun eq => different ((point z).1 eq).2.symm
      rw [interleavedCableCopy_apply, ite_eq_right zero, zero_mul]
    · simp
  · rw [ite_eq_right copy, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    have zero : ¬ y = Core.interleavedCableCopyRow n z := fun eq => copy ((point z).1 eq).1
    rw [interleavedCableCopy_apply, ite_eq_right zero, zero_mul]

omit [Fintype C] [DecidableEq C] in
private theorem equalOffPorts_doubledCablePortEmbedding {m n : ℕ}
    (f : Fin m ↪ Fin n) (y : Fin (n + n) → C) (x : Fin n → C) :
    EqualOffPorts (doubledCablePortEmbedding f) y (Core.interleavedCableCopyRow n x) ↔
      EqualOffPorts f (readCopiedCable y) x ∧
        EqualOffPorts (doubledCablePortEmbedding f) y
          (Core.interleavedCableCopyRow n (readCopiedCable y)) := by
  constructor
  · intro off
    have untouched (i : Fin n) (drop : i ∉ Set.range f) : readCopiedCable y i = x i := by
      have dropPair : pairedCablePort i 0 ∉ Set.range (doubledCablePortEmbedding f) := by
        simpa only [mem_range_doubledCablePortEmbedding, copiedPortSlot_pairedCablePort] using drop
      have read := off (pairedCablePort i 0) dropPair
      change readCopiedCable y i = x (copiedPortSlot (pairedCablePort i 0)) at read
      simpa only [copiedPortSlot_pairedCablePort] using read
    refine ⟨untouched, ?_⟩
    intro j drop
    change y j = readCopiedCable y (copiedPortSlot j)
    have agree : y j = x (copiedPortSlot j) := off j drop
    rw [agree, untouched _ ((not_congr (mem_range_doubledCablePortEmbedding f j)).1 drop)]
  · rintro ⟨old, new⟩ j drop
    have agree : y j = readCopiedCable y (copiedPortSlot j) := new j drop
    change y j = x (copiedPortSlot j)
    rw [agree, old _ ((not_congr (mem_range_doubledCablePortEmbedding f j)).1 drop)]

omit [Fintype C] [DecidableEq C] in
private theorem isCopiedCable_doubledCablePortEmbedding {m n : ℕ}
    (f : Fin m ↪ Fin n) (y : Fin (n + n) → C) :
    y = Core.interleavedCableCopyRow n (readCopiedCable y) ↔
      (y ∘ doubledCablePortEmbedding f =
        Core.interleavedCableCopyRow m (readCopiedCable y ∘ f)) ∧
      EqualOffPorts (doubledCablePortEmbedding f) y (Core.interleavedCableCopyRow n (readCopiedCable y)) := by
  rw [← interleavedCableCopyRow_comp_doubled]
  constructor
  · intro equal
    exact ⟨congrArg (fun z => z ∘ doubledCablePortEmbedding f) equal, fun j _ => congrFun equal j⟩
  · rintro ⟨localRead, rest⟩
    funext j
    by_cases belongs : j ∈ Set.range (doubledCablePortEmbedding f)
    · obtain ⟨k, rfl⟩ := belongs
      exact congrFun localRead k
    · exact rest j belongs

/-- An operator intertwining the two COPY sides on a set of slots
intertwines them after placing those slots in the full cable. -/
theorem interleavedCableCopy_localize {m n : ℕ} (f : Fin m ↪ Fin n)
    (L : Matrix (Fin (m + m) → C) (Fin (m + m) → C) ℂ)
    (M : Matrix (Fin m → C) (Fin m → C) ℂ)
    (intertwine : L * interleavedCableCopy (C := C) m = interleavedCableCopy (C := C) m * M) :
    localizeMatrix (doubledCablePortEmbedding f) L * interleavedCableCopy (C := C) n =
      interleavedCableCopy (C := C) n * localizeMatrix f M := by
  ext y x
  let g := doubledCablePortEmbedding f
  have localRead := congrFun (congrFun intertwine (y ∘ g)) (x ∘ f)
  rw [mul_interleavedCableCopy_apply, interleavedCableCopy_mul_apply,
    readCopiedCable_comp_doubled] at localRead
  rw [mul_interleavedCableCopy_apply, interleavedCableCopy_mul_apply,
    localizeMatrix_apply, interleavedCableCopyRow_comp_doubled, localRead, localizeMatrix_apply]
  rw [equalOffPorts_doubledCablePortEmbedding]
  simp only [isCopiedCable_doubledCablePortEmbedding f y]
  by_cases base : EqualOffPorts f (readCopiedCable y) x
    <;> by_cases rest : EqualOffPorts g y (Core.interleavedCableCopyRow n (readCopiedCable y))
    <;> by_cases copied : y ∘ g = Core.interleavedCableCopyRow m (readCopiedCable y ∘ f)
    <;> simp [g, base, rest, copied]

end SymPlGH.CopyPartition
