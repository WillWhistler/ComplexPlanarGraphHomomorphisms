module

public import SymPlGH.Core.Physical.PhysicalRegularProduct

/-!
# Ports of an interleaved COPY

A copied port has an original slot and a choice of the first or
second member of its pair. Placing a subset of original slots
places both members of each corresponding pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

/-- The original slot of a port of an interleaved COPY. -/
def copiedPortSlot {n : ℕ} (j : Fin (n + n)) : Fin n :=
  ⟨j.val / 2, by have := j.isLt; omega⟩

/-- Which member of its original pair the port is. -/
def copiedPortLeg {n : ℕ} (j : Fin (n + n)) : Fin 2 :=
  ⟨j.val % 2, by omega⟩

/-- The specified member of a pair in an interleaved COPY. -/
def pairedCablePort {n : ℕ} (i : Fin n) (b : Fin 2) : Fin (n + n) :=
  ⟨2 * i.val + b.val, by have := i.isLt; have := b.isLt; omega⟩

/-- The original slot of a paired cable port is its slot. -/
@[simp] theorem copiedPortSlot_pairedCablePort {n : ℕ} (i : Fin n) (b : Fin 2) :
    copiedPortSlot (pairedCablePort i b) = i := by
  apply Fin.ext
  change (2 * i.val + b.val) / 2 = i.val
  have := b.isLt
  omega

/-- The leg of a paired cable port is its leg. -/
@[simp] theorem copiedPortLeg_pairedCablePort {n : ℕ} (i : Fin n) (b : Fin 2) :
    copiedPortLeg (pairedCablePort i b) = b := by
  apply Fin.ext
  change (2 * i.val + b.val) % 2 = b.val
  have := b.isLt
  omega

/-- A copied port is the paired port of its slot and leg. -/
@[simp] theorem pairedCablePort_slot_leg {n : ℕ} (j : Fin (n + n)) :
    pairedCablePort (copiedPortSlot j) (copiedPortLeg j) = j := by
  apply Fin.ext
  change 2 * (j.val / 2) + j.val % 2 = j.val
  omega

/-- An embedding of old slots places both members of each of
their interleaved copies. -/
def doubledCablePortEmbedding {m n : ℕ} (f : Fin m ↪ Fin n) : Fin (m + m) ↪ Fin (n + n) :=
  ⟨fun j => pairedCablePort (f (copiedPortSlot j)) (copiedPortLeg j), by
    intro i j eq
    have a : copiedPortSlot i = copiedPortSlot j := f.injective (by
      simpa only [copiedPortSlot_pairedCablePort] using congrArg copiedPortSlot eq)
    have b : copiedPortLeg i = copiedPortLeg j := by
      simpa only [copiedPortLeg_pairedCablePort] using congrArg copiedPortLeg eq
    rw [← pairedCablePort_slot_leg i, ← pairedCablePort_slot_leg j, a, b]⟩

/-- The doubled cable embedding maps the slot of a copied port by `f`. -/
@[simp] theorem copiedPortSlot_doubledCablePortEmbedding {m n : ℕ}
    (f : Fin m ↪ Fin n) (j : Fin (m + m)) :
    copiedPortSlot (doubledCablePortEmbedding f j) = f (copiedPortSlot j) :=
  copiedPortSlot_pairedCablePort _ _

/-- The doubled cable embedding keeps the leg of a copied port. -/
@[simp] theorem copiedPortLeg_doubledCablePortEmbedding {m n : ℕ}
    (f : Fin m ↪ Fin n) (j : Fin (m + m)) :
    copiedPortLeg (doubledCablePortEmbedding f j) = copiedPortLeg j :=
  copiedPortLeg_pairedCablePort _ _

/-- The doubled cable embedding sends the paired port `(i, b)` to the paired port `(f i, b)`. -/
@[simp] theorem doubledCablePortEmbedding_pairedCablePort {m n : ℕ}
    (f : Fin m ↪ Fin n) (i : Fin m) (b : Fin 2) :
    doubledCablePortEmbedding f (pairedCablePort i b) = pairedCablePort (f i) b := by
  change pairedCablePort (f (copiedPortSlot (pairedCablePort i b))) (copiedPortLeg (pairedCablePort i b)) = _
  simp

/-- A position lies in the range of the doubled embedding exactly when its copied port slot lies in
    the range of `f`. -/
theorem mem_range_doubledCablePortEmbedding {m n : ℕ}
    (f : Fin m ↪ Fin n) (j : Fin (n + n)) :
    j ∈ Set.range (doubledCablePortEmbedding f) ↔ copiedPortSlot j ∈ Set.range f := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨copiedPortSlot i, (copiedPortSlot_doubledCablePortEmbedding _ _).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨pairedCablePort i (copiedPortLeg j), by
      rw [doubledCablePortEmbedding_pairedCablePort, hi, pairedCablePort_slot_leg]⟩

variable {C : Type*}

/-- Read the first member of each interleaved pair. -/
def readCopiedCable {n : ℕ} (y : Fin (n + n) → C) : Fin n → C :=
  fun i => y (pairedCablePort i 0)

/-- Reading a copied cable recovers the copied row. -/
@[simp] theorem readCopiedCable_interleavedCableCopyRow (n : ℕ) (x : Fin n → C) :
    readCopiedCable (Core.interleavedCableCopyRow n x) = x := by
  funext i
  change x (copiedPortSlot (pairedCablePort i 0)) = x i
  rw [copiedPortSlot_pairedCablePort]

/-- Restricting the interleaved copy row of `x` along the doubled embedding of `f` gives the
    interleaved copy row of `x ∘ f`. -/
theorem interleavedCableCopyRow_comp_doubled {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin n → C) :
    Core.interleavedCableCopyRow n x ∘ doubledCablePortEmbedding f =
      Core.interleavedCableCopyRow m (x ∘ f) := by
  funext j
  change x (copiedPortSlot (doubledCablePortEmbedding f j)) = x (f (copiedPortSlot j))
  rw [copiedPortSlot_doubledCablePortEmbedding]

/-- Reading a copied cable after the doubled embedding of `f` is reading the cable and then
    composing with `f`. -/
theorem readCopiedCable_comp_doubled {m n : ℕ} (f : Fin m ↪ Fin n) (y : Fin (n + n) → C) :
    readCopiedCable (y ∘ doubledCablePortEmbedding f) = readCopiedCable y ∘ f := by
  funext i
  change y (doubledCablePortEmbedding f (pairedCablePort i 0)) = y (pairedCablePort (f i) 0)
  rw [doubledCablePortEmbedding_pairedCablePort]

end SymPlGH.CopyPartition
