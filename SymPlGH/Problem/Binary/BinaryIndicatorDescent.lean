module

public import SymPlGH.Problem.Binary.BinaryIndicatorXorMerge
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Certified cyclic choice for the indicator descent

A nonaffine Boolean indicator with nonzero vacuum has two supported
words whose XOR is outside its support. A cyclic cut brings a differing
port to the front. A nonaffine zero cap at that port gives the descent;
an affine zero cap supplies the closure needed by the parity merge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement

/-- The exclusive or of two support words of the zero slice is in the support. -/
theorem caiFuAffineZeroSlice_xor_nonzero {n : ℕ}
    (f : (Fin (n + 2) → Fin 2) → ℂ) (vacuum : f (fun _ => 0) ≠ 0)
    (affine : IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => f (Fin.cons 0 x)⟩)
    (x y : Fin (n + 2) → Fin 2) (xBit : x 0 = 0) (yBit : y 0 = 0)
    (xIn : f x ≠ 0) (yIn : f y ≠ 0) : f (binaryXor x y) ≠ 0 := by
  let face : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 1, fun word => f (Fin.cons 0 word)⟩
  have insertZero {z : Fin (n + 2) → Fin 2} (head : z 0 = 0) :
      Fin.cons 0 (Fin.tail z) = z := by
    simpa only [head] using Fin.cons_self_tail z
  have faceVacuum : face.table (fun _ => 0) ≠ 0 := by
    change f (Fin.cons 0 (Fin.tail (fun _ : Fin (n + 2) => (0 : Fin 2)))) ≠ 0
    rwa [insertZero rfl]
  have support := IsCFGWBinaryAffine.is_binary_affine_support Complex.I Complex.I_sq
    face affine ⟨_, faceVacuum⟩
  have capX : face.table (Fin.tail x) ≠ 0 := by
    change f (Fin.cons 0 (Fin.tail x)) ≠ 0
    rwa [insertZero xBit]
  have capY : face.table (Fin.tail y) ≠ 0 := by
    change f (Fin.cons 0 (Fin.tail y)) ≠ 0
    rwa [insertZero yBit]
  have result := support.xor_nonzero_of_vacuum face faceVacuum _ _ capX capY
  change f (Fin.cons 0 (Fin.tail (binaryXor x y))) ≠ 0 at result
  have xorBit : binaryXor x y 0 = 0 := by simp [binaryXor, xBit, yBit]
  rwa [insertZero xorBit] at result

private theorem indicator_exists_xor_obstruction {n : ℕ}
    (f : (Fin n → Fin 2) → ℂ) (range : ∀ x, f x = 0 ∨ f x = 1)
    (vacuum : f (fun _ => 0) ≠ 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I ⟨n, f⟩) :
    ∃ a b, f a ≠ 0 ∧ f b ≠ 0 ∧ f (binaryXor a b) = 0 := by
  by_contra! allClosed
  let source : SymPlGH.Statement.Signature ℂ 2 := ⟨n, f⟩
  have support := IsBinaryAffineSupport.of_vacuum_xor source vacuum allClosed
  exact nonaffine (support.isCFGWBinaryAffine_of_zero_one Complex.I source range)

/-- A cyclic cut moves a differing bit of an XOR obstruction to the
first port, with the two words ordered by that bit. -/
theorem caiFuXorObstruction_cyclicCut {n : ℕ} {K : Type} [Zero K]
    (f : (Fin (n + 2) → Fin 2) → K) (vacuum : f (fun _ => 0) ≠ 0)
    (obstruction : ∃ a b, f a ≠ 0 ∧ f b ≠ 0 ∧ f (binaryXor a b) = 0) :
    ∃ (shift : Fin (n + 2)) (a b : Fin (n + 2) → Fin 2),
      a 0 = 0 ∧ b 0 = 1 ∧ f (a ∘ finCycle shift) ≠ 0 ∧
        f (b ∘ finCycle shift) ≠ 0 ∧ f (binaryXor a b ∘ finCycle shift) = 0 := by
  obtain ⟨a, b, port, aIn, bIn, hole, aBit, bBit⟩ :
      ∃ (a b : Fin (n + 2) → Fin 2) (port : Fin (n + 2)),
        f a ≠ 0 ∧ f b ≠ 0 ∧ f (binaryXor a b) = 0 ∧ a port = 0 ∧ b port = 1 := by
    obtain ⟨a, b, aIn, bIn, hole⟩ := obstruction
    have different : a ≠ b := by
      rintro rfl
      exact vacuum (by simpa only [binaryXor_self_zero] using hole)
    have differs : ∃ port, a port ≠ b port := by
      by_contra! allAgree
      exact different (funext allAgree)
    obtain ⟨port, diff⟩ := differs
    have bitCases : ∀ u v : Fin 2, u ≠ v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by decide
    rcases bitCases (a port) (b port) diff with left | right
    · exact ⟨a, b, port, aIn, bIn, hole, left.1, left.2⟩
    · rw [binaryXor_comm a b] at hole
      exact ⟨b, a, port, bIn, aIn, hole, right.2, right.1⟩
  let shift := -port
  let e := finCycle shift
  let rotated := fun x : Fin (n + 2) → Fin 2 => f (x ∘ e)
  let a' := a ∘ e.symm
  let b' := b ∘ e.symm
  have eInv : e.symm 0 = port := by
    apply e.injective
    rw [e.apply_symm_apply]
    simp [e, shift]
  have restore (x : Fin (n + 2) → Fin 2) : (x ∘ e.symm) ∘ e = x := by
    funext i
    simp [Function.comp_apply]
  have a'Bit : a' 0 = 0 := by simpa [a', Function.comp_apply, eInv] using aBit
  have b'Bit : b' 0 = 1 := by simpa [b', Function.comp_apply, eInv] using bBit
  have a'In : rotated a' ≠ 0 := by simpa [rotated, a', restore] using aIn
  have b'In : rotated b' ≠ 0 := by simpa [rotated, b', restore] using bIn
  have hole' : rotated (binaryXor a' b') = 0 := by
    change f ((binaryXor a' b') ∘ e) = 0
    change f (binaryXor (a' ∘ e) (b' ∘ e)) = 0
    simpa [a', b', restore] using hole
  exact ⟨shift, a', b', a'Bit, b'Bit, a'In, b'In, hole'⟩

/-- Choose a cyclic cut so that either the first zero cap or the first
adjacent parity merge is nonaffine. Both targets have smaller arity. -/
theorem caiFuIndicator_zeroCap_or_merge {n : ℕ}
    (f : (Fin (n + 2) → Fin 2) → ℂ) (range : ∀ x, f x = 0 ∨ f x = 1)
    (vacuum : f (fun _ => 0) ≠ 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I ⟨n + 2, f⟩) :
    ∃ shift : Fin (n + 2),
      let rotated := fun x : Fin (n + 2) → Fin 2 => f (x ∘ finCycle shift)
      (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => rotated (Fin.cons 0 x)⟩) ∨
        (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuXorMergeValue rotated⟩) := by
  obtain ⟨shift, a, b, aBit, bBit, aIn, bIn, hole⟩ :=
    caiFuXorObstruction_cyclicCut f vacuum (indicator_exists_xor_obstruction f range vacuum nonaffine)
  let rotated := fun x : Fin (n + 2) → Fin 2 => f (x ∘ finCycle shift)
  have rotatedVacuum : rotated (fun _ => 0) ≠ 0 := vacuum
  refine ⟨shift, ?_⟩
  change (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => rotated (Fin.cons 0 x)⟩) ∨
    (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuXorMergeValue rotated⟩)
  by_cases pinAffine : IsCFGWBinaryAffine Complex.I ⟨n + 1, fun x => rotated (Fin.cons 0 x)⟩
  · exact Or.inr (caiFuXorMergeValue_nonaffine rotated (fun x => range (x ∘ finCycle shift))
      rotatedVacuum a b aBit bBit aIn bIn hole (caiFuAffineZeroSlice_xor_nonzero rotated rotatedVacuum pinAffine))
  · exact Or.inl pinAffine

end SymPlGH.Bridge
