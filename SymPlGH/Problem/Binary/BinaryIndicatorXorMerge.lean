module

public import SymPlGH.Problem.Binary.BinaryAffineLinearSupport
public import SymPlGH.Core.CaiFuMinimalParityFace

/-!
# Arity descent for Boolean indicator signatures

Cai–Fu Lemma 4.7 merges the first two inputs using a ternary even
parity gate. The sum over the two lifts is nonaffine when a support
obstruction crosses the first coordinate and the zero slice at that
coordinate is XOR-closed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.GHStatement

/-- Replace the first two bits by their XOR, leaving the remaining
inputs in order. -/
def caiFuXorMergeWord {n : ℕ} (x : Fin (n + 2) → Fin 2) : Fin (n + 1) → Fin 2 :=
  Fin.cons (x 0 + x 1) (fun i : Fin n => x i.succ.succ)

/-- The lift with specified first input to the parity gate. -/
def caiFuXorMergeLift {n : ℕ} (first : Fin 2) (z : Fin (n + 1) → Fin 2) :
    Fin (n + 2) → Fin 2 :=
  Fin.cons first (Fin.cons (first + z 0) (Fin.tail z))

/-- The two input assignments yielding the same merged assignment
differ by this mask. -/
def caiFuXorMergeFlip (n : ℕ) : Fin (n + 2) → Fin 2 :=
  Fin.cons 1 (Fin.cons 1 (fun _ : Fin n => 0))

/-- Contract the two inputs against the ternary even parity table. -/
def caiFuXorMergeValue {n : ℕ} {K : Type} [Add K]
    (f : (Fin (n + 2) → Fin 2) → K) (z : Fin (n + 1) → Fin 2) : K :=
  f (caiFuXorMergeLift 0 z) + f (caiFuXorMergeLift 1 z)

/-- The merge word of the zero word is zero. -/
@[simp] theorem caiFuXorMergeWord_zero (n : ℕ) :
    caiFuXorMergeWord (fun _ : Fin (n + 2) => 0) = fun _ => 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- The merge word of an exclusive or is the exclusive or of the merge words. -/
theorem caiFuXorMergeWord_xor {n : ℕ} (x y : Fin (n + 2) → Fin 2) :
    caiFuXorMergeWord (binaryXor x y) =
      binaryXor (caiFuXorMergeWord x) (caiFuXorMergeWord y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1)
    ac_rfl
  · rfl

private theorem caiFuXorMergeLift_first {n : ℕ} (x : Fin (n + 2) → Fin 2) :
    caiFuXorMergeLift (x 0) (caiFuXorMergeWord x) = x := by
  have bit : ∀ a b : Fin 2, a + (a + b) = b := by decide
  funext i
  refine Fin.cases rfl (fun j => Fin.cases ?_ (fun k => rfl) j) i
  exact bit (x 0) (x 1)

private theorem caiFuXorMergeLift_other {n : ℕ} (x : Fin (n + 2) → Fin 2) :
    caiFuXorMergeLift (x 0 + 1) (caiFuXorMergeWord x) =
      binaryXor x (caiFuXorMergeFlip n) := by
  have bit : ∀ a b : Fin 2, (a + 1) + (a + b) = b + 1 := by decide
  funext i
  refine Fin.cases rfl (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact bit (x 0) (x 1)
  · change x k.succ.succ = x k.succ.succ + 0
    rw [add_zero]

/-- The merge value at the merge word of `x` is `f x` plus `f` at `x` exclusive-or the merge flip. -/
theorem caiFuXorMergeValue_word {n : ℕ} {K : Type} [AddCommMagma K]
    (f : (Fin (n + 2) → Fin 2) → K) (x : Fin (n + 2) → Fin 2) :
    caiFuXorMergeValue f (caiFuXorMergeWord x) =
      f x + f (binaryXor x (caiFuXorMergeFlip n)) := by
  have cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have first := caiFuXorMergeLift_first x
  have other := caiFuXorMergeLift_other x
  rcases cases (x 0) with zero | one
  · rw [zero] at first other
    have flip : (0 : Fin 2) + 1 = 1 := by decide
    rw [flip] at other
    rw [caiFuXorMergeValue, first, other]
  · rw [one] at first other
    have flip : (1 : Fin 2) + 1 = 0 := by decide
    rw [flip] at other
    rw [caiFuXorMergeValue, other, first, add_comm]

/-- Each lift has the same total parity as the merged assignment. -/
theorem caiFuXorMergeLift_weight_mod_two {n : ℕ}
    (first : Fin 2) (z : Fin (n + 1) → Fin 2) :
    booleanHammingWeight (caiFuXorMergeLift first z) % 2 = booleanHammingWeight z % 2 := by
  have bit : ∀ a b : Fin 2, (a.val + (a + b).val) % 2 = b.val := by decide
  unfold booleanHammingWeight
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => (z i).val)]
  change (first.val + ((first + z 0).val + ∑ i : Fin n, (z i.succ).val)) % 2 = _
  have pairParity := bit first (z 0)
  omega

/-- The merged table inherits the original parity condition. -/
theorem caiFuXorMergeValue_parity {n : ℕ} {K : Type} [AddZeroClass K]
    (f : (Fin (n + 2) → Fin 2) → K) (parity : ℕ)
    (supported : ∀ x, booleanHammingWeight x % 2 ≠ parity → f x = 0)
    (z : Fin (n + 1) → Fin 2) (hz : booleanHammingWeight z % 2 ≠ parity) :
    caiFuXorMergeValue f z = 0 := by
  unfold caiFuXorMergeValue
  rw [supported _ (by simpa only [caiFuXorMergeLift_weight_mod_two] using hz),
    supported _ (by simpa only [caiFuXorMergeLift_weight_mod_two] using hz), zero_add]

/-- The zero slice of an indicator and one obstruction crossing that
slice force a nonaffine parity merge. -/
theorem caiFuXorMergeValue_nonaffine {n : ℕ}
    (f : (Fin (n + 2) → Fin 2) → ℂ) (indicator : ∀ x, f x = 0 ∨ f x = 1)
    (vacuum : f (fun _ => 0) ≠ 0)
    (a b : Fin (n + 2) → Fin 2) (aBit : a 0 = 0) (bBit : b 0 = 1)
    (aIn : f a ≠ 0) (bIn : f b ≠ 0) (hole : f (binaryXor a b) = 0)
    (slice : ∀ x y, x 0 = 0 → y 0 = 0 → f x ≠ 0 → f y ≠ 0 →
      f (binaryXor x y) ≠ 0) :
    ¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuXorMergeValue f⟩ := by
  intro affine
  let g : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 1, caiFuXorMergeValue f⟩
  let t := caiFuXorMergeFlip n
  let c := binaryXor a b
  have value (x : Fin (n + 2) → Fin 2) :
      g.table (caiFuXorMergeWord x) = f x + f (binaryXor x t) :=
    caiFuXorMergeValue_word f x
  have nonzeroOf (x : Fin (n + 2) → Fin 2) (hx : f x ≠ 0) :
      g.table (caiFuXorMergeWord x) ≠ 0 := by
    rw [value, (indicator x).resolve_left hx]
    rcases indicator (binaryXor x t) with zero | one
    · norm_num [zero]
    · norm_num [one]
  have gVacuum : g.table (fun _ => 0) ≠ 0 := by
    simpa only [caiFuXorMergeWord_zero] using nonzeroOf (fun _ => 0) vacuum
  have affineSupport : IsBinaryAffineSupport g :=
    IsCFGWBinaryAffine.is_binary_affine_support Complex.I Complex.I_sq g affine ⟨_, gVacuum⟩
  have gC : g.table (caiFuXorMergeWord c) ≠ 0 := by
    change g.table (caiFuXorMergeWord (binaryXor a b)) ≠ 0
    rw [caiFuXorMergeWord_xor]
    exact affineSupport.xor_nonzero_of_vacuum g gVacuum _ _ (nonzeroOf a aIn) (nonzeroOf b bIn)
  have cFlipIn : f (binaryXor c t) ≠ 0 := by
    simpa only [value, show f c = 0 from hole, zero_add] using gC
  have bFlipOut : f (binaryXor b t) = 0 := by
    rcases indicator (binaryXor b t) with zero | one
    · exact zero
    · have magnitude := IsCFGWBinaryAffine.complex_nonzero_norm_eq g affine
        (caiFuXorMergeWord b) (caiFuXorMergeWord c) (nonzeroOf b bIn) gC
      rw [value, value, (indicator b).resolve_left bIn, one, show f c = 0 from hole,
        (indicator (binaryXor c t)).resolve_left cFlipIn, zero_add] at magnitude
      norm_num at magnitude
  have cFlipBit : binaryXor c t 0 = 0 := by
    change (a 0 + b 0) + 1 = 0
    rw [aBit, bBit]
    decide
  have impossible := slice a (binaryXor c t) aBit cFlipBit aIn cFlipIn
  apply impossible
  have cancelled : binaryXor a (binaryXor c t) = binaryXor b t := by
    simp only [c, ← binaryXor_assoc, binaryXor_self_zero, binaryXor_zero_left]
  rw [cancelled, bFlipOut]

end SymPlGH.Bridge
