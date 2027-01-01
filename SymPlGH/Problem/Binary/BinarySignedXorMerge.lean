module

public import SymPlGH.Problem.Binary.BinaryIndicatorXorMerge
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The support part of Cai–Fu's signed arity descent

The sum and the signed sum of the two XOR lifts are both available
when the first port admits a sign gate. At a single supported lift,
both outputs have unit norm. At two supported lifts the parallelogram
law prevents both outputs from having norm zero or one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement

/-- Multiply the table by the sign of its first bit. -/
def caiFuSignFirst {n : ℕ} {K : Type} [Neg K]
    (f : (Fin (n + 1) → Fin 2) → K) (word : Fin (n + 1) → Fin 2) : K :=
  if word 0 = 0 then f word else -f word

/-- The two parity lifts, with a sign on the first input. -/
def caiFuSignedXorMergeValue {n : ℕ} {K : Type} [Sub K]
    (f : (Fin (n + 2) → Fin 2) → K) (word : Fin (n + 1) → Fin 2) : K :=
  f (caiFuXorMergeLift 0 word) - f (caiFuXorMergeLift 1 word)

/-- The signed xor merge value of `f` is the xor merge value of `f` with its first coordinate
    signed. -/
theorem caiFuSignedXorMergeValue_eq_mergeSign {n : ℕ} {K : Type} [AddGroup K]
    (f : (Fin (n + 2) → Fin 2) → K) (word : Fin (n + 1) → Fin 2) :
    caiFuSignedXorMergeValue f word = caiFuXorMergeValue (caiFuSignFirst f) word := by
  have zero : caiFuXorMergeLift 0 word 0 = 0 := rfl
  have one : caiFuXorMergeLift 1 word 0 = 1 := rfl
  simp [caiFuSignedXorMergeValue, caiFuXorMergeValue, caiFuSignFirst,
    zero, one, sub_eq_add_neg]

/-- The signed xor merge at a merged word has the norm of the difference of the signature at the
    word and at its flipped word. -/
theorem caiFuSignedXorMergeValue_word_norm {n : ℕ}
    (f : (Fin (n + 2) → Fin 2) → ℂ) (word : Fin (n + 2) → Fin 2) :
    ‖caiFuSignedXorMergeValue f (caiFuXorMergeWord word)‖ =
      ‖f word - f (binaryXor word (caiFuXorMergeFlip n))‖ := by
  rw [caiFuSignedXorMergeValue_eq_mergeSign, caiFuXorMergeValue_word]
  have flipped : (binaryXor word (caiFuXorMergeFlip n)) 0 = 0 ↔ word 0 ≠ 0 := by
    change word 0 + 1 = 0 ↔ word 0 ≠ 0
    have bit : ∀ u : Fin 2, u + 1 = 0 ↔ u ≠ 0 := by decide
    exact bit (word 0)
  by_cases zero : word 0 = 0
  · simp [caiFuSignFirst, zero, flipped, sub_eq_add_neg]
  · simp only [caiFuSignFirst, ite_eq_right zero, ite_eq_left (flipped.mpr zero)]
    rw [add_comm, ← sub_eq_add_neg, norm_sub_rev]

/-- If the nonzero entries have unit norm, a support obstruction
crossing an XOR-closed zero slice forces the unsigned or signed
adjacent parity merge to be nonaffine. -/
theorem caiFuXorMerge_or_signed_nonaffine {n : ℕ}
    (f : (Fin (n + 2) → Fin 2) → ℂ)
    (unit : ∀ x, f x ≠ 0 → ‖f x‖ = 1) (vacuum : f (fun _ => 0) ≠ 0)
    (a b : Fin (n + 2) → Fin 2) (aBit : a 0 = 0) (bBit : b 0 = 1)
    (aIn : f a ≠ 0) (bIn : f b ≠ 0) (hole : f (binaryXor a b) = 0)
    (slice : ∀ x y, x 0 = 0 → y 0 = 0 → f x ≠ 0 → f y ≠ 0 →
      f (binaryXor x y) ≠ 0) :
    (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuXorMergeValue f⟩) ∨
      (¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, caiFuSignedXorMergeValue f⟩) := by
  let plus : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 1, caiFuXorMergeValue f⟩
  let minus : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 1, caiFuSignedXorMergeValue f⟩
  by_cases plusAffine : IsCFGWBinaryAffine Complex.I plus
  · right
    intro minusAffine
    let t := caiFuXorMergeFlip n
    let c := binaryXor a b
    have plusValue (x : Fin (n + 2) → Fin 2) :
        plus.table (caiFuXorMergeWord x) = f x + f (binaryXor x t) := caiFuXorMergeValue_word f x
    have minusNorm (x : Fin (n + 2) → Fin 2) :
        ‖minus.table (caiFuXorMergeWord x)‖ = ‖f x - f (binaryXor x t)‖ :=
      caiFuSignedXorMergeValue_word_norm f x
    have single (x : Fin (n + 2) → Fin 2) (nonzero : f x ≠ 0) (zero : f (binaryXor x t) = 0) :
        ‖plus.table (caiFuXorMergeWord x)‖ = 1 ∧ ‖minus.table (caiFuXorMergeWord x)‖ = 1 := by
      rw [plusValue, minusNorm, zero, add_zero, sub_zero, unit x nonzero]
      exact ⟨rfl, rfl⟩
    have singleFlip (x : Fin (n + 2) → Fin 2) (zero : f x = 0) (nonzero : f (binaryXor x t) ≠ 0) :
        ‖plus.table (caiFuXorMergeWord x)‖ = 1 ∧ ‖minus.table (caiFuXorMergeWord x)‖ = 1 := by
      rw [plusValue, minusNorm, zero, zero_add, zero_sub, norm_neg, unit _ nonzero]
      exact ⟨rfl, rfl⟩
    have normNonzero (z : ℂ) (hnorm : ‖z‖ = 1) : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have componentNorm (g : SymPlGH.Statement.Signature ℂ 2)
        (affine : IsCFGWBinaryAffine Complex.I g) (x y : Fin g.arity → Fin 2)
        (unitY : ‖g.table y‖ = 1) : ‖g.table x‖ = 0 ∨ ‖g.table x‖ = 1 := by
      by_cases zero : g.table x = 0
      · left
        rw [zero, norm_zero]
      · right
        exact (affine.complex_nonzero_norm_eq g x y zero (normNonzero _ unitY)).trans unitY
    have doubleCannotWithSingle (x y : Fin (n + 2) → Fin 2)
        (xIn : f x ≠ 0) (xFlipIn : f (binaryXor x t) ≠ 0)
        (yNorm : ‖plus.table (caiFuXorMergeWord y)‖ = 1 ∧ ‖minus.table (caiFuXorMergeWord y)‖ = 1) :
        False := by
      have p := componentNorm plus plusAffine (caiFuXorMergeWord x) (caiFuXorMergeWord y) yNorm.1
      have m := componentNorm minus minusAffine (caiFuXorMergeWord x) (caiFuXorMergeWord y) yNorm.2
      rw [plusValue] at p
      rw [minusNorm] at m
      have law := parallelogram_law_with_norm ℝ (f x) (f (binaryXor x t))
      rw [unit x xIn, unit _ xFlipIn] at law
      rcases p with p | p <;> rcases m with m | m <;> norm_num [p, m] at law
    have cOut : f c = 0 := hole
    have bFlipBit : binaryXor b t 0 = 0 := by
      change b 0 + 1 = 0
      rw [bBit]
      decide
    have cFlipBit : binaryXor c t 0 = 0 := by
      change (a 0 + b 0) + 1 = 0
      rw [aBit, bBit]
      decide
    have aFlipOut : f (binaryXor a t) = 0 := by
      by_contra aFlipIn
      by_cases bFlipIn : f (binaryXor b t) ≠ 0
      · have cFlipIn : f (binaryXor c t) ≠ 0 := by
          simpa only [c, binaryXor_assoc] using slice a (binaryXor b t) aBit bFlipBit aIn bFlipIn
        exact doubleCannotWithSingle a c aIn aFlipIn (singleFlip c cOut cFlipIn)
      · exact doubleCannotWithSingle a b aIn aFlipIn (single b bIn (not_ne_iff.mp bFlipIn))
    have bFlipOut : f (binaryXor b t) = 0 := by
      by_contra bFlipIn
      exact doubleCannotWithSingle b a bIn bFlipIn (single a aIn aFlipOut)
    have aNorm := single a aIn aFlipOut
    have bNorm := single b bIn bFlipOut
    have fillIn (g : SymPlGH.Statement.Signature ℂ 2)
        (affine : IsCFGWBinaryAffine Complex.I g) (vac : g.table (fun _ => 0) ≠ 0) :
        ∀ x y, g.table x ≠ 0 → g.table y ≠ 0 → g.table (binaryXor x y) ≠ 0 :=
      fun x y hx hy => (affine.is_binary_affine_support Complex.I Complex.I_sq g
        ⟨_, vac⟩).xor_nonzero_of_vacuum g vac x y hx hy
    have cFlipIn : f (binaryXor c t) ≠ 0 := by
      by_contra cFlipOut
      by_cases pVac : plus.table (fun _ => 0) ≠ 0
      · have added := fillIn plus plusAffine pVac _ _
          (normNonzero _ aNorm.1) (normNonzero _ bNorm.1)
        rw [← caiFuXorMergeWord_xor, plusValue, hole, cFlipOut, zero_add] at added
        exact added rfl
      · have mVac : minus.table (fun _ => 0) ≠ 0 := by
          intro zero
          let z : Fin (n + 2) → Fin 2 := fun _ => 0
          have sumZero : f z + f (binaryXor z t) = 0 := by
            rw [← plusValue z, show z = (fun _ => 0) from rfl, caiFuXorMergeWord_zero]
            exact not_ne_iff.mp pVac
          have diffZero : f z - f (binaryXor z t) = 0 := by
            have measured := minusNorm z
            rw [caiFuXorMergeWord_zero, zero, norm_zero] at measured
            exact norm_eq_zero.mp measured.symm
          have twice : (2 : ℂ) * f z = 0 := by linear_combination sumZero + diffZero
          exact mul_ne_zero (by norm_num) vacuum twice
        have added := fillIn minus minusAffine mVac _ _
          (normNonzero _ aNorm.2) (normNonzero _ bNorm.2)
        rw [← caiFuXorMergeWord_xor] at added
        have normAtC := minusNorm c
        rw [cOut, cFlipOut, sub_zero, norm_zero] at normAtC
        exact added (norm_eq_zero.mp normAtC)
    have contradiction := slice a (binaryXor c t) aBit cFlipBit aIn cFlipIn
    have cancel : binaryXor a (binaryXor c t) = binaryXor b t := by
      simp only [c, ← binaryXor_assoc, binaryXor_self_zero, binaryXor_zero_left]
    exact contradiction (cancel.symm ▸ bFlipOut)
  · exact Or.inl plusAffine

end SymPlGH.Bridge
