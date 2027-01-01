module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryPair
public import SymPlGH.Problem.Binary.BinaryAffineLinearSupport

/-!
# The defective-support branch of the quaternary pair contraction

The zero-capped child has four possible even entries. If exactly one
of its `011` and `110` entries vanishes while `000` and `101` stay
nonzero, its support fails XOR closure and hence is not affine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem qsupport_xor_101_110 :
    binaryXor ![1,0,1] ![1,1,0] = ![0,1,1] := by
  funext i
  fin_cases i <;> decide

private theorem qsupport_xor_101_011 :
    binaryXor ![1,0,1] ![0,1,1] = ![1,1,0] := by
  funext i
  fin_cases i <;> decide

/-- Exactly three supported even words, including the vacuum, force
nonaffine support; the missing fourth word is the XOR of the other
two nonzero even words. -/
theorem caiFuLemma46QuaternaryChild_nonaffineSupport_of_entries
    (child : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (h000 : child.sourceValue ![0,0,0] ≠ 0)
    (h101 : child.sourceValue ![1,0,1] ≠ 0)
    (hmissing :
      (child.sourceValue ![0,1,1] = 0 ∧
        child.sourceValue ![1,1,0] ≠ 0) ∨
      (child.sourceValue ![0,1,1] ≠ 0 ∧
        child.sourceValue ![1,1,0] = 0)) :
    ¬ IsBinaryAffineSupport ⟨3,child.sourceValue⟩ := by
  intro affine
  have vacuum : child.sourceValue (fun _ => 0) ≠ 0 := by
    simpa only [show (fun _ : Fin 3 => (0 : Fin 2)) = ![0,0,0] by
      funext i; fin_cases i <;> rfl] using h000
  rcases hmissing with ⟨h011, h110⟩ | ⟨h011, h110⟩
  · have closed := affine.xor_nonzero_of_vacuum
      (⟨3,child.sourceValue⟩ : SymPlGH.Statement.Signature K 2) vacuum
      ![1,0,1] ![1,1,0] h101 h110
    rw [qsupport_xor_101_110] at closed
    exact closed h011
  · have closed := affine.xor_nonzero_of_vacuum
      (⟨3,child.sourceValue⟩ : SymPlGH.Statement.Signature K 2) vacuum
      ![1,0,1] ![0,1,1] h101 h011
    rw [qsupport_xor_101_011] at closed
    exact closed h110

/-- The four sign coefficients in the normalized quaternary table
give the exact surviving child coefficient in each case. -/
theorem caiFuLemma46QuaternaryPair_signAlternatives [CharZero K]
    (e₁ e₂ e₃ e₄ : K)
    (h₁ : e₁ ^ 2 = 1) (h₂ : e₂ ^ 2 = 1)
    (h₃ : e₃ ^ 2 = 1) (h₄ : e₄ ^ 2 = 1)
    (hprod : e₁ * e₂ * e₃ * e₄ = -1) :
    (1 + e₃ * e₄ = 0 ∧ e₃ * (e₁ + e₂) = 2 * (e₃ * e₁)) ∨
      (1 + e₃ * e₄ = 2 ∧ e₃ * (e₁ + e₂) = 0) := by
  rcases (sq_eq_one_iff.mp h₁) with h₁' | h₁' <;>
    rcases (sq_eq_one_iff.mp h₂) with h₂' | h₂' <;>
    rcases (sq_eq_one_iff.mp h₃) with h₃' | h₃' <;>
    rcases (sq_eq_one_iff.mp h₄) with h₄' | h₄' <;>
    simp [h₁', h₂', h₃', h₄'] at hprod ⊢ <;>
    norm_num at hprod <;> norm_num

private theorem qsupport_epsilon_missing [CharZero K]
    (e₁ e₂ e₃ e₄ : K)
    (h₁ : e₁ ^ 2 = 1) (h₂ : e₂ ^ 2 = 1)
    (h₃ : e₃ ^ 2 = 1) (h₄ : e₄ ^ 2 = 1)
    (hprod : e₁ * e₂ * e₃ * e₄ = -1) :
    (1 + e₃ * e₄ = 0 ∧ e₃ * (e₁ + e₂) ≠ 0) ∨
      (1 + e₃ * e₄ ≠ 0 ∧ e₃ * (e₁ + e₂) = 0) := by
  rcases caiFuLemma46QuaternaryPair_signAlternatives e₁ e₂ e₃ e₄ h₁ h₂ h₃ h₄ hprod with h | h
  · left
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have nonzero (e : K) (square : e ^ 2 = 1) : e ≠ 0 := by
      intro zero
      rw [zero, zero_pow (by decide : 2 ≠ 0)] at square
      exact zero_ne_one square
    exact mul_ne_zero (by norm_num) (mul_ne_zero (nonzero e₃ h₃) (nonzero e₁ h₁))
  · exact Or.inr ⟨h.1 ▸ by norm_num, h.2⟩

/-- The product of the two dressed middle entries is a sign. -/
theorem caiFuLemma46QuaternaryPair_middleProduct
    (e₁ e₃ u v alpha : K)
    (h₃ : e₃ ^ 2 = 1) (hu : u ^ 2 = 1)
    (hv : v ^ 2 = 1) (halpha : alpha ^ 2 = u * v) :
    (e₃ * u * v * alpha) * (e₁ * e₃ * v * alpha) = e₁ * v := by
  calc
    _ = e₁ * e₃ ^ 2 * v ^ 2 * u * alpha ^ 2 := by ring
    _ = e₁ * u ^ 2 * v := by rw [h₃, hv, halpha]; ring
    _ = e₁ * v := by rw [hu]; ring

/-- The cross sum of the dressed entries depends only on the signs. -/
theorem caiFuLemma46QuaternaryPair_crossSum
    (e₁ e₂ e₃ u v alpha : K)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (halpha : alpha ^ 2 = u * v) :
    (e₃ * u * v * alpha) * (e₂ * alpha) +
        (e₁ * e₃ * v * alpha) * (u * alpha) =
      e₃ * (e₁ + e₂) := by
  have huv : (u * v) ^ 2 = 1 := by
    calc
      _ = u ^ 2 * v ^ 2 := by ring
      _ = 1 := by rw [hu, hv]; ring
  calc
    _ = e₃ * (e₁ + e₂) * (u * v) * alpha ^ 2 := by ring
    _ = e₃ * (e₁ + e₂) * (u * v) ^ 2 := by rw [halpha]; ring
    _ = e₃ * (e₁ + e₂) := by rw [huv]; ring

/-- The two-copy contraction followed by a zero cap preserves the
even support condition. -/
theorem caiFuLemma46QuaternaryZeroChild_oddZero
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (hwireA : ∀ a b : Fin 2,
      wireA.sourceValue ![a,b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Fin 2,
      wireB.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (x y z : Fin 2)
    (odd : booleanHammingWeight ![x,y,z] % 2 ≠ 0) :
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![x,y,z] = 0 := by
  have h0001 : source.sourceValue ![0,0,0,1] = 0 := even _ (by decide)
  have h0010 : source.sourceValue ![0,0,1,0] = 0 := even _ (by decide)
  have h0100 : source.sourceValue ![0,1,0,0] = 0 := even _ (by decide)
  have h0111 : source.sourceValue ![0,1,1,1] = 0 := even _ (by decide)
  have h1000 : source.sourceValue ![1,0,0,0] = 0 := even _ (by decide)
  have h1011 : source.sourceValue ![1,0,1,1] = 0 := even _ (by decide)
  have h1101 : source.sourceValue ![1,1,0,1] = 0 := even _ (by decide)
  have h1110 : source.sourceValue ![1,1,1,0] = 0 := even _ (by decide)
  rw [caiFuLemma46QuaternaryZeroChild_value source wireA wireB pin
    hwireA hwireB pinValue]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [booleanHammingWeight, Fin.sum_univ_succ, h0001, h0010,
      h0100, h0111, h1000, h1011, h1101, h1110] at odd ⊢

/-- Published dimension-three quaternary base: the ordered physical
two-copy contraction and first-zero cap have a three-point even
support when the normalized epsilon product is negative. The source
table and coefficient laws are explicit premises. -/
theorem caiFuLemma46QuaternaryZeroChild_nonaffineSupport
    [CharZero K]
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (hwireA : ∀ a b : Fin 2,
      wireA.sourceValue ![a,b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Fin 2,
      wireB.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (e₁ e₂ e₃ e₄ u v alpha : K)
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1)
    (he₃ : e₃ ^ 2 = 1) (he₄ : e₄ ^ 2 = 1)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (halpha : alpha ^ 2 = u * v)
    (hepsilon : e₁ * e₂ * e₃ * e₄ = -1)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = 1)
    (h0101 : source.sourceValue ![0,1,0,1] = e₃ * u * v * alpha)
    (h0110 : source.sourceValue ![0,1,1,0] = e₁ * e₃ * v * alpha)
    (h1001 : source.sourceValue ![1,0,0,1] = u * alpha)
    (h1010 : source.sourceValue ![1,0,1,0] = e₂ * alpha)
    (h1100 : source.sourceValue ![1,1,0,0] = 1)
    (h1111 : source.sourceValue ![1,1,1,1] = e₃ * e₄)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    ¬ IsBinaryAffineSupport
      ⟨3, (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue⟩ := by
  let child := caiFuLemma46QuaternaryZeroChild source wireA wireB pin
  obtain ⟨h000, h011, h101, h110⟩ :=
    caiFuLemma46QuaternaryZeroChild_evenEntries source wireA wireB pin
      hwireA hwireB pinValue
      (e₃ * u * v * alpha) (e₁ * e₃ * v * alpha)
      (u * alpha) (e₂ * alpha) (e₃ * e₄)
      h0000 h0011 h0101 h0110 h1001 h1010 h1100 h1111 even
  have htwo : (2 : K) ≠ 0 := by norm_num
  have he₁ne : e₁ ≠ 0 := by
    intro hz
    simp [hz] at he₁
  have hvne : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  have h101' : child.sourceValue ![1,0,1] = 2 * (e₁ * v) := by
    calc
      _ = 2 * (e₃ * u * v * alpha) * (e₁ * e₃ * v * alpha) := by
        simpa [child] using h101
      _ = 2 * ((e₃ * u * v * alpha) * (e₁ * e₃ * v * alpha)) := by ring
      _ = 2 * (e₁ * v) := by rw [caiFuLemma46QuaternaryPair_middleProduct e₁ e₃ u v alpha he₃ hu hv halpha]
  have h110' : child.sourceValue ![1,1,0] = e₃ * (e₁ + e₂) := by
    calc
      _ = (e₃ * u * v * alpha) * (e₂ * alpha) +
          (e₁ * e₃ * v * alpha) * (u * alpha) := by
        simpa [child] using h110
      _ = e₃ * (e₁ + e₂) := caiFuLemma46QuaternaryPair_crossSum e₁ e₂ e₃ u v alpha hu hv halpha
  have h101ne : child.sourceValue ![1,0,1] ≠ 0 := by
    rw [h101']
    exact mul_ne_zero htwo (mul_ne_zero he₁ne hvne)
  have hmissing :
      (child.sourceValue ![0,1,1] = 0 ∧
        child.sourceValue ![1,1,0] ≠ 0) ∨
      (child.sourceValue ![0,1,1] ≠ 0 ∧
        child.sourceValue ![1,1,0] = 0) := by
    rcases qsupport_epsilon_missing e₁ e₂ e₃ e₄
      he₁ he₂ he₃ he₄ hepsilon with h | h
    · left
      exact ⟨by simpa [child] using h011.trans h.1,
        by rw [h110']; exact h.2⟩
    · right
      exact ⟨by rw [show child.sourceValue ![0,1,1] = 1 + e₃ * e₄ by
        simpa [child] using h011]; exact h.1,
        by rw [h110']; exact h.2⟩
  exact caiFuLemma46QuaternaryChild_nonaffineSupport_of_entries child
    (by simpa [child] using h000.symm ▸ htwo) h101ne hmissing

end SymPlGH.Bridge
