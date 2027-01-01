module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryEncodedHardInterface

/-!
# A binary seed after symmetric unary dressing

Guo–Williams Theorem 2.11 is the binary planar hardness theorem used
inside its symmetric mixing proof. Its four easy equations are recorded
literally below. If a symmetric binary table is outside official product
type, dressing both ports by one of three unary ratios with distinct
squares avoids all four equations. The hardness assertion of Theorem
2.11 and the planar dressing compiler remain separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix
open scoped Classical

/-- The symmetric binary table with Hamming layers `x,y,z`. -/
def caiFuSymmetricBinaryMatrix {K : Type*}
    (x y z : K) : Fin 2 → Fin 2 → K :=
  fun first second =>
    if first = 0 then
      if second = 0 then x else y
    else if second = 0 then y else z

/-- The exact four algebraic easy cases in Guo–Williams Theorem 2.11.
This predicate carries no complexity assertion. -/
def GuoWilliamsBinaryEasyEquations {K : Type*} [Field K]
    (x y z : K) : Prop :=
  x * z = y ^ 2 ∨
    y = 0 ∨
    (x * z = -(y ^ 2) ∧ x = -z) ∨
    x = z

/-- Literal local gadget table: attach one normalized unary `[1,t]`
to each ordered port of the symmetric binary. -/
theorem caiFuSymmetricBinary_dressed_entry
    {K : Type*} [Field K]
    (x y z t : K) (first second : Fin 2) :
    caiFuSymmetricBinaryMatrix x (y * t) (z * t ^ 2)
        first second =
      caiFuSymmetricBinaryMatrix x y z first second *
        (if first = 0 then 1 else t) *
        (if second = 0 then 1 else t) := by
  fin_cases first <;> fin_cases second <;>
    simp [caiFuSymmetricBinaryMatrix, pow_two, mul_assoc]

/-- With a named projective unary `s[1,t]`, the same two leaves
contribute the exact nonzero correction `s²`. -/
theorem caiFuSymmetricBinary_scaledDressed_entry
    {K : Type*} [Field K]
    (x y z s t : K) (first second : Fin 2) :
    caiFuSymmetricBinaryMatrix x y z first second *
        (s * (if first = 0 then 1 else t)) *
        (s * (if second = 0 then 1 else t)) =
      s ^ 2 *
        caiFuSymmetricBinaryMatrix x (y * t) (z * t ^ 2)
          first second := by
  rw [caiFuSymmetricBinary_dressed_entry]
  ring

/-- Three distinct squared ratios cannot all hit the two exceptional
diagonal equations `x=±z t²`, unless the original binary table is
antidiagonal. -/
theorem caiFu_threeSquares_avoid_diagonalEquations
    {K : Type*} [Field K]
    (x z t₀ t₁ t₂ : K)
    (hdiag : x ≠ 0 ∨ z ≠ 0)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) :
    (x ≠ z * t₀ ∧ x ≠ -(z * t₀)) ∨
      (x ≠ z * t₁ ∧ x ≠ -(z * t₁)) ∨
      (x ≠ z * t₂ ∧ x ≠ -(z * t₂)) := by
  classical
  by_cases hz : z = 0
  · have hx : x ≠ 0 := hdiag.resolve_right (fun h => h hz)
    left
    simp [hz, hx]
  by_contra hnone
  have h₀ : x = z * t₀ ∨ x = -(z * t₀) := by
    by_contra h
    exact hnone (Or.inl (not_or.mp h))
  have h₁ : x = z * t₁ ∨ x = -(z * t₁) := by
    by_contra h
    exact hnone (Or.inr (Or.inl (not_or.mp h)))
  have h₂ : x = z * t₂ ∨ x = -(z * t₂) := by
    by_contra h
    exact hnone (Or.inr (Or.inr (not_or.mp h)))
  have hroot (t : K) (h : x = z * t ∨ x = -(z * t)) :
      t = x / z ∨ t = -(x / z) := by
    rcases h with h | h
    · left
      apply (eq_div_iff hz).2
      simpa only [mul_comm] using h.symm
    · right
      have hneg : -t = x / z := (eq_div_iff hz).2 (by
        calc
          -t * z = -(z * t) := by ring
          _ = x := h.symm)
      calc
        t = -(-t) := by ring
        _ = -(x / z) := by rw [hneg]
  have hsubset : ({t₀, t₁, t₂} : Finset K) ⊆
      {x / z, -(x / z)} := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with h | h | h
    · simpa only [h] using hroot t₀ h₀
    · simpa only [h] using hroot t₁ h₁
    · simpa only [h] using hroot t₂ h₂
  have hcard : ({t₀, t₁, t₂} : Finset K).card = 3 := by
    simp [h01, h02, h12]
  have hsmall : ({x / z, -(x / z)} : Finset K).card ≤ 2 := by
    exact Finset.card_le_two
  have := Finset.card_le_card hsubset
  omega

/-- A nonzero unary ratio with `b⁴ ≠ 1` gives three pairwise distinct
squares `1,b²,b⁴`. -/
theorem caiFu_threePoweredSquares_distinct
    {K : Type*} [Field K]
    (b : K) (hb : b ≠ 0) (hfour : b ^ 4 ≠ 1) :
    (1 : K) ≠ b ^ 2 ∧ (1 : K) ≠ b ^ 4 ∧ b ^ 2 ≠ b ^ 4 := by
  have htwo : b ^ 2 ≠ 1 := by
    intro h
    apply hfour
    calc
      b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; ring
  refine ⟨Ne.symm htwo, Ne.symm hfour, ?_⟩
  intro h
  have hnonzero : b ^ 2 ≠ 0 := pow_ne_zero _ hb
  have heq : (b ^ 2) * 1 = (b ^ 2) * (b ^ 2) := by
    simpa only [mul_one, ← pow_add] using h
  exact htwo ((mul_left_cancel₀ hnonzero heq).symm)

/-- The exact algebraic choice needed before applying the published
binary planar hardness theorem: one of the three powered unary
attachements escapes each of its four easy equations. -/
theorem caiFu_binary_threePower_dressing_escapes_easy
    {K : Type*} [Field K]
    (x y z b : K)
    (hy : y ≠ 0) (hdet : x * z ≠ y ^ 2)
    (hdiag : x ≠ 0 ∨ z ≠ 0)
    (hb : b ≠ 0) (hfour : b ^ 4 ≠ 1) :
    ∃ k : Fin 3,
      ¬ GuoWilliamsBinaryEasyEquations
        x (y * b ^ k.val) (z * b ^ (2 * k.val)) := by
  have ⟨h01, h02, h12⟩ :=
    caiFu_threePoweredSquares_distinct b hb hfour
  have hchoices := caiFu_threeSquares_avoid_diagonalEquations
    x z 1 (b ^ 2) (b ^ 4) hdiag h01 h02 h12
  have hgood (t : K) (ht : t ≠ 0)
      (hplus : x ≠ z * t ^ 2)
      (hminus : x ≠ -(z * t ^ 2)) :
      ¬ GuoWilliamsBinaryEasyEquations x (y * t) (z * t ^ 2) := by
    intro heasy
    rcases heasy with houter | hmiddle | haffine | hequal
    · have hfactor : (x * z - y ^ 2) * t ^ 2 = 0 := by
        calc
          _ = x * (z * t ^ 2) - (y * t) ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr houter
      exact hdet (sub_eq_zero.mp
        ((mul_eq_zero.mp hfactor).resolve_right (pow_ne_zero _ ht)))
    · exact hy ((mul_eq_zero.mp hmiddle).resolve_right ht)
    · exact hminus haffine.2
    · exact hplus hequal
  rcases hchoices with h₀ | h₁ | h₂
  · refine ⟨0, ?_⟩
    simpa using hgood 1 one_ne_zero
      (by simpa using h₀.1) (by simpa using h₀.2)
  · refine ⟨1, ?_⟩
    simpa [pow_mul] using hgood b hb h₁.1 h₁.2
  · refine ⟨2, ?_⟩
    have hp : (b ^ 2) ^ 2 = b ^ 4 := by ring
    change ¬ GuoWilliamsBinaryEasyEquations x (y * b ^ 2) (z * b ^ 4)
    simpa only [hp] using
      hgood (b ^ 2) (pow_ne_zero _ hb)
        (by simpa only [hp] using h₂.1)
        (by simpa only [hp] using h₂.2)

/-- Official non-product type excludes the determinant, diagonal, and
antidiagonal easy shapes separately. The determinant condition alone
would incorrectly include weighted equality. -/
theorem caiFuSymmetricBinary_nonproduct_core
    (P : Presentation 2) (x y z : P.K)
    (hnot : ¬ FixedLanguageProductType P
      (matrixLanguage (caiFuSymmetricBinaryMatrix x y z))) :
    y ≠ 0 ∧ x * z ≠ y ^ 2 ∧ (x ≠ 0 ∨ z ≠ 0) := by
  let matrix := caiFuSymmetricBinaryMatrix x y z
  have hcrit : ¬ BinaryProductTypeCriterion P matrix := by
    intro h
    exact hnot ((binaryProductTypeCriterion_iff P matrix).mp h)
  have hy : y ≠ 0 := by
    intro hzero
    apply hcrit
    exact Or.inr (Or.inl (by
      simpa [matrix, caiFuSymmetricBinaryMatrix]
        using And.intro hzero hzero))
  have hdet : x * z ≠ y ^ 2 := by
    intro hzero
    apply hcrit
    left
    apply (binaryOuterProduct_iff_detZero P matrix).mpr
    simpa [matrix, caiFuSymmetricBinaryMatrix, pow_two] using hzero
  have hdiag : x ≠ 0 ∨ z ≠ 0 := by
    by_contra hzero
    have hx : x = 0 := not_not.mp (not_or.mp hzero).1
    have hz : z = 0 := not_not.mp (not_or.mp hzero).2
    apply hcrit
    exact Or.inr (Or.inr (by
      simpa [matrix, caiFuSymmetricBinaryMatrix]
        using And.intro hx hz))
  exact ⟨hy, hdet, hdiag⟩

/-- A symmetric binary symbol outside official product type, paired
with one unary ratio outside the fourth roots, has a powered
port-dressing that violates every GW Theorem 2.11 easy equation. -/
theorem caiFuSymmetricBinary_nonproduct_threePower_hardEquations
    (P : Presentation 2) (x y z b : P.K)
    (hnot : ¬ FixedLanguageProductType P
      (matrixLanguage (caiFuSymmetricBinaryMatrix x y z)))
    (hb : b ≠ 0) (hfour : b ^ 4 ≠ 1) :
    ∃ k : Fin 3,
      ¬ GuoWilliamsBinaryEasyEquations
        x (y * b ^ k.val) (z * b ^ (2 * k.val)) := by
  obtain ⟨hy, hdet, hdiag⟩ :=
    caiFuSymmetricBinary_nonproduct_core P x y z hnot
  exact caiFu_binary_threePower_dressing_escapes_easy
    x y z b hy hdet hdiag hb hfour

end SymPlGH.Bridge
