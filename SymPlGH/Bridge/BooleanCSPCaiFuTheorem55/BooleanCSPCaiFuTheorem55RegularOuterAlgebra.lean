module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53OriginalBoundedQuery
/-!
# The regular outer-block clearing contraction in Cai–Fu Theorem 5.5

This is the exact ordered numeric table of the two-copy chorded
four-port construction on paper p.72. The chord has diagonal table
`[1,0,z]`; the second copy sees its joined ports in reversed order.
The physical ordered-coupon construction and paid interpolation are
separate from this finite algebra.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators

variable {K : Type} [Field K]

private theorem hamming_four (bits : Fin 4 → Fin 2) :
    booleanHammingWeight bits =
      (bits 0).val + (bits 1).val + (bits 2).val + (bits 3).val := by
  simp [booleanHammingWeight, Fin.sum_univ_succ]
  omega

/-- The ordered two-copy contraction with a diagonal chord on the
third port. Its local variables are `a=x₃'` and `b=x₄'`; the second
copy receives `(b,a,x₃,x₄)`. -/
def caiFuFourRegularChordChild
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (bits : Fin 4 → Fin 2) : K :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    table ![bits 0,bits 1,a,b] *
      table ![b,a,bits 2,bits 3] *
        (if a = 0 then 1 else z)

private theorem caiFuFourRegularChordChild_expand
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (bits : Fin 4 → Fin 2) :
    caiFuFourRegularChordChild table z bits =
      table ![bits 0,bits 1,0,0] * table ![0,0,bits 2,bits 3] +
      table ![bits 0,bits 1,0,1] * table ![1,0,bits 2,bits 3] +
      z * table ![bits 0,bits 1,1,0] * table ![0,1,bits 2,bits 3] +
      z * table ![bits 0,bits 1,1,1] * table ![1,1,bits 2,bits 3] := by
  simp [caiFuFourRegularChordChild, Fin.sum_univ_two]
  ring

/-- The outer matrix of the child before choosing the chord weight.
The ordered entries follow the paper's `M_{x₁x₂,x₄x₃}` convention. -/
theorem caiFuFourRegularChordChild_outerEntries
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    let b := table ![0,0,1,1]
    let c := table ![1,1,0,0]
    let d := table ![1,1,1,1]
    caiFuFourRegularChordChild table z ![0,0,0,0] = 1 + z * b * c ∧
    caiFuFourRegularChordChild table z ![0,0,1,1] = b + z * b * d ∧
    caiFuFourRegularChordChild table z ![1,1,0,0] = c + z * d * c ∧
    caiFuFourRegularChordChild table z ![1,1,1,1] = c * b + z * d * d := by
  have h0001 : table ![0,0,0,1] = 0 := heven _ (by decide)
  have h0010 : table ![0,0,1,0] = 0 := heven _ (by decide)
  have h0100 : table ![0,1,0,0] = 0 := heven _ (by decide)
  have h1000 : table ![1,0,0,0] = 0 := heven _ (by decide)
  have h0111 : table ![0,1,1,1] = 0 := heven _ (by decide)
  have h1011 : table ![1,0,1,1] = 0 := heven _ (by decide)
  have h1101 : table ![1,1,0,1] = 0 := heven _ (by decide)
  have h1110 : table ![1,1,1,0] = 0 := heven _ (by decide)
  dsimp only
  constructor
  · rw [caiFuFourRegularChordChild_expand]
    simp [hVac, h0001, h0010, h0100, h1000]
  constructor
  · rw [caiFuFourRegularChordChild_expand]
    simp [hVac, h0001, h0010, h0111, h1011]
  constructor
  · rw [caiFuFourRegularChordChild_expand]
    simp [hVac, h1101, h1110, h0100, h1000]
  · rw [caiFuFourRegularChordChild_expand]
    simp [h1101, h1110, h0111, h1011]

/-- The inner block is `B * [[zα,zβ],[γ,δ]]`, still in the ordered
column convention `x₄x₃`. -/
theorem caiFuFourRegularChordChild_innerEntries
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    let α := table ![0,1,1,0]
    let β := table ![0,1,0,1]
    let γ := table ![1,0,1,0]
    let δ := table ![1,0,0,1]
    caiFuFourRegularChordChild table z ![0,1,1,0] = β * γ + z * α * α ∧
    caiFuFourRegularChordChild table z ![0,1,0,1] = β * δ + z * α * β ∧
    caiFuFourRegularChordChild table z ![1,0,1,0] = δ * γ + z * γ * α ∧
    caiFuFourRegularChordChild table z ![1,0,0,1] = δ * δ + z * γ * β := by
  have h0001 : table ![0,0,0,1] = 0 := heven _ (by decide)
  have h0010 : table ![0,0,1,0] = 0 := heven _ (by decide)
  have h0100 : table ![0,1,0,0] = 0 := heven _ (by decide)
  have h1000 : table ![1,0,0,0] = 0 := heven _ (by decide)
  have h0111 : table ![0,1,1,1] = 0 := heven _ (by decide)
  have h1011 : table ![1,0,1,1] = 0 := heven _ (by decide)
  have h1101 : table ![1,1,0,1] = 0 := heven _ (by decide)
  have h1110 : table ![1,1,1,0] = 0 := heven _ (by decide)
  dsimp only
  constructor
  · rw [caiFuFourRegularChordChild_expand]
    simp [h0100, h0111]
  constructor
  · rw [caiFuFourRegularChordChild_expand]
    simp [h0100, h0111, h0001]
  constructor
  · rw [caiFuFourRegularChordChild_expand]
    simp [h1000, h1011]
  · rw [caiFuFourRegularChordChild_expand]
    simp [h1000, h1011, h0001]

/-- Both source determinants scale by the same chord weight and are
squared; this is the regular `det A ≠ ± det B` mechanism. -/
theorem caiFuFourRegularChordChild_outerDet
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    caiFuFourOuterDet (caiFuFourRegularChordChild table z) =
      z * (caiFuFourOuterDet table) ^ 2 := by
  obtain ⟨h0,h1,h2,h3⟩ :=
    caiFuFourRegularChordChild_outerEntries table z hVac heven
  simp only [caiFuFourOuterDet]
  rw [h0,h1,h2,h3,hVac]
  ring

/-- For a quaternary table vanishing on odd weight inputs, the inner determinant of its regular
    chord child at `z` is `z` times the square of the table's inner determinant. -/
theorem caiFuFourRegularChordChild_innerDet
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    caiFuFourInnerDet (caiFuFourRegularChordChild table z) =
      z * (caiFuFourInnerDet table) ^ 2 := by
  obtain ⟨h0,h1,h2,h3⟩ :=
    caiFuFourRegularChordChild_innerEntries table z heven
  simp only [caiFuFourInnerDet]
  rw [h0,h1,h2,h3]
  ring

/-- Each summand of an odd child assignment has an odd factor in
one of the two source copies. -/
theorem caiFuFourRegularChordChild_even
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    ∀ bits, booleanHammingWeight bits % 2 = 1 →
      caiFuFourRegularChordChild table z bits = 0 := by
  intro bits hodd
  have hterm (a b : Fin 2) :
      table ![bits 0,bits 1,a,b] *
        table ![b,a,bits 2,bits 3] = 0 := by
    have hsum := hamming_four bits
    have hsum1 := hamming_four ![bits 0,bits 1,a,b]
    have hsum2 := hamming_four ![b,a,bits 2,bits 3]
    simp at hsum1 hsum2
    have hor :
        booleanHammingWeight ![bits 0,bits 1,a,b] % 2 = 1 ∨
        booleanHammingWeight ![b,a,bits 2,bits 3] % 2 = 1 := by
      omega
    rcases hor with hfirst | hsecond
    · rw [heven _ hfirst, zero_mul]
    · rw [heven _ hsecond, mul_zero]
  rw [caiFuFourRegularChordChild_expand]
  simp [mul_assoc, hterm]

/-- The regular `d ≠ 0`, `det A ≠ ± det B` branch of Theorem 5.5.
One chord of weight `−1/d` clears both mixed outer entries and
retains a nonzero vacuum, top value, outer determinant, and
matchgate defect. -/
theorem caiFuFourRegularChordChild_clearsOuter
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hd : table ![1,1,1,1] ≠ 0)
    (hOuter : caiFuFourOuterDet table ≠ 0)
    (hDifferent : caiFuFourOuterDet table ≠ caiFuFourInnerDet table)
    (hOpposite : caiFuFourOuterDet table ≠ -caiFuFourInnerDet table) :
    let child := caiFuFourRegularChordChild table
      (-(table ![1,1,1,1])⁻¹)
    child ![0,0,0,0] ≠ 0 ∧
      child ![0,0,1,1] = 0 ∧
      child ![1,1,0,0] = 0 ∧
      child ![1,1,1,1] ≠ 0 ∧
      caiFuFourOuterDet child ≠ 0 ∧
      caiFuFourOuterDet child - caiFuFourInnerDet child ≠ 0 ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        child bits = 0) := by
  let d := table ![1,1,1,1]
  let z := -d⁻¹
  let child := caiFuFourRegularChordChild table z
  have hsq : (caiFuFourOuterDet table) ^ 2 ≠
      (caiFuFourInnerDet table) ^ 2 := by
    intro heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq | heq
    · exact hDifferent heq
    · exact hOpposite heq
  obtain ⟨h0,h1,h2,h3⟩ :=
    caiFuFourRegularChordChild_outerEntries table z hVac heven
  have h0' : child ![0,0,0,0] =
      (caiFuFourOuterDet table) * d⁻¹ := by
    change caiFuFourRegularChordChild table z ![0,0,0,0] = _
    rw [h0]
    simp [z, d, caiFuFourOuterDet, hVac]
    field_simp [hd]
    ring
  have h1' : child ![0,0,1,1] = 0 := by
    change caiFuFourRegularChordChild table z ![0,0,1,1] = _
    rw [h1]
    simp [z, d]
    field_simp [hd]
    ring
  have h2' : child ![1,1,0,0] = 0 := by
    change caiFuFourRegularChordChild table z ![1,1,0,0] = _
    rw [h2]
    simp [z, d]
    field_simp [hd]
    ring
  have h3' : child ![1,1,1,1] = -caiFuFourOuterDet table := by
    change caiFuFourRegularChordChild table z ![1,1,1,1] = _
    rw [h3]
    simp [z, d, caiFuFourOuterDet, hVac]
    field_simp [hd]
    ring
  have hdetOuter : caiFuFourOuterDet child =
      z * (caiFuFourOuterDet table) ^ 2 :=
    caiFuFourRegularChordChild_outerDet table z hVac heven
  have hdetInner : caiFuFourInnerDet child =
      z * (caiFuFourInnerDet table) ^ 2 :=
    caiFuFourRegularChordChild_innerDet table z heven
  dsimp only
  refine ⟨?_, h1', h2', ?_, ?_, ?_, ?_⟩
  · change child ![0,0,0,0] ≠ 0
    rw [h0']
    exact mul_ne_zero hOuter (inv_ne_zero hd)
  · change child ![1,1,1,1] ≠ 0
    rw [h3']
    exact neg_ne_zero.mpr hOuter
  · rw [hdetOuter]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd))
      (pow_ne_zero 2 hOuter)
  · rw [hdetOuter, hdetInner, ← mul_sub]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd))
      (sub_ne_zero.mpr hsq)
  · exact caiFuFourRegularChordChild_even table z heven

end SymPlGH.Bridge
