module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54TriplePaidQuery

/-!
# Cai–Fu Lemma 5.4, the generic outer matrix branch

For `bc ≠ 2d`, the paper chooses `u = (d-bc)⁻¹` and
`v = (bc-2d)⁻¹`. The ordered three-copy outer block has vacuum one,
upper-right entry zero, and determinant `(d-bc)^3 uv`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {K : Type} [Field K]

/-- The matrix `[[1, b], [c, d]]`. -/
def caiFuLemma54OuterGeneral (b c d : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, b; c, d]

/-- The matrix `[[1, b v], [c u, d u v]]`. -/
def caiFuLemma54OuterGeneralWeighted (b c d u v : K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![1, b * v; c * u, d * u * v]

/-- Literal first-row formulas in equation (5.40). -/
theorem caiFuLemma54OuterGeneral_firstRow
    (b c d u v : K) :
    let triple := caiFuLemma54OuterGeneral b c d *
      caiFuLemma54OuterGeneralWeighted b c d u v *
      caiFuLemma54OuterGeneral b c d
    triple 0 0 = 1 + b * c * (u + v + d * u * v) ∧
      triple 0 1 = b * (1 + b * c * u + d * v * (1 + d * u)) := by
  constructor
  · simp_rw [Matrix.mul_apply]
    simp [caiFuLemma54OuterGeneral,
      caiFuLemma54OuterGeneralWeighted, Fin.sum_univ_two]
    ring
  · simp_rw [Matrix.mul_apply]
    simp [caiFuLemma54OuterGeneral,
      caiFuLemma54OuterGeneralWeighted, Fin.sum_univ_two]
    ring

/-- Both determinants in the three-copy chain are cubes of the
original determinant times the product of the diagonal weights. -/
theorem caiFuLemma54OuterGeneral_tripleDet
    (b c d u v : K) :
    (caiFuLemma54OuterGeneral b c d *
      caiFuLemma54OuterGeneralWeighted b c d u v *
      caiFuLemma54OuterGeneral b c d).det =
      (d - b * c) ^ 3 * (u * v) := by
  rw [Matrix.det_mul, Matrix.det_mul]
  simp [caiFuLemma54OuterGeneral,
    caiFuLemma54OuterGeneralWeighted, Matrix.det_fin_two_of]
  ring

/-- The paper's generic `bc ≠ 2d` weights make the two first-row
brackets vanish exactly. -/
theorem caiFuLemma54GenericWeights_clear
    (b c d : K)
    (hDelta : d - b * c ≠ 0)
    (hDenom : b * c - 2 * d ≠ 0) :
    let u := (d - b * c)⁻¹
    let v := (b * c - 2 * d)⁻¹
    u + v + d * u * v = 0 ∧
      1 + b * c * u + d * v * (1 + d * u) = 0 := by
  let delta := d - b * c
  let t := b * c - 2 * d
  let u := delta⁻¹
  let v := t⁻¹
  have hdelta : delta ≠ 0 := hDelta
  have ht : t ≠ 0 := hDenom
  have hdeltaCancel : delta * delta⁻¹ = 1 := mul_inv_cancel₀ hdelta
  have htCancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  constructor
  · have hprod : delta * t * (u + v + d * u * v) = 0 := by
      calc
        _ = t * (delta * delta⁻¹) +
              delta * (t * t⁻¹) +
              d * (delta * delta⁻¹) * (t * t⁻¹) := by
                dsimp [u, v]
                ring
        _ = 0 := by
          rw [hdeltaCancel, htCancel]
          dsimp [delta, t]
          ring
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hdelta ht)
  · have hprod : delta * t *
        (1 + b * c * u + d * v * (1 + d * u)) = 0 := by
      calc
        _ = delta * t + b * c * t * (delta * delta⁻¹) +
              d * delta * (t * t⁻¹) +
              d ^ 2 * (delta * delta⁻¹) * (t * t⁻¹) := by
                dsimp [u, v]
                ring
        _ = 0 := by
          rw [hdeltaCancel, htCancel]
          dsimp [delta, t]
          ring
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hdelta ht)

/-- The chosen generic triple has a unit vacuum and a zero
upper-right outer entry, with a nonzero outer determinant whenever
the source outer determinant is nonzero. -/
theorem caiFuLemma54OuterGeneral_clear
    (b c d : K)
    (hDelta : d - b * c ≠ 0)
    (hDenom : b * c - 2 * d ≠ 0) :
    let u := (d - b * c)⁻¹
    let v := (b * c - 2 * d)⁻¹
    let triple := caiFuLemma54OuterGeneral b c d *
      caiFuLemma54OuterGeneralWeighted b c d u v *
      caiFuLemma54OuterGeneral b c d
    triple 0 0 = 1 ∧ triple 0 1 = 0 ∧ triple.det ≠ 0 := by
  let u := (d - b * c)⁻¹
  let v := (b * c - 2 * d)⁻¹
  obtain ⟨hsum, hbracket⟩ :=
    caiFuLemma54GenericWeights_clear b c d hDelta hDenom
  obtain ⟨h00, h01⟩ := caiFuLemma54OuterGeneral_firstRow b c d u v
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [h00, hsum]
    ring
  · rw [h01, hbracket]
    ring
  · rw [caiFuLemma54OuterGeneral_tripleDet]
    exact mul_ne_zero (pow_ne_zero 3 hDelta)
      (mul_ne_zero (inv_ne_zero hDelta) (inv_ne_zero hDenom))

/-- The generic `bc ≠ 2d` branch is a paid one-query reduction from
the original actual palette. Its output has vacuum one, vanishing
upper-right outer entry, nonzero top and opposite nonzero
determinants. The other outer off-diagonal entry may remain nonzero;
the zero-side Lemma 5.4 branch can be applied again to clear it. -/
theorem caiFuLemma54Generic_paidUpperClear
    (Q : Presentation 2)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (caps : ActualEqualityCaps Q.palette)
    (resources : CaiFuLemma53InterpolationResources Q)
    (hVac : source.sourceValue ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      source.sourceValue bits = 0)
    (hOuter : caiFuFourOuterDet source.sourceValue ≠ 0)
    (hInner : caiFuFourInnerDet source.sourceValue =
      -caiFuFourOuterDet source.sourceValue)
    (hDenom : source.sourceValue ![0,0,1,1] *
      source.sourceValue ![1,1,0,0] -
        2 * source.sourceValue ![1,1,1,1] ≠ 0) :
    let b := source.sourceValue ![0,0,1,1]
    let c := source.sourceValue ![1,1,0,0]
    let d := source.sourceValue ![1,1,1,1]
    let u := (d - b * c)⁻¹
    let v := (b * c - 2 * d)⁻¹
    let child := caiFuLemma54TripleTable source.sourceValue u v
    let childSig := caiFuFourTableSignature child
    child ![0,0,0,0] = 1 ∧
      child ![0,0,1,1] = 0 ∧
      child ![1,1,1,1] ≠ 0 ∧
      caiFuFourOuterDet child = -caiFuFourInnerDet child ∧
      caiFuFourOuterDet child ≠ 0 ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 → child bits = 0) ∧
      Nonempty (StructuredFiniteQuery
        (planeInputBitEncoding
          (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
            [guoWilliamsMarkedDiagonalSignature 1 v]).extend [] [childSig]))
        (planeInputBitEncoding Q)
        (valueBitEncoding Q) (valueBitEncoding Q)
        (planarHolantTarget
          (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
            [guoWilliamsMarkedDiagonalSignature 1 v]).extend [] [childSig]))
        (planarHolantTarget Q)) := by
  let table := source.sourceValue
  let b := table ![0,0,1,1]
  let c := table ![1,1,0,0]
  let d := table ![1,1,1,1]
  let delta := d - b * c
  let u := delta⁻¹
  let v := (b * c - 2 * d)⁻¹
  let child := caiFuLemma54TripleTable table u v
  have hVacTable : table ![0,0,0,0] = 1 := hVac
  have hDeltaEq : caiFuFourOuterDet table = delta := by
    simp [caiFuFourOuterDet, delta, b, c, d, hVacTable]
  have hDelta : delta ≠ 0 := by
    rw [← hDeltaEq]
    exact hOuter
  have hA : caiFuFourOuterBlock table =
      caiFuLemma54OuterGeneral b c d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourOuterBlock, caiFuLemma54OuterGeneral,
        b, c, d, hVacTable]
  have hM : caiFuFourOuterBlock
      (caiFuLemma54DressedTable table u v) =
      caiFuLemma54OuterGeneralWeighted b c d u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourOuterBlock,
        caiFuLemma54OuterGeneralWeighted,
        caiFuLemma54DressedTable, b, c, d, hVacTable]
    all_goals ring
  have hBlock : caiFuFourOuterBlock child =
      caiFuLemma54OuterGeneral b c d *
        caiFuLemma54OuterGeneralWeighted b c d u v *
        caiFuLemma54OuterGeneral b c d := by
    rw [caiFuLemma54TripleTable_outerBlock table u v heven,
      hA, hM]
  obtain ⟨h00Block, h01Block, hdetBlock⟩ :=
    caiFuLemma54OuterGeneral_clear b c d hDelta hDenom
  have h00 : child ![0,0,0,0] = 1 := by
    have h := congrFun (congrFun hBlock 0) 0
    change child ![0,0,0,0] = _ at h
    exact h.trans h00Block
  have h01 : child ![0,0,1,1] = 0 := by
    have h := congrFun (congrFun hBlock 0) 1
    change child ![0,0,1,1] = _ at h
    exact h.trans h01Block
  have hdetOuter (t : (Fin 4 → Fin 2) → Q.K) :
      (caiFuFourOuterBlock t).det = caiFuFourOuterDet t := by
    rw [Matrix.det_fin_two]
    rfl
  have houterValue : caiFuFourOuterDet child = delta ^ 3 * (u * v) := by
    calc
      caiFuFourOuterDet child = (caiFuFourOuterBlock child).det :=
        (hdetOuter child).symm
      _ = (caiFuLemma54OuterGeneral b c d *
            caiFuLemma54OuterGeneralWeighted b c d u v *
            caiFuLemma54OuterGeneral b c d).det := by rw [hBlock]
      _ = delta ^ 3 * (u * v) :=
        caiFuLemma54OuterGeneral_tripleDet b c d u v
  have houterNonzero : caiFuFourOuterDet child ≠ 0 := by
    rw [houterValue]
    exact mul_ne_zero (pow_ne_zero 3 hDelta)
      (mul_ne_zero (inv_ne_zero hDelta) (inv_ne_zero hDenom))
  have hinnerValue : caiFuFourInnerDet child =
      (-delta) ^ 3 * (u * v) := by
    rw [caiFuLemma54TripleTable_innerDet table u v heven,
      hInner, hDeltaEq]
  have htop : child ![1,1,1,1] ≠ 0 := by
    intro h
    apply houterNonzero
    simp [caiFuFourOuterDet, h00, h01, h]
  dsimp only
  refine ⟨h00, h01, htop, ?_, houterNonzero, ?_, ?_⟩
  · rw [houterValue, hinnerValue]
    ring
  · exact caiFuLemma54TripleTable_even table u v heven
  · exact cai_fu_lemma54_triple_paid_finite_query Q source caps resources u v

/-- In the exceptional equation `bc=2d`, the original number field
already contains useful weights: `u=1/d`, `v=-3/(2d)`. They clear
the upper-right entry and give vacuum `-3`, which can be paid during
normalization. No square-root extension is needed. -/
theorem caiFuLemma54ExceptionalWeights_clear
    [CharZero K]
    (b c d : K) (hd : d ≠ 0) (hbc : b * c = 2 * d) :
    let u := d⁻¹
    let v := -(3 : K) * ((2 : K) * d)⁻¹
    let triple := caiFuLemma54OuterGeneral b c d *
      caiFuLemma54OuterGeneralWeighted b c d u v *
      caiFuLemma54OuterGeneral b c d
    triple 0 0 = -(3 : K) ∧ triple 0 1 = 0 ∧
      triple.det ≠ 0 := by
  let u := d⁻¹
  let v := -(3 : K) * ((2 : K) * d)⁻¹
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h2d : (2 : K) * d ≠ 0 := mul_ne_zero h2 hd
  have hdelta : d - b * c ≠ 0 := by
    rw [hbc]
    convert neg_ne_zero.mpr hd using 1
    ring
  have hsum : u + v + d * u * v = -(2 : K) * d⁻¹ := by
    dsimp [u, v]
    field_simp [hd, h2d]
    ring
  have hbracket : 1 + b * c * u + d * v * (1 + d * u) = 0 := by
    rw [hbc]
    dsimp [u, v]
    field_simp [hd, h2d]
    ring
  obtain ⟨h00,h01⟩ := caiFuLemma54OuterGeneral_firstRow b c d u v
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [h00, hsum, hbc]
    field_simp [hd]
    ring
  · rw [h01, hbracket]
    ring
  · rw [caiFuLemma54OuterGeneral_tripleDet]
    exact mul_ne_zero (pow_ne_zero 3 hdelta)
      (mul_ne_zero (inv_ne_zero hd)
        (mul_ne_zero (neg_ne_zero.mpr h3) (inv_ne_zero h2d)))

/-- The `bc=2d` branch uses only scalar operations in the original
field. The actual triple child has vacuum `-3`; the paid query names
its vacuum-one normalization, charging `-3` for every occurrence. -/
theorem caiFuLemma54Exceptional_paidNormalizedUpperClear
    (Q : Presentation 2)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (caps : ActualEqualityCaps Q.palette)
    (resources : CaiFuLemma53InterpolationResources Q)
    (hVac : source.sourceValue ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      source.sourceValue bits = 0)
    (hOuter : caiFuFourOuterDet source.sourceValue ≠ 0)
    (hInner : caiFuFourInnerDet source.sourceValue =
      -caiFuFourOuterDet source.sourceValue)
    (hbc : source.sourceValue ![0,0,1,1] *
      source.sourceValue ![1,1,0,0] =
        2 * source.sourceValue ![1,1,1,1]) :
    let d := source.sourceValue ![1,1,1,1]
    let u := d⁻¹
    let v := -(3 : Q.K) * ((2 : Q.K) * d)⁻¹
    let child := caiFuLemma54TripleTable source.sourceValue u v
    let normalized := caiFuFourNormalizeVacuum child
    let childSig := caiFuFourTableSignature normalized
    child ![0,0,0,0] = -(3 : Q.K) ∧
      normalized ![0,0,0,0] = 1 ∧
      normalized ![0,0,1,1] = 0 ∧
      normalized ![1,1,1,1] ≠ 0 ∧
      caiFuFourOuterDet normalized =
        -caiFuFourInnerDet normalized ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0) ∧
      Nonempty (StructuredFiniteQuery
        (planeInputBitEncoding
          (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
            [guoWilliamsMarkedDiagonalSignature 1 v]).extend [] [childSig]))
        (planeInputBitEncoding Q)
        (valueBitEncoding Q) (valueBitEncoding Q)
        (planarHolantTarget
          (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
            [guoWilliamsMarkedDiagonalSignature 1 v]).extend [] [childSig]))
        (planarHolantTarget Q)) := by
  letI : CharZero Q.K := Algebra.charZero_of_charZero ℚ Q.K
  let table := source.sourceValue
  let b := table ![0,0,1,1]
  let c := table ![1,1,0,0]
  let d := table ![1,1,1,1]
  let u := d⁻¹
  let v := -(3 : Q.K) * ((2 : Q.K) * d)⁻¹
  let child := caiFuLemma54TripleTable table u v
  let normalized := caiFuFourNormalizeVacuum child
  have hVacTable : table ![0,0,0,0] = 1 := hVac
  have hDeltaEq : caiFuFourOuterDet table = d - b * c := by
    simp [caiFuFourOuterDet, b, c, d, hVacTable]
  have hbcTable : b * c = 2 * d := hbc
  have hd : d ≠ 0 := by
    intro h
    apply hOuter
    rw [hDeltaEq, hbcTable, h]
    ring
  have hA : caiFuFourOuterBlock table =
      caiFuLemma54OuterGeneral b c d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourOuterBlock, caiFuLemma54OuterGeneral,
        b, c, d, hVacTable]
  have hM : caiFuFourOuterBlock
      (caiFuLemma54DressedTable table u v) =
      caiFuLemma54OuterGeneralWeighted b c d u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourOuterBlock,
        caiFuLemma54OuterGeneralWeighted,
        caiFuLemma54DressedTable, b, c, d, hVacTable]
    all_goals ring
  have hBlock : caiFuFourOuterBlock child =
      caiFuLemma54OuterGeneral b c d *
        caiFuLemma54OuterGeneralWeighted b c d u v *
        caiFuLemma54OuterGeneral b c d := by
    rw [caiFuLemma54TripleTable_outerBlock table u v heven,
      hA, hM]
  obtain ⟨h00Block, h01Block, hdetBlock⟩ :=
    caiFuLemma54ExceptionalWeights_clear b c d hd hbc
  have h00 : child ![0,0,0,0] = -(3 : Q.K) := by
    have h := congrFun (congrFun hBlock 0) 0
    change child ![0,0,0,0] = _ at h
    exact h.trans h00Block
  have h01 : child ![0,0,1,1] = 0 := by
    have h := congrFun (congrFun hBlock 0) 1
    change child ![0,0,1,1] = _ at h
    exact h.trans h01Block
  have hdetOuter (t : (Fin 4 → Fin 2) → Q.K) :
      (caiFuFourOuterBlock t).det = caiFuFourOuterDet t := by
    rw [Matrix.det_fin_two]
    rfl
  have houterValue : caiFuFourOuterDet child =
      (d - b * c) ^ 3 * (u * v) := by
    calc
      caiFuFourOuterDet child = (caiFuFourOuterBlock child).det :=
        (hdetOuter child).symm
      _ = (caiFuLemma54OuterGeneral b c d *
            caiFuLemma54OuterGeneralWeighted b c d u v *
            caiFuLemma54OuterGeneral b c d).det := by rw [hBlock]
      _ = (d - b * c) ^ 3 * (u * v) :=
        caiFuLemma54OuterGeneral_tripleDet b c d u v
  have hOuterChild : caiFuFourOuterDet child ≠ 0 := by
    exact (hdetOuter child).symm ▸ (hBlock ▸ hdetBlock)
  have hInnerValue : caiFuFourInnerDet child =
      (-(d - b * c)) ^ 3 * (u * v) := by
    rw [caiFuLemma54TripleTable_innerDet table u v heven,
      hInner, hDeltaEq]
  have h3 : (3 : Q.K) ≠ 0 := by norm_num
  have hChildVac : child ![0,0,0,0] ≠ 0 := by
    rw [h00]
    exact neg_ne_zero.mpr h3
  have htop : child ![1,1,1,1] ≠ 0 := by
    intro h
    apply hOuterChild
    simp [caiFuFourOuterDet, h01, h]
  have hnormVac : normalized ![0,0,0,0] = 1 := by
    simp [normalized, caiFuFourNormalizeVacuum,
      inv_mul_cancel₀ hChildVac]
  have hnorm01 : normalized ![0,0,1,1] = 0 := by
    simp [normalized, caiFuFourNormalizeVacuum, h01]
  have hnormTop : normalized ![1,1,1,1] ≠ 0 := by
    exact mul_ne_zero (inv_ne_zero hChildVac) htop
  have hnormOuter : caiFuFourOuterDet normalized ≠ 0 := by
    rw [caiFuFourNormalizeVacuum_outerDet]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hChildVac))
      hOuterChild
  dsimp only
  refine ⟨h00, hnormVac, hnorm01, hnormTop, ?_, hnormOuter, ?_, ?_⟩
  · rw [caiFuFourNormalizeVacuum_outerDet,
      caiFuFourNormalizeVacuum_innerDet, houterValue, hInnerValue]
    ring
  · intro bits hodd
    have hzero : child bits = 0 :=
      caiFuLemma54TripleTable_even table u v heven bits hodd
    change (child ![0,0,0,0])⁻¹ * child bits = 0
    rw [hzero, mul_zero]
  · exact cai_fu_lemma54_triple_normalized_paid_finite_query
      Q source caps resources u v hChildVac

end SymPlGH.Bridge
