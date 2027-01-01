module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedPortDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54ZeroSideMatrix

/-!
# Ordered physical three-copy chain for Cai–Fu Lemma 5.4

Two selected-port diagonal actions dress the middle four-port
boundary. The checked planar quaternary pair is then used twice.
All four exposed ports retain their original right-shore order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The two diagonal actions on the paper's second and fourth
variables, in physical application order. -/
def caiFuLemma54DressedTable
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (bits : Fin 4 → Fin 2) : K :=
  (if bits 3 = 0 then 1 else v) *
    ((if bits 1 = 0 then 1 else u) * table bits)

/-- Matrix-order numeric value of the ordered three-copy chain. -/
def caiFuLemma54TripleTable
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (bits : Fin 4 → Fin 2) : K :=
  ∑ y1 : Fin 2, ∑ y2 : Fin 2,
    (∑ x4 : Fin 2, ∑ x3 : Fin 2,
      table ![bits 0,bits 1,x3,x4] *
        caiFuLemma54DressedTable table u v ![x4,x3,y2,y1]) *
      table ![y1,y2,bits 2,bits 3]

/-- Literal actual dressing of the middle copy. -/
def caiFuLemma54DressedPhysical
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (diagU diagV : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuActualRightDiagonalAt caps 3 3
    (caiFuActualRightDiagonalAt caps 3 1 source diagU) diagV

/-- The dressed physical boundary has the values of the dressed table. -/
theorem caiFuLemma54DressedPhysical_value
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (diagU diagV : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (u v : K)
    (hU : ∀ a b : Fin 2,
      diagU.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else u) else 0)
    (hV : ∀ a b : Fin 2,
      diagV.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else v) else 0)
    (bits : Fin 4 → Fin 2) :
    (caiFuLemma54DressedPhysical caps source diagU diagV).sourceValue bits =
      caiFuLemma54DressedTable source.sourceValue u v bits := by
  rw [caiFuLemma54DressedPhysical,
    caiFuActualRightDiagonalAt_value caps 3 3 _ diagV v hV,
    caiFuActualRightDiagonalAt_value caps 3 1 source diagU u hU]
  rfl

/-- The actual all-right four-port triple chain with two neutral
left equality joins at each of its two stages. -/
def caiFuLemma54TriplePhysical
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (diagU diagV : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  let middle := caiFuLemma54DressedPhysical caps source diagU diagV
  let firstTwo := caiFuLemma46QuaternaryPair source
    (caiFuFourRotateTwo middle) (caps.cap false) (caps.cap false)
  caiFuLemma46QuaternaryPair firstTwo
    (caiFuFourRotateTwo source) (caps.cap false) (caps.cap false)

/-- With diagonals `diag(1, u)` and `diag(1, v)`, the physical triple gadget has the Lemma 5.4
    triple table of the source at `u` and `v` as its value. -/
theorem caiFuLemma54TriplePhysical_value
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (diagU diagV : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (u v : K)
    (hU : ∀ a b : Fin 2,
      diagU.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else u) else 0)
    (hV : ∀ a b : Fin 2,
      diagV.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else v) else 0)
    (bits : Fin 4 → Fin 2) :
    (caiFuLemma54TriplePhysical caps source diagU diagV).sourceValue bits =
      caiFuLemma54TripleTable source.sourceValue u v bits := by
  have hwire (a b : Fin 2) :
      (caps.cap false).sourceValue ![a,b] =
        if a = b then 1 else 0 := by
    simpa using congrFun (caps.value false) ![a,b]
  unfold caiFuLemma54TriplePhysical caiFuLemma54TripleTable
  rw [caiFuLemma46QuaternaryPair_copyValue _ _ _ _ hwire hwire]
  simp_rw [caiFuFourRotateTwo_value]
  simp_rw [caiFuLemma46QuaternaryPair_copyValue _ _ _ _ hwire hwire]
  simp_rw [caiFuFourRotateTwo_value]
  simp_rw [caiFuLemma54DressedPhysical_value caps source diagU diagV u v hU hV]
  rfl

/-- With even parity, the outer block of the literal three-copy
tensor is the ordered product of its three outer blocks. -/
theorem caiFuLemma54TripleTable_outerBlock
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    caiFuFourOuterBlock (caiFuLemma54TripleTable table u v) =
      caiFuFourOuterBlock table *
        caiFuFourOuterBlock (caiFuLemma54DressedTable table u v) *
        caiFuFourOuterBlock table := by
  have h0001 : table ![0,0,0,1] = 0 := heven _ (by decide)
  have h0010 : table ![0,0,1,0] = 0 := heven _ (by decide)
  have h0100 : table ![0,1,0,0] = 0 := heven _ (by decide)
  have h1000 : table ![1,0,0,0] = 0 := heven _ (by decide)
  have h0111 : table ![0,1,1,1] = 0 := heven _ (by decide)
  have h1011 : table ![1,0,1,1] = 0 := heven _ (by decide)
  have h1101 : table ![1,1,0,1] = 0 := heven _ (by decide)
  have h1110 : table ![1,1,1,0] = 0 := heven _ (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp_rw [Matrix.mul_apply]
  all_goals simp [caiFuFourOuterBlock, caiFuLemma54TripleTable,
    caiFuLemma54DressedTable, Fin.sum_univ_two,
    h0001, h0010, h0100, h1000, h0111, h1011, h1101, h1110]

/-- The same exact ordered product identity holds in the inner
parity sector. -/
theorem caiFuLemma54TripleTable_innerBlock
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    caiFuFourInnerBlock (caiFuLemma54TripleTable table u v) =
      caiFuFourInnerBlock table *
        caiFuFourInnerBlock (caiFuLemma54DressedTable table u v) *
        caiFuFourInnerBlock table := by
  have h0001 : table ![0,0,0,1] = 0 := heven _ (by decide)
  have h0010 : table ![0,0,1,0] = 0 := heven _ (by decide)
  have h0100 : table ![0,1,0,0] = 0 := heven _ (by decide)
  have h1000 : table ![1,0,0,0] = 0 := heven _ (by decide)
  have h0111 : table ![0,1,1,1] = 0 := heven _ (by decide)
  have h1011 : table ![1,0,1,1] = 0 := heven _ (by decide)
  have h1101 : table ![1,1,0,1] = 0 := heven _ (by decide)
  have h1110 : table ![1,1,1,0] = 0 := heven _ (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp_rw [Matrix.mul_apply]
  all_goals simp [caiFuFourInnerBlock, caiFuLemma54TripleTable,
    caiFuLemma54DressedTable, Fin.sum_univ_two,
    h0001, h0010, h0100, h1000, h0111, h1011, h1101, h1110]

/-- The literal three-copy table realizes the paper's cleared
outer block in the `b=0` branch. -/
theorem caiFuLemma54TripleTable_zeroB_outer
    [CharZero K]
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (hB : table ![0,0,1,1] = 0)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hd : table ![1,1,1,1] ≠ 0) :
    let d := table ![1,1,1,1]
    let u := d⁻¹
    let v := -(2 : K) * d⁻¹
    caiFuFourOuterBlock (caiFuLemma54TripleTable table u v) =
      !![1, 0; 0, -(2 : K) * d] := by
  let c := table ![1,1,0,0]
  let d := table ![1,1,1,1]
  let u := d⁻¹
  let v := -(2 : K) * d⁻¹
  have hOuter : caiFuFourOuterBlock table =
      caiFuLemma54OuterZeroB c d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourOuterBlock, caiFuLemma54OuterZeroB,
        c, d, hVac, hB]
  have hMiddle : caiFuFourOuterBlock
      (caiFuLemma54DressedTable table u v) =
      caiFuLemma54OuterZeroBWeighted c d u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourOuterBlock, caiFuLemma54OuterZeroBWeighted,
        caiFuLemma54DressedTable, c, d, hVac, hB]
    all_goals ring
  dsimp only
  rw [caiFuLemma54TripleTable_outerBlock table u v heven,
    hOuter, hMiddle]
  exact caiFuLemma54ZeroB_outerTriple c d hd

/-- In both parity sectors the physical three-copy value has the
exact matrix products of Lemma 5.4(A). -/
theorem caiFuLemma54TripleTable_innerDet
    (table : (Fin 4 → Fin 2) → K)
    (u v : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    caiFuFourInnerDet (caiFuLemma54TripleTable table u v) =
      (caiFuFourInnerDet table) ^ 3 * (u * v) := by
  let α := table ![0,1,1,0]
  let β := table ![0,1,0,1]
  let γ := table ![1,0,1,0]
  let δ := table ![1,0,0,1]
  have hB : caiFuFourInnerBlock table =
      caiFuLemma54InnerBlock α β γ δ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourInnerBlock, caiFuLemma54InnerBlock,
        α, β, γ, δ]
  have hMiddle : caiFuFourInnerBlock
      (caiFuLemma54DressedTable table u v) =
      caiFuLemma54InnerWeighted α β γ δ u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caiFuFourInnerBlock, caiFuLemma54InnerWeighted,
        caiFuLemma54DressedTable, α, β, γ, δ]
    all_goals ring
  have hdet (t : (Fin 4 → Fin 2) → K) :
      (caiFuFourInnerBlock t).det = caiFuFourInnerDet t := by
    rw [Matrix.det_fin_two]
    rfl
  calc
    caiFuFourInnerDet (caiFuLemma54TripleTable table u v) =
        (caiFuFourInnerBlock (caiFuLemma54TripleTable table u v)).det :=
      (hdet _).symm
    _ = (caiFuLemma54InnerBlock α β γ δ *
          caiFuLemma54InnerWeighted α β γ δ u v *
          caiFuLemma54InnerBlock α β γ δ).det := by
      rw [caiFuLemma54TripleTable_innerBlock table u v heven,
        hB, hMiddle]
    _ = (α * δ - β * γ) ^ 3 * (u * v) :=
      caiFuLemma54_innerTriple_det α β γ δ u v
    _ = _ := by rfl

private theorem lemma54_hamming_four (bits : Fin 4 → Fin 2) :
    booleanHammingWeight bits =
      (bits 0).val + (bits 1).val + (bits 2).val + (bits 3).val := by
  simp [booleanHammingWeight, Fin.sum_univ_succ]
  omega

/-- Each summand of the three-copy chain is zero on an odd external
assignment, because at least one of its three original table factors
has odd support. -/
theorem caiFuLemma54TripleTable_even
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0) :
    ∀ bits, booleanHammingWeight bits % 2 = 1 →
      caiFuLemma54TripleTable table u v bits = 0 := by
  intro bits hodd
  unfold caiFuLemma54TripleTable
  apply Finset.sum_eq_zero
  intro y1 _
  apply Finset.sum_eq_zero
  intro y2 _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro x4 _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro x3 _
  have hF := lemma54_hamming_four ![bits 0,bits 1,x3,x4]
  have hH := lemma54_hamming_four ![x4,x3,y2,y1]
  have hG := lemma54_hamming_four ![y1,y2,bits 2,bits 3]
  have hOut := lemma54_hamming_four bits
  have hor :
      booleanHammingWeight ![bits 0,bits 1,x3,x4] % 2 = 1 ∨
      booleanHammingWeight ![x4,x3,y2,y1] % 2 = 1 ∨
      booleanHammingWeight ![y1,y2,bits 2,bits 3] % 2 = 1 := by
    simp at hF hH hG
    omega
  rcases hor with hfirst | hmiddle | hlast
  · rw [heven _ hfirst]
    simp
  · rw [caiFuLemma54DressedTable, heven _ hmiddle]
    simp
  · rw [heven _ hlast]
    simp

end

end SymPlGH.Bridge
