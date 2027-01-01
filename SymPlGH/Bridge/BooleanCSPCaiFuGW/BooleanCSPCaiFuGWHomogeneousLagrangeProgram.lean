module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWHomogeneousLagrange
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Bridge.Challenge.ChallengeFieldListSum
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Polynomial-time recovery of the diagonal oracle value

The oracle samples are ordered field triples containing the two opposite
diagonal weights and the raw answer. Both the indices and product lengths
come from the actual frames.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {d : ℕ}

/-- The first coordinate is the denominator of the finisher slope. -/
abbrev GuoWilliamsDiagonalCoordinates (P : Presentation d) := P.K × P.K

/-- A pair of diagonal weights with its uniform replacement answer. -/
abbrev GuoWilliamsDiagonalSample (P : Presentation d) :=
  GuoWilliamsDiagonalCoordinates P × P.K

/-- The bit encoding of `GuoWilliamsDiagonalCoordinates P`. -/
def guoWilliamsDiagonalCoordinatesEncoding (P : Presentation d) :
    BitEncoding (GuoWilliamsDiagonalCoordinates P) :=
  prodBitEncoding (valueBitEncoding P) (valueBitEncoding P)

/-- The bit encoding of `GuoWilliamsDiagonalSample P`. -/
def guoWilliamsDiagonalSampleEncoding (P : Presentation d) :
    BitEncoding (GuoWilliamsDiagonalSample P) :=
  prodBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P) (valueBitEncoding P)

/-- The bit encoding of `GuoWilliamsDiagonalCoordinates P × List (GuoWilliamsDiagonalSample P)`. -/
def guoWilliamsDiagonalReadoutEncoding (P : Presentation d) :
    BitEncoding (GuoWilliamsDiagonalCoordinates P × List (GuoWilliamsDiagonalSample P)) :=
  prodBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)
    (listBitEncoding (guoWilliamsDiagonalSampleEncoding P))

def diagonalCrossProgram (P : Presentation d) :
    Program (GuoWilliamsDiagonalCoordinates P × GuoWilliamsDiagonalCoordinates P) P.K
      (prodBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)
        (guoWilliamsDiagonalCoordinatesEncoding P))
      (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let left := projectFirst C C
  let right := projectSecond C C
  let leftDenom := (projectFirst V V).comp left
  let leftNumer := (projectSecond V V).comp left
  let rightDenom := (projectFirst V V).comp right
  let rightNumer := (projectSecond V V).comp right
  let mul := bitizedFieldMultiplicationProgram P
  exact (bitizedFieldSubtractionProgram P).comp
    ((mul.comp (leftNumer.fanout rightDenom)).fanout (mul.comp (leftDenom.fanout rightNumer)))

abbrev IndexedSample (P : Presentation d) := ℕ × GuoWilliamsDiagonalSample P

def indexedSampleEncoding (P : Presentation d) : BitEncoding (IndexedSample P) :=
  prodBitEncoding natBitEncoding (guoWilliamsDiagonalSampleEncoding P)

def indexedSampleCoordinates (P : Presentation d) :
    Program (IndexedSample P) (GuoWilliamsDiagonalCoordinates P)
      (indexedSampleEncoding P) (guoWilliamsDiagonalCoordinatesEncoding P) :=
  (projectFirst (guoWilliamsDiagonalCoordinatesEncoding P) (valueBitEncoding P)).comp
    (projectSecond natBitEncoding (guoWilliamsDiagonalSampleEncoding P))

def diagonalLagrangeFactorProgram (P : Presentation d) :
    Program ((GuoWilliamsDiagonalCoordinates P × IndexedSample P) × IndexedSample P) P.K
      (prodBitEncoding
        (prodBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P) (indexedSampleEncoding P))
        (indexedSampleEncoding P))
      (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let S := guoWilliamsDiagonalSampleEncoding P
  let I := indexedSampleEncoding P
  let context := projectFirst (prodBitEncoding C I) I
  let next := projectSecond (prodBitEncoding C I) I
  let target := (projectFirst C I).comp context
  let selected := (projectSecond C I).comp context
  let node := indexedSampleCoordinates P
  let selectedNode := node.comp selected
  let nextNode := node.comp next
  let same := equal.comp (((projectFirst natBitEncoding S).comp selected).fanout
    ((projectFirst natBitEncoding S).comp next))
  let cross := diagonalCrossProgram P
  let quotient := (bitizedFieldDivisionProgram P).comp
    ((cross.comp (target.fanout nextNode)).fanout (cross.comp (selectedNode.fanout nextNode)))
  let unit := constant (prodBitEncoding (prodBitEncoding C I) I) V 1
  exact (selectByBool V).comp (same.fanout (unit.fanout quotient))

private theorem diagonalLagrangeFactorProgram_run (P : Presentation d)
    (target : GuoWilliamsDiagonalCoordinates P) (sample next : IndexedSample P) :
    (diagonalLagrangeFactorProgram P).run ((target, sample), next) =
      if sample.1 = next.1 then 1 else
        (target.2 * next.2.1.1 - target.1 * next.2.1.2) /
          (sample.2.1.2 * next.2.1.1 - sample.2.1.1 * next.2.1.2) := by
  change (if decide (sample.1 = next.1) then (1 : P.K) else
    (target.2 * next.2.1.1 - target.1 * next.2.1.2) /
      (sample.2.1.2 * next.2.1.1 - sample.2.1.1 * next.2.1.2)) = _
  by_cases same : sample.1 = next.1 <;> simp only [same, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]

def diagonalLagrangeTermProgram (P : Presentation d) :
    Program ((GuoWilliamsDiagonalCoordinates P × List (IndexedSample P)) × IndexedSample P) P.K
      (prodBitEncoding
        (prodBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)
          (listBitEncoding (indexedSampleEncoding P)))
        (indexedSampleEncoding P))
      (valueBitEncoding P) := by
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let I := indexedSampleEncoding P
  let L := listBitEncoding I
  let context := projectFirst (prodBitEncoding C L) I
  let selected := projectSecond (prodBitEncoding C L) I
  let target := (projectFirst C L).comp context
  let row := (projectSecond C L).comp context
  let answer := ((projectSecond C (valueBitEncoding P)).comp
    (projectSecond natBitEncoding (guoWilliamsDiagonalSampleEncoding P))).comp selected
  let factors := (retainedWordRow (diagonalLagrangeFactorProgram P)).comp
    ((target.fanout selected).fanout row)
  exact (bitizedFieldMultiplicationProgram P).comp
    (answer.fanout ((bitizedFieldListProductProgram P).comp factors))

private theorem diagonalLagrangeTermProgram_run (P : Presentation d)
    (target : GuoWilliamsDiagonalCoordinates P) (rows : List (IndexedSample P)) (sample : IndexedSample P) :
    (diagonalLagrangeTermProgram P).run ((target, rows), sample) =
      sample.2.2 * (rows.map fun row =>
        if sample.1 = row.1 then (1 : P.K) else
          (target.2 * row.2.1.1 - target.1 * row.2.1.2) /
            (sample.2.1.2 * row.2.1.1 - sample.2.1.1 * row.2.1.2)).prod := by
  change (bitizedFieldMultiplicationProgram P).run (sample.2.2,
    (bitizedFieldListProductProgram P).run
      ((retainedWordRow (diagonalLagrangeFactorProgram P)).run ((target, sample), rows))) = _
  rw [bitizedFieldMultiplicationProgram_run, bitizedFieldListProductProgram_run, retainedWordRow_run]
  simp only [diagonalLagrangeFactorProgram_run]

/-- Recover a target value by the homogeneous determinant formula. -/
def guoWilliamsDiagonalReadoutProgram (P : Presentation d) :
    Program (GuoWilliamsDiagonalCoordinates P × List (GuoWilliamsDiagonalSample P)) P.K
      (guoWilliamsDiagonalReadoutEncoding P) (valueBitEncoding P) := by
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let S := guoWilliamsDiagonalSampleEncoding P
  let L := listBitEncoding S
  let target := projectFirst C L
  let numbered := (enumerateFramedList S).comp (projectSecond C L)
  let terms := (retainedWordRow (diagonalLagrangeTermProgram P)).comp
    ((target.fanout numbered).fanout numbered)
  exact (bitizedFieldListSumProgram P).comp terms

/-- The run is the determinant formula on an entire row of replacement answers. -/
theorem guoWilliamsDiagonalReadoutProgram_run_ofFn (P : Presentation d)
    {m : ℕ} (y x answer : Fin m → P.K) (u v : P.K) :
    (guoWilliamsDiagonalReadoutProgram P).run ((v, u), List.ofFn fun i => ((y i, x i), answer i)) =
      ∑ i : Fin m, answer i *
        ∏ j ∈ Finset.univ.erase i, (u * y j - v * x j) / (x i * y j - y i * x j) := by
  classical
  let samples : List (GuoWilliamsDiagonalSample P) := List.ofFn fun i => ((y i, x i), answer i)
  have enumerate : (enumerateFramedList (guoWilliamsDiagonalSampleEncoding P)).run samples =
      List.ofFn fun i : Fin m => (i.val, (y i, x i), answer i) := by
    simp [samples, List.mapIdx_eq_ofFn]
  change (bitizedFieldListSumProgram P).run ((retainedWordRow (diagonalLagrangeTermProgram P)).run
    (((v, u), (enumerateFramedList (guoWilliamsDiagonalSampleEncoding P)).run samples),
      (enumerateFramedList (guoWilliamsDiagonalSampleEncoding P)).run samples)) = _
  simp only [enumerate, bitizedFieldListSumProgram_run, retainedWordRow_run,
    List.map_ofFn, diagonalLagrangeTermProgram_run, Function.comp_apply, List.sum_ofFn, List.prod_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let factor (j : Fin m) :=
    if i.val = j.val then (1 : P.K) else
      (u * y j - v * x j) / (x i * y j - y i * x j)
  change (∏ j : Fin m, factor j) = _
  have own : factor i = 1 := by simp [factor]
  rw [← Finset.prod_erase (Finset.univ : Finset (Fin m)) own]
  apply Finset.prod_congr rfl
  intro j hj
  have ne : i.val ≠ j.val := fun equal =>
    (Finset.mem_erase.mp hj).1 (Fin.ext equal).symm
  simp [factor, ne]

/-- Correctness on the exact replacement answers of a homogeneous
diagonal partition function, including both target axes. -/
theorem guoWilliamsDiagonalReadoutProgram_correct (P : Presentation d)
    {n : ℕ} (coefficient : Fin (n + 1) → P.K)
    (y x : Fin (n + 1) → P.K) (nonzero : ∀ i, y i ≠ 0)
    (distinct : Function.Injective (fun i => x i / y i)) (u v : P.K) :
    (guoWilliamsDiagonalReadoutProgram P).run
        ((v, u), List.ofFn fun i => ((y i, x i),
          guoWilliamsDiagonalHomogeneousValue coefficient (x i) (y i))) =
      guoWilliamsDiagonalHomogeneousValue coefficient u v := by
  rw [guoWilliamsDiagonalReadoutProgram_run_ofFn]
  exact (guoWilliamsDiagonalHomogeneousValue_eq_lagrange coefficient x y nonzero distinct u v).symm

end

end SymPlGH.Bridge
