module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57RightCopyFour
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RegularOuterAlgebra

/-!
# The sparse crossed equality case of Cai–Fu Theorem 5.7

The unmarked two-copy contraction squares the outer endpoints.
When the product of the crossed coefficients vanishes, all mixed
entries vanish. A second contraction gives unit right EQ₄ if the
original top coefficient is a fourth root of one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

private def unmarkedFourPair
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuLemma46QuaternaryPair source
    ((source.rotateN 2).relabelColour (caiFuAllNegative_rotateWord 2 4)) wire wire

private theorem unmarkedFourPair_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (word : Fin 4 → Fin 2) :
    (unmarkedFourPair source wire).sourceValue word =
      caiFuFourRegularChordChild source.sourceValue 1 word := by
  unfold unmarkedFourPair
  rw [caiFuLemma46QuaternaryPair_copyValue _ _ wire wire wireValue wireValue]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
  have rotate (a b : Fin 2) : rotateAssignmentN 2 ![word 2,word 3,b,a] = ![b,a,word 2,word 3] := by
    funext j
    fin_cases j <;> rfl
  simp_rw [rotate]
  unfold caiFuFourRegularChordChild
  simp only [ite_self, mul_one]
  exact Finset.sum_comm

private def weightedCopyFour (d : K) (word : Fin 4 → Fin 2) : K :=
  if word = (fun _ => 0) then 1 else if word = (fun _ => 1) then d else 0

private theorem weightedCopyFour_one :
    weightedCopyFour (1 : K) = (caiFuCopySignature (F := K) 4).table := by
  funext word
  by_cases zero : word = (fun _ => 0)
  · have different : (fun _ : Fin 4 => (0 : Fin 2)) ≠ (fun _ => 1) := by decide
    simp [weightedCopyFour, caiFuCopySignature, zero, different]
  · simp [weightedCopyFour, caiFuCopySignature, zero]

private theorem allFourWords_even_cases : ∀ word : Fin 4 → Fin 2,
    booleanHammingWeight word % 2 = 1 ∨
      word = ![0,0,0,0] ∨ word = ![0,0,1,1] ∨ word = ![0,1,0,1] ∨ word = ![0,1,1,0] ∨
      word = ![1,0,0,1] ∨ word = ![1,0,1,0] ∨ word = ![1,1,0,0] ∨ word = ![1,1,1,1] := by
  decide

private theorem weightedCopyFour_odd (d : K) (word : Fin 4 → Fin 2)
    (odd : booleanHammingWeight word % 2 = 1) : weightedCopyFour d word = 0 := by
  have different := (by decide : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w % 2 = 1 →
    w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 1)) word odd
  simp [weightedCopyFour, different.1, different.2]

private theorem unmarkedFourPair_weightedCopy
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = 0)
    (h0110 : source.sourceValue ![0,1,1,0] = 0)
    (h1001 : source.sourceValue ![1,0,0,1] = 0)
    (h1100 : source.sourceValue ![1,1,0,0] = 0)
    (cross : source.sourceValue ![0,1,0,1] * source.sourceValue ![1,0,1,0] = 0) :
    (unmarkedFourPair source wire).sourceValue =
      weightedCopyFour (source.sourceValue ![1,1,1,1] ^ 2) := by
  let t := source.sourceValue
  let d := t ![1,1,1,1]
  obtain ⟨r0, rb, rc, rd⟩ := caiFuFourRegularChordChild_outerEntries t 1 h0000 even
  obtain ⟨rA, rB, rG, rD⟩ := caiFuFourRegularChordChild_innerEntries t 1 even
  have gCross : t ![1,0,1,0] * t ![0,1,0,1] = 0 := (mul_comm _ _).trans cross
  simp only [t, one_mul, h0011, h1100, zero_mul, mul_zero, add_zero, zero_add] at r0 rb rc rd
  simp only [t, one_mul, h0110, h1001, zero_mul, mul_zero, add_zero, cross, gCross] at rA rB rG rD
  let zeroWord := (fun _ : Fin 4 => (0 : Fin 2))
  let oneWord := (fun _ : Fin 4 => (1 : Fin 2))
  have p0000 : (![0,0,0,0] : Fin 4 → Fin 2) = zeroWord := by decide
  have p1111 : (![1,1,1,1] : Fin 4 → Fin 2) = oneWord := by decide
  have zeroNeOne : zeroWord ≠ oneWord := by decide
  have mixed : ∀ word : Fin 4 → Fin 2, word ≠ zeroWord → word ≠ oneWord → weightedCopyFour (d ^ 2) word = 0 :=
    fun word nonzero nonone => by rw [weightedCopyFour, ite_eq_right nonzero, ite_eq_right nonone]
  funext word
  rw [unmarkedFourPair_value source wire wireValue]
  rcases allFourWords_even_cases word with odd | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [weightedCopyFour_odd _ _ odd]
    exact caiFuFourRegularChordChild_even t 1 even word odd
  · exact r0.trans (by rw [p0000]; simp [weightedCopyFour, zeroWord])
  · exact rb.trans (mixed _ (by decide) (by decide)).symm
  · exact rB.trans (mixed _ (by decide) (by decide)).symm
  · exact rA.trans (mixed _ (by decide) (by decide)).symm
  · exact rD.trans (mixed _ (by decide) (by decide)).symm
  · exact rG.trans (mixed _ (by decide) (by decide)).symm
  · exact rc.trans (mixed _ (by decide) (by decide)).symm
  · rw [rd, ← pow_two, p1111]
    simp [weightedCopyFour, oneWord, zeroWord, Ne.symm zeroNeOne]

/-- Two actual unmarked pair contractions give EQ₄ in the
sparse crossed case with zero product and fourth-root top. -/
theorem caiFuTheorem57SparseCross_exists_rightCopyFour
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = 0)
    (h0110 : source.sourceValue ![0,1,1,0] = 0)
    (h1001 : source.sourceValue ![1,0,0,1] = 0)
    (h1100 : source.sourceValue ![1,1,0,0] = 0)
    (cross : source.sourceValue ![0,1,0,1] * source.sourceValue ![1,0,1,0] = 0)
    (top : source.sourceValue ![1,1,1,1] ^ 4 = 1) :
    ∃ eq : PaletteFormalBoundary palette (fun _ : Fin 4 => false),
      eq.sourceValue = (caiFuCopySignature (F := K) 4).table := by
  let first := unmarkedFourPair source wire
  have firstValue : first.sourceValue = weightedCopyFour (source.sourceValue ![1,1,1,1] ^ 2) :=
    unmarkedFourPair_weightedCopy source wire wireValue even h0000 h0011 h0110 h1001 h1100 cross
  have firstEven (word : Fin 4 → Fin 2) (odd : booleanHammingWeight word % 2 = 1) :
      first.sourceValue word = 0 := by rw [firstValue, weightedCopyFour_odd _ _ odd]
  have vac : first.sourceValue ![0,0,0,0] = 1 := by
    rw [firstValue, weightedCopyFour, ite_eq_left (by decide)]
  have firstTop : first.sourceValue ![1,1,1,1] = source.sourceValue ![1,1,1,1] ^ 2 := by
    rw [firstValue, weightedCopyFour, ite_eq_right (by decide), ite_eq_left (by decide)]
  have zero (word : Fin 4 → Fin 2) (notZero : word ≠ (fun _ => 0)) (notOne : word ≠ (fun _ => 1)) :
      first.sourceValue word = 0 := by rw [firstValue, weightedCopyFour, ite_eq_right notZero, ite_eq_right notOne]
  refine ⟨unmarkedFourPair first wire, ?_⟩
  rw [unmarkedFourPair_weightedCopy first wire wireValue firstEven vac
    (zero _ (by decide) (by decide)) (zero _ (by decide) (by decide))
    (zero _ (by decide) (by decide)) (zero _ (by decide) (by decide))
    (by rw [zero _ (by decide) (by decide), zero_mul])]
  rw [firstTop, ← pow_mul, show (2 * 2 : ℕ) = 4 by decide, top, weightedCopyFour_one]


/-- With unit outer pair entries, zero middle block and top minus
one, the unmarked pair is right EQ₄ times the scalar two. -/
theorem caiFuTheorem57ZeroMiddle_topNegOne_exists_scaledCopyFour
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = 1)
    (h0110 : source.sourceValue ![0,1,1,0] = 0)
    (h0101 : source.sourceValue ![0,1,0,1] = 0)
    (h1010 : source.sourceValue ![1,0,1,0] = 0)
    (h1001 : source.sourceValue ![1,0,0,1] = 0)
    (h1100 : source.sourceValue ![1,1,0,0] = 1)
    (top : source.sourceValue ![1,1,1,1] = -1) :
    ∃ eq : PaletteFormalBoundary palette (fun _ : Fin 4 => false),
      ∀ word, eq.sourceValue word = 2 * (caiFuCopySignature (F := K) 4).table word := by
  let t := source.sourceValue
  obtain ⟨r0, rB, rC, rD⟩ := caiFuFourRegularChordChild_outerEntries t 1 h0000 even
  obtain ⟨rAlpha, rBeta, rGamma, rDelta⟩ := caiFuFourRegularChordChild_innerEntries t 1 even
  norm_num [t, h0011, h1100, top] at r0 rB rC rD
  simp only [t, h0110, h0101, h1010, h1001, mul_zero, add_zero] at rAlpha rBeta rGamma rDelta
  have zeroWord : (![0,0,0,0] : Fin 4 → Fin 2) = fun _ => 0 := by decide
  have oneWord : (![1,1,1,1] : Fin 4 → Fin 2) = fun _ => 1 := by decide
  have different : (fun _ : Fin 4 => (0 : Fin 2)) ≠ (fun _ => 1) := by decide
  have vacValue : (caiFuCopySignature (F := K) 4).table ![0,0,0,0] = 1 := by
    simp [caiFuCopySignature, zeroWord, different]
  have topValue : (caiFuCopySignature (F := K) 4).table ![1,1,1,1] = 1 := by
    simp [caiFuCopySignature, oneWord, Ne.symm different]
  have copyZero (word : Fin 4 → Fin 2)
      (notZero : word ≠ (fun _ => 0)) (notOne : word ≠ (fun _ => 1)) :
      (caiFuCopySignature (F := K) 4).table word = 0 := by
    simp [caiFuCopySignature, notZero, notOne]
  refine ⟨unmarkedFourPair source wire, fun word => ?_⟩
  rw [unmarkedFourPair_value source wire wireValue]
  rcases allFourWords_even_cases word with odd | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have different := (by decide : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w % 2 = 1 →
      w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 1)) word odd
    rw [copyZero word different.1 different.2, mul_zero]
    exact caiFuFourRegularChordChild_even t 1 even word odd
  · rw [r0, vacValue, mul_one]
  · rw [rB, copyZero _ (by decide) (by decide), mul_zero]
  · rw [rBeta, copyZero _ (by decide) (by decide), mul_zero]
  · rw [rAlpha, copyZero _ (by decide) (by decide), mul_zero]
  · rw [rDelta, copyZero _ (by decide) (by decide), mul_zero]
  · rw [rGamma, copyZero _ (by decide) (by decide), mul_zero]
  · rw [rC, copyZero _ (by decide) (by decide), mul_zero]
  · rw [rD, topValue, mul_one]

end

end SymPlGH.Bridge
