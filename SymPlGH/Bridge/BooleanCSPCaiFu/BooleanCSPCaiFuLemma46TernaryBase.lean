module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstZeroCap
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstSign
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48EvenVacuumGeometry

/-!
# The compressed even ternary in Cai–Fu Lemma 4.6

The first operation caps the middle source coordinate at zero. The
remaining boundary is ordered as `(third, first)`, so its two nonzero
entries are the vacuum and the `101` entry of the original ternary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Physically cap the middle leg of an all-right ternary with an
actual left zero pin, retaining the order `(third, first)`. -/
noncomputable def caiFuLemma46MiddleZeroCap
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuActualFirstZeroCap 1
    ((source.rotateN 2).relabelColour (caiFuAllNegative_rotateWord 2 3)) pin

/-- With a pin supported on `0`, capping the middle port of a ternary boundary gives `source
    ![first, 0, third]` at `![third, first]`. -/
theorem caiFuLemma46MiddleZeroCap_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (third first : Fin 2) :
    (caiFuLemma46MiddleZeroCap source pin).sourceValue ![third,first] =
      source.sourceValue ![first,0,third] := by
  rw [caiFuLemma46MiddleZeroCap, caiFuActualFirstZeroCap_value 1 _ pin pinValue]
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On the published even-support ternary table the middle zero cap
is the diagonal `[1,0,b]`, where `b` is the source `101` entry. -/
theorem caiFuLemma46MiddleZeroCap_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (b : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry : source.sourceValue ![1,0,1] = b)
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (u v : Fin 2) :
    (caiFuLemma46MiddleZeroCap source pin).sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else b) else 0 := by
  rw [caiFuLemma46MiddleZeroCap_value source pin pinValue]
  fin_cases u <;> fin_cases v <;>
    simp [vacuum, entry, even ![1,0,0] (by decide),
      even ![0,0,1] (by decide)]

private theorem caiFuLemma46_boxDiagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (a b : K)
    (sourceValue : ∀ u v : Fin 2, source.sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else a) else 0)
    (boxValue : ∀ u v : Fin 2, box.sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else b) else 0)
    (u v : Fin 2) :
    (caiFuActualRightFirstBox 1 source box wire).sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else a * b) else 0 := by
  rw [caiFuActualRightFirstBox_value 1 source box wire wireValue]
  have hword (z : Fin 2) : Fin.cons z (Fin.tail ![u,v]) = ![z,v] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hword, sourceValue, boxValue]
  fin_cases u <;> fin_cases v <;> simp

/-- Three copies of the middle-zero diagonal are connected in
series. Every intermediate boundary remains an actual all-right
binary, and its coefficient is `b³`. -/
noncomputable def caiFuLemma46TripleCap
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  let cap := caiFuLemma46MiddleZeroCap source pin
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let left := caiFuActualLeftBinaryOfRight caps cap
  caiFuActualRightFirstBox 1
    (caiFuActualRightFirstBox 1 cap left wire) left wire

/-- The triple cap is diagonal with entries `1` and `b ^ 3`. -/
theorem caiFuLemma46TripleCap_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (b : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry : source.sourceValue ![1,0,1] = b)
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (u v : Fin 2) :
    (caiFuLemma46TripleCap source pin eqFour wire copyValue wireValue).sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else b ^ 3) else 0 := by
  let cap := caiFuLemma46MiddleZeroCap source pin
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let left := caiFuActualLeftBinaryOfRight caps cap
  have hcap (x y : Fin 2) : cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then 1 else b) else 0 :=
    caiFuLemma46MiddleZeroCap_diagonal source pin pinValue b vacuum entry even x y
  have hleft (x y : Fin 2) : left.sourceValue ![x,y] =
      if x = y then (if x = 0 then 1 else b) else 0 := by
    rw [caiFuActualLeftBinaryOfRight_value, hcap]
  have hdouble (x y : Fin 2) :
      (caiFuActualRightFirstBox 1 cap left wire).sourceValue ![x,y] =
        if x = y then (if x = 0 then 1 else b * b) else 0 :=
    caiFuLemma46_boxDiagonal cap left wire wireValue b b hcap hleft x y
  change (caiFuActualRightFirstBox 1
    (caiFuActualRightFirstBox 1 cap left wire) left wire).sourceValue ![u,v] = _
  rw [caiFuLemma46_boxDiagonal _ left wire wireValue (b * b) b hdouble hleft]
  fin_cases u <;> fin_cases v <;> simp [pow_succ, mul_assoc]

/-- Dress the first source port by the triple cap. The boundary
remains all-right and keeps the original three-port order. -/
noncomputable def caiFuLemma46DressFirst
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => false) :=
  let triple := caiFuLemma46TripleCap source pin eqFour wire copyValue wireValue
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  caiFuActualRightFirstBox 2 source
    (caiFuActualLeftBinaryOfRight caps triple) wire

/-- Dressing the first slot multiplies the value by `b ^ 3` when that slot is `1`. -/
theorem caiFuLemma46DressFirst_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (b : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry : source.sourceValue ![1,0,1] = b)
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (first middle third : Fin 2) :
    (caiFuLemma46DressFirst source pin eqFour wire copyValue wireValue).sourceValue
        ![first,middle,third] =
      source.sourceValue ![first,middle,third] *
        (if first = 0 then 1 else b ^ 3) := by
  let triple := caiFuLemma46TripleCap source pin eqFour wire copyValue wireValue
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let left := caiFuActualLeftBinaryOfRight caps triple
  have htriple (u v : Fin 2) : triple.sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else b ^ 3) else 0 :=
    caiFuLemma46TripleCap_diagonal source pin eqFour wire copyValue wireValue
      pinValue b vacuum entry even u v
  have hleft (u v : Fin 2) : left.sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else b ^ 3) else 0 := by
    rw [caiFuActualLeftBinaryOfRight_value, htriple]
  change (caiFuActualRightFirstBox 2 source left wire).sourceValue
    ![first,middle,third] = _
  rw [caiFuActualRightFirstBox_value 2 source left wire wireValue]
  have hword (u : Fin 2) :
      Fin.cons u (Fin.tail ![first,middle,third]) = ![u,middle,third] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hword, hleft]
  rw [Finset.sum_eq_single first]
  · simp
  · intro u _ different
    simp [different]
  · simp

/-- Dressing the first slot multiplies the value of any word by `b ^ 3` when its first letter is
    `1`. -/
theorem caiFuLemma46DressFirst_value_all
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (b : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry : source.sourceValue ![1,0,1] = b)
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (word : Fin 3 → Fin 2) :
    (caiFuLemma46DressFirst source pin eqFour wire copyValue wireValue).sourceValue
        word = source.sourceValue word *
          (if word 0 = 0 then 1 else b ^ 3) := by
  have hword : word = ![word 0,word 1,word 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hword]
  exact caiFuLemma46DressFirst_value source pin eqFour wire copyValue
    wireValue pinValue b vacuum entry even _ _ _

/-- Rotate the dressed ternary so that its original middle leg is
first, then perform the actual even-vacuum parity readout. -/
noncomputable def caiFuLemma46TernaryReadout
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (resources : CaiFuActualLowParityResources palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  let dressed := caiFuLemma46DressFirst source pin eqFour wire copyValue wireValue
  let shifted := (dressed.rotateN 2).relabelColour
    (caiFuAllNegative_rotateWord 2 3)
  caiFuActualEvenVacuumRight resources wire wireValue 2 shifted

/-- The ternary readout is a diagonal sum of the dressed source values. -/
theorem caiFuLemma46TernaryReadout_diagonal_sum
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (resources : CaiFuActualLowParityResources palette)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (b : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry : source.sourceValue ![1,0,1] = b)
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (x y : Fin 2) :
    (caiFuLemma46TernaryReadout source pin eqFour wire copyValue wireValue
      resources).sourceValue ![x,y] =
      if x = y then
        ∑ tail : Fin 2 → Fin 2,
          source.sourceValue ![tail 1,x,tail 0] *
            (if tail 1 = 0 then 1 else b ^ 3)
      else 0 := by
  let dressed := caiFuLemma46DressFirst source pin eqFour wire copyValue wireValue
  let shifted := (dressed.rotateN 2).relabelColour
    (caiFuAllNegative_rotateWord 2 3)
  have hdressed (word : Fin 3 → Fin 2) :
      dressed.sourceValue word = source.sourceValue word *
        (if word 0 = 0 then 1 else b ^ 3) :=
    caiFuLemma46DressFirst_value_all source pin eqFour wire copyValue
      wireValue pinValue b vacuum entry even word
  have hshiftEven (word : Fin 3 → Fin 2)
      (odd : booleanHammingWeight word % 2 ≠ 0) :
      shifted.sourceValue word = 0 := by
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateN, hdressed]
    rw [even _ (by rwa [booleanHammingWeight_rotateAssignmentN])]
    simp
  rw [caiFuLemma46TernaryReadout,
    caiFuActualEvenVacuumRight_diagonal resources wire wireValue 2
      shifted hshiftEven x y]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true]
    apply Finset.sum_congr rfl
    intro tail _
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateN, hdressed]
    have hrotate :
        rotateAssignmentN 2
          (Fin.cons x tail ∘ Fin.cast (by omega : 1 + 2 = 2 + 1)) =
            ![tail 1,x,tail 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hrotate]
    rfl
  · simp [hxy]

private def caiFuLemma46TailPairEquiv :
    (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun tail := (tail 0, tail 1)
  invFun pair := ![pair.1,pair.2]
  left_inv tail := by
    funext i
    fin_cases i <;> rfl
  right_inv pair := by
    cases pair
    rfl

private theorem caiFuLemma46_tail_sum_four
    (f : (Fin 2 → Fin 2) → K) :
    (∑ tail : Fin 2 → Fin 2, f tail) =
      f ![0,0] + f ![0,1] + f ![1,0] + f ![1,1] := by
  calc
    _ = ∑ pair : Fin 2 × Fin 2, f ![pair.1,pair.2] := by
      apply Fintype.sum_equiv caiFuLemma46TailPairEquiv
      intro tail
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, add_assoc]

/-- The complete compressed ternary base returns the exact diagonal
`[2,0,a+c·b³]`. The square-root coefficients may be substituted later;
this physical theorem needs only `b⁴=1` and even source support. -/
theorem caiFuLemma46TernaryReadout_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (resources : CaiFuActualLowParityResources palette)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (a b c : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry011 : source.sourceValue ![0,1,1] = a)
    (entry101 : source.sourceValue ![1,0,1] = b)
    (entry110 : source.sourceValue ![1,1,0] = c)
    (fourth : b ^ 4 = 1)
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (x y : Fin 2) :
    (caiFuLemma46TernaryReadout source pin eqFour wire copyValue wireValue
      resources).sourceValue ![x,y] =
      if x = y then (if x = 0 then 2 else a + c * b ^ 3) else 0 := by
  rw [caiFuLemma46TernaryReadout_diagonal_sum source pin eqFour wire
    copyValue wireValue resources pinValue b vacuum entry101 even]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true]
    rw [caiFuLemma46_tail_sum_four]
    have h100 : source.sourceValue ![1,0,0] = 0 := even _ (by decide)
    have h001 : source.sourceValue ![0,0,1] = 0 := even _ (by decide)
    have h010 : source.sourceValue ![0,1,0] = 0 := even _ (by decide)
    have h111 : source.sourceValue ![1,1,1] = 0 := even _ (by decide)
    have hb : b * b ^ 3 = 1 := by
      calc
        b * b ^ 3 = b ^ 4 := by ring
        _ = 1 := fourth
    fin_cases x <;>
      simp [vacuum, entry011, entry101, entry110,
        h100, h001, h010, h111, hb] <;> ring
  · simp [hxy]

/-- The compressed cross coefficient has the opposite square from
the product of its two affine slice coefficients. After the threefold
inverse dressing, the right diagonal ratio cannot be a fourth root
of one. This proof is in the original characteristic-zero field. -/
theorem caiFuLemma46_defectiveRatio_notFourthRoot
    [CharZero K] (a b c : K)
    (ha : a ^ 4 = 1) (hb : b ^ 4 = 1)
    (hc : c ^ 2 = -((a * b) ^ 2)) :
    ((a + c * b ^ 3) / 2) ^ 4 ≠ 1 := by
  let d := c * b ^ 3
  have hd : d ^ 2 = -(a ^ 2) := by
    calc
      d ^ 2 = c ^ 2 * b ^ 4 * b ^ 2 := by dsimp [d]; ring
      _ = -((a * b) ^ 2) * 1 * b ^ 2 := by rw [hc, hb]
      _ = -(a ^ 2) * b ^ 4 := by ring
      _ = -(a ^ 2) := by rw [hb]; ring
  have hsquare : (a + d) ^ 2 = (2 : K) * a * d := by
    calc
      (a + d) ^ 2 = a ^ 2 + 2 * a * d + d ^ 2 := by ring
      _ = 2 * a * d := by rw [hd]; ring
  have hfourth : (a + d) ^ 4 = -(4 : K) := by
    calc
      (a + d) ^ 4 = ((a + d) ^ 2) ^ 2 := by ring
      _ = ((2 : K) * a * d) ^ 2 := by rw [hsquare]
      _ = 4 * a ^ 2 * d ^ 2 := by ring
      _ = -(4 : K) * a ^ 4 := by rw [hd]; ring
      _ = -(4 : K) := by rw [ha]; ring
  intro root
  have htwo : ((2 : K) ^ 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hratio : (a + d) ^ 4 / (2 : K) ^ 4 = 1 := by
    simpa only [d, div_pow] using root
  have heq : (a + d) ^ 4 = (2 : K) ^ 4 :=
    by simpa only [one_mul] using (div_eq_iff htwo).mp hratio
  rw [hfourth] at heq
  norm_num at heq

/-- The exact dimension-two ternary terminal of Lemma 4.6. A
middle zero cap, threefold diagonal chain, first-port dressing, and
even-vacuum readout give a physical all-right diagonal whose ratio
is outside the fourth roots. The source classification only has to
supply the four entries and the defective-square equation. -/
theorem caiFuLemma46TernaryBase_nonFourthDiagonal
    [CharZero K]
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (resources : CaiFuActualLowParityResources palette)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0)
    (a b c : K)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (entry011 : source.sourceValue ![0,1,1] = a)
    (entry101 : source.sourceValue ![1,0,1] = b)
    (entry110 : source.sourceValue ![1,1,0] = c)
    (ha : a ^ 4 = 1) (hb : b ^ 4 = 1)
    (hc : c ^ 2 = -((a * b) ^ 2))
    (even : ∀ word : Fin 3 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    (∀ x y : Fin 2,
      (caiFuLemma46TernaryReadout source pin eqFour wire copyValue wireValue
        resources).sourceValue ![x,y] =
        if x = y then (if x = 0 then 2 else a + c * b ^ 3) else 0) ∧
      ((a + c * b ^ 3) / 2) ^ 4 ≠ 1 := by
  exact ⟨caiFuLemma46TernaryReadout_diagonal source pin eqFour wire
      copyValue wireValue resources pinValue a b c vacuum entry011 entry101
      entry110 hb even,
    caiFuLemma46_defectiveRatio_notFourthRoot a b c ha hb hc⟩

end SymPlGH.Bridge
