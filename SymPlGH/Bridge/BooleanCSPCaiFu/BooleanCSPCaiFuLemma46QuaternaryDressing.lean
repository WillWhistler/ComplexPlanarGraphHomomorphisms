module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternarySupport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalDoubledEdge

/-!
# The two actual diagonal faces of the quaternary source

Repeated zero caps retain the first or last adjacent pair of source
ports. Each resulting right binary is turned to the left through
actual equality collars and chained three times to obtain its inverse
fourth-root diagonal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsBinaryAffineSupport)

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Cap the last two source ports, keeping the original first pair. -/
def caiFuLemma46QuaternaryFace12
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  rightFanPinLast palette 1 (rightFanPinLast palette 2 source pin) pin

/-- Cap the first two source ports, keeping the original last pair. -/
def caiFuLemma46QuaternaryFace34
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuActualFirstZeroCap 1 (caiFuActualFirstZeroCap 2 source pin) pin

/-- With a pin supported on `0`, the face keeping the first two ports pins the last two to `0`: its
    value at `![a, b]` is `source ![a, b, 0, 0]`. -/
theorem caiFuLemma46QuaternaryFace12_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (a b : Fin 2) :
    (caiFuLemma46QuaternaryFace12 source pin).sourceValue ![a,b] =
      source.sourceValue ![a,b,0,0] := by
  unfold caiFuLemma46QuaternaryFace12
  rw [rightFanPinLast_sourceValue_of_delta palette 1 _ pin 0 pinValue,
    rightFanPinLast_sourceValue_of_delta palette 2 source pin 0 pinValue]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- With a pin supported on `0`, the face keeping the last two ports pins the first two to `0`: its
    value at `![a, b]` is `source ![0, 0, a, b]`. -/
theorem caiFuLemma46QuaternaryFace34_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (a b : Fin 2) :
    (caiFuLemma46QuaternaryFace34 source pin).sourceValue ![a,b] =
      source.sourceValue ![0,0,a,b] := by
  unfold caiFuLemma46QuaternaryFace34
  rw [caiFuActualFirstZeroCap_value 1 _ pin pinValue,
    caiFuActualFirstZeroCap_value 2 source pin pinValue]
  rfl

/-- The face of ports `1, 2` of a pinned quaternary boundary is diagonal with entries `1` and `c`. -/
theorem caiFuLemma46QuaternaryFace12_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (c : K)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (entry : source.sourceValue ![1,1,0,0] = c)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (a b : Fin 2) :
    (caiFuLemma46QuaternaryFace12 source pin).sourceValue ![a,b] =
      if a = b then (if a = 0 then 1 else c) else 0 := by
  rw [caiFuLemma46QuaternaryFace12_value source pin pinValue]
  fin_cases a <;> fin_cases b <;>
    simp [vacuum, entry,
      even ![0,1,0,0] (by decide), even ![1,0,0,0] (by decide)]

/-- The face of ports `3, 4` of a pinned quaternary boundary is diagonal with entries `1` and `b`. -/
theorem caiFuLemma46QuaternaryFace34_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (b : K)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (entry : source.sourceValue ![0,0,1,1] = b)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (a c : Fin 2) :
    (caiFuLemma46QuaternaryFace34 source pin).sourceValue ![a,c] =
      if a = c then (if a = 0 then 1 else b) else 0 := by
  rw [caiFuLemma46QuaternaryFace34_value source pin pinValue]
  fin_cases a <;> fin_cases c <;>
    simp [vacuum, entry,
      even ![0,0,0,1] (by decide), even ![0,0,1,0] (by decide)]

private theorem quaternaryFace_boxDiagonal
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

/-- Two serial actual binary boxes, together with the original face,
give the third power of its diagonal coefficient. -/
noncomputable def caiFuLemma46TripleFace
    (face : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let left := caiFuActualLeftBinaryOfRight caps face
  caiFuActualRightFirstBox 1
    (caiFuActualRightFirstBox 1 face left wire) left wire

/-- The triple face is diagonal with entries `1` and `b ^ 3`. -/
theorem caiFuLemma46TripleFace_diagonal
    (face : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (b : K)
    (faceValue : ∀ u v : Fin 2, face.sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else b) else 0)
    (u v : Fin 2) :
    (caiFuLemma46TripleFace face eqFour wire copyValue wireValue).sourceValue
        ![u,v] =
      if u = v then (if u = 0 then 1 else b ^ 3) else 0 := by
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let left := caiFuActualLeftBinaryOfRight caps face
  have hleft (x y : Fin 2) : left.sourceValue ![x,y] =
      if x = y then (if x = 0 then 1 else b) else 0 := by
    rw [caiFuActualLeftBinaryOfRight_value, faceValue]
  have hdouble (x y : Fin 2) :
      (caiFuActualRightFirstBox 1 face left wire).sourceValue ![x,y] =
        if x = y then (if x = 0 then 1 else b * b) else 0 :=
    quaternaryFace_boxDiagonal face left wire wireValue b b faceValue hleft x y
  change (caiFuActualRightFirstBox 1
    (caiFuActualRightFirstBox 1 face left wire) left wire).sourceValue
      ![u,v] = _
  rw [quaternaryFace_boxDiagonal _ left wire wireValue (b * b) b hdouble hleft]
  fin_cases u <;> fin_cases v <;> simp [pow_succ, mul_assoc]

private theorem qdress_restore (slot : Fin 4)
    (word : Fin 4 → Fin 2) :
    rotateAssignmentN (4 - slot.val)
      (rotateAssignmentN slot.val word) = word := by
  funext i
  fin_cases slot <;> fin_cases i <;> rfl

private theorem qdress_first (slot : Fin 4)
    (word : Fin 4 → Fin 2) :
    rotateAssignmentN slot.val word 0 = word slot := by
  fin_cases slot <;> rfl

/-- Dress a selected original quaternary port by an actual left
binary diagonal, returning the free output to the right shore. -/
noncomputable def caiFuLemma46RightDiagonalAt
    (slot : Fin 4)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  (((caiFuActualRightFirstBox 3
      ((source.rotateN (4 - slot.val)).relabelColour
        (caiFuAllNegative_rotateWord (4 - slot.val) 4))
      box wire).rotateN slot.val).relabelColour
        (caiFuAllNegative_rotateWord slot.val 4))

/-- Dressing one slot by a diagonal multiplies the value by `b` when that slot is `1`. -/
theorem caiFuLemma46RightDiagonalAt_value
    (slot : Fin 4)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2,
      wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (b : K)
    (boxValue : ∀ a c : Fin 2,
      box.sourceValue ![a,c] =
        if a = c then (if a = 0 then 1 else b) else 0)
    (word : Fin 4 → Fin 2) :
    (caiFuLemma46RightDiagonalAt slot source box wire).sourceValue word =
      source.sourceValue word * (if word slot = 0 then 1 else b) := by
  unfold caiFuLemma46RightDiagonalAt
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuActualRightFirstBox_value 3 _ box wire wireValue]
  simp_rw [boxValue]
  rw [Finset.sum_eq_single (rotateAssignmentN slot.val word 0)]
  · simp only [Fin.cons_self_tail]
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateN,
      qdress_restore, qdress_first]
    simp
  · intro a _ different
    simp [different]
  · simp

/-- Extract both normalized two-bit faces, take three serial copies
of each, and dress the original second and fourth clockwise ports.
The construction uses only the original actual four-port boundary,
unit zero pin, equality resource, and right equality wire. -/
noncomputable def caiFuLemma46QuaternaryDress
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ a b : Fin 2,
      wire.sourceValue ![a,b] = if a = b then 1 else 0) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let face12 := caiFuLemma46QuaternaryFace12 source pin
  let face34 := caiFuLemma46QuaternaryFace34 source pin
  let left12 := caiFuActualLeftBinaryOfRight caps
    (caiFuLemma46TripleFace face12 eqFour wire copyValue wireValue)
  let left34 := caiFuActualLeftBinaryOfRight caps
    (caiFuLemma46TripleFace face34 eqFour wire copyValue wireValue)
  caiFuLemma46RightDiagonalAt 3
    (caiFuLemma46RightDiagonalAt 1 source left12 wire) left34 wire

/-- The quaternary dressing multiplies the value by the cubed diagonal entries at the dressed
    slots. -/
theorem caiFuLemma46QuaternaryDress_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ a b : Fin 2,
      wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (b c : K)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (firstPair : source.sourceValue ![1,1,0,0] = c)
    (lastPair : source.sourceValue ![0,0,1,1] = b)
    (even : ∀ sourceWord : Fin 4 → Fin 2,
      booleanHammingWeight sourceWord % 2 ≠ 0 →
        source.sourceValue sourceWord = 0)
    (word : Fin 4 → Fin 2) :
    (caiFuLemma46QuaternaryDress source pin eqFour wire
      copyValue wireValue).sourceValue word =
      source.sourceValue word *
        (if word 1 = 0 then 1 else c ^ 3) *
        (if word 3 = 0 then 1 else b ^ 3) := by
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let face12 := caiFuLemma46QuaternaryFace12 source pin
  let face34 := caiFuLemma46QuaternaryFace34 source pin
  let left12 := caiFuActualLeftBinaryOfRight caps
    (caiFuLemma46TripleFace face12 eqFour wire copyValue wireValue)
  let left34 := caiFuActualLeftBinaryOfRight caps
    (caiFuLemma46TripleFace face34 eqFour wire copyValue wireValue)
  have hleft12 (a z : Fin 2) : left12.sourceValue ![a,z] =
      if a = z then (if a = 0 then 1 else c ^ 3) else 0 := by
    rw [caiFuActualLeftBinaryOfRight_value]
    exact caiFuLemma46TripleFace_diagonal face12 eqFour wire
      copyValue wireValue c
      (caiFuLemma46QuaternaryFace12_diagonal source pin pinValue
        c vacuum firstPair even) a z
  have hleft34 (a z : Fin 2) : left34.sourceValue ![a,z] =
      if a = z then (if a = 0 then 1 else b ^ 3) else 0 := by
    rw [caiFuActualLeftBinaryOfRight_value]
    exact caiFuLemma46TripleFace_diagonal face34 eqFour wire
      copyValue wireValue b
      (caiFuLemma46QuaternaryFace34_diagonal source pin pinValue
        b vacuum lastPair even) a z
  change (caiFuLemma46RightDiagonalAt 3
    (caiFuLemma46RightDiagonalAt 1 source left12 wire)
      left34 wire).sourceValue word = _
  rw [caiFuLemma46RightDiagonalAt_value 3 _ left34 wire
      wireValue (b ^ 3) hleft34,
    caiFuLemma46RightDiagonalAt_value 1 source left12 wire
      wireValue (c ^ 3) hleft12]

/-- The entire even coefficient table after the actual dressing. In
particular the two extracted face entries become fourth powers;
the remaining five relations are explicit products of original
source entries with the two cubic face values. -/
theorem caiFuLemma46QuaternaryDress_evenTable
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ a b : Fin 2,
      wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (b c alpha beta gamma delta d : K)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = b)
    (h0101 : source.sourceValue ![0,1,0,1] = beta)
    (h0110 : source.sourceValue ![0,1,1,0] = alpha)
    (h1001 : source.sourceValue ![1,0,0,1] = delta)
    (h1010 : source.sourceValue ![1,0,1,0] = gamma)
    (h1100 : source.sourceValue ![1,1,0,0] = c)
    (h1111 : source.sourceValue ![1,1,1,1] = d)
    (even : ∀ sourceWord : Fin 4 → Fin 2,
      booleanHammingWeight sourceWord % 2 ≠ 0 →
        source.sourceValue sourceWord = 0) :
    let dressed := caiFuLemma46QuaternaryDress source pin eqFour wire
      copyValue wireValue
    dressed.sourceValue ![0,0,0,0] = 1 ∧
    dressed.sourceValue ![0,0,1,1] = b ^ 4 ∧
    dressed.sourceValue ![1,1,0,0] = c ^ 4 ∧
    dressed.sourceValue ![1,1,1,1] = d * c ^ 3 * b ^ 3 ∧
    dressed.sourceValue ![0,1,0,1] = beta * c ^ 3 * b ^ 3 ∧
    dressed.sourceValue ![0,1,1,0] = alpha * c ^ 3 ∧
    dressed.sourceValue ![1,0,0,1] = delta * b ^ 3 ∧
    dressed.sourceValue ![1,0,1,0] = gamma := by
  dsimp
  have hv (word : Fin 4 → Fin 2) :=
    caiFuLemma46QuaternaryDress_value source pin eqFour wire
      copyValue wireValue pinValue b c h0000 h1100 h0011 even word
  repeat' constructor <;> simp [hv, h0000, h0011, h0101, h0110,
    h1001, h1010, h1100, h1111]
  constructor <;> ring

/-- The dressed quaternary boundary vanishes on odd words. -/
theorem caiFuLemma46QuaternaryDress_oddZero
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ a b : Fin 2,
      wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (b c : K)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h1100 : source.sourceValue ![1,1,0,0] = c)
    (h0011 : source.sourceValue ![0,0,1,1] = b)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (word : Fin 4 → Fin 2)
    (odd : booleanHammingWeight word % 2 ≠ 0) :
    (caiFuLemma46QuaternaryDress source pin eqFour wire
      copyValue wireValue).sourceValue word = 0 := by
  rw [caiFuLemma46QuaternaryDress_value source pin eqFour wire
    copyValue wireValue pinValue b c h0000 h1100 h0011 even]
  rw [even word odd, zero_mul, zero_mul]

end SymPlGH.Bridge
