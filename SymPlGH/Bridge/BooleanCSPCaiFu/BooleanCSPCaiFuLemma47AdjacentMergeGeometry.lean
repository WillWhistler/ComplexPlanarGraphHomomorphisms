module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTrace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualParityReadout
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst

/-!
# Planar parity merge of two adjacent right inputs

A left ternary even-parity corolla meets two adjacent right boundary ports.
The surviving left leg precedes the untouched right tail.  The physical
bundle closes the two seam pairs in their cyclic order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
  SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- A general actual left ternary boundary with its first port moved
to the end of the two-pair gluing seam. -/
def caiFuActualParitySeamBoundary
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => true) :=
  gate.rotateBack.relabelColour (by funext i; rfl)

/-- The physical two-pair planar seam for any actual left ternary
boundary, independent of its coefficient table. -/
def caiFuActualAdjacentParityMergeRawBoundary
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true)) :
    PaletteFormalBoundary palette (oppositeParallelWord n 1) :=
  joinNegativePositiveBundle palette n 1 2 hn
    ((source.rotateN n).relabelColour
      (caiFuAllNegative_rotateWord n (n + 2)))
    (caiFuActualParitySeamBoundary gate)

/-- Close the first two right inputs against the last two ports of the
rotated ternary parity gate.  The untouched right ports remain in order,
followed by the free left parity leg. -/
def caiFuActualAdjacentParityMergeRaw
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette (oppositeParallelWord n 1) :=
  caiFuActualAdjacentParityMergeRawBoundary n hn source gate.boundary

/-- The raw adjacent parity merge boundary is the parallel contraction of the rotated source with
    the gate. -/
theorem caiFuActualAdjacentParityMergeRawBoundary_value
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (assignment : Fin (n + 1) → Fin 2) :
    (caiFuActualAdjacentParityMergeRawBoundary n hn source gate).sourceValue
        assignment =
      parallelBundleContract n 1 2
        (juxtaposeBoundaryTensor (n + 2) (1 + 2)
          ((source.rotateN n).relabelColour
            (caiFuAllNegative_rotateWord n (n + 2))).sourceValue
          (caiFuActualParitySeamBoundary gate).sourceValue) assignment := by
  exact congrFun (joinNegativePositiveBundle_value palette n 1 2 hn
    ((source.rotateN n).relabelColour
      (caiFuAllNegative_rotateWord n (n + 2)))
    (caiFuActualParitySeamBoundary gate)) assignment

/-- The raw boundary of the adjacent parity merge is the double sum, over the two merged bits, of
    the source value times the gate value. -/
theorem caiFuActualAdjacentParityMergeRawBoundary_nested
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeRawBoundary n hn source gate).sourceValue
        (Fin.append tail ![output]) =
      ∑ y : Fin 2, ∑ x : Fin 2,
        source.sourceValue (Fin.cons y (Fin.cons x tail)) *
          gate.sourceValue ![output, x, y] := by
  rw [caiFuActualAdjacentParityMergeRawBoundary_value]
  simp only [parallelBundleContract]
  have hfirst (y : Fin 2) :
      Fin.append (Fin.snoc (Fin.append tail ![output] ∘ Fin.castAdd (1 + 0)) y)
          (Fin.cons y (Fin.append tail ![output] ∘ Fin.natAdd (n + 0))) =
        Fin.append (Fin.snoc tail y) ![y, output] := by
    have htail : Fin.append tail ![output] ∘ Fin.castAdd (1 + 0) = tail := by
      funext i
      simp
    have hout : Fin.append tail ![output] ∘ Fin.natAdd (n + 0) = ![output] := by
      funext i
      simp
    rw [htail, hout]
    rfl
  simp_rw [hfirst]
  have hsecond (y x : Fin 2) :
      Fin.append
          (Fin.snoc
            (Fin.append (Fin.snoc tail y) ![y, output] ∘ Fin.castAdd (1 + 1)) x)
          (Fin.cons x
            (Fin.append (Fin.snoc tail y) ![y, output] ∘ Fin.natAdd (n + 1))) =
        Fin.append (Fin.snoc (Fin.snoc tail y) x) ![x, y, output] := by
    have htail :
        Fin.append (Fin.snoc tail y) ![y, output] ∘ Fin.castAdd (1 + 1) =
          Fin.snoc tail y := by
      funext i
      simp
    have hout :
        Fin.append (Fin.snoc tail y) ![y, output] ∘ Fin.natAdd (n + 1) =
          ![y, output] := by
      funext i
      simp
    rw [htail, hout]
    rfl
  simp_rw [hsecond]
  simp only [juxtaposeBoundaryTensor,
    PaletteFormalBoundary.sourceValue_relabelColour]
  have hhost (y x : Fin 2) :
      Fin.append (Fin.snoc (Fin.snoc tail y) x) ![x, y, output] ∘
          Fin.castAdd (1 + 2) = Fin.snoc (Fin.snoc tail y) x := by
    funext i
    exact Fin.append_left _ _ i
  have hgate (y x : Fin 2) :
      Fin.append (Fin.snoc (Fin.snoc tail y) x) ![x, y, output] ∘
          Fin.natAdd (n + 2) = ![x, y, output] := by
    funext i
    exact Fin.append_right _ _ i
  simp_rw [hhost, hgate]
  have hsnoc (y x : Fin 2) :
      Fin.snoc (Fin.snoc tail y) x = Fin.append tail ![y, x] := by
    calc
      _ = Fin.append (Fin.snoc tail y) ![x] := by
        rw [Fin.snoc_eq_append]
        congr 1
      _ = Fin.append tail ![y, x] := by
        simpa using (Fin.append_left_snoc tail y ![x])
  have hrot (y x : Fin 2) :
      rotateAssignmentN n (Fin.snoc (Fin.snoc tail y) x) =
        Fin.cons y (Fin.cons x tail) := by
    rw [hsnoc]
    funext i
    refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun further => ?_) rest) i
    · rw [rotateAssignmentN_apply]
      have index : (0 : Fin (n + 2)) + Fin.ofNat (n + 2) n =
          Fin.natAdd n (0 : Fin 2) := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt (show n < n + 2 by omega)]
      rw [index, Fin.append_right, Fin.cons_zero]
      rfl
    · rw [rotateAssignmentN_apply]
      have index : (0 : Fin (n + 1)).succ + Fin.ofNat (n + 2) n =
          Fin.natAdd n (1 : Fin 2) := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show n < n + 2 by omega)]
        have below : 1 + n < n + 2 := by omega
        rw [Nat.mod_eq_of_lt below]
        omega
      rw [index, Fin.append_right, Fin.cons_succ, Fin.cons_zero]
      rfl
    · rw [rotateAssignmentN_apply]
      have index : further.succ.succ + Fin.ofNat (n + 2) n =
          Fin.castAdd 2 further := by
        apply Fin.ext
        rw [Fin.val_add]
        have shift : (Fin.ofNat (n + 2) n).val = n :=
          Nat.mod_eq_of_lt (by omega)
        rw [shift]
        change (further.val + 1 + 1 + n) % (n + 2) = further.val
        rw [show further.val + 1 + 1 + n = further.val + (n + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : further.val < n + 2)]
      rw [index, Fin.append_left, Fin.cons_succ, Fin.cons_succ]
  have hseam (y x : Fin 2) :
      (caiFuActualParitySeamBoundary gate).sourceValue ![x, y, output] =
        gate.sourceValue ![output, x, y] := by
    unfold caiFuActualParitySeamBoundary
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateBack]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp_rw [PaletteFormalBoundary.sourceValue_rotateN, hrot, hseam]

/-- The raw adjacent parity merge is the double sum, over the two merged bits, of the source value
    times the gate value. -/
theorem caiFuActualAdjacentParityMergeRaw_nested
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeRaw n hn source gate).sourceValue
        (Fin.append tail ![output]) =
      ∑ y : Fin 2, ∑ x : Fin 2,
        source.sourceValue (Fin.cons y (Fin.cons x tail)) *
          gate.boundary.sourceValue ![output, x, y] :=
  caiFuActualAdjacentParityMergeRawBoundary_nested n hn source
    gate.boundary tail output

/-- A ternary even parity gate has value `1` when `output + x + y` is even, and `0` otherwise. -/
theorem CaiFuEvenParityGateResource.ternary_table
    (gate : CaiFuEvenParityGateResource palette 2)
    (output x y : Fin 2) :
    gate.boundary.sourceValue ![output, x, y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0 := by
  have h := gate.boundary_table output ![y, x]
  have hword : Fin.append ![output] (![y, x] ∘ Fin.revPerm) =
      ![output, x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hword] at h
  fin_cases output <;> fin_cases x <;> fin_cases y <;>
    simpa [booleanHammingWeight, Fin.sum_univ_two] using h

/-- The raw adjacent parity merge sums the source over the two values whose exclusive or is the
    output. -/
theorem caiFuActualAdjacentParityMergeRaw_xor
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeRaw n hn source gate).sourceValue
        (Fin.append tail ![output]) =
      source.sourceValue (Fin.cons 0 (Fin.cons output tail)) +
      source.sourceValue (Fin.cons 1 (Fin.cons (1 + output) tail)) := by
  rw [caiFuActualAdjacentParityMergeRaw_nested]
  simp_rw [gate.ternary_table]
  fin_cases output <;>
    simp [Fin.sum_univ_two]

/-- Rotating the colour word of the parity merge gives `true` followed by `n` copies of `false`. -/
theorem caiFuParityMerge_rotatedWord (n : ℕ) :
    rotateBoundaryColour (oppositeParallelWord n 1) =
      Fin.cons true (fun _ : Fin n => false) := by
  funext i
  cases i using Fin.cases with
  | zero =>
      have hidx : (finRotate (n + 1)).symm 0 = Fin.last n := by
        apply (finRotate (n + 1)).injective
        rw [(finRotate (n + 1)).apply_symm_apply]
        exact (finRotate_last).symm
      change oppositeParallelWord n 1 ((finRotate (n + 1)).symm 0) = true
      rw [hidx]
      simp [oppositeParallelWord]
  | succ j =>
      have hidx : (finRotate (n + 1)).symm j.succ = j.castSucc := by
        apply (finRotate (n + 1)).injective
        rw [(finRotate (n + 1)).apply_symm_apply]
        apply Fin.ext
        rw [finRotate_apply, Fin.val_add_one_of_lt j.isLt]
        rfl
      change oppositeParallelWord n 1 ((finRotate (n + 1)).symm j.succ) = false
      rw [hidx]
      simp [oppositeParallelWord, j.isLt]

/-- The free left leg is first, followed by the right tail in its
original order. -/
def caiFuActualAdjacentParityMerge
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette
      (Fin.cons true (fun _ : Fin n => false)) :=
  (caiFuActualAdjacentParityMergeRaw n hn source gate).rotate.relabelColour
    (caiFuParityMerge_rotatedWord n)

/-- The actual planar parity merge has exactly the two XOR lifts of
each output assignment, with no normalization factor. -/
theorem caiFuActualAdjacentParityMerge_xor
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMerge n hn source gate).sourceValue
        (Fin.cons output tail) =
      source.sourceValue (Fin.cons 0 (Fin.cons output tail)) +
      source.sourceValue (Fin.cons 1 (Fin.cons (1 + output) tail)) := by
  have hassign :
      (Fin.cons output tail) ∘ finRotate (n + 1) =
        Fin.append tail ![output] := by
    calc
      _ = Fin.snoc tail output := (Fin.snoc_eq_cons_rotate tail output).symm
      _ = Fin.append tail ![output] := by
        simpa using (Fin.append_right_eq_snoc tail ![output]).symm
  unfold caiFuActualAdjacentParityMerge
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [PaletteFormalBoundary.sourceValue_rotate]
  change (caiFuActualAdjacentParityMergeRaw n hn source gate).sourceValue
    ((Fin.cons output tail) ∘ finRotate (n + 1)) = _
  rw [hassign]
  exact caiFuActualAdjacentParityMergeRaw_xor n hn source gate tail output

/-- Move any cyclic cut to the first two source ports before the
adjacent parity merge.  The output still has its left leg first. -/
def caiFuActualAdjacentParityMergeAtCut
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette
      (Fin.cons true (fun _ : Fin n => false)) :=
  caiFuActualAdjacentParityMerge n hn
    ((source.rotateN steps).relabelColour
      (caiFuAllNegative_rotateWord steps (n + 2))) gate

/-- Exact XOR-lift readout for any cyclic placement of the selected
adjacent source pair.  `rotateAssignmentN` is the explicit inverse
coordinate permutation back to the original source. -/
theorem caiFuActualAdjacentParityMergeAtCut_xor
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeAtCut n hn steps source gate).sourceValue
        (Fin.cons output tail) =
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 0 (Fin.cons output tail))) +
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 1
            (Fin.cons (1 + output) tail))) := by
  unfold caiFuActualAdjacentParityMergeAtCut
  rw [caiFuActualAdjacentParityMerge_xor]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]

/-- An explicit listed right binary equality can return the free
parity leg to the all-right shore. -/
structure CaiFuNamedRightEqualityTwo (palette : Palette K 2) where
  label : Fin palette.right.length
  arityEq : (palette.right.get label).arity = 2
  table : ∀ first second : Fin 2,
    (palette.right.get label).table
      (![first, second] ∘ Fin.cast arityEq) =
        if first = second then 1 else 0

/-- The two-port boundary of a named right binary equality. -/
def CaiFuNamedRightEqualityTwo.boundary
    (equality : CaiFuNamedRightEqualityTwo palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette true equality.label 2 equality.arityEq

/-- The named right binary equality has the equality table as its value. -/
theorem CaiFuNamedRightEqualityTwo.boundary_table
    (equality : CaiFuNamedRightEqualityTwo palette)
    (first second : Fin 2) :
    equality.boundary.sourceValue ![first, second] =
      if first = second then 1 else 0 := by
  have hsource : equality.boundary.sourceValue =
      fun assignment => (palette.right.get equality.label).table
        (assignment ∘ Fin.cast equality.arityEq) := by
    simpa [CaiFuNamedRightEqualityTwo.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette true equality.label 2 equality.arityEq)
  rw [hsource]
  exact equality.table first second

end SymPlGH.Bridge
