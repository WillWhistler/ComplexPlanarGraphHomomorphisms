module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma47AdjacentMergeGeometry
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTernaryParityTransfer

/-!
# Adjacent XOR merge with a composite actual parity boundary

The left parity gate and the right equality wire may be actual planar
diagrams rather than named palette labels.  This is the interface needed
after transferring a right ternary parity row across equality collars.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
  SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Merging two adjacent ports by a parity gate sums the source over the two values whose exclusive
    or is the output. -/
theorem caiFuActualAdjacentParityMergeRawBoundary_xor
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (hgate : ∀ output x y : Fin 2,
      gate.sourceValue ![output, x, y] =
        if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeRawBoundary n hn source gate).sourceValue
        (Fin.append tail ![output]) =
      source.sourceValue (Fin.cons 0 (Fin.cons output tail)) +
      source.sourceValue (Fin.cons 1 (Fin.cons (1 + output) tail)) := by
  rw [caiFuActualAdjacentParityMergeRawBoundary_nested]
  simp_rw [hgate]
  fin_cases output <;> simp [Fin.sum_univ_two]

/-- First output leg left, remaining ordered ports right, for any
actual ternary boundary with the exact even-parity table. -/
def caiFuActualAdjacentParityMergeBoundary
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true)) :
    PaletteFormalBoundary palette
      (Fin.cons true (fun _ : Fin n => false)) :=
  (caiFuActualAdjacentParityMergeRawBoundary n hn source gate).rotate.relabelColour
    (caiFuParityMerge_rotatedWord n)

/-- The rotated adjacent parity merge sums the source over the two values whose exclusive or is the
    output. -/
theorem caiFuActualAdjacentParityMergeBoundary_xor
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (hgate : ∀ output x y : Fin 2,
      gate.sourceValue ![output, x, y] =
        if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeBoundary n hn source gate).sourceValue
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
  unfold caiFuActualAdjacentParityMergeBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  change (caiFuActualAdjacentParityMergeRawBoundary n hn source gate).sourceValue
    ((Fin.cons output tail) ∘ finRotate (n + 1)) = _
  rw [hassign]
  exact caiFuActualAdjacentParityMergeRawBoundary_xor
    n hn source gate hgate tail output

/-- The adjacent XOR merge of a source boundary at a cut, through a composite parity boundary. -/
def caiFuActualAdjacentParityMergeBoundaryAtCut
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true)) :
    PaletteFormalBoundary palette
      (Fin.cons true (fun _ : Fin n => false)) :=
  caiFuActualAdjacentParityMergeBoundary n hn
    ((source.rotateN steps).relabelColour
      (caiFuAllNegative_rotateWord steps (n + 2))) gate

/-- The adjacent parity merge at a cut sums the rotated source over the two values whose exclusive
    or is the output. -/
theorem caiFuActualAdjacentParityMergeBoundaryAtCut_xor
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (hgate : ∀ output x y : Fin 2,
      gate.sourceValue ![output, x, y] =
        if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeBoundaryAtCut n hn steps source gate).sourceValue
        (Fin.cons output tail) =
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 0 (Fin.cons output tail))) +
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 1
            (Fin.cons (1 + output) tail))) := by
  unfold caiFuActualAdjacentParityMergeBoundaryAtCut
  rw [caiFuActualAdjacentParityMergeBoundary_xor]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  exact hgate

/-- A composite right equality boundary transfers the free left leg
back to the all-right shore.  It need not be a named palette corolla. -/
def caiFuActualAdjacentParityMergeRightBoundary
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  ((caiFuActualAdjacentParityMergeBoundaryAtCut n hn steps source gate).attachTwoPortAtFirst
      rightEq (by simp)).relabelColour (by
        funext i
        cases i using Fin.cases <;> rfl)

/-- Merging two adjacent right ports through a parity gate gives the boundary whose value at a word
    is the sum of the source values over the two bit pairs of the given XOR. -/
theorem caiFuActualAdjacentParityMergeRightBoundary_xor
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (hgate : ∀ output x y : Fin 2,
      gate.sourceValue ![output, x, y] =
        if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (heq : ∀ x y : Fin 2, rightEq.sourceValue ![x, y] =
      if x = y then 1 else 0)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualAdjacentParityMergeRightBoundary
        n hn steps source gate rightEq).sourceValue
        (Fin.cons output tail) =
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 0 (Fin.cons output tail))) +
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 1
            (Fin.cons (1 + output) tail))) := by
  unfold caiFuActualAdjacentParityMergeRightBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [Fin.tail_cons, Fin.cons_zero]
  have hbox (x : Fin 2) :
      Fin.cons x (fun _ : Fin 1 => output) = ![x, output] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hbox, heq]
  fin_cases output <;>
    simp [caiFuActualAdjacentParityMergeBoundaryAtCut_xor,
      hgate]

/-- The transferred actual left parity boundary satisfies precisely
the ordered ternary table expected by the planar merge. -/
theorem caiFuActualLeftTernaryOfRight_ternaryTable
    (caps : ActualEqualityCaps palette)
    (rightParity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (hparity : ∀ bits : Fin 3 → Fin 2,
      rightParity.sourceValue bits =
        if booleanHammingWeight bits % 2 = 0 then 1 else 0)
    (output x y : Fin 2) :
    (caiFuActualLeftTernaryOfRight caps rightParity).sourceValue
        ![output, x, y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0 := by
  rw [caiFuActualLeftTernaryOfRight_value, hparity]
  fin_cases output <;> fin_cases x <;> fin_cases y <;>
    simp [booleanHammingWeight, Fin.sum_univ_three]

/-- The complete actual resource chain: left EQ₄ and right EQ₂ make
left EQ₂; three equality collars turn a right parity ternary into a
left parity ternary; the latter merges an adjacent pair of any right
boundary; and the right EQ₂ returns the free output leg to the right.
The result has exactly the two XOR-lift coefficients. -/
noncomputable def caiFuActualTransferredParityMergeRight
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (rightParity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x, y] =
      if x = y then 1 else 0) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  caiFuActualAdjacentParityMergeRightBoundary n hn steps source
    (caiFuActualLeftTernaryOfRight
      (caiFuTernaryParityTransferCaps eqFour rightEq hfour hright) rightParity)
    rightEq

/-- The transferred parity merge on the right reads the exclusive or of the merged ports. -/
theorem caiFuActualTransferredParityMergeRight_xor
    (n : ℕ) (hn : 0 < n) (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (rightParity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x, y] =
      if x = y then 1 else 0)
    (hparity : ∀ bits : Fin 3 → Fin 2,
      rightParity.sourceValue bits =
        if booleanHammingWeight bits % 2 = 0 then 1 else 0)
    (tail : Fin n → Fin 2) (output : Fin 2) :
    (caiFuActualTransferredParityMergeRight n hn steps source
        eqFour rightEq rightParity hfour hright).sourceValue
        (Fin.cons output tail) =
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 0 (Fin.cons output tail))) +
      source.sourceValue
          (rotateAssignmentN steps (Fin.cons 1
            (Fin.cons (1 + output) tail))) := by
  unfold caiFuActualTransferredParityMergeRight
  exact caiFuActualAdjacentParityMergeRightBoundary_xor
    n hn steps source _
    (caiFuActualLeftTernaryOfRight_ternaryTable
      _ rightParity hparity)
    rightEq hright tail output

end SymPlGH.Bridge
