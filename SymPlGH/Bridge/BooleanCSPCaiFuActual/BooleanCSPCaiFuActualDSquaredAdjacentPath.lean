module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredRightReturn
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroCap

/-!
# Physical adjacent D-squared flips at a selected ordered pair

Move any ordinary adjacent pair to the final two ports, attach the
actual D-squared block, turn its outputs back to the right shore, then
restore the original boundary cut. The pointwise table below keeps the
rotation of the assignment explicit before the path algebra is used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Flip only the final two bits of an ordered Boolean boundary. -/
def caiFuLastPairFlipAssignment (n : ℕ)
    (bits : Fin (n + 2) → Fin 2) : Fin (n + 2) → Fin 2 :=
  Fin.append (bits ∘ Fin.castAdd 2)
    ![caiFuPairFlipBit (bits (Fin.natAdd n (0 : Fin 2))),
      caiFuPairFlipBit (bits (Fin.natAdd n (1 : Fin 2)))]

private theorem lastPair_assignmentDecomp (n : ℕ)
    (bits : Fin (n + 2) → Fin 2) :
    Fin.append (bits ∘ Fin.castAdd 2)
      ![bits (Fin.natAdd n (0 : Fin 2)),
        bits (Fin.natAdd n (1 : Fin 2))] = bits := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · fin_cases j <;> rw [Fin.append_right] <;> rfl

/-- The all-right D-squared join acts on an arbitrary input tuple by
flipping its final two coordinates. -/
theorem caiFuActualDSquaredAdjacentLast_right_value
    (n : ℕ) (hn : 0 < n)
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (bits : Fin (n + 2) → Fin 2) :
    (caiFuActualMixedPairReturnRight n caps
      (caiFuActualDSquaredAdjacentLast n hn source block)).sourceValue bits =
      scalar * source.sourceValue (caiFuLastPairFlipAssignment n bits) := by
  let head : Fin n → Fin 2 := bits ∘ Fin.castAdd 2
  let x := bits (Fin.natAdd n (0 : Fin 2))
  let y := bits (Fin.natAdd n (1 : Fin 2))
  have hbits : Fin.append head ![x,y] = bits :=
    lastPair_assignmentDecomp n bits
  rw [← hbits]
  simpa [caiFuLastPairFlipAssignment, Function.comp_def] using
    (caiFuActualDSquaredAdjacentLast_right_table n hn caps source
      block scalar hblock head x y)

/-- Place ordered adjacent ports `i,i+1` at the end before the D²
join and restore the original cut afterward. Every intermediate
operation is an actual planar boundary operation. -/
noncomputable def caiFuActualAdjacentPairFlipAt
    (n : ℕ) (hn : 0 < n) (i : Fin (n + 1))
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false) :=
  let rotated := (source.rotateN (n - i.val)).relabelColour
    (caiFuAllNegative_rotateWord (n - i.val) (n + 2))
  let flipped := caiFuActualMixedPairReturnRight n caps
    (caiFuActualDSquaredAdjacentLast n hn rotated block)
  (flipped.rotateN (i.val + 2)).relabelColour
    (caiFuAllNegative_rotateWord (i.val + 2) (n + 2))

/-- Exact pointwise table before simplifying the conjugated cyclic
rotation into the two selected coordinate toggles. -/
theorem caiFuActualAdjacentPairFlipAt_rotatedValue
    (n : ℕ) (hn : 0 < n) (i : Fin (n + 1))
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (bits : Fin (n + 2) → Fin 2) :
    (caiFuActualAdjacentPairFlipAt n hn i caps source block).sourceValue
        bits =
      scalar * source.sourceValue
        (rotateAssignmentN (n - i.val)
          (caiFuLastPairFlipAssignment n
            (rotateAssignmentN (i.val + 2) bits))) := by
  unfold caiFuActualAdjacentPairFlipAt
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuActualDSquaredAdjacentLast_right_value n hn
    caps _ block scalar hblock]
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]

/-- The selected ordered adjacent pair action on assignments. -/
def caiFuAdjacentPairFlipAssignment (n : ℕ)
    (i : Fin (n + 1)) (bits : Fin (n + 2) → Fin 2) :
    Fin (n + 2) → Fin 2 :=
  fun port => if port.val = i.val ∨ port.val = i.val + 1 then
    caiFuPairFlipBit (bits port) else bits port

private theorem lastPairFlip_apply (n : ℕ)
    (bits : Fin (n + 2) → Fin 2) (port : Fin (n + 2)) :
    caiFuLastPairFlipAssignment n bits port =
      if n ≤ port.val then caiFuPairFlipBit (bits port) else bits port := by
  refine Fin.addCases (fun left => ?_) (fun right => ?_) port
  · have hnot : ¬ n ≤ (Fin.castAdd 2 left : Fin (n + 2)).val := by
      simp only [Fin.val_castAdd]
      omega
    simp [caiFuLastPairFlipAssignment]
  · fin_cases right <;>
      simp [caiFuLastPairFlipAssignment]

private theorem rotatedPair_is_selected (n : ℕ) (i : Fin (n + 1))
    (port : Fin (n + 2)) :
    n ≤ (port + Fin.ofNat (n + 2) (n - i.val)).val ↔
      port.val = i.val ∨ port.val = i.val + 1 := by
  have : NeZero (n + 2) := ⟨by omega⟩
  rw [Fin.val_add, Fin.val_ofNat,
    Nat.mod_eq_of_lt (by omega : n - i.val < n + 2)]
  by_cases hlt : port.val + (n - i.val) < n + 2
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega :
        port.val + (n - i.val) - (n + 2) < n + 2)]
    omega

private theorem rotatedPair_roundtrip (n : ℕ) (i : Fin (n + 1))
    (bits : Fin (n + 2) → Fin 2) :
    rotateAssignmentN (n - i.val)
      (rotateAssignmentN (i.val + 2) bits) = bits := by
  have : NeZero (n + 2) := ⟨by omega⟩
  have hsum :
      Fin.ofNat (n + 2) (n - i.val) +
        Fin.ofNat (n + 2) (i.val + 2) = 0 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n - i.val < n + 2)]
    have heq : (n - i.val) + (i.val + 2) = n + 2 := by omega
    calc
      ((n - i.val) + (i.val + 2) % (n + 2)) % (n + 2) =
          (((n - i.val) % (n + 2)) +
            ((i.val + 2) % (n + 2))) % (n + 2) := by
            rw [Nat.mod_eq_of_lt (by omega : n - i.val < n + 2)]
      _ = ((n - i.val) + (i.val + 2)) % (n + 2) :=
        (Nat.add_mod _ _ _).symm
      _ = 0 := by rw [heq]; simp
  funext port
  rw [rotateAssignmentN_apply, rotateAssignmentN_apply]
  rw [add_assoc, hsum]
  simp

/-- Conjugating the final-pair flip by the physical cyclic cut is
literally the selected ordered adjacent pair flip. -/
theorem rotatedLastPairFlip_eq_adjacent (n : ℕ)
    (i : Fin (n + 1)) (bits : Fin (n + 2) → Fin 2) :
    rotateAssignmentN (n - i.val)
        (caiFuLastPairFlipAssignment n
          (rotateAssignmentN (i.val + 2) bits)) =
      caiFuAdjacentPairFlipAssignment n i bits := by
  have : NeZero (n + 2) := ⟨by omega⟩
  funext port
  rw [rotateAssignmentN_apply, lastPairFlip_apply]
  have hselected := rotatedPair_is_selected n i port
  have hround := congrFun (rotatedPair_roundtrip n i bits) port
  rw [rotateAssignmentN_apply] at hround
  change
    (if n ≤ (port + Fin.ofNat (n + 2) (n - i.val)).val then
      caiFuPairFlipBit
        (rotateAssignmentN (i.val + 2) bits
          (port + Fin.ofNat (n + 2) (n - i.val)))
    else rotateAssignmentN (i.val + 2) bits
      (port + Fin.ofNat (n + 2) (n - i.val))) =
      (if port.val = i.val ∨ port.val = i.val + 1 then
        caiFuPairFlipBit (bits port) else bits port)
  by_cases hleft : n ≤ (port + Fin.ofNat (n + 2) (n - i.val)).val
  · have hright := hselected.mp hleft
    simp only [hleft, hright, ↓reduceIte]
    exact congrArg caiFuPairFlipBit hround
  · have hright : ¬(port.val = i.val ∨ port.val = i.val + 1) :=
      fun h => hleft (hselected.mpr h)
    simp only [hleft, hright, ↓reduceIte]
    exact hround

/-- Exact physical action at an arbitrary adjacent pair in the
original all-right port order. -/
theorem caiFuActualAdjacentPairFlipAt_value
    (n : ℕ) (hn : 0 < n) (i : Fin (n + 1))
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (bits : Fin (n + 2) → Fin 2) :
    (caiFuActualAdjacentPairFlipAt n hn i caps source block).sourceValue
        bits =
      scalar * source.sourceValue
        (caiFuAdjacentPairFlipAssignment n i bits) := by
  rw [caiFuActualAdjacentPairFlipAt_rotatedValue n hn i caps source
    block scalar hblock bits,
    rotatedLastPairFlip_eq_adjacent]

end SymPlGH.Bridge
