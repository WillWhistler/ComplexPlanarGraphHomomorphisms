module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenCopyBoundary
public import SymPlGH.Bridge.Palette.PalettePartialContextValue

/-!
# The diagonal readout of a right boundary

A left copy ties all ports of the right boundary to one state and
leaves two ports open. Two right equality wires return the output to
the right shore while preserving its diagonal entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

noncomputable section
open scoped Classical

variable {K : Type} [Field K] {palette : Palette K 2}

def moveFirstThroughWire (boundary : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette ![false,true] :=
  (boundary.attachTwoPortAtFirst wire (by decide)).relabelColour <| by
    funext i
    fin_cases i <;> rfl

private theorem pairAssignment (u v : Fin 2) :
    Fin.cons u (fun _ : Fin 1 => v) = (![u,v] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem moveFirstThroughWire_value
    (boundary : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (weight : Fin 2 → K)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then weight u else 0)
    (u v : Fin 2) :
    (moveFirstThroughWire boundary wire).sourceValue ![u,v] = boundary.sourceValue ![u,v] * weight u := by
  rw [moveFirstThroughWire, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  have input (t : Fin 2) : Fin.cons t (Fin.tail ![u,v]) = (![t,v] : Fin 2 → Fin 2) := by
    funext i
    fin_cases i <;> rfl
  simp_rw [input, pairAssignment, wireValue]
  fin_cases u <;> simp [Fin.sum_univ_two]

/-- Replace both exposed left ports by the opposite ports of two
copies of a weighted right equality. -/
def caiFuLeftBinaryDressedRight (boundary : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  (((moveFirstThroughWire boundary wire).attachTwoPortAtLast wire (by decide)).rotate).relabelColour <| by
    funext i
    fin_cases i <;> rfl

/-- Dressing a binary boundary by a diagonal wire of weights `w` gives `boundary ![u, v] * w u * w
    v`. -/
theorem caiFuLeftBinaryDressedRight_value
    (boundary : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (weight : Fin 2 → K)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then weight u else 0)
    (u v : Fin 2) :
    (caiFuLeftBinaryDressedRight boundary wire).sourceValue ![u,v] =
      boundary.sourceValue ![u,v] * weight u * weight v := by
  rw [caiFuLeftBinaryDressedRight, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  have rotate : (![u,v] ∘ finRotate 2 : Fin 2 → Fin 2) = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  have rotateValue (val : (Fin 2 → Fin 2) → K) :
      rotateBoundaryTensorLinear 2 val ![u,v] = val ![v,u] :=
    congrArg val rotate
  rw [rotateValue, PaletteFormalBoundary.sourceValue_attachTwoPortAtLast, PaletteFormalBoundary.twoPortLastContract]
  have input (t : Fin 2) : Fin.snoc (Fin.tail ![v,u]) t = (![u,t] : Fin 2 → Fin 2) := by
    funext i
    fin_cases i <;> rfl
  simp_rw [input, pairAssignment, wireValue, moveFirstThroughWire_value boundary wire weight wireValue]
  fin_cases v <;> simp [Fin.sum_univ_two]

def copyContext (arity : ℕ)
    (copy : PaletteFormalBoundary palette (fun _ : Fin (arity + 2) => true)) :
    PaletteFormalBoundary palette
      (Fin.append (oppositeReversedWord (fun _ : Fin arity => false)) (fun _ : Fin 2 => true)) :=
  copy.relabelColour <| by
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [oppositeReversedWord]

def leftDiagonalReadout (arity : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin arity => false))
    (copy : PaletteFormalBoundary palette (fun _ : Fin (arity + 2) => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  right.partialContextContract palette (fun _ => false) (fun _ => true) (copyContext arity copy)

private theorem appendPair_constant_iff {arity : ℕ} (middle : Fin arity → Fin 2)
    (u v : Fin 2) :
    (∃ state : Fin 2, Fin.append middle ![u,v] = fun _ => state) ↔
      middle = (fun _ => u) ∧ u = v := by
  constructor
  · rintro ⟨state, uniform⟩
    have first : u = state := by
      simpa only [Fin.append_right, Matrix.cons_val_zero] using congrFun uniform (Fin.natAdd arity (0 : Fin 2))
    have last : v = state := by
      simpa only [Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero] using
        congrFun uniform (Fin.natAdd arity (1 : Fin 2))
    refine ⟨?_, first.trans last.symm⟩
    funext i
    exact (Fin.append_left middle ![u,v] i).symm.trans ((congrFun uniform (Fin.castAdd 2 i)).trans first.symm)
  · rintro ⟨equal, rfl⟩
    refine ⟨u, ?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [equal]
    · fin_cases j <;> simp

private theorem leftDiagonalReadout_value (arity : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin arity => false))
    (copy : PaletteFormalBoundary palette (fun _ : Fin (arity + 2) => true))
    (copyValue : copy.sourceValue = (caiFuCopySignature (F := K) (arity + 2)).table)
    (u v : Fin 2) :
    (leftDiagonalReadout arity right copy).sourceValue ![u,v] =
      if u = v then right.sourceValue (fun _ => u) else 0 := by
  rw [leftDiagonalReadout, PaletteFormalBoundary.sourceValue_partialContextContract]
  simp only [copyContext, PaletteFormalBoundary.sourceValue_relabelColour, copyValue]
  have read (middle : Fin arity → Fin 2) :
      (caiFuCopySignature (F := K) (arity+2)).table (Fin.append middle ![u,v]) =
        if middle = (fun _ => u) ∧ u = v then 1 else 0 := by
    rw [caiFuCopySignature_positive_readout (by omega : 0 < arity+2)]
    simp only [appendPair_constant_iff]
  change (∑ middle : Fin arity → Fin 2,
    right.sourceValue (middle ∘ Fin.revPerm) *
      (caiFuCopySignature (F := K) (arity+2)).table (Fin.append middle ![u,v])) = _
  simp_rw [read, mul_ite, mul_one, mul_zero]
  by_cases same : u = v
  · subst v
    simp [Finset.sum_ite_eq', Function.comp_def]
  · simp [same]

/-- Tie all original bits to one state and expose two right ports. -/
def caiFuActualEvenCopyDiagonal (arity : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin arity => false))
    (copy : PaletteFormalBoundary palette (fun _ : Fin (arity + 2) => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuLeftBinaryDressedRight (leftDiagonalReadout arity right copy) wire

/-- With a copy gadget and an identity wire, the even copy diagonal at `(u, v)` is the right
    boundary value at the constant `u` word when `u = v`, and `0` otherwise. -/
theorem caiFuActualEvenCopyDiagonal_value (arity : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin arity => false))
    (copy : PaletteFormalBoundary palette (fun _ : Fin (arity + 2) => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copyValue : copy.sourceValue = (caiFuCopySignature (F := K) (arity + 2)).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (u v : Fin 2) :
    (caiFuActualEvenCopyDiagonal arity right copy wire).sourceValue ![u,v] =
      if u = v then right.sourceValue (fun _ => u) else 0 := by
  rw [caiFuActualEvenCopyDiagonal, caiFuLeftBinaryDressedRight_value _ wire (fun _ => 1) wireValue,
    mul_one, mul_one, leftDiagonalReadout_value arity right copy copyValue]

end

end SymPlGH.Bridge
