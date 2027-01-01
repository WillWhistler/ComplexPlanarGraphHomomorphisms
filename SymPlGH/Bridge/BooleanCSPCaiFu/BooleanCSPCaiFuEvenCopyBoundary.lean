module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue

/-!
# Actual higher even copies from four ports and a wire

An equality wire transfers one left port to the right shore. Join
that port of a four-copy boundary to a supplied left copy to add two
external ports. Each constant assignment has exactly one internal
extension.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

noncomputable section
open scoped Classical

variable {K : Type} [Field K] {palette : Palette K 2}

/-- A positive-arity copy has weight one exactly on constant assignments. -/
theorem caiFuCopySignature_positive_readout {arity : ℕ} (positive : 0 < arity)
    (assignment : Fin arity → Fin 2) :
    (caiFuCopySignature (F := K) arity).table assignment =
      if ∃ bit : Fin 2, assignment = fun _ => bit then 1 else 0 := by
  by_cases zero : (assignment = fun _ => 0)
  · have one : (assignment ≠ fun _ => 1) := by
      intro one
      have impossible := congrFun (zero.symm.trans one) ⟨0, positive⟩
      exact (by decide : (0 : Fin 2) ≠ 1) impossible
    have supported : ∃ bit : Fin 2, assignment = fun _ => bit := ⟨0, zero⟩
    simp only [caiFuCopySignature, ite_eq_left zero, ite_eq_right one, add_zero, ite_eq_left supported]
  · by_cases one : (assignment = fun _ => 1)
    · have supported : ∃ bit : Fin 2, assignment = fun _ => bit := ⟨1, one⟩
      simp only [caiFuCopySignature, ite_eq_right zero, ite_eq_left one, zero_add, ite_eq_left supported]
    · have unsupported : ¬ ∃ bit : Fin 2, assignment = fun _ => bit := by
        rintro ⟨bit, uniform⟩
        fin_cases bit
        · exact zero uniform
        · exact one uniform
      simp only [caiFuCopySignature, ite_eq_right zero, ite_eq_right one, add_zero, ite_eq_right unsupported]

private theorem pairAssignment (u v : Fin 2) :
    Fin.cons u (fun _ : Fin 1 => v) = (![u,v] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

def copyFourWithLastWire
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (Fin.snoc (fun _ : Fin 3 => true) false) :=
  ((eqFour.attachTwoPortAtFirst wire (by decide)).rotateBack).relabelColour <| by
    funext i
    fin_cases i <;> decide

private theorem copyFourWithLastWire_value
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (copy : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (assignment : Fin 4 → Fin 2) :
    (copyFourWithLastWire eqFour wire).sourceValue assignment =
      if ∃ bit : Fin 2, assignment = fun _ => bit then 1 else 0 := by
  rw [copyFourWithLastWire, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateBack,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  let rotate := (finRotate 4).symm
  let rotated := assignment ∘ rotate
  change (∑ bit : Fin 2, eqFour.sourceValue (Fin.cons bit (Fin.tail rotated)) *
    wire.sourceValue (Fin.cons bit (fun _ : Fin 1 => rotated 0))) = _
  simp_rw [pairAssignment, wireValue, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Fin.cons_self_tail, copy]
  rw [caiFuCopySignature_positive_readout (by decide)]
  have invariant : (∃ bit : Fin 2, rotated = fun _ => bit) ↔
      ∃ bit : Fin 2, assignment = fun _ => bit := by
    constructor
    · rintro ⟨bit, uniform⟩
      refine ⟨bit, ?_⟩
      funext i
      obtain ⟨j, rfl⟩ := rotate.surjective i
      exact congrFun uniform j
    · rintro ⟨bit, uniform⟩
      refine ⟨bit, ?_⟩
      funext i
      exact congrFun uniform (rotate i)
  simp only [invariant]

theorem cons_true (arity : ℕ) :
    (fun _ : Fin (arity + 1) => true) = Fin.cons true (fun _ : Fin arity => true) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem BooleanCSPCaiFuEvenCopyBoundary.appendTrue (a b : ℕ) :
    Fin.append (fun _ : Fin a => true) (fun _ : Fin b => true) =
      (fun _ : Fin (a+b) => true) := by
  funext i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
open BooleanCSPCaiFuEvenCopyBoundary

/-- Attach one four-copy through a right equality wire to a nonempty
left copy, increasing its arity by two. -/
def caiFuEvenCopyStep (arity : ℕ)
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (old : PaletteFormalBoundary palette (fun _ : Fin (arity+1) => true)) :
    PaletteFormalBoundary palette (fun _ : Fin (3+arity) => true) :=
  (lastFirstJoin (a := 3) (b := arity) (by decide) palette
    (fun _ => true) (fun _ => true) (copyFourWithLastWire eqFour wire)
    (old.relabelColour (cons_true arity))).relabelColour (appendTrue 3 arity)

/-- If the four-port gadget is the copy signature, the wire is the identity, and the old boundary
    is the copy signature of arity `arity + 1`, one even copy step gives the copy signature of
    arity `3 + arity`. -/
theorem caiFuEvenCopyStep_value (arity : ℕ)
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (old : PaletteFormalBoundary palette (fun _ : Fin (arity+1) => true))
    (fourValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (oldValue : old.sourceValue = (caiFuCopySignature (F := K) (arity+1)).table) :
    (caiFuEvenCopyStep arity eqFour wire old).sourceValue =
      (caiFuCopySignature (F := K) (3+arity)).table := by
  funext assignment
  rw [caiFuEvenCopyStep, PaletteFormalBoundary.sourceValue_relabelColour]
  rw [lastFirstJoin_copyTable (a := 3) (b := arity) (by decide) palette
    (fun _ => true) (fun _ => true) (copyFourWithLastWire eqFour wire)
    (old.relabelColour (cons_true arity)) (copyFourWithLastWire_value eqFour wire fourValue wireValue)]
  · exact (caiFuCopySignature_positive_readout (by omega) assignment).symm
  · intro boundary
    rw [PaletteFormalBoundary.sourceValue_relabelColour, oldValue]
    exact caiFuCopySignature_positive_readout (by omega) boundary

def castCopy {oldWidth newWidth : ℕ} (same : oldWidth = newWidth)
    (boundary : PaletteFormalBoundary palette (fun _ : Fin oldWidth => true)) :
    PaletteFormalBoundary palette (fun _ : Fin newWidth => true) :=
  (boundary.castPortCount same).relabelColour rfl

private theorem castCopy_value {oldWidth newWidth : ℕ} (same : oldWidth = newWidth)
    (boundary : PaletteFormalBoundary palette (fun _ : Fin oldWidth => true))
    (value : boundary.sourceValue = (caiFuCopySignature (F := K) oldWidth).table) :
    (castCopy same boundary).sourceValue = (caiFuCopySignature (F := K) newWidth).table := by
  subst newWidth
  simpa [castCopy, Function.comp_def] using value

variable (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
variable (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))

/-- Build any even left copy of width at least four. -/
def caiFuEvenCopy : (steps : ℕ) → PaletteFormalBoundary palette (fun _ : Fin (2 * steps + 4) => true)
  | 0 => eqFour
  | steps + 1 => castCopy (by omega) (caiFuEvenCopyStep (2 * steps + 3) eqFour wire
      (castCopy (by omega) (caiFuEvenCopy steps)))

/-- Chaining `steps` wires onto an arity-four equality gives the equality of arity `2 * steps + 4`. -/
theorem caiFuEvenCopy_value
    (fourValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (steps : ℕ) :
    (caiFuEvenCopy eqFour wire steps).sourceValue = (caiFuCopySignature (F := K) (2 * steps + 4)).table := by
  induction steps with
  | zero => exact fourValue
  | succ steps ih =>
      simp only [caiFuEvenCopy]
      exact castCopy_value _ _ (caiFuEvenCopyStep_value _ eqFour wire _
        fourValue wireValue (castCopy_value _ _ ih))

/-- For every even arity at least four there is a boundary of that arity with the copy value. -/
theorem exists_caiFuEvenCopy_value
    (fourValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (arity : ℕ) (atLeast : 4 ≤ arity) (even : arity % 2 = 0) :
    ∃ copy : PaletteFormalBoundary palette (fun _ : Fin arity => true),
      copy.sourceValue = (caiFuCopySignature (F := K) arity).table := by
  let steps := (arity - 4) / 2
  have same : 2 * steps + 4 = arity := by dsimp [steps]; omega
  exact ⟨castCopy same (caiFuEvenCopy eqFour wire steps),
    castCopy_value same _ (caiFuEvenCopy_value eqFour wire fourValue wireValue steps)⟩

end

end SymPlGH.Bridge
