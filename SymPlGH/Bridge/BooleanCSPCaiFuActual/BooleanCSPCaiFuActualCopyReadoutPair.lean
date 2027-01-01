module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualParityReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledBooleanBranch
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerFixedCopies

/-!
# Physical equality readout of two extreme table entries

The first gadget in Cai–Fu's distinct-value lemma connects every
remaining port of one right signature to a single left equality
corolla. The same checked planar bundle used for the parity readout
performs this contraction. Its output is the two extreme entries of
the right table, in their ordered zero/one positions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {F : Type} [Field F]

/-- A named left equality corolla whose first port is the surviving
output and whose other ports meet the right boundary in reverse
cyclic order. -/
structure CaiFuCopyReadoutGateResource
    (palette : Palette F 2) (arity : ℕ) where
  label : Fin palette.left.length
  arityEq : (palette.left.get label).arity = 1 + arity
  table : ∀ (output : Fin 2) (middle : Fin arity → Fin 2),
    (palette.left.get label).table
        ((Fin.append ![output] (middle ∘ Fin.revPerm)) ∘
          Fin.cast arityEq) =
      if middle = (fun _ => output) then 1 else 0

/-- The resource is a literal one-vertex planar boundary. -/
def CaiFuCopyReadoutGateResource.boundary
    {palette : Palette F 2} {arity : ℕ}
    (gate : CaiFuCopyReadoutGateResource palette arity) :
    PaletteFormalBoundary palette
      (fun _ : Fin (1 + arity) => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette false
    gate.label (1 + arity) gate.arityEq

/-- The copy readout gate has value one at an output bit and middle word exactly when every middle
    bit equals the output bit, and zero otherwise. -/
theorem CaiFuCopyReadoutGateResource.boundary_table
    {palette : Palette F 2} {arity : ℕ}
    (gate : CaiFuCopyReadoutGateResource palette arity)
    (output : Fin 2) (middle : Fin arity → Fin 2) :
    gate.boundary.sourceValue
        (Fin.append ![output] (middle ∘ Fin.revPerm)) =
      if middle = (fun _ => output) then 1 else 0 := by
  have hsource : gate.boundary.sourceValue =
      fun assignment => (palette.left.get gate.label).table
        (assignment ∘ Fin.cast gate.arityEq) := by
    simpa [CaiFuCopyReadoutGateResource.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false gate.label (1 + arity) gate.arityEq)
  rw [hsource]
  exact gate.table output middle

def caiFuCopyReadoutGateOfGet
    (palette : Palette F 2) (arity : ℕ)
    (label : Fin palette.left.length)
    (signature : Statement.Signature F 2)
    (hget : palette.left.get label = signature)
    (harity : signature.arity = 1 + arity)
    (htable : ∀ (output : Fin 2)
      (middle : Fin arity → Fin 2),
      signature.table
          ((Fin.append ![output] (middle ∘ Fin.revPerm)) ∘
            Fin.cast harity) =
        if middle = (fun _ => output) then 1 else 0) :
    CaiFuCopyReadoutGateResource palette arity := by
  cases hget
  exact ⟨label, harity, htable⟩

/-- The input-paid bounded direct-copy palette supplies the exact
left equality corolla for every right source arity within its bound. -/
def caiFuBoundedCopyReadoutGate
    (right : List (Statement.Signature F 2))
    (bound arity : ℕ) (hbound : arity ≤ bound) :
    CaiFuCopyReadoutGateResource
      (caiFuBoundedCopyPalette right bound) arity := by
  let label : Fin (caiFuBoundedCopyPalette right bound).left.length :=
    ⟨1 + arity, by simp [caiFuBoundedCopyPalette]; omega⟩
  have hget :
      (caiFuBoundedCopyPalette right bound).left.get label =
        caiFuCopySignature (1 + arity) := by
    simp [label, caiFuBoundedCopyPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range]
  apply caiFuCopyReadoutGateOfGet
    (caiFuBoundedCopyPalette right bound) arity label
    (caiFuCopySignature (1 + arity)) hget rfl
  intro output middle
  have hrev :
      (middle ∘ Fin.revPerm) =
          (fun _ : Fin arity => output) ↔
        middle = (fun _ : Fin arity => output) := by
    constructor
    · intro h
      funext port
      have hv := congrFun h (Fin.rev port)
      simpa [Function.comp_def] using hv
    · intro h
      rw [h]
      rfl
  change (caiFuCopySignature (F := F) (1 + arity)).table
      (Fin.append ![output] (middle ∘ Fin.revPerm)) = _
  simpa [hrev] using
    (caiFuCopySignature_append_table
      (F := F) arity ![output]
        (middle ∘ Fin.revPerm))

/-- The actual planar equality contraction reads precisely the two
constant-colour entries, with no cancellation or normalization. -/
theorem CaiFuCopyReadoutGateResource.actualReadout_value
    {palette : Palette F 2} {arity : ℕ}
    (gate : CaiFuCopyReadoutGateResource palette arity)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (output : Fin 2) :
    (caiFuActualParityReadoutBoundary palette arity
      gate.boundary right).sourceValue ![output] =
      right.sourceValue (fun _ => output) := by
  rw [caiFuActualParityReadoutBoundary_sum]
  simp only [gate.boundary_table]
  simp

end SymPlGH.Bridge
