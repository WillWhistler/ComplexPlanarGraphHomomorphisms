module

public import SymPlGH.Bridge.Group.GroupActualAnnularHostSpider
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorLastCollar
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Group.GroupActualAnnularHostSwap
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
/-!
# Finite actual host-wire schedules beside one annular tail

A schedule uses adjacent actual self-swaps and equality tripods to
identify host coordinates. Its final port is always the physical
tail. The schedule records its exact assignment action independently
of any choice of tensor values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Insert a second copy of the final host label immediately before
the physical tail. -/
def annularDuplicateLastHost (a : ℕ)
    (assignment : Fin ((a+1)+1) → Domain d) :
    Fin ((a+2)+1) → Domain d :=
  let earlier := Fin.init (Fin.init assignment)
  let output := (Fin.init assignment) (Fin.last a)
  let tail := assignment (Fin.last (a+1))
  Fin.append (Fin.append earlier ![output,output]) ![tail]

/-- The output assignment splits into its earlier host interval,
final host label, and final physical tail. -/
theorem annularLastHostAssignment_split (a : ℕ)
    (assignment : Fin ((a+1)+1) → Domain d) :
    assignment =
      Fin.append
        (Fin.append (Fin.init (Fin.init assignment))
          ![(Fin.init assignment) (Fin.last a)])
        ![assignment (Fin.last (a+1))] := by
  rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc]
  simp only [Matrix.cons_val_zero]
  rw [Fin.snoc_init_self (Fin.init assignment),
    Fin.snoc_init_self assignment]

/-- A finite plan whose input and output widths count host ports;
the physical tail is an additional final port at every stage. -/
inductive AnnularHostWireSchedule : ℕ → ℕ → Type
  | identity (width : ℕ) : AnnularHostWireSchedule width width
  | cross {source : ℕ} (left right : ℕ)
      (before : AnnularHostWireSchedule source (left+2+right)) :
      AnnularHostWireSchedule source (left+2+right)
  | identify {source a : ℕ}
      (before : AnnularHostWireSchedule source (a+2)) :
      AnnularHostWireSchedule source (a+1)

/-- Run the second finite host-wire schedule after the first. -/
def AnnularHostWireSchedule.append
    {source middle target : ℕ}
    (first : AnnularHostWireSchedule source middle)
    (second : AnnularHostWireSchedule middle target) :
    AnnularHostWireSchedule source target :=
  match second with
  | .identity _ => first
  | .cross left right before =>
      .cross left right (first.append before)
  | .identify before => .identify (first.append before)

/-- Transport only the recorded output width of a schedule. -/
def AnnularHostWireSchedule.castTarget
    {source target target' : ℕ}
    (schedule : AnnularHostWireSchedule source target)
    (h : target = target') :
    AnnularHostWireSchedule source target' := by
  cases h
  exact schedule

/-- Number of actual self-swaps used by a schedule. -/
def AnnularHostWireSchedule.crossCount
    {source target : ℕ} :
    AnnularHostWireSchedule source target → ℕ
  | .identity _ => 0
  | .cross _ _ before => before.crossCount + 1
  | .identify before => before.crossCount

set_option backward.proofsInPublic true in
/-- Interpret a finite schedule as an actual palette boundary. -/
noncomputable def AnnularHostWireSchedule.compile
    {palette : Palette F d} {source target : ℕ}
    (schedule : AnnularHostWireSchedule source target)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (source+1) => true))
    (swap : ActualMixedUnitSwap palette true)
    (spider : ActualAnnularHostSpider palette) :
    PaletteFormalBoundary palette
      (fun _ : Fin (target+1) => true) :=
  match schedule with
  | .identity _ => host
  | .cross left right before => by
      let e : (left+2+right)+1 = (left+2)+(right+1) := by omega
      let previous := before.compile host swap spider
      let shaped := (previous.castPortCount e).relabelColour (by rfl)
      let crossed := actualAnnularHostAdjacentSwap left right shaped swap
      exact (crossed.castPortCount e.symm).relabelColour (by rfl)
  | .identify before =>
      actualAnnularLastHostIdentify _
        (before.compile host swap spider) spider

/-- The assignment seen by the original host after a finite wire
schedule. Adjacent crossings transpose labels and each tripod
duplicates the selected final host label. -/
noncomputable def AnnularHostWireSchedule.pullAssignment
    {source target : ℕ}
    (schedule : AnnularHostWireSchedule source target) :
    (Fin (target+1) → Domain d) →
      Fin (source+1) → Domain d :=
  match schedule with
  | .identity _ => id
  | .cross left right before =>
      let e : (left+2+right)+1 = (left+2)+(right+1) := by omega
      fun assignment =>
        before.pullAssignment
          ((adjacentSwapAssignment left (right+1)
            (assignment ∘ Fin.cast e.symm)) ∘ Fin.cast e)
  | .identify before =>
      fun assignment =>
        before.pullAssignment (annularDuplicateLastHost _ assignment)

/-- A finite schedule has exactly its declared assignment action,
with coefficient one and an untouched final physical tail. -/
theorem AnnularHostWireSchedule.compile_value
    {palette : Palette F d} {source target : ℕ}
    (schedule : AnnularHostWireSchedule source target)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (source+1) => true))
    (swap : ActualMixedUnitSwap palette true)
    (spider : ActualAnnularHostSpider palette)
    (assignment : Fin (target+1) → Domain d) :
    (schedule.compile host swap spider).sourceValue assignment =
      host.sourceValue (schedule.pullAssignment assignment) := by
  induction schedule with
  | identity => rfl
  | cross left right before ih =>
      simp only [AnnularHostWireSchedule.compile,
        AnnularHostWireSchedule.pullAssignment,
        PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_castPortCount]
      rw [actualAnnularHostAdjacentSwap_value]
      exact ih _
  | identify before ih =>
      let earlier := Fin.init (Fin.init assignment)
      let output := (Fin.init assignment) (Fin.last _)
      let tail := assignment (Fin.last _)
      calc
        ((AnnularHostWireSchedule.identify before).compile
          host swap spider).sourceValue assignment =
            (actualAnnularLastHostIdentify _
              (before.compile host swap spider) spider).sourceValue
              (Fin.append (Fin.append earlier ![output]) ![tail]) := by
          rw [annularLastHostAssignment_split _ assignment]
          rfl
        _ = (before.compile host swap spider).sourceValue
              (annularDuplicateLastHost _ assignment) := by
          rw [actualAnnularLastHostIdentify_copyValue]
          rfl
        _ = host.sourceValue
              (before.pullAssignment
                (annularDuplicateLastHost _ assignment)) := ih _
        _ = host.sourceValue
          ((AnnularHostWireSchedule.identify before).pullAssignment
            assignment) := rfl

end SymPlGH.Bridge
