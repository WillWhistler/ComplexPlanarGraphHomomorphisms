module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacHead
public import SymPlGH.Paper.Section14RecordMoveWLPEmission

/-!
# The records along the move for one term at an unshaded doubled leaf (Lemma 14.11, Lemma 14.40)

The move for one term at the unshaded doubled leaf at `d` (`wlpStep`, with the emission of the kit `leafEmission`)
is followed on records with the program and the expressions of the record `F` after the move:

* `r.withProgOf F`, `r.withPEOf F`: the program, then the program and the expressions of `F`, the diagram staying;
* `Record.wlpTrackAlign`: the content of the bigon rotated by the items before the string `U` (`bigonPre`), as the
  aligned form of the bigon (`Record.leafAligned`) rotates it;
* `Record.wlpTrackPre`: the content of the face beyond the leg of `P_z` rotated to start at the far side of `U`
  (`Record.wlpPre`), as the move rotates the old content `ρ`;
* `Record.wlpTrackEmit`: the content of the bigon replaced by the emitted vector before its last rotation
  (`emitStep`), the readout leaf of (B2) read beside it and attached to the tree of the hub (`hubAddReadout`);
* `Record.wlpTrackRun`: the emitted vector rotated by the items it moves to the end (`Record.emitMoved`), so that the
  bigon reads the string of the stretch, the readout and the near side of `U`.

From the last of them the move merges the bigon into the face beyond (the juxtaposition, the closing along `U` and
the last rotation) and gives `F`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The tree of the hub with the readout leaf of (B2)**: the readout leaf with key `key` on the node `p`, attached
by the equality tensor of the cleared tree of the hub after the leg of `P_z`; the tree itself without a readout or
when it is not cleared. -/
def hubAddReadout : Option (ℕ × ℕ × ℕ) → RTree → RTree
  | some (key, k, p), T =>
    match hubSplit T with
    | some (some (κ, pU, inv), cz, th) => .equality (.cons (.crossing κ pU inv (.corner cz)) (.cons (.readout key k p 0) th))
    | some (none, cz, th) => .equality (.cons (.corner cz) (.cons (.readout key k p 0) th))
    | none => T
  | none, T => T

namespace Record

section Faces

variable (r : Record) (d : ℕ)

/-- The index of the bigon of the leaf at `d`: the face with the dart `d`. -/
def wlpBigonIdx : ℕ := r.faces.findIdx fun f => decide (d ∈ f.1)

/-- The index of the face beyond the leg of `P_z`: the face with the dart `leafKi d`. -/
def wlpBeyondIdx : ℕ := r.faces.findIdx fun f => decide (r.graph.leafKi d ∈ f.1)

/-- The reading of the bigon. -/
def wlpBigonReading : List RItem := Record.faceReading (r.faces.getD (r.wlpBigonIdx d) ([], [], 0))

/-- The reading of the face beyond. -/
def wlpBeyondReading : List RItem := Record.faceReading (r.faces.getD (r.wlpBeyondIdx d) ([], [], 0))

/-- **The reading of the aligned bigon**: from the string `U` on, then the items before it. -/
def wlpAlignedReading : List RItem :=
  (r.wlpBigonReading d).drop (r.bigonPre d).length ++ (r.wlpBigonReading d).take (r.bigonPre d).length

/-- **The reading of the rotated face beyond**: from the far side of `U` on, then the items before it. -/
def wlpPreReading : List RItem :=
  (r.wlpBeyondReading d).drop (r.wlpPre d).length ++ (r.wlpBeyondReading d).take (r.wlpPre d).length

end Faces

section Track

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (F : Record)

/-- The record with the program and the expressions of the emitted vector written after those of `r`, as the
content of the face beyond is written (`wlpContent`). -/
def wlpTrackS₀ : Record :=
  { r with program := r.program ++ (leafEmission ops cT dT).prog r d,
           exprs := r.exprs ++ (leafEmission ops cT dT).exprs r d }

/-- The stored form of the old content of the face beyond. -/
def wlpFormBeyond : BVForm :=
  (r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
    ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩

/-- The node of the old content of the face beyond rotated to start at the far side of `U`. -/
def wlpPreNode : ℕ :=
  (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) ((r.wlpPre d).map r.wlpItemPair)).2.node

/-- **The reading of the bigon with the emitted vector before its last rotation**: the readout of (B2) before the
aligned reading on the right side of the hub, after it on the left side. -/
def wlpEmitReading : List RItem :=
  if r.hubSide d then _root_.SymPlGH.Paper.Section14Record.readoutItems (r.leafReadout (leafEmission ops cT dT) d) ++ r.wlpAlignedReading d
  else r.wlpAlignedReading d ++ _root_.SymPlGH.Paper.Section14Record.readoutItems (r.leafReadout (leafEmission ops cT dT) d)

/-- The node of the emitted vector before its last rotation. -/
def wlpEmitNode : ℕ :=
  (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2.node

/-- The number of items that the last rotation of the emitted vector moves to the end. -/
def wlpMovedLen : ℕ :=
  (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
    ((r.leafAligned ops d).1.program.length + 1)).length

/-- **The reading of the bigon with the emitted vector**: the string of the stretch, the readout and the near side
of `U`. -/
def wlpRunReading : List RItem :=
  (r.wlpEmitReading ops cT dT d).drop (r.wlpMovedLen ops d) ++ (r.wlpEmitReading ops cT dT d).take (r.wlpMovedLen ops d)

/-- **The record with the aligned bigon.** -/
def wlpTrackAlign : Record :=
  if r.bigonPre d = [] then r.withPEOf F
  else (r.withPEOf F).rotWrap (r.wlpBigonIdx d) (r.wlpAlignedReading d) (r.leafAligned ops d).2.node

/-- **The record with the rotated face beyond.** -/
def wlpTrackPre : Record :=
  if r.wlpPre d = [] then r.wlpTrackAlign ops d F
  else (r.wlpTrackAlign ops d F).rotWrap (r.wlpBeyondIdx d) (r.wlpPreReading d) (r.wlpPreNode ops cT dT d)

/-- **The record with the emitted vector before its last rotation**: the content of the bigon is the emitted
vector, the bigon reads the readout of (B2) beside its aligned reading, and the readout is attached to the tree of
the hub. -/
def wlpTrackEmit : Record :=
  { r.wlpTrackPre ops cT dT d F with
    faces := (r.wlpTrackPre ops cT dT d F).faces.set (r.wlpBigonIdx d)
      (((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)).1, [r.wlpEmitReading ops cT dT d],
        r.wlpEmitNode ops cT d)
    vertexTrees := (r.wlpTrackPre ops cT dT d F).vertexTrees.map fun v =>
      if v.1 = r.graph.leafR₂ d then (v.1, hubAddReadout (r.leafReadout (leafEmission ops cT dT) d) v.2) else v }

/-- **The record with the emitted vector**: rotated by the items it moves to the end. -/
def wlpTrackRun : Record :=
  if r.wlpMovedLen ops d = 0 then r.wlpTrackEmit ops cT dT d F
  else (r.wlpTrackEmit ops cT dT d F).rotWrap (r.wlpBigonIdx d) (r.wlpRunReading ops cT dT d) (r.leafRun ops cT d).2.node

end Track

end Record

end SymPlGH.Paper.Section14Record
