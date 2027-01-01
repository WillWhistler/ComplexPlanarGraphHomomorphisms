module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentBeyond

/-!
# The unshaded bigon on records: the record after the vacuum step (Theorem 14.10, `The content`)

At the dart `i` of the bigon, the stored form of the content of the disk is `J(β_{N'} ⊗ β_N)`. When the left wire `N`
is present, its base vector leaves the disk (`Record.vacFull`): the trees, the program and the readings change as in
`Record.vacTrees` for the letter `M = wire N`; the disk reads the emitted vector (`vacDiskStep`); the face beyond the
stem of the deleted `Q` reads its content with `β_N` at the place of the far side of the crossing (`vacBeyondStep`),
the items `Y₁` before that place and `Y₂` from it (`Record.vacSplit`). Without the left wire the record is kept. The
record step `vacRec` makes the vacuum step with given operations of the kit on forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The items of the face beyond before and from the place of `β_N`**: in the reading of the face holding `kb`
after `Record.vacTrees`, the items before the far side of the joined crossing, and (in the old strings) the far side
of the old crossing, if any, followed by the items after it. -/
def Record.vacSplit (r : Record) (i : ℕ) (M : Letter) : List RItem × List RItem :=
  let rd := Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0))
  let k := rd.findIdx fun it => decide (it.key = r.vacFreshKey ∧ it.side = some true)
  (rd.take k, ((r.vacCross i).map fun x => (⟨x.1, some true, x.2.1⟩ : RItem)).toList ++ rd.drop (k + 1))

section Full

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record after the vacuum step** at the dart `i` (proof of Theorem 14.10, `The content`). -/
def Record.vacFull (ops : KitFormOps K Kt letters bank Gen) (r : Record) (i : ℕ) : Record :=
  let fi := r.vacFaceIdx i
  match r.formOfNode (r.faces.getD fi ([], [], 0)).2.2 with
  | none => r
  | some fm =>
    match fm.left with
    | none => r
    | some N =>
      let M := K.wire N
      let r₂ := vacDiskStep ops ops.unitTag r.program.length fi fm (r.vacTrees i M)
      let fj := r.vacFaceIdx (r.graph.vacKb i)
      match r.formOfNode (r.faces.getD fj ([], [], 0)).2.2 with
      | none => r₂
      | some fm₂ => vacBeyondStep ops r N r.program.length fj fm₂ (r.vacSplit i M).1 (r.vacSplit i M).2 r₂

end Full

/-- **The vacuum step on records**, with the operations `ops` of the kit on forms. -/
def Record.vacRec {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record)
    (i : ℕ) : Record :=
  r.vacFull ops i

end SymPlGH.Paper.Section14Record
