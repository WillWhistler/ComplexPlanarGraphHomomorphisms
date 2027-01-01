module

public import SymPlGH.Paper.Section14RecordMoveM2FacesRot
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch
public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvClear

/-!
# The record before the contraction on the program of the rotated record (Lemma 14.8)

The rotation of the content of the white face around `z` (`m2RotStage`) extends the program and changes the content
of that face. The record before the move, with the program of the rotated record in place of its own
(`Record.withProgram`), agrees with the rotated record but for the expressions, the forms and the contents, and has
its program (`M2RotAgree.withProgram_left`, `M2RotAgree.withProgram_right`). So every part of the contraction read off
the graph, the trees, the readings and the program is the same for the two (`M2RotAgree.m2Nf_of_program`, ...). It
keeps the invariants of the run but those of the contents (`RunInvCore.withProgram`): the program only grows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A record with another program.** -/
def Record.withProgram (r : Record) (ws : WordProgram) : Record := { r with program := ws }

namespace M2RotAgree

variable {r r₁ : Record} (hA : M2RotAgree r r₁)
include hA

/-- The record with the program of the agreeing record agrees with the record. -/
theorem withProgram_left : M2RotAgree r (r.withProgram r₁.program) :=
  ⟨rfl, rfl, rfl, rfl, hA.program, rfl⟩

/-- The agreeing record agrees with the record with its program. -/
theorem withProgram_right : M2RotAgree (r.withProgram r₁.program) r₁ :=
  ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram]⟩, hA.q⟩

end M2RotAgree

/-! ## The parts of the contraction on records with one program -/

namespace M2RotAgree

variable {r r₁ : Record} (hA : M2RotAgree r r₁) (hp : r₁.program = r.program) (d : ℕ)
include hA hp

theorem m2Wy_of_program : r₁.m2Wy d = r.m2Wy d := by
  unfold Record.m2Wy; rw [hA.m2Fz, hp]

theorem m2Nf_of_program : r₁.m2Nf d = r.m2Nf d := by
  unfold Record.m2Nf; rw [hA.m2Fz, hA.m2Wy_of_program hp, hA.keyBound, hA.m2Tx, hA.m2Tx']

theorem m2St_of_program : r₁.m2St d = r.m2St d := by
  unfold Record.m2St; rw [hA.m2Fz, hA.keyBound, hA.m2Nf_of_program hp]

theorem m2Pn_of_program : r₁.m2Pn d = r.m2Pn d := by
  unfold Record.m2Pn; rw [hA.m2Fz, hp]

theorem m2OldLegs_of_program (nm : Naming) : r₁.m2OldLegs nm d = r.m2OldLegs nm d := by
  unfold Record.m2OldLegs; rw [hA.m2Interval, hA.m2z, hp]

theorem m2Naming_of_program (nm : Naming) (yf ys : List ℕ) : r₁.m2Naming nm d yf ys = r.m2Naming nm d yf ys := by
  unfold Record.m2Naming
  rw [hA.m2Interval, hA.m2z, hA.keyBound, hA.rerootAt, hA.graph, hp, hA.m2IK_eq, hA.m2OldLegs_of_program hp]

/-- The entries of a face after the contraction depend only on its darts and entries. -/
theorem m2FaceE_of_program {f f₁ : List ℕ × List (List RItem) × ℕ} (h₁ : f₁.1 = f.1) (h₂ : f₁.2.1 = f.2.1) :
    r₁.m2FaceE d f₁ = r.m2FaceE d f := by
  funext i
  unfold Record.m2FaceE
  rw [hA.m2St_of_program hp, hA.keyBound, hA.m2Tx, hA.m2Tx', hA.graph, hA.m2z, hA.m2Ra, hA.stretchItems, hA.m2Fz,
    hA.m2Wy_of_program hp, faceItems_congr h₁ h₂]

end M2RotAgree

/-! ## The invariants on the longer program -/

variable {K : RecordKit} {r r₁ : Record}

/-- **The record with the program of the rotated record keeps the invariants of the run but those of the
contents.** -/
theorem RunInvCore.withProgram (hK : K.DetachedLocal) (hI : RunInvCore K r) (hI₁ : RunInvCore K r₁)
    (hA : M2RotAgree r r₁) : RunInvCore K (r.withProgram r₁.program) := by
  have hE : r.Extends (r.withProgram r₁.program) := ⟨hA.program, ⟨[], by simp [Record.withProgram]⟩⟩
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hle := hE.programLength_le
  have hex : (r.withProgram r₁.program).exprs = r.exprs := rfl
  have hnv : ∀ i < r.exprs.length, nodeValue K (r.withProgram r₁.program) i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hE hI.backward hI.exprsBelow i hi
  have hlg : ∀ i < r.exprs.length, (r.withProgram r₁.program).exprLegs K i = r.exprLegs K i := fun i hi =>
    exprLegs_extend hK hE hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) i hi
  have htr : (r.withProgram r₁.program).trees = r₁.trees := by
    rw [hA.trees]; rfl
  exact
    { backward := hI₁.backward
      normal := hI.normal
      treesBelow := fun t ht => hI₁.treesBelow t (htr ▸ ht)
      fit := fun t ht => hI₁.fit t (htr ▸ ht)
      keyed := hI.keyed
      typed := wellTyped_extend hO hE fun i hold hi => absurd hi (by rw [hex]; omega)
      exprsBelow := fun e he => cvNodesBelow_mono hle e (hI.exprsBelow e he)
      exprLinear := hI.exprLinear
      exprBackward := hI.exprBackward
      contentsFree := hI.contentsFree
      contentLegs := fun f hf => by
        obtain ⟨tgt, hl⟩ := hI.contentLegs f hf
        exact ⟨tgt, by rw [hlg _ (lt_of_exprLegs_some hl), hl]⟩
      stretchesKeyed := hI.stretchesKeyed
      facesNodup := hI.facesNodup
      keysNodup := hI.keysNodup
      wordsNonempty := hI₁.wordsNonempty
      formItems := fun fm hfm => by
        obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems fm hfm
        exact ⟨src, tgt, by rw [hlg _ (lt_of_exprLegs_some h₁), h₁], by rw [hlg _ (lt_of_exprLegs_some h₂), h₂]⟩
      mapsFree := hI.mapsFree
      formsNodup := hI.formsNodup
      formsInBanks := hI.formsInBanks
      formsGen := fun fm hfm => by
        obtain ⟨src, tgt, -, h₂⟩ := hI.formItems fm hfm
        rw [hnv _ (lt_of_exprLegs_some h₂)]; exact hI.formsGen fm hfm
      exprTyped := exprTyped_extend hO hE hI.exprTyped hI.exprBackward fun i hi hold => absurd hi (by rw [hex]; omega)
      entriesStart := hI.entriesStart
      itemsOfTrees := hI.itemsOfTrees
      fixedArity := fixedArity_extend hE hI.exprsBelow hI.fixedArity (new := []) (by rw [hex, List.append_nil])
        (by simp)
      stretchesShaded := hI.stretchesShaded
      belowSep := by
        have hb : (r.withProgram r₁.program).below = r.below :=
          funext fun f => funext fun u => below_congr_exprs hex f u
        unfold Record.BelowSep
        rw [hb]
        exact hI.belowSep }

end SymPlGH.Paper.Section14Record
