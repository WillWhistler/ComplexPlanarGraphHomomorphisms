module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedCommonTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReading

/-!
# The runs of the shaded doubled leaf: the faces other than `W` after the box (proof of Lemma 14.23)

Away from the final digon, a face of the record after the box other than `W` and the box face is the face of the
record after the re-rooting, with its reading re-keyed and its content. Its items are old items of a face other than
`W`, re-keyed, so the records after the re-rooting and after the box agree on their keys
(`Record.slBox_sideAgree`). So the face is covered after the box as soon as it is covered in a record with the trees,
the program and the expressions after the re-rooting and the faces other than `W` of the record after the re-rooting
(`Record.slBox_otherCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {K₂ : RecordKit} {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K₂ Kt₂ letters₂ bank Gen) (scale : ℕ → ℕ)

/-- **The faces other than `W` after the box are covered** (see the head of the file). -/
theorem slBox_otherCover {r : Record} {d : ℕ} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) (R : Record) (N : ℕ) {s : Record}
    (hc : FaceCover Cat K s) (hst : s.trees = (r.slRr R d).trees) (hsp : s.program = R.program)
    (hse : s.exprs = R.exprs) (hsl : s.faces.length = r.faces.length)
    (hsf : ∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) →
      s.faces.getD f ([], [], 0) = (r.slRrE R d).faces.getD f ([], [], 0))
    (hP : ((r.slPreBox ops R d).rtrees.flatMap RTree.keys).Nodup) :
    ∀ f < r.faces.length, f ≠ Section14Record.faceOf r (r.graph.L d) →
      FaceCoverAt (Cat := Cat) (K := K) (r.slBoxRec ops scale R d N) f := by
  intro f hf hfW
  have hSh := slShape_of_denotes hd hu hI ha
  set SB := r.slBoxRec ops scale R d N with hSB
  have hgB : SB.faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
    rw [hSB, slBoxRec_getD_O ops scale r R d N hfW hf, slPreBox_getD_O ops r R d hfW, hsf f hfW]
  have hp : SB.program = s.program := by rw [hsp]; rfl
  have he : SB.exprs = s.exprs := by rw [hse]; rfl
  have hfc : Record.faceContent SB f = Record.faceContent s f := by unfold Record.faceContent; rw [hgB]
  have hsl' : Record.readingSlots Cat SB f = Record.readingSlots Cat s f := by
    unfold Record.readingSlots; rw [hgB, itemLen_of_program Cat hp]
  have htag : Record.nodeTagged Cat K SB (Record.faceContent SB f) =
      Record.nodeTagged Cat K s (Record.faceContent s f) := by rw [hfc, nodeTagged_congr_fc hp he]
  have hfs : f < s.faces.length := by rw [hsl]; exact hf
  have hfB : f < SB.faces.length := by rw [hSB, slBoxRec_faces_length]; omega
  have hagree : ∀ x ∈ Record.readingSlots Cat s f, Record.SideAgree s SB x.1 := by
    intro x hx
    unfold Record.readingSlots at hx
    obtain ⟨it, hit, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx'
    rw [hsf f hfW] at hit
    have eF : (r.slRrE R d).faces.getD f ([], [], 0) =
        ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map
          (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), (r.faces.getD f ([], [], 0)).2.2) :=
      (Record.slRr_rerootItems hI hSh R).face_getD f
    rw [eF] at hit
    obtain ⟨it₀, hit₀, rfl⟩ := faceReading_map_mem hit
    have hit₀' : it₀ ∈ Record.faceReading (r.faces.getD f ([], [], 0)) := hit₀
    have hall : it₀ ∈ r.allItems := mem_allItems_of_faceReading hit₀'
    obtain ⟨en, hen, hi⟩ := List.mem_flatten.mp ((faceReading_mem_iff _ _).mp hit₀')
    have hS : it₀ ∈ r.slS d := Record.mem_slS_other (r := r) (d := d) hf hfW hen hi
    exact (Record.slBox_sideAgree ops scale hd hu hI ha hfin R N hst hsp hP hS hall).1
  intro t ht
  rw [hfc, exprLegs_congr_fc hp he] at ht
  have h := slotOcc_carry (o := 0) hp hfB (fun Q B hB => by rw [shiftB_zero, htag]; exact hB) hagree
    (hc f hfs t ht)
  rw [hsl', htag, hp]
  exact h

end Record

end SymPlGH.Paper.Section14Record
