module

public import SymPlGH.Paper.Section14RecordPlusRunsClosedPorts
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces

/-!
# Faces covered by their own targets, and the final digon of the shaded doubled leaf (proof of Lemma 14.23)

At a record whose stage invariants hold, a face whose reading has as many letters as the ports of the target of its
content is covered as soon as the expansion of its content reads those ports by identity leaves
(`faceCoverAt_of_portsOut`); a face whose reading is empty is covered outright, its ports having no letters
(`faceCoverAt_of_slots_nil`). In the final digon the record after the shaded doubled leaf has one face, with the
empty reading, so it keeps the cover of the faces (`shadedLeafOpAt_faceCover_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Ports without letters are covered by the empty reading**: no occurrence stands in them. -/
theorem Record.slotOcc_of_pLen_zero {r : Record} {W : List (ℕ × Bool)} (h : Cat.pLen r.program W = 0) :
    Record.SlotOcc Cat K r W [] [] := by
  refine ⟨by rw [h]; rfl, rfl, fun q hq hpos L w R hW kd hk => ?_⟩
  exfalso
  have h1 := occPos_lt_plen (Cat := Cat) hq hk hpos
  have e : Cat.pLen r.program W = Cat.pLen r.program L + (Cat.plen r.program w + Cat.pLen r.program R) := by
    rw [hW]; simp [PlusCatalogue.pLen, List.sum_append]
  omega

section Faces

variable {letters : List ℕ} {r : Record} (hS : StageInv K letters r)
include hS

/-- **A face whose content reads the ports of its target by identity leaves is covered.** -/
theorem faceCoverAt_of_portsOut {f : ℕ} (hf : f < r.faces.length)
    (h : ∀ t, r.exprLegs K (Record.faceContent r f) = some ([], t) →
      PortsOut Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.ports r.program t)) :
    FaceCoverAt (Cat := Cat) (K := K) r f := by
  intro t ht
  exact slotOcc_of_portsOut hf (Record.pLen_faceTarget hS hf ht).symm (h t ht)

/-- **A face with the empty reading is covered**, in a covered record. -/
theorem faceCoverAt_of_slots_nil (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hcov : r.Covered Cat K) {f : ℕ} (hf : f < r.faces.length) (hnil : Record.readingSlots Cat r f = []) :
    FaceCoverAt (Cat := Cat) (K := K) r f := by
  intro t ht
  have h1 := Record.pLen_faceTarget (Cat := Cat) hS hf ht
  have h2 := Record.tgtL_faceContent_length (Cat := Cat) hS hl hold hcov hf ht
  rw [hnil] at h1 h2
  have hT : (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
      (WPos.content f) = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_map]; exact h2)
  rw [hnil, hT]
  exact Record.slotOcc_of_pLen_zero h1

end Faces

/-! ## The final digon -/

section Final

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **In the final digon the record after the shaded doubled leaf keeps the cover of the faces**: it has one face,
with the empty reading. -/
theorem shadedLeafOpAt_faceCover_final {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = true) (hS : StageInv K letters r') (hl : Cat.WordsListed r'.program)
    (hold : Cat.OldWords r'.program) (hcov : r'.Covered Cat K) : FaceCover Cat K r' := by
  obtain ⟨c, hc⟩ := shadedLeafOp_faces_final ops test scale h hf
  refine (faceCover_iff_at _).mpr fun g hg => ?_
  have hg0 : g = 0 := by rw [hc] at hg; simpa using hg
  subst hg0
  refine faceCoverAt_of_slots_nil hS hl hold hcov hg ?_
  unfold Record.readingSlots
  rw [hc]
  rfl

end Final

end SymPlGH.Paper.Section14Record
