module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWFace

/-!
# The runs of the shaded doubled leaf: the cover of the faces of the record after the box (proof of Lemma 14.23)

In the final digon the record after the box has two faces, `W` and the box face. A rotated content of `W` reads the
ports of its target items by identity leaves (`SLPortsEnd.rotItems`), and so does the regrouped box
(`Record.slBoxRec_trackD`). Both faces being tracked, the record after the box keeps the cover of its faces
(`Record.slBoxRec_faceCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The rotated content of `W` reads the ports of its target items by identity leaves** in the record after the
box, when `W` is rotated past some item. -/
theorem slBoxRec_W_portsOut (r R : Record) (d N : ℕ) (hl : Cat.WordsListed R.program)
    (hold : Cat.OldWords R.program) (hT : R.WellTyped K) (hcov : R.Covered Cat K)
    (hext : (r.slRf₂ ops d).1.Extends R) (hYA : r.slY₀ d ≠ [] ∨ r.slA d ≠ []) {t : List Item}
    (hlg : R.exprLegs K (r.slRf₂ ops d).2.node = some ([], t)) :
    PortsOut Cat (r.slBoxRec ops scale R d N).program
      (Record.nodeTagged Cat K (r.slBoxRec ops scale R d N) (r.slRf₂ ops d).2.node)
      (Cat.ports (r.slBoxRec ops scale R d N).program t) := by
  have hE : SLPortsEnd Cat K (r.slRf₂ ops d) := by
    unfold Record.slRf₂
    rcases hYA with hY | hA
    · by_cases hA : r.slA d = []
      · rw [hA]
        simp only [List.map_nil, slRotItems]
        exact SLPortsEnd.rotItems ops _ _ fun h => hY (List.map_eq_nil_iff.mp h)
      · exact SLPortsEnd.rotItems ops _ _ fun h => hA (List.map_eq_nil_iff.mp h)
    · exact SLPortsEnd.rotItems ops _ _ fun h => hA (List.map_eq_nil_iff.mp h)
  obtain ⟨x, hx⟩ := Record.plusAt_some hl hold hT hcov hlg
  have e : Record.nodeTagged Cat K (r.slBoxRec ops scale R d N) = Record.nodeTagged Cat K R :=
    nodeTagged_congr (Cat := Cat) (K := K) rfl rfl
  rw [e, nodeTagged_of_plusAt Cat K hx]
  exact hE R hext hT x t ⟨hx, hlg⟩

/-- **The record after the box keeps the cover of its faces** in the final digon, when both of its faces are tracked
and their contents read the ports of their target items by identity leaves. -/
theorem slBoxRec_faceCover_of (r R : Record) (d N : ℕ) (hT : R.WellTyped K) (hflen : r.faces.length = 1)
    {A B : List RItem} {tB tD : List Item}
    (hW : Record.FaceTrack K (r.slBoxRec ops scale R d N) 0 A tB)
    (hD : Record.FaceTrack K (r.slBoxRec ops scale R d N) 1 B tD)
    (hpW : PortsOut Cat (r.slBoxRec ops scale R d N).program
      (Record.nodeTagged Cat K (r.slBoxRec ops scale R d N) (Record.faceContent (r.slBoxRec ops scale R d N) 0))
      (Cat.ports (r.slBoxRec ops scale R d N).program tB))
    (hpD : PortsOut Cat (r.slBoxRec ops scale R d N).program
      (Record.nodeTagged Cat K (r.slBoxRec ops scale R d N) (Record.faceContent (r.slBoxRec ops scale R d N) 1))
      (Cat.ports (r.slBoxRec ops scale R d N).program tD)) :
    FaceCover Cat K (r.slBoxRec ops scale R d N) := by
  refine (faceCover_iff_at _).mpr fun f hf => ?_
  rw [slBoxRec_faces_length, hflen] at hf
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · exact hW.faceCoverAt hT hpW
  · exact hD.faceCoverAt hT hpD

end Record

end SymPlGH.Paper.Section14Record
