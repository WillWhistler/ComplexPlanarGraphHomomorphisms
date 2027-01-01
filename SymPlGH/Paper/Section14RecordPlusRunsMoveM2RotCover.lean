module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentCover
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivView

/-!
# The rotation of the white face keeps the cover of the faces (Lemma 14.8)

When the content of the white face around `z` is rotated, the record with the grown program is covered (the growth
keeps the cover), and the view is a content rotated in its face from it (`m2Rot_rotContent`), whose new content has
the items read first after the others; so the view is covered (`Record.RotContent.face_cover`, `m2RotCover_holds`).
Otherwise the view is the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotation, read on the view, keeps the cover of the faces.** -/
theorem m2RotCover_holds : M2RotCover Cat Kt K letters decs PM ops := by
  intro hrot _ hdim PL MC hbank _ Dt _ _ st r nm d facts _ hCat hNew hK hWL hOW hcv hP
  have hI : RunInv K r := facts.2.2.2.1
  have hon := facts.2.2.2.2.2.1
  by_cases hw : r.m2Wrap d = true
  · have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
    obtain ⟨⟨more, hm⟩, -⟩ := m2RotDual_grow hI.backward hw hl
    have hgrow : Record.ProgGrow r (r.m2RotGrow d) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
    have hP' := plusInv_extend Cat K hCat hNew hK hI.growInv hgrow hP
    have hcv' := faceCover_extend hCat hNew hK hI.growInv hgrow hP hcv
    obtain ⟨T₁, T₂, h, -, hv, ho⟩ := m2Rot_rotContent Cat ops hrot hI facts.2.2.2.2.1 hK hdim PL MC hbank hon hw
      hCat hNew hWL hOW hcv hP.covered hP'.covered
    refine h.face_cover hcv' ho fun t ht => ?_
    rw [hv] at ht
    obtain rfl : T₂ ++ T₁ = t := (Prod.mk.inj (Option.some.inj ht)).2
    rw [h.prog]
    simp [PlusCatalogue.ports]
  · rw [m2RotView_of_not ops (by simpa using hw)]
    exact hcv

end SymPlGH.Paper.Section14Record
