module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeAbs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePre

/-!
# The merge of the shaded bigon keeps the runs of the diagram, from the facts of the runs before it
(proof of Lemma 14.23)

From the record before the juxtaposition, with its two faces across the bigon tracked, its faces covered, its items
of distinct keys and sides and its crossings of one node per key, to a record `R` whose merged face holds the merged
content, the runs of the diagram go over (`Record.sbMerge_plusRunInvW_pre`): the passages, the keys of the crossings
and readout leaves, the slots and the covers of the two faces and the keys of the removed crossings are those of the
record before the juxtaposition (`Record.sbPreMerge_disj`, `Record.sbPreMerge_stub_inv`, `Record.sbPreMerge_goneFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_plusRunInvW_pre (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hfc : FaceCover Cat K (XS)) (hkX : ((XS).allItems.map RItem.vacPair).Nodup)
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    (hr : PlusRunInvW Cat K (XS)) : PlusRunInvW Cat K R := by
  have hne : r.sbI₂ d ≠ r.sbI₁ d := fun e => hFS.ne e.symm
  have hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v :=
    fun κ p hc => Record.lookup_of_crossing _ hc
  have hdisj := Record.sbPreMerge_disj ops hI h
  have hinvs := Record.sbPreMerge_stub_inv ops hI h
  have hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup := by
    have := Record.two_faces_nodup hkX htB.fi_lt htD.fi_lt hne
    rwa [htB.reading, htD.reading] at this
  have keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [show Record.readingSlots Cat (XS) (r.sbI₂ d) = _ from readingSlots_eq_itemSlots _ _ _, htB.reading]
      exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [show Record.readingSlots Cat (XS) (r.sbI₁ d) = _ from readingSlots_eq_itemSlots _ _ _, htD.reading]
      exact itemSlots_keyed_nd _ _ htD.keyed κ c
  have tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q) := by
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htB.legs
    · rw [if_neg hne.symm]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htD.legs
  have hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e' := by
    intro fx fx' hfx hfx' e he e' he' hc
    have lt : ∀ g, (g = r.sbI₂ d ∨ g = r.sbI₁ d) → g < (XS).faces.length := by
      rintro g (rfl | rfl); exacts [htB.fi_lt, htD.fi_lt]
    exact hr.codes fx fx' e e' he he' (lt fx hfx) (lt fx' hfx') hc
  have goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d',
      (κ, p, d') ∉ Record.readoutItems (XS) := by
    intro κ hκ p d' hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
    exact hdisj _ _ _ _ (Record.sb_stub_cross h ops e he) hr'
  have goneFace := Record.sbPreMerge_goneFace (Cat := Cat) ops hI h hFS hlen hblk hkX
  exact Record.sbMerge_plusRunInvW'' r d ops hI hfs hFS h hCat hNew hK hcovr htr hWL hOW hwt hcov hF hB hlen hblk htB htD hcu hinv hcrl hdisj hinvs hnd hfc keyed tgtCov hRp hRe hmF hRc hRread kept face_lt face_mF face_inj face_ne face_onto tag slots goneNew goneRead goneFace hcodes legs shared hr

end SymPlGH.Paper.Section14Record
