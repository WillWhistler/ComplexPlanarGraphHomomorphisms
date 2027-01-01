module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodesFaces
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCover

/-!
# No leg of the entrance carries two markers

The markers of the contents of the faces of the entrance with forms carry the codes of legs of boxes, distinct within
a content, and the contents of distinct faces carry the codes of boxes of disjoint stretches of nodes; so a code is
carried by one marker of one face (`entrance_codes`, the field `codes` of `PlusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}

/-- **The stretch of each node of a chain.** -/
theorem MChain.get {r : Record} : ∀ (lo : ℕ) (ns : List ℕ), MChain (Cat := Cat) (K := K) (L := L) r lo ns →
    ∀ f (hf : f < ns.length), ∃ lf, lo ≤ lf ∧ lf ≤ ns[f] ∧ MarkIs Cat K L r ns[f] lf ∧
      ∀ g (hg : g < f), ns[g]'(by omega) < lf
  | _, [], _, f, hf => by simp at hf
  | lo, n :: ns, ⟨hm, hl, hc⟩, f, hf => by
    cases f with
    | zero => exact ⟨lo, le_rfl, hl, hm, fun g hg => by omega⟩
    | succ f =>
      obtain ⟨lf, h1, h2, h3, h4⟩ := MChain.get (n + 1) ns hc f (by simp at hf; omega)
      refine ⟨lf, by omega, h2, h3, fun g hg => ?_⟩
      cases g with
      | zero => simp; omega
      | succ g => simpa using h4 g (by omega)

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
include hC hcov

/-- **The content of a face is the expansion of its node.** -/
theorem ewf_content_EL {f : ℕ} (hf : f < (entranceWithForms C x wt ops B banks).faces.length) :
    EL Cat K ((entranceWithForms C x wt ops B banks).exprLegs K) (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) =
      some (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
        (Record.faceContent (entranceWithForms C x wt ops B banks) f)) := by
  have h1 := entranceWithForms_faces_is (Cat := Cat) (K := K) C x wt ops B banks hC hcov
  obtain ⟨hlt1, hn⟩ := forall₂_get h1 f hf
  obtain ⟨-, -, -, c, hc, -⟩ := hn
  have he : Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) = c := by
    unfold Record.nodeTagged Record.faceContent
    unfold EL at hc
    rw [show ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)) =
      (entranceWithForms C x wt ops B banks).faces.getD f default from rfl, hc]
    rfl
  rw [he]
  unfold Record.faceContent
  exact hc

/-- **The codes of the markers of the face `f`** come from boxes of the stretch of its content. -/
theorem ewf_face_codes {f : ℕ} (hf : f < (entranceWithForms C x wt ops B banks).faces.length) :
    ∃ lf, CodesIn Cat (entranceWithForms C x wt ops B banks)
      (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
        (Record.faceContent (entranceWithForms C x wt ops B banks) f)) lf
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) ∧
      ∀ g < f, Record.faceContent (entranceWithForms C x wt ops B banks) g < lf := by
  obtain ⟨hch, -⟩ := entranceWithForms_faces_codes (Cat := Cat) C x wt ops B banks hC hcov
  have hl : f < ((entranceWithForms C x wt ops B banks).faces.map fun f => f.2.2).length := by simpa using hf
  obtain ⟨lf, -, -, hm, hlt⟩ := MChain.get _ _ hch f hl
  have hfc : ((entranceWithForms C x wt ops B banks).faces.map fun f => f.2.2)[f] =
      Record.faceContent (entranceWithForms C x wt ops B banks) f := by
    simp [Record.faceContent, List.getElem?_eq_getElem hf]
  rw [hfc] at hm
  refine ⟨lf, hm _ (ewf_content_EL C x wt ops B banks hC hcov hf), fun g hg => ?_⟩
  have := hlt g hg
  simp only [List.getElem_map] at this
  simpa [Record.faceContent, List.getElem?_eq_getElem (show g < (entranceWithForms C x wt ops B banks).faces.length by omega)] using this

/-- **No leg of the entrance carries two markers** (the field `codes` of `PlusRunInvW`). -/
theorem entrance_codes : ∀ f f' e e',
    e ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f)) →
    e' ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f')) →
    f < (entranceWithForms C x wt ops B banks).faces.length → f' < (entranceWithForms C x wt ops B banks).faces.length →
    e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro f f' e e' he he' hf hf' hcode
  obtain ⟨lf, hc, hlt⟩ := ewf_face_codes C x wt ops B banks hC hcov hf
  obtain ⟨lf', hc', hlt'⟩ := ewf_face_codes C x wt ops B banks hC hcov hf'
  have hm : ∀ {c : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers c → e.2.1 ∈ codesAt c 0 := by
    intro c e h; rw [← markers_codes]; exact List.mem_map_of_mem h
  obtain ⟨i, t, g, j, hi1, hi2, -, -, he1⟩ := hc.2 _ (hm he)
  obtain ⟨i', t', g', j', hi1', hi2', -, -, he1'⟩ := hc'.2 _ (hm he')
  have hii : i = i' := (legCode_inj (he1.symm.trans (hcode.trans he1'))).1
  have hff : f = f' := by
    rcases lt_trichotomy f f' with h | h | h
    · have := hlt' f h; omega
    · exact h
    · have := hlt f' h; omega
  subst hff
  refine ⟨rfl, ?_⟩
  have hnd := hc.1
  rw [← markers_codes] at hnd
  exact List.inj_on_of_nodup_map hnd he he' hcode

end Instance

end SymPlGH.Paper.Section14Record
