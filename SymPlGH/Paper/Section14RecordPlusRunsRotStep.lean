module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# A rotation of a content in its face, the reading moved along (Lemma 14.39(d): a rotation)

Let a record `s` have at the face `fi` the content `c`, with the target items `T₁ T₂` read by the reading `A₁ A₂`,
and let its expressions hold a node `c' = rotate c n` that rotates `c` by the letters of `A₁`. The record `V` with the
program, the expressions and the trees of `s`, whose face `fi` is replaced by a face with the content `c'` and the
reading `A₂ A₁`, is the content of `fi` rotated in its face (`Record.rotContent_step`, `Record.RotContent`), when the
face `fi` of `s` is covered and its items have distinct keys and sides: the other faces stay, the expansion of the
new content is the rotation of the old one (`nodeTagged_rotate`), the reading is rotated by the letters of `A₁`
(`split_reading`), the legs of the local tensors and the shared leaves stay with the expressions and the items. So
the rotation keeps the runs of the diagram (`Record.runLink_rotStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- A list with one entry replaced, flattened through a map, is a permutation of the old one when the new entry
maps to a permutation of the old entry. -/
theorem flatMap_set_perm_rs {α β : Type} (g : α → List β) : ∀ (l : List α) {i : ℕ} (hi : i < l.length) {x : α},
    (g x).Perm (g l[i]) → ((l.set i x).flatMap g).Perm (l.flatMap g)
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _, x, h => by simpa using h.append_right (l.flatMap g)
  | a :: l, i + 1, hi, x, h => by
    simp only [List.set_cons_succ, List.flatMap_cons]
    exact (flatMap_set_perm_rs g l (by simpa using hi) h).append_left (g a)

theorem exprLegs_congr {s V : Record} (hp : V.program = s.program) (he : V.exprs = s.exprs) :
    V.exprLegs K = s.exprLegs K := by
  funext c; unfold Record.exprLegs; rw [hp, he]

/-- **A content rotated in its face, the reading moved along.** -/
theorem Record.rotContent_step {s V : Record} {fi c' n : ℕ} {fV : List ℕ × List (List RItem) × ℕ}
    {A₁ A₂ : List RItem} {ta : List Item}
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hT : s.WellTyped K)
    (hcov : Record.Covered Cat K s)
    (hp : V.program = s.program) (he : V.exprs = s.exprs) (hvt : V.vertexTrees = s.vertexTrees)
    (hst : V.stretches = s.stretches) (hfaces : V.faces = s.faces.set fi fV) (hfi : fi < s.faces.length)
    (hc' : fV.2.2 = c') (hrs : Record.faceReading (s.faces.getD fi ([], [], 0)) = A₁ ++ A₂)
    (hrV : Record.faceReading fV = A₂ ++ A₁)
    (hperm : (fV.2.1.flatten).Perm ((s.faces.getD fi ([], [], 0)).2.1.flatten))
    (hrot : s.exprs[c']? = some (.rotate (Record.faceContent s fi) n))
    (hlt : Record.faceContent s fi < c')
    (hl : s.exprLegs K (Record.faceContent s fi) = some ([], ta))
    (hn : n = (A₁.flatMap s.itemWord).length)
    (hw : itemsWord s.program ta = (A₁ ++ A₂).flatMap s.itemWord)
    (hnd : ((A₁ ++ A₂).map RItem.vacPair).Nodup)
    (hcv : FaceCoverAt (Cat := Cat) (K := K) s fi) :
    ∃ T₁ T₂ : List Item, ta = T₁ ++ T₂ ∧ s.exprLegs K c' = some ([], T₂ ++ T₁) ∧
      itemsWord s.program T₁ = A₁.flatMap s.itemWord ∧ itemsWord s.program T₂ = A₂.flatMap s.itemWord ∧
      Record.RotContent Cat K s V fi (Cat.ports s.program T₁) (Cat.ports s.program T₂) := by
  set c := Record.faceContent s fi with hcdef
  have hgetO : ∀ f, f ≠ fi → V.faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
    intro f hf
    rw [hfaces, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]
  have hgetW : V.faces.getD fi ([], [], 0) = fV := by
    rw [hfaces, List.getD_eq_getElem?_getD, List.getElem?_set_self hfi]; rfl
  have hfcO : ∀ f, f ≠ fi → Record.faceContent V f = Record.faceContent s f := fun f hf => by
    unfold Record.faceContent; rw [hgetO f hf]
  have hfcW : Record.faceContent V fi = c' := by unfold Record.faceContent; rw [hgetW, hc']
  have htag : ∀ x, Record.nodeTagged Cat K V x = Record.nodeTagged Cat K s x := fun x => by
    rw [nodeTagged_congr (Cat := Cat) (K := K) hp he]
  have hin : ∀ it ∈ ta, it.InProgram s.program := by
    obtain ⟨src, tgt, hlg, -, -, hon⟩ := hT c (Record.exprLegs_lt hl)
    rw [hl] at hlg
    cases hlg
    exact fun it hit => hon it (by simpa using hit)
  obtain ⟨X, hX⟩ := Record.plusFrom_some hWL hOW hT hcov hl
  obtain ⟨T₁, T₂, hsp, hlc', -⟩ := plusAt_rotate Cat K hT hrot hlt (by unfold Record.plusAt; exact hX) hl
  have hsp' := hsp
  rw [hn] at hsp'
  obtain ⟨hta, hw₁, hw₂, hpl₁, -⟩ := split_reading (Cat := Cat) s hin hw hsp'
  obtain ⟨hc'lt, hec'⟩ := exprs_get_of_getElem? hrot
  obtain ⟨hrotT, hXs⟩ := nodeTagged_rotate Cat K s hc'lt hec' hlt (by rw [← hta]; exact hl)
    (by rw [← hta]; exact hsp) hX
  have hslotsO : ∀ f, f ≠ fi → Record.readingSlots Cat V f = Record.readingSlots Cat s f := by
    intro f hf
    unfold Record.readingSlots Record.itemLen
    rw [hgetO f hf, hp]
  have hslots_s : Record.readingSlots Cat s fi = Record.itemSlots Cat s (A₁ ++ A₂) := by
    rw [readingSlots_eq_itemSlots, hrs]
  have hslots_V : Record.readingSlots Cat V fi = Record.itemSlots Cat s (A₂ ++ A₁) := by
    rw [readingSlots_eq_itemSlots, hgetW, hrV]
    unfold Record.itemSlots Record.itemLen
    rw [hp]
  have htr : V.trees = s.trees := by unfold Record.trees; rw [hvt, hst]
  have hcrV : Record.crossingItems V = Record.crossingItems s := by unfold Record.crossingItems; rw [htr]
  have hroV : Record.readoutItems V = Record.readoutItems s := by unfold Record.readoutItems; rw [htr]
  have hinvV : Record.crossingInvs V = Record.crossingInvs s := by unfold Record.crossingInvs; rw [htr]
  have hall : (V.allItems).Perm s.allItems := by
    show ((V.faces).flatMap fun f => f.2.1.flatten).Perm (s.faces.flatMap fun f => f.2.1.flatten)
    rw [hfaces]
    refine flatMap_set_perm_rs (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) s.faces hfi ?_
    have e : s.faces.getD fi ([], [], 0) = s.faces[fi] := List.getD_eq_getElem _ _ hfi
    rw [← e]; exact hperm
  have hitemN : ∀ x, x ∈ Record.itemNodes V ↔ x ∈ Record.itemNodes s := by
    intro x
    unfold Record.itemNodes
    rw [hcrV, hroV]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨it, hit, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨it, hall.subset hit, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((⟨it, hit, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨it, hall.symm.subset hit, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
  have hshared : ∀ q < s.program.length, Record.SharedLeaf K V q ↔ Record.SharedLeaf K s q := by
    intro q _
    refine sharedLeaf_congr_roots (by rw [hp]) fun _ => ?_
    unfold Record.roots
    rw [hp, he]
    simp only [List.mem_append]
    constructor
    · rintro ⟨p', hp', hr⟩
      exact ⟨p', hp'.imp (fun h => (hitemN p').mp h) id, hr⟩
    · rintro ⟨p', hp', hr⟩
      exact ⟨p', hp'.imp (fun h => (hitemN p').mpr h) id, hr⟩
  have hlegs : Record.markerLeaf Cat V = Record.markerLeaf Cat s := by
    funext e; unfold Record.markerLeaf Record.legLeaf; rw [hp, he]
  have hwords : Record.legWords Cat K V = Record.legWords Cat K s := by
    funext i j; unfold Record.legWords; rw [hp, he]
  have hstarts : Record.runStarts Cat K V = Record.runStarts Cat K s := by
    funext i j o; unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hwords]
  have haux : Record.markerAux Cat K V = Record.markerAux Cat K s := by
    funext e; unfold Record.markerAux Record.legAux Record.legLetter; rw [hwords]
  obtain ⟨hsrc, htl⟩ := Record.runSrc_nodeTagged_nil hWL hOW hT hcov hl
  rw [hta, ports_append, pLen_append] at htl
  have hcover := hcv ta hl
  rw [hta, ports_append] at hcover
  refine ⟨T₁, T₂, hta, hlc', hw₁, hw₂, hp, hcrV, hroV, hinvV, by rw [hfaces, List.length_set], hfi,
    fun f hf => ?_, hslotsO, ?_, ?_, hsrc, htl, hlegs, hstarts, haux, hshared, hcover, fun q hq => ?_,
    fun κ k => ?_⟩
  · rw [hfcO f hf, htag]
  · rw [hfcW, htag, hrotT, hXs]
  · rw [hslots_V, hslots_s, itemSlots_append, itemSlots_append, hpl₁, List.rotate_append_length_eq]
  · have := Record.tgtCover_nodeTagged Cat K hWL hOW hT hcov hq c hl
    rw [hta, ports_append] at this; exact this
  · rw [hslots_s]; exact itemSlots_keyed s _ hnd κ k

/-- **A content rotated in its face, the reading moved along, keeps the runs of the diagram.** -/
theorem Record.runLink_rotStep {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}
    (h : Record.RotContent Cat K s V fi Y C) : Record.RunLink Cat K s V := Record.RunLink.rot h

end SymPlGH.Paper.Section14Record
