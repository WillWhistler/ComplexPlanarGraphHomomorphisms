module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransferParts

/-!
# The merged content gives two faces merged into one (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

`faceMerge_of_parts`: the merged content `mgZ6` over the contents of the faces `fB` and `fD` of `r`, with its runs
(`merge_runs`), its target and the targets of its steps (`merge_tgt`), its markers (`merge_markers`), the letters of
the readings through its steps (`Record.MergeRegions`), and the faces, the keys and the legs of the merged record,
gives two faces merged into one (`Record.FaceMerge`): the closed keys are `mgGone`, a closed pair of a closing joins
the letters of the diagram at the two sides of its crossing (`closeCut_pair`, `cut_linked_sides`), and the old letter
at a closed side is the letter of the diagram paired with it (`Record.mgGoneLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r R : Record} {fB fD mF kP kR : ℕ} {φ : ℕ → ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)
set_option hygiene false in
local notation "EE" => mgZ6 Cat r.program XB XD o₁ o₂ o₅ o₃ o₆
set_option hygiene false in
local notation "ββ" => mergeBack Cat r.program fB fD XB XD o₁ o₂ o₅ o₃ o₆
set_option hygiene false in
local notation "RR" => fun a b => (contentJoins Cat r.program fB XB a b ∨ contentJoins Cat r.program fD XD a b) ∨
  (a, b) ∈ mergeCut Cat r.program fB fD XB XD o₁ o₂ o₅ o₃ o₆

/-- **The merged content gives two faces merged into one** (see the head of the file). -/
theorem faceMerge_of_parts (prog : R.program = r.program)
    (hfB : fB < r.faces.length) (hfD : fD < r.faces.length) (hne : fB ≠ fD) (hmF : mF < R.faces.length)
    (face_lt : ∀ f < R.faces.length, φ f < r.faces.length) (face_mF : φ mF = fB)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ fD)
    (face_onto : ∀ g < r.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K r (Record.faceContent r (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat r (φ f))
    (kept : ∀ κ, ¬ mgGone o₃ o₆ kP kR κ → Record.SideAgree r R κ)
    (goneNew : ∀ κ, mgGone o₃ o₆ kP kR κ →
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d, (κ, p, d) ∉ Record.readoutItems R)
    (goneRead : ∀ κ, mgGone o₃ o₆ kP kR κ → ∀ p d, (κ, p, d) ∉ Record.readoutItems r)
    (goneFace : ∀ f < r.faces.length, ∀ j κ c k : ℕ, mgGone o₃ o₆ kP kR κ →
      (Record.readingSlots Cat r f)[j]? = some (κ, c, k) → f = fB ∨ f = fD)
    (hE : Record.nodeTagged Cat K R (Record.faceContent R mF) = EE)
    (runs : RunRep Cat r.program EE RR (fun p => (∃ z, p = .content fB z) ∨ ∃ z, p = .content fD z)
      (fun p => contentLetter Cat r.program fB XB p ∨ contentLetter Cat r.program fD XD p) ββ)
    (hT : (tgtL (Cat.plusProgram r.program) EE 0).map ββ =
      closeOTgt Cat r.program o₆ (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃))
    (hTT : (tgtL (Cat.plusProgram r.program) (mgT Cat r.program XB XD o₁ o₂) 0).map
      (mgBackT Cat r.program fB fD XB XD o₁ o₂) = Record.mgTgtT Cat K r fB fD o₁ o₂)
    (hT5 : (tgtL (Cat.plusProgram r.program) (mgZ5 Cat r.program XB XD o₁ o₂ o₅ o₃) 0).map
      (mgBack5 Cat r.program fB fD XB XD o₁ o₂ o₅ o₃) = Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃)
    (mk : MarkRep EE ββ (fun p l => (∃ e ∈ markers XB, p = .content fB (e.1, 0) ∧ l = e.2.1) ∨
      ∃ e ∈ markers XD, p = .content fD (e.1, 0) ∧ l = e.2.1))
    (hSn : Record.readingSlots Cat R mF = closeOTgt Cat r.program o₆ (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃))
    (hM : Record.MergeRegions Cat r fB fD o₁ o₂ o₅ o₃ o₆ kP kR)
    (lB : (Record.readingSlots Cat r fB).length = (tgtL (Cat.plusProgram r.program) XB 0).length)
    (lD : (Record.readingSlots Cat r fD).length = (tgtL (Cat.plusProgram r.program) XD 0).length)
    (hnd : ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst).Nodup)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p')
    (hmk : ∃ a b, markers EE = (markers XB).map (fun e => (e.1 + a, e.2)) ++ (markers XD).map (fun e => (e.1 + b, e.2)))
    (hcodes : ∀ fx fx', (fx = fB ∨ fx = fD) → (fx' = fB ∨ fx' = fD) →
      ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (hmlet : ∀ e ∈ markers EE, LetterAt (Cat.plusProgram r.program) EE 0 (e.1, 0))
    (legs : ∀ f < r.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat r e ∧ Record.markerAux Cat K R e = Record.markerAux Cat K r e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)) :
    Record.FaceMerge Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) ββ (Classical.choose runs.back) RR
      (Record.mgGoneLetter r fB (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD)) := by
  have hδ := Classical.choose_spec runs.back
  set δ := Classical.choose runs.back
  have hplink : ∀ {z : (ℕ × ℕ × ℕ) × WPos}, (z ∈ Record.facePairs Cat K r fB ∨ z ∈ Record.facePairs Cat K r fD) →
      Record.WLinked Cat K r (.side z.1.1 z.1.2.1 z.1.2.2) z.2 := fun hz => pair_linked hfB hfD lB lD hz
  -- the closed pairs of the first closing
  have cut3 : ∀ t, o₃ = some t → ∀ a b, (a, b) ∈ RunRep.closeCut Cat r.program (mgT Cat r.program XB XD o₁ o₂) t.1
      t.2.1 (mgBackT Cat r.program fB fD XB XD o₁ o₂) → Record.WLinked Cat K r a b := by
    intro t ht a b hab
    obtain ⟨p, X₁, X₂, hcr, hS, hA, hm⟩ := hM.first t ht
    obtain ⟨-, hiff, -⟩ := closeCut_pair (Cat := Cat) (r := r) hTT (X₁ := X₁) (X₂ := X₂) (i₁ := ⟨kP, some true, p⟩)
      (i₂ := ⟨kP, some false, p⟩) rfl hS (length_mgSlotsT lB lD) hA hm
    obtain ⟨k, hk, h1, h2, -, -⟩ := (hiff a b).mp hab
    simp only at hk h1 h2
    rw [← mgPairsT_eq lB lD] at h1 h2
    have l1 := hplink (mem_mgPairsT_old h1)
    have l2 := hplink (mem_mgPairsT_old h2)
    simp only at l1 l2
    have e : Record.itemLen Cat r p - 1 - (Record.itemLen Cat r p - 1 - k) = k := by omega
    have := cut_linked_sides hcr rfl (show Record.itemLen Cat r p - 1 - k < Record.itemLen Cat r p by omega) l2
      (by rw [e]; exact l1)
    exact Relation.EqvGen.symm _ _ this
  -- the closed pairs of the second closing
  have cut6 : ∀ t, o₆ = some t → ∀ a b, (a, b) ∈ RunRep.closeCut Cat r.program
      (mgZ5 Cat r.program XB XD o₁ o₂ o₅ o₃) t.1 t.2.1 (mgBack5 Cat r.program fB fD XB XD o₁ o₂ o₅ o₃) →
      Record.WLinked Cat K r a b := by
    intro t ht a b hab
    obtain ⟨p, X₁, X₂, hcr, hS, hA, hm⟩ := hM.second t ht
    obtain ⟨-, hiff, -⟩ := closeCut_pair (Cat := Cat) (r := r) hT5 (X₁ := X₁) (X₂ := X₂) (i₁ := ⟨kR, some false, p⟩)
      (i₂ := ⟨kR, some true, p⟩) rfl hS (length_mgSlots5 lB lD) hA hm
    obtain ⟨k, hk, h1, h2, -, -⟩ := (hiff a b).mp hab
    simp only at hk h1 h2
    rw [← mgPairs5_eq lB lD] at h1 h2
    have l1 := hplink (mem_mgPairs5_old h1)
    have l2 := hplink (mem_mgPairs5_old h2)
    simp only at l1 l2
    exact cut_linked_sides hcr rfl hk l1 l2
  have hEp : Record.nodeTagged Cat K R (Record.faceContent R mF) = EE := hE
  refine ⟨prog, hfB, hfD, hne, hmF, face_lt, face_mF, face_inj, face_ne, face_onto, tag, slots, kept, goneNew,
    goneRead, goneFace, ?letter, ?linkRel, ?relLinked, ?relBack, ?letterBack, ?joinRel, ?goneJoin, ?goneSide,
    ?tgtOld, ?tgtNew, ?marker, ?marker', ?markerInj, ?markerBack, legs, shared⟩
  case letter =>
    intro u hu
    rw [hEp] at hu
    rcases runs.letter u hu with ⟨z, hz, hl⟩ | ⟨z, hz, hl⟩
    · exact ⟨fB, z, .inl rfl, hz, hl⟩
    · exact ⟨fD, z, .inr rfl, hz, hl⟩
  case linkRel =>
    intro u v h
    rw [hEp] at h
    exact runs.fwd u v h
  case relLinked =>
    rintro a b ((⟨s, t, φ', rfl, rfl, hj⟩ | ⟨s, t, φ', rfl, rfl, hj⟩) | hc)
    · exact Relation.EqvGen.rel _ _ ⟨rfl, hfB, φ', hj⟩
    · exact Relation.EqvGen.rel _ _ ⟨rfl, hfD, φ', hj⟩
    · unfold mergeCut at hc
      rcases List.mem_append.mp hc with h | h
      · cases ho : o₃ with
        | none => rw [ho] at h; exact absurd h (by simp [closeOCut])
        | some t => rw [ho] at h; exact cut3 t ho a b h
      · cases ho : o₆ with
        | none => rw [ho] at h; exact absurd h (by simp [closeOCut])
        | some t => rw [ho] at h; exact cut6 t ho a b h
  case relBack =>
    intro a b hab
    rw [hEp]; exact hδ.1 a b hab
  case letterBack =>
    intro u hu
    rw [hEp] at hu ⊢; exact hδ.2 u hu
  case joinRel =>
    intro fx hfx y z φ' hj
    rcases hfx with rfl | rfl
    · exact .inl (.inl ⟨y, z, φ', rfl, rfl, hj⟩)
    · exact .inl (.inr ⟨y, z, φ', rfl, rfl, hj⟩)
  case goneJoin =>
    intro f y κ c k hg hj
    obtain ⟨hf, j, b, hj1, hs⟩ := hj
    have hBD := goneFace f hf j κ c k hg hs
    have hp : ((κ, c, k), WPos.content f y) ∈ Record.facePairs Cat K r f := by
      refine pair_at ?_ hs ?_
      · rw [List.length_map]
        rcases hBD with rfl | rfl
        · exact lB
        · exact lD
      · simp only [tgtL, List.map_map, List.getElem?_map, hj1]; rfl
    have hmem : ((κ, c, k), WPos.content f y) ∈ Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD := by
      rcases hBD with rfl | rfl
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ hp
    rw [mgGoneLetter_eq hnd hmem]
    exact Relation.EqvGen.refl _
  case goneSide =>
    intro κ c k κ' c' k' hg hj
    obtain ⟨rfl, hj⟩ := hj
    rcases hj with ⟨p', hp', rfl, rfl, hk, rfl⟩ | ⟨p', d, hp', -⟩
    swap
    · exact absurd hp' (goneRead κ hg p' d)
    have hsub : ∀ z, z ∈ Record.mgPairsT Cat K r fB fD o₁ o₂ ∨ z ∈ Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃ →
        z ∈ Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD := by
      rintro z (hz | hz)
      · rcases mem_mgPairsT_old hz with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
      · rcases mem_mgPairs5_old hz with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
    rcases hg with ⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩
    · obtain ⟨p, X₁, X₂, hcr, hS, hA, hm⟩ := hM.first t ht
      have hpp := hcu _ _ _ hp' hcr
      subst hpp
      obtain ⟨-, -, hex⟩ := closeCut_pair (Cat := Cat) (r := r) hTT (X₁ := X₁) (X₂ := X₂)
        (i₁ := ⟨κ, some true, p'⟩) (i₂ := ⟨κ, some false, p'⟩) rfl hS (length_mgSlotsT lB lD) hA hm
      obtain ⟨a, b, hab, ha, hb⟩ := hex (Record.itemLen Cat r p' - 1 - k) (by simp only; omega)
      rw [← mgPairsT_eq lB lD] at ha hb
      have e : Record.itemLen Cat r p' - 1 - (Record.itemLen Cat r p' - 1 - k) = k := by omega
      simp only [e] at hb
      have ga : Record.mgGoneLetter r fB (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD) κ 1
          (Record.itemLen Cat r p' - 1 - k) = a := mgGoneLetter_eq hnd (hsub _ (.inl ha))
      have gb : Record.mgGoneLetter r fB (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD) κ 0 k = b :=
        mgGoneLetter_eq hnd (hsub _ (.inl hb))
      rw [ga, gb]
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inr ?_))
      unfold mergeCut
      refine List.mem_append_left _ ?_
      rw [ht]; exact hab
    · obtain ⟨p, X₁, X₂, hcr, hS, hA, hm⟩ := hM.second t ht
      have hpp := hcu _ _ _ hp' hcr
      subst hpp
      obtain ⟨-, -, hex⟩ := closeCut_pair (Cat := Cat) (r := r) hT5 (X₁ := X₁) (X₂ := X₂)
        (i₁ := ⟨κ, some false, p'⟩) (i₂ := ⟨κ, some true, p'⟩) rfl hS (length_mgSlots5 lB lD) hA hm
      obtain ⟨a, b, hab, ha, hb⟩ := hex k hk
      rw [← mgPairs5_eq lB lD] at ha hb
      have ga : Record.mgGoneLetter r fB (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD) κ 0 k = a :=
        mgGoneLetter_eq hnd (hsub _ (.inr ha))
      have gb : Record.mgGoneLetter r fB (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD) κ 1
          (Record.itemLen Cat r p' - 1 - k) = b := mgGoneLetter_eq hnd (hsub _ (.inr hb))
      rw [ga, gb]
      refine Relation.EqvGen.rel _ _ (.inr ?_)
      unfold mergeCut
      refine List.mem_append_right _ ?_
      rw [ht]; exact hab
  case tgtOld =>
    rw [hEp, hT, hSn]
    have hl := length_closeOTgt_eq (Cat := Cat) (ws := r.program) (length_mgSlots5 (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) lB lD) o₆
    refine ⟨hl, fun j κ c k w hs hw => ?_⟩
    have hz := pair_at hl hs hw
    rw [← mgPairs6_eq lB lD] at hz
    exact hplink (mem_mgPairs6_old hz)
  case tgtNew =>
    intro fx hfx j y b κ c k hj hs hg
    have hp : ((κ, c, k), WPos.content fx y) ∈ Record.facePairs Cat K r fx := by
      refine pair_at ?_ hs ?_
      · rw [List.length_map]
        rcases hfx with rfl | rfl
        · exact lB
        · exact lD
      · simp only [tgtL, List.map_map, List.getElem?_map, hj]; rfl
    have h6 := mem_mgPairs6 Cat K hM lB lD (z := ((κ, c, k), WPos.content fx y))
      (by rcases hfx with rfl | rfl; exacts [.inl hp, .inr hp])
      (fun h e => hg (.inl ⟨h, e⟩)) (fun h e => hg (.inr ⟨h, e⟩))
    rw [mgPairs6_eq lB lD] at h6
    obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp h6
    rw [List.getElem?_zip_eq_some] at hj'
    obtain ⟨hs', hw'⟩ := hj'
    rw [← hT] at hw'
    rw [List.getElem?_map] at hw'
    obtain ⟨u, hu, hβ⟩ := Option.map_eq_some_iff.mp hw'
    simp only at hβ
    have hu' := hu
    simp only [tgtL, List.getElem?_map] at hu'
    obtain ⟨⟨u', b'⟩, hub, hue⟩ := Option.map_eq_some_iff.mp hu'
    simp only at hue
    subst hue
    have hlen : j' < (tgtL (Cat.plusProgram r.program) EE 0).length := (List.getElem?_eq_some_iff.mp hu).1
    have hlet := tgtL_letter (ws := Cat.plusProgram r.program) hlen
    rw [List.getD_eq_getElem?_getD, hu] at hlet
    refine ⟨j', u', b', by rw [hEp]; exact hub, by rw [hSn]; exact hs', ?_⟩
    rw [hEp, ← hβ]
    exact hδ.2 u' hlet
  case marker =>
    intro e he
    rw [hEp] at he
    rcases mk.fwd e he with ⟨e₀, he₀, h1, h2⟩ | ⟨e₀, he₀, h1, h2⟩
    · exact ⟨fB, e₀, .inl rfl, he₀, h1, h2⟩
    · exact ⟨fD, e₀, .inr rfl, he₀, h1, h2⟩
  case marker' =>
    intro fx hfx e₀ he₀
    rcases hfx with rfl | rfl
    · obtain ⟨e, he, h⟩ := mk.bwd _ e₀.2.1 (.inl ⟨e₀, he₀, rfl, rfl⟩)
      exact ⟨e, by rw [hEp]; exact he, h⟩
    · obtain ⟨e, he, h⟩ := mk.bwd _ e₀.2.1 (.inr ⟨e₀, he₀, rfl, rfl⟩)
      exact ⟨e, by rw [hEp]; exact he, h⟩
  case markerInj =>
    intro e he e' he' hb
    rw [hEp] at he he'
    have old : ∀ x ∈ markers EE, ∃ fx x₀, (fx = fB ∨ fx = fD) ∧
        x₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)) ∧
        ββ (x.1, 0) = .content fx (x₀.1, 0) ∧ x.2.1 = x₀.2.1 := by
      intro x hx
      rcases mk.fwd x hx with ⟨e₀, he₀, h1, h2⟩ | ⟨e₀, he₀, h1, h2⟩
      · exact ⟨fB, e₀, .inl rfl, he₀, h1, h2⟩
      · exact ⟨fD, e₀, .inr rfl, he₀, h1, h2⟩
    obtain ⟨fx, x₀, hfx, hx₀, hb₀, hc₀⟩ := old e he
    obtain ⟨fx', x₀', hfx', hx₀', hb₀', hc₀'⟩ := old e' he'
    rw [hb, hb₀'] at hb₀
    simp only [WPos.content.injEq, Prod.mk.injEq, and_true] at hb₀
    obtain ⟨rfl, h1⟩ := hb₀
    have hxx := markers_eq_of_fst hx₀' hx₀ h1
    subst hxx
    have hc : e.2.1 = e'.2.1 := by rw [hc₀, hc₀']
    obtain ⟨sa, sb, hmeq⟩ := hmk
    have split : ∀ x ∈ markers EE, ∃ fy y, (fy = fB ∨ fy = fD) ∧
        y ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fy)) ∧ x.2 = y.2 ∧
        x.1 = y.1 + (if fy = fB then sa else sb) := by
      intro x hx
      rw [hmeq] at hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact ⟨fB, y, .inl rfl, hy, rfl, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact ⟨fD, y, .inr rfl, hy, rfl, by simp [Ne.symm hne]⟩
    obtain ⟨fy, y, hfy, hy, hy2, hy1⟩ := split e he
    obtain ⟨fy', y', hfy', hy', hy2', hy1'⟩ := split e' he'
    obtain ⟨rfl, rfl⟩ := hcodes fy fy' hfy hfy' y hy y' hy' (by rw [← hy2, ← hy2', hc])
    exact Prod.ext (by rw [hy1, hy1']) (by rw [hy2, hy2'])
  case markerBack =>
    intro e he
    rw [hEp] at he ⊢
    exact hδ.2 _ (hmlet e he)

end SymPlGH.Paper.Section14Record
