module

public import SymPlGH.Paper.Section14RecordNormRecParts

/-!
# The normal form of the trees of a record describes the same state (proof of Lemma 14.23, `Trees`)

`normRec_spec`: a record that describes an unmarked state with the invariant and without ghosts, with the enumeration
`e` of the darts, keeps the invariants between the stages and has sound forms, becomes after the normal form of its
trees (`normRec`) a record of the run describing the same state, with the same dart code, exponent, corner and
readout leaves and vertex trees, as many tree leaves, the program grown by at most three nodes for each crossing
removed, and no new expression node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Spec

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

variable (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
  (hs : StageInv K letters r)

include hd hu hng hs in
/-- **The stretches after the normal form carry the items the steps make of the old ones.** -/
theorem stretchItems_normRec (i : ℕ) :
    NormStep.applyAll (normRun r).2.2 (r.stretchItems i) = (normRec r).stretchItems i := by
  have hL := normList_spec Kt r.trees _ (normReady hd hu hng hs)
  obtain ⟨-, hst, -⟩ := normRec_fill r hL.pairs
  unfold Record.stretchItems
  rw [NormStep.applyAll_flatMap]
  have hmem : ∀ g ∈ (r.stretches.lookup i).getD [], ∃ s ∈ r.stretches, s.1 = i ∧ g ∈ s.2 :=
    fun g hg => mem_lookup_getD_key hg
  have hrel := lookup_rel (Q := List.Forall₂ fun (h h' : Bool × RTree) => h.1 = h'.1 ∧
    NormPair Kt r.program r.normKey (normRun r).2.1 (normRun r).2.2 h.2 h'.2) .nil hst i
  refine (forall₂_flatMap_eq_mem _ _ hrel fun g g' hg hp => ?_).symm
  obtain ⟨s, hs', hsi, hgs⟩ := hmem g hg
  obtain ⟨d, hde, hF⟩ := stretch_match hd hs s hs'
  obtain ⟨fT, hfT, -, hmT⟩ := forall₂_mem_right_norm hF g hgs
  obtain ⟨-, -, -, hci⟩ := hang_facts hu hng hs (black_of_stretch hd hu hs hs' hde) hfT
    (mem_rtrees_of_stretch hs' hgs) hmT
  exact (hang_coarse (hp.2.coarse nm) hci).2


theorem rel_flatMap {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {f : α → List γ} {g : β → List δ} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, R a b → List.Forall₂ Q (f a) (g b)) →
      List.Forall₂ Q (l.flatMap f) (l'.flatMap g)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hab h, k => by
    simp only [List.flatMap_cons]
    exact List.rel_append (k _ _ hab) (rel_flatMap h k)

theorem forall₂_trans_mem {α β γ : Type} {R₁ : α → β → Prop} {R₂ : β → γ → Prop} {R₃ : α → γ → Prop} :
    ∀ {a : List α} {b : List β} {c : List γ}, List.Forall₂ R₁ a b → List.Forall₂ R₂ b c →
      (∀ x y z, x ∈ a → y ∈ b → R₁ x y → R₂ y z → R₃ x z) → List.Forall₂ R₃ a c
  | [], [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂, f =>
    .cons (f _ _ _ List.mem_cons_self List.mem_cons_self h₁ h₂)
      (forall₂_trans_mem t₁ t₂ fun x y z hx hy => f x y z (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

/-- The tree of the state matches the normal form, given that it matched the tree. -/
theorem matches_norm {Kt : OpenKit} {sd : Bool} {T : CTree} {ws ws' : WordProgram} {nm nm' : Naming} {t t' : RTree}
    (hm : CTree.Matches Kt sd T (t.toCTree ws nm)) (hal : CTree.AllLive T.clean)
    (hag : CTree.Agrees Kt sd (t'.toCTree ws' nm') (t.toCTree ws nm))
    (hmg : CTree.Merged (t.toCTree ws nm) T.clean → CTree.StripsFull T.clean →
      CTree.Merged (t'.toCTree ws' nm') (CTree.clearDead T.clean).clean) :
    CTree.Matches Kt sd T (t'.toCTree ws' nm') := by
  refine ⟨hm.1.trans hag.flip, ?_⟩
  have := hmg hm.2 (CTree.stripsFull_clean_norm T)
  rwa [CTree.clearDead_of_allLive _ hal, CTree.clean_clean] at this

include hd hu hng hs in
/-- **The record after the normal form describes the same state.** -/
theorem normRec_denotes (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) :
    DenotesE Kt K (normRec r) (normNaming (normRun r).2.2 nm) e st := by
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨hvt, hst, htr⟩ := normRec_fill r hL.pairs
  obtain ⟨more, hmore⟩ := hL.ok.grow
  have hext : r.Extends (normRec r) := ⟨⟨more, hmore⟩, ⟨[], by simp [normRec]⟩⟩
  have hnv : ∀ i < r.exprs.length, nodeValue K (normRec r) i = nodeValue K r i :=
    fun i hi => nodeValue_extend hK hext hs.backward hs.exprsBelow i hi
  have hcont : ∀ f ∈ r.faces, contentMap K (normRec r) f.2.2 = contentMap K r f.2.2 := fun f hf => by
    obtain ⟨fm, hfm, hn⟩ := hfs.2 f hf
    have hlt := (hfs.1 fm hfm).1
    rw [hn] at hlt
    funext l
    simp only [contentMap, hnv _ hlt]
  have hlegsE : ∀ f ∈ r.faces, ∀ its ∈ f.2.1, readingLegs (normRec r).program (normNaming (normRun r).2.2 nm)
      (NormStep.applyAll (normRun r).2.2 its) = readingLegs r.program nm its :=
    fun f hf its hits => (entry_coarse hd hu hng hs hf hits).1.eq.2
  have hlet' := normList_letters st.ltr Kt r.trees _ hready nm (trees_letters hd hu hs)
  have hd₀ := hd
  obtain ⟨hdim, ⟨hl, hr, hsh, hcol, hcn, ⟨vs, hperm, hvs⟩, hfr, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hwp, hws⟩,
    hlet, hro, hlegs, hcor⟩ := hd₀
  have hlegsT : ((normRec r).ctrees (normNaming (normRun r).2.2 nm)).flatMap CTree.legs =
      (r.ctrees nm).flatMap CTree.legs := by
    rw [Record.ctrees_eq_map, Record.ctrees_eq_map, Record.rtrees_eq_trees, Record.rtrees_eq_trees, htr,
      List.flatMap_map, List.flatMap_map]
    exact forall₂_flatMap_eq_mem _ _ hL.pairs fun t t' _ hp => (hp.agrees nm false).legs
  have hleavesT : ((normRec r).ctrees (normNaming (normRun r).2.2 nm)).flatMap CTree.leaves =
      (r.ctrees nm).flatMap CTree.leaves := by
    rw [Record.ctrees_eq_map, Record.ctrees_eq_map, Record.rtrees_eq_trees, Record.rtrees_eq_trees, htr,
      List.flatMap_map, List.flatMap_map]
    exact forall₂_flatMap_eq_mem _ _ hL.pairs fun t t' _ hp => (hp.agrees nm false).leaves
  set F : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
    fun f => (f.1, f.2.1.map (NormStep.applyAll (normRun r).2.2), f.2.2) with hF
  have hfaces' : (normRec r).faces = F outer :: inner.map F := by
    show r.faces.map F = _
    rw [hfaces, List.map_cons]
  have hout : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hinn : ∀ f ∈ inner, f ∈ r.faces := fun f hf => by rw [hfaces]; exact List.mem_cons_of_mem _ hf
  refine ⟨hdim, ⟨hl, hr, hsh, hcol, hcn, ⟨vs, hperm, ?_⟩, fun d => ?_, F outer, inner.map F, hfaces',
    ⟨ds₀, hp, faceMatch_norm _ hom (hlegsE outer hout) (hcont outer hout)⟩, ws, hwp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- the vertices
    refine forall₂_trans_mem hvs hvt fun v w w' hv hw h₁ h₂ => ⟨h₁.1.trans h₂.1, ?_⟩
    obtain ⟨hal, -⟩ := vertex_facts hng (hs.vertexLeaves w hw) (hperm.mem_iff.mp hv) h₁.2
    exact matches_norm h₁.2 hal (h₂.2.agrees nm _) (h₂.2.merged nm _)
  · -- the fringes
    have hrel := lookup_rel (Q := List.Forall₂ fun (h h' : Bool × RTree) => h.1 = h'.1 ∧
      NormPair Kt r.program r.normKey (normRun r).2.1 (normRun r).2.2 h.2 h'.2) .nil hst (e d).val
    refine forall₂_trans_mem (hfr d) hrel fun f g g' hf hg h₁ h₂ => ⟨h₁.1.trans h₂.1, ?_⟩
    obtain ⟨s, hs', hsk, hgs⟩ := mem_lookup_getD_key hg
    obtain ⟨hal, -⟩ := hang_facts hu hng hs (black_of_stretch hd hu hs hs' hsk.symm) hf
      (mem_rtrees_of_stretch hs' hgs) h₁.2
    exact matches_norm h₁.2 hal (h₂.2.agrees nm _) (h₂.2.merged nm _)
  · -- the inner faces
    rw [List.forall₂_map_left_iff]
    exact forall₂_imp_mem_norm hws fun f w hf h => faceMatch_norm _ h (hlegsE f (hinn f hf)) (hcont f (hinn f hf))
  · -- the letters of the trees
    have hQ : List.Forall₂ (fun (a b : Bool × CTree) => a.1 = b.1 ∧ b.2.legs = a.2.legs ∧
        b.2.word (Kt.strand b.1) = a.2.word (Kt.strand a.1))
        (r.strandTrees nm) ((normRec r).strandTrees (normNaming (normRun r).2.2 nm)) := by
      unfold Record.strandTrees
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine hvt.imp fun {w w'} h => ⟨by rw [← h.1]; rfl, (h.2.agrees nm false).legs, ?_⟩
        rw [← h.1]
        exact (h.2.agrees nm _).2.1
      · refine rel_flatMap hst fun s s' h => ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine h.2.imp fun {g g'} hg => ⟨hg.1, (hg.2.agrees nm false).legs, ?_⟩
        rw [← hg.1]
        exact (hg.2.agrees nm _).2.1
    intro t ht a ha
    obtain ⟨t₀, ht₀, q₁, q₂, q₃⟩ := forall₂_mem_right_norm hQ t ht
    rw [q₂, q₃] at ha
    exact hlet t₀ ht₀ a ha
  · -- the readout leaves
    intro t ht
    rw [Record.rtrees_eq_trees, htr] at ht
    exact RTree.letters_readouts t (hlet' t ht)
  · rw [hlegsT]; exact hlegs
  · rw [hleavesT]; exact hcor

end Spec

end SymPlGH.Paper.Section14Record
