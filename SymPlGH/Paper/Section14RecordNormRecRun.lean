module

public import SymPlGH.Paper.Section14RecordNormRecSpec

/-!
# The normal form of the trees of a record is a record of the run (proof of Lemma 14.23, `Trees`)

`normRec_runInv`: after the normal form of its trees, a record that describes an unmarked state with the invariant
and without ghosts, keeps the invariants between the stages and has sound forms keeps the invariants of the run, its
trees in normal form. `normRec_spec`: the normal form of the trees as the printed step of a move
(`NormRecSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem map_fst_of_forall₂ {α β γ : Type} {Q : β → γ → Prop} :
    ∀ {l : List (α × β)} {l' : List (α × γ)}, List.Forall₂ (fun a b => a.1 = b.1 ∧ Q a.2 b.2) l l' →
      l'.map Prod.fst = l.map Prod.fst
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hab h => by simp [hab.1, map_fst_of_forall₂ h]

theorem readingLegs_flatMap {α : Type} (ws : WordProgram) (nm : Naming) (g : α → List RItem) (l : List α) :
    readingLegs ws nm (l.flatMap g) = l.flatMap fun a => readingLegs ws nm (g a) := by
  simp [readingLegs, List.flatMap_assoc]

theorem flatMap_letters {ltr : ℕ → Letter} {ws : WordProgram} {nm : Naming} {w : RItem → Word} {l : List RItem}
    (h : ∀ it ∈ l, (it.legs ws nm).map ltr = w it) : l.flatMap w = (readingLegs ws nm l).map ltr := by
  rw [readingLegs, List.map_flatMap]
  exact List.flatMap_congr fun it hit => (h it hit).symm

/-- The nodes below a node of the expressions are those of the record before the normal form. -/
theorem below_normRec (r : Record) : ∀ (n i : ℕ), (normRec r).below n i = r.below n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [Record.below, Record.below]
    have h : (normRec r).below n = r.below n := funext (below_normRec r n)
    rw [h]
    rfl

section Run

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

variable (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
  (hs : StageInv K letters r)

include hd hu hng hs in
/-- **After the normal form the record keeps the invariants of the run.** -/
theorem normRec_runInv (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) : RunInv K (normRec r) := by
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨hvt, hst, htr⟩ := normRec_fill r hL.pairs
  obtain ⟨more, hmore⟩ := hL.ok.grow
  have hext : r.Extends (normRec r) := ⟨⟨more, hmore⟩, ⟨[], by simp [normRec]⟩⟩
  have hO : OldExprs K r := ⟨hs.backward, hs.exprsBelow, hs.typed, hK⟩
  have hlen : (normRec r).exprs.length = r.exprs.length := rfl
  have hnv : ∀ i < r.exprs.length, nodeValue K (normRec r) i = nodeValue K r i :=
    fun i hi => nodeValue_extend hK hext hs.backward hs.exprsBelow i hi
  have hel : ∀ i < r.exprs.length, (normRec r).exprLegs K i = r.exprLegs K i :=
    fun i hi => exprLegs_extend hK hext hs.backward hs.exprsBelow (itemsOn_of_wellTyped hs.typed) i hi
  have hcontLt : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨fm, hfm, hn⟩ := hfs.2 f hf
    rw [← hn]; exact (hfs.1 fm hfm).1
  set A := NormStep.applyAll (normRun r).2.2 with hA
  set nm' := normNaming (normRun r).2.2 nm with hnm'
  set F : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
    fun f => (f.1, f.2.1.map A, f.2.2) with hF
  have hfaces : (normRec r).faces = r.faces.map F := rfl
  have hmemF : ∀ f' ∈ (normRec r).faces, ∃ f ∈ r.faces, f' = F f := fun f' hf' => by
    rw [hfaces] at hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact ⟨f, hf, rfl⟩
  have hEC := fun {f} (hf : f ∈ r.faces) {its} (hits : its ∈ f.2.1) => entry_coarse hd hu hng hs hf hits
  have hwords : NProgOn (fun W : Word => W ≠ []) (normRec r).program :=
    normList_progOn Kt wordClosed_ne r.trees _ hready hs.wordsNonempty
  have htrees' : (normRec r).rtrees = (normRun r).1 := by rw [Record.rtrees_eq_trees, htr]
  -- the items of the readings after the normal form
  have hall : (normRec r).allItems = r.faces.flatMap fun f => (f.2.1.map A).flatten := by
    unfold Record.allItems; rw [hfaces, List.flatMap_map]
  have hmemA : ∀ it ∈ (normRec r).allItems, it ∈ (normRun r).1.flatMap RTree.ritems := by
    intro it hit
    rw [hall] at hit
    obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨its', hits', hit⟩ := List.mem_flatten.mp hit
    obtain ⟨its, hits, rfl⟩ := List.mem_map.mp hits'
    exact (hEC hf hits).2 it hit
  have hlegsAll : readingLegs (normRec r).program nm' (normRec r).allItems = readingLegs r.program nm r.allItems := by
    rw [hall, Record.allItems, readingLegs_flatMap, readingLegs_flatMap]
    refine List.flatMap_congr fun f hf => ?_
    rw [readingLegs_flatten, readingLegs_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun its hits => (hEC hf hits).1.eq.2
  obtain ⟨hnd, hne⟩ := items_legs_nodup hd hu hs
  have holdNd : (r.allItems.flatMap (RItem.legs r.program nm)).Nodup :=
    legs_nodup_of_keySide hnd hs.itemsOfTrees hs.keyed.1
  have hnewItem : ∀ it ∈ (normRun r).1.flatMap RTree.ritems, it.legs (normRec r).program nm' ≠ [] := by
    intro it hit
    obtain ⟨t', ht', hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨t, ht, hp⟩ := forall₂_mem_right_norm hL.pairs t' ht'
    rw [RTree.ritems_eq] at hit
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit
    cases y with
    | inr c => simp at hy'
    | inl it' =>
      simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
      subst hy'
      obtain ⟨-, hnode⟩ := RTree.citems_facts t' hp.below _ hy
      have hw := hwords _ hnode
      simp only [RItem.legs, names, ne_eq, List.map_eq_nil_iff, List.range_eq_nil, List.length_eq_zero_iff]
      exact hw
  refine ⟨hL.ok.backward, ⟨fun v' hv' => ?_, fun s' hs' h' hh' => ?_⟩, fun t' ht' => ?_, fun t' ht' => ?_,
    ⟨?_, fun it hit => ?_⟩, wellTyped_extend hO hext fun i h₁ h₂ => absurd h₂ (by omega),
    fun x hx => ENode.nodesBelow_le_norm hL.ok.length_le _ (hs.exprsBelow x hx), hs.exprLinear, hs.exprBackward,
    ⟨?_, fun f' hf' => ?_⟩, fun f' hf' => ?_, ⟨?_, fun s' hs' => ?_⟩, ⟨?_, fun f' hf' => ?_, fun f' hf' => ?_⟩,
    by rw [htrees']; exact hL.nodup, hwords, fun fm hfm => ?_, fun fm hfm => ⟨(hs.mapsFree fm hfm).1, (hs.mapsFree fm hfm).2.1, fun f' hf' => ?_⟩,
    hs.formsNodup, hs.formsInBanks, fun fm hfm => ?_,
    exprTyped_extend hO hext hs.exprTyped hs.exprBackward fun i hi h => absurd hi (by omega),
    fun f' hf' a ha => ?_, fun it hit => by rw [htrees']; exact hmemA it hit,
    fixedArity_extend hext hs.exprsBelow hs.fixedArity (new := []) (by simp [normRec]) (by simp),
    fun s' hs' => ?_, fun f' hf' => ?_, ?_, fun f' hf' => ?_⟩
  · -- the trees of the vertices
    obtain ⟨v, hv, hrel⟩ := forall₂_mem_right_norm hvt v' hv'
    rcases hs.vertexLeaves v hv with hl | hl
    · exact Or.inl (hrel.2.normal hl)
    · exact Or.inr (hrel.2.dead hl)
  · -- the hanging trees
    obtain ⟨s, hs₀, hrel⟩ := forall₂_mem_right_norm hst s' hs'
    obtain ⟨h, hh, hrel'⟩ := forall₂_mem_right_norm hrel.2 h' hh'
    obtain ⟨d, hde, hFr⟩ := stretch_match hd hs s hs₀
    obtain ⟨fT, hfT, -, hmT⟩ := forall₂_mem_right_norm hFr h hh
    obtain ⟨-, -, hlv, -⟩ := hang_facts hu hng hs (black_of_stretch hd hu hs hs₀ hde) hfT
      (mem_rtrees_of_stretch hs₀ hh) hmT
    exact hrel'.2.normal hlv
  · rw [htr] at ht'
    obtain ⟨t, -, hp⟩ := forall₂_mem_right_norm hL.pairs t' ht'
    exact hp.below
  · rw [htr] at ht'
    obtain ⟨t, -, hp⟩ := forall₂_mem_right_norm hL.pairs t' ht'
    exact hp.fit
  · -- distinct keys and sides
    have hnd' : ((normRec r).allItems.flatMap (RItem.legs (normRec r).program nm')).Nodup := by
      have := hlegsAll; unfold readingLegs at this; rw [this]; exact holdNd
    exact keySide_nodup_of_legs hnd' fun it hit => hnewItem it (hmemA it hit)
  · -- the items name the trees
    obtain ⟨t', ht', hit'⟩ := List.mem_flatMap.mp (hmemA it hit)
    obtain ⟨h₁, h₂⟩ := RTree.ritems_kinds t' it hit'
    have hct : t' ∈ (normRec r).trees := by rw [htr]; exact ht'
    exact ⟨fun h => List.mem_flatMap.mpr ⟨t', hct, h₁ h⟩, fun h => List.mem_flatMap.mpr ⟨t', hct, h₂ h⟩⟩
  · -- the contents are free
    have := hs.contentsFree.1
    rw [hfaces, List.map_map]
    simpa [Function.comp_def, hF] using this
  · obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    exact hs.contentsFree.2 f hf
  · -- the items of the contents
    obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    obtain ⟨its, helc, hFc⟩ := hs.contentItems f hf
    have hon := itemsOn_of_wellTyped hs.typed _ _ helc
    obtain ⟨ls', hfl, hF'⟩ := regroup_flatten (fun l => (itemsWord r.program l).length)
      (fun a b => by simp [itemsWord]) rfl A f.2.1.reverse (fun G hG => (hEC hf (List.mem_reverse.mp hG)).1)
      its hFc
    refine ⟨ls', by rw [hel _ (hcontLt f hf), hfl]; exact helc, ?_⟩
    have hrd : Record.faceReading (F f) = (f.2.1.reverse.map A).flatten := by
      simp [Record.faceReading, hF, List.map_reverse]
    rw [hrd]
    refine forall₂_imp_right hF' fun it l hl h => ?_
    have hw : itemsWord (normRec r).program l = itemsWord r.program l := by
      rw [show (normRec r).program = r.program ++ more from hmore]
      refine itemsWord_append_prog _ _ _ fun x hx => ?_
      have : x ∈ its.flatten := by rw [← hfl]; exact List.mem_flatten.mpr ⟨l, hl, hx⟩
      exact hon x (by simpa using this)
    rw [hw]
    exact h
  · exact map_fst_of_forall₂ hst ▸ hs.stretchesKeyed.1
  · obtain ⟨s, hs₀, hrel⟩ := forall₂_mem_right_norm hst s' hs'
    rw [← hrel.1]; exact hs.stretchesKeyed.2 s hs₀
  · simpa [hfaces, List.flatMap_map, hF] using hs.facesNodup.1
  · obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    exact hs.facesNodup.2.1 f hf
  · obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    simpa [hF] using hs.facesNodup.2.2 f hf
  · -- the items of the forms
    obtain ⟨src, tgt, h₁, h₂⟩ := hs.formItems fm hfm
    obtain ⟨l₁, l₂, -⟩ := hfs.1 fm hfm
    exact ⟨src, tgt, by rw [hel _ l₁]; exact h₁, by rw [hel _ l₂]; exact h₂⟩
  · obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    exact (hs.mapsFree fm hfm).2.2 f hf
  · obtain ⟨-, l₂, -⟩ := hfs.1 fm hfm
    rw [hnv _ l₂]; exact hs.formsGen fm hfm
  · -- the entries start with the stretches
    obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    simp only [hF, List.zip_map_right, List.mem_map] at ha
    obtain ⟨⟨i, its⟩, hi, rfl⟩ := ha
    obtain ⟨rest, hrest⟩ := hs.entriesStart f hf (i, its) hi
    simp only at hrest
    refine ⟨A rest, ?_⟩
    simp only [Prod.map, id]
    rw [← hrest, hA, NormStep.applyAll_append_items, stretchItems_normRec hd hu hng hs]
    rfl
  · obtain ⟨s, hs₀, hrel⟩ := forall₂_mem_right_norm hst s' hs'
    rw [← hrel.1]; exact hs.stretchesShaded s hs₀
  · -- the letters of the contents
    obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    rw [show (F f).2.2 = f.2.2 from rfl, hnv _ (hcontLt f hf), hs.contentLetters f hf]
    have hold := items_letters st.ltr (r := r) (nm := nm) hs.keysNodup (trees_letters hd hu hs)
    have hnew := items_letters st.ltr (r := normRec r) (nm := nm') (by rw [htrees']; exact hL.nodup)
      (by rw [htrees']; exact normList_letters st.ltr Kt r.trees _ hready nm (trees_letters hd hu hs))
    have hmf : ∀ it ∈ Record.faceReading f, it ∈ r.allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨f, hf, by
        simpa [Record.faceReading] using hit⟩
    have hmf' : ∀ it ∈ Record.faceReading (F f), it ∈ (normRec r).allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨F f, by rw [hfaces]; exact List.mem_map_of_mem hf, by
        simpa [Record.faceReading] using hit⟩
    have e₁ := flatMap_letters (w := r.itemWord) fun it hit => hold it (hs.itemsOfTrees it (hmf it hit))
    have e₂ := flatMap_letters (w := (normRec r).itemWord) fun it hit =>
      hnew it (by rw [htrees']; exact hmemA it (hmf' it hit))
    have hfl : readingLegs (normRec r).program nm' (Record.faceReading (F f)) =
        readingLegs r.program nm (Record.faceReading f) := faceReading_legs A f fun its hits => (hEC hf hits).1.eq.2
    rw [← List.map_flatMap, ← List.map_flatMap, e₁, e₂, hfl]
  · -- the nodes below the contents and the maps stay apart
    have hb : (normRec r).below = r.below := funext fun n => funext (below_normRec r n)
    have hc : (normRec r).faces.map (fun f => f.2.2) = r.faces.map (fun f => f.2.2) := by
      rw [hfaces, List.map_map]; rfl
    obtain ⟨b₁, b₂, b₃⟩ := hs.belowSep
    refine ⟨?_, ?_, fun f' hf' fm hfm hne x hx => ?_⟩
    · rw [hb, hc]; exact b₁
    · rw [hb]; exact b₂
    · obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
      rw [hb] at hx ⊢
      exact b₃ f hf fm hfm hne x hx
  · -- the words of the contents
    obtain ⟨f, hf, rfl⟩ := hmemF f' hf'
    rw [show (F f).2.2 = f.2.2 from rfl, hnv _ (hcontLt f hf), hs.contentWord f hf]
    have hold := items_letters st.ltr (r := r) (nm := nm) hs.keysNodup (trees_letters hd hu hs)
    have hnew := items_letters st.ltr (r := normRec r) (nm := nm') (by rw [htrees']; exact hL.nodup)
      (by rw [htrees']; exact normList_letters st.ltr Kt r.trees _ hready nm (trees_letters hd hu hs))
    have hmf : ∀ it ∈ Record.faceReading f, it ∈ r.allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨f, hf, by
        simpa [Record.faceReading] using hit⟩
    have hmf' : ∀ it ∈ Record.faceReading (F f), it ∈ (normRec r).allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨F f, by rw [hfaces]; exact List.mem_map_of_mem hf, by
        simpa [Record.faceReading] using hit⟩
    have e₁ := flatMap_letters (w := r.itemWord) fun it hit => hold it (hs.itemsOfTrees it (hmf it hit))
    have e₂ := flatMap_letters (w := (normRec r).itemWord) fun it hit =>
      hnew it (by rw [htrees']; exact hmemA it (hmf' it hit))
    have hfl : readingLegs (normRec r).program nm' (Record.faceReading (F f)) =
        readingLegs r.program nm (Record.faceReading f) := faceReading_legs A f fun its hits => (hEC hf hits).1.eq.2
    rw [e₁, e₂, hfl]


include hd hu hng hs in
/-- The forms after the normal form are sound. -/
theorem normRec_formsSound (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) : (normRec r).FormsSound K Kt := by
  have hL := normList_spec Kt r.trees _ (normReady hd hu hng hs)
  obtain ⟨more, hmore⟩ := hL.ok.grow
  have hext : r.Extends (normRec r) := ⟨⟨more, hmore⟩, ⟨[], by simp [normRec]⟩⟩
  have hnv : ∀ i < r.exprs.length, nodeValue K (normRec r) i = nodeValue K r i :=
    fun i hi => nodeValue_extend hK hext hs.backward hs.exprsBelow i hi
  refine ⟨fun fm hfm => ?_, fun face hface => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hfs.1 fm hfm
    simp only [hnv _ h₁, hnv _ h₂]
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hface
    exact hfs.2 f hf

end Run

/-- **The normal form of the trees of a record** (proof of Lemma 14.23, `Trees`): `normRec` is the normal form step
of a move. -/
theorem normRec_spec {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (hK : K.DetachedLocal) :
    NormRecSpec Kt K letters decs PM normRec := by
  intro Dt _ _ st r nm e hd hu hng hs hfs
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨hvt, -, htr⟩ := normRec_fill r hL.pairs
  refine ⟨normNaming (normRun r).2.2 nm, e, normRec_denotes hd hu hng hs hK hfs, normRec_runInv hd hu hng hs hK hfs,
    normList_progOn Kt (wordClosed_onWord letters) r.trees _ hready hs.programOn,
    normRec_formsSound hd hu hng hs hK hfs, rfl, rfl, ?_, ?_, hvt.length_eq.symm, ?_, ?_, ?_⟩
  · unfold Record.treeCorners; rw [htr]
    exact forall₂_sum_eq_mem _ _ hL.pairs fun t t' _ hp => hp.corners
  · unfold Record.treeReadouts; rw [htr]
    exact forall₂_sum_eq_mem _ _ hL.pairs fun t t' _ hp => by simpa [RTree.readouts] using hp.readouts
  · unfold Record.treeLeaves; rw [htr]
    exact le_of_eq (forall₂_sum_eq_mem _ _ hL.pairs fun t t' _ hp => hp.leaves)
  · unfold Record.programNodes Record.treeCrossings; rw [htr]
    exact hL.potential
  · show r.exprs.length ≤ r.exprs.length + _
    omega


end SymPlGH.Paper.Section14Record
