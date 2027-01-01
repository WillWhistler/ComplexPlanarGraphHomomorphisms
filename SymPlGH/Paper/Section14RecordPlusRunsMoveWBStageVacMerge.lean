module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMergeFree
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm
public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBareCover

/-!
# The end of the row of the runs of the vacuum step (Theorem 14.10, Lemma 14.40)

After the second rotation (`Record.vacTrack₄`) the row of the runs of the vacuum step ends at the record after the
step (`Record.vacFull`):

* when a crossing `κ` (by the node `p`, by the passage, `vacCross_false`) stood above the leaf of the deleted `Q`,
  the crossing `κ` (outer) and the crossing `kM` by the letter `M` (inner) merge into the joined crossing `κQ` by the
  concatenation `n + 1 = cat n p` that `vacNodes` wrote, a step of the normal form (`Record.vacMergeItems`); the node
  `n + 1` occurs nowhere before the merge (`Record.vacTrack₄_absent`, from `Record.vacFull_free`); the record after
  the merge has the diagram of the record after the step (`Record.vacSameDiagramM`);
* without a crossing above the leaf, `kM` is the joined crossing, and the record after the second rotation has the
  diagram of the record after the step.

So the record after the step keeps the runs of the diagram and the cover of the faces (`Record.vacTrack₄_vacFull`),
and the rest of the row of the runs of the vacuum step holds once the addition does (`vacTailRuns_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem vac_if_pos {c : Prop} {_ : Decidable c} (h : c) {α : Sort _} {t e : α} : (if c then t else e) = t := by
  simp [h]

theorem vac_if_neg {c : Prop} {_ : Decidable c} (h : ¬ c) {α : Sort _} {t e : α} : (if c then t else e) = e := by
  simp [h]

/-! ## Crossings and readout leaves of lists of trees -/

mutual
theorem RTree.vacCrossT_keys : ∀ t : RTree, t.crossT.map Prod.fst = t.crossingKeys
  | .equality cs => RForest.vacCrossT_keys cs
  | .crossing key p inv c => by simp [RTree.crossT, RTree.crossingKeys, RTree.vacCrossT_keys c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.vacCrossT_keys : ∀ cs : RForest, cs.crossT.map Prod.fst = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossT, RForest.crossingKeys, RTree.vacCrossT_keys t, RForest.vacCrossT_keys rest]
end

mutual
theorem RTree.vacReadouts_keys : ∀ t : RTree, t.readoutsKND.map Prod.fst = t.readoutKeys
  | .equality cs => RForest.vacReadouts_keys cs
  | .crossing _ _ _ c => RTree.vacReadouts_keys c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.vacReadouts_keys : ∀ cs : RForest, cs.readoutsKND.map Prod.fst = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.readoutsKND, RForest.readoutKeys, RTree.vacReadouts_keys t, RForest.vacReadouts_keys rest]
end

theorem vacWrap_crossT (o : Option RForest) (X : RTree) :
    (vacWrap o X).crossT = X.crossT ++ o.elim [] RForest.crossT := by
  cases o <;> simp [vacWrap, RTree.crossT, RForest.crossT]

theorem vacWrap_readouts (o : Option RForest) (X : RTree) :
    (vacWrap o X).readoutsKND = X.readoutsKND ++ o.elim [] RForest.readoutsKND := by
  cases o <;> simp [vacWrap, RTree.readoutsKND, RForest.readoutsKND]

theorem vac_crossingItems_eq (r : Record) :
    Record.crossingItems r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
  unfold Record.crossingItems
  simp [List.map_flatMap, RTree.crossT_kn]

theorem vac_crossingInvs_eq (r : Record) :
    Record.crossingInvs r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
  unfold Record.crossingInvs
  simp [List.map_flatMap, RTree.crossT_ki]

theorem vacLookup_none {l : List (ℕ × ℕ × Bool)} {k : ℕ} (h : ∀ c ∈ l, c.1 ≠ k) :
    (l.map fun c => (c.1, c.2.2)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.lookup]
    rw [show (k == c.1) = false by simpa using (h c List.mem_cons_self).symm]
    exact ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

theorem vacLookup_mem {l l' : List (ℕ × ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup) (hnd' : (l'.map Prod.fst).Nodup)
    (hm : ∀ c, c ∈ l ↔ c ∈ l') (k : ℕ) :
    (l.map fun c => (c.1, c.2.2)).lookup k = (l'.map fun c => (c.1, c.2.2)).lookup k := by
  by_cases hk : ∃ c ∈ l, c.1 = k
  · obtain ⟨⟨k', p, v⟩, hc, rfl⟩ := hk
    rw [lookup_of_mem_cross hnd hc, lookup_of_mem_cross hnd' ((hm _).mp hc)]
  · push Not at hk
    rw [vacLookup_none hk, vacLookup_none fun c hc => hk c ((hm c).mpr hc)]

theorem vac_flatMap_id {g : RItem → List RItem} : ∀ {l : List RItem}, (∀ x ∈ l, g x = [x]) → l.flatMap g = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, h x List.mem_cons_self, vac_flatMap_id fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-! ## Lists of faces -/

theorem vac_getD_modify {L : List (List ℕ × List (List RItem) × ℕ)} {j f : ℕ} (hf : f < L.length)
    (g : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) :
    (L.modify j g).getD f ([], [], 0) = if f = j then g (L.getD f ([], [], 0)) else L.getD f ([], [], 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hf), List.getElem_modify, List.getD_eq_getElem _ _ hf]
  by_cases h : f = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem vac_getD_snd_of_map {L L' : List (List ℕ × List (List RItem) × ℕ)}
    (h : L'.map (fun f => (f.1, f.2.1)) = L.map (fun f => (f.1, f.2.1))) (f : ℕ) :
    (L'.getD f ([], [], 0)).2.1 = (L.getD f ([], [], 0)).2.1 := by
  have e := congrArg (fun l => l[f]?) h
  simp only [List.getElem?_map] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h1 : L'[f]? <;> cases h2 : L[f]? <;> simp_all

theorem vac_flatten_map_flatMap (g : RItem → List RItem) :
    ∀ E : List (List RItem), (E.map (List.flatMap g)).flatten = E.flatten.flatMap g
  | [] => rfl
  | e :: E => by simp [List.flatMap_append, vac_flatten_map_flatMap g E]

theorem vac_reading_flatMap (g : RItem → List RItem) (f : List ℕ × List (List RItem) × ℕ) (ds : List ℕ) (c : ℕ) :
    Record.faceReading (ds, f.2.1.map (List.flatMap g), c) = (Record.faceReading f).flatMap g := by
  unfold Record.faceReading
  simp only
  rw [← List.map_reverse, vac_flatten_map_flatMap]

theorem vac_reading_step (x : NormStep) (f : List ℕ × List (List RItem) × ℕ) (hx : ∃ φ : RItem → Option RItem,
    ∀ l, x.applyItems l = l.filterMap φ) :
    Record.faceReading (f.1, f.2.1.map x.applyItems, f.2.2) = x.applyItems (Record.faceReading f) := by
  obtain ⟨φ, hφ⟩ := hx
  have e : x.applyItems = List.filterMap φ := funext hφ
  unfold Record.faceReading
  simp only [e, ← List.map_reverse, List.filterMap_flatten]

theorem vac_merge_filterMap (key k₁ k₂ n₁ n₂ P : ℕ) : ∃ φ : RItem → Option RItem,
    ∀ l, (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems l = l.filterMap φ :=
  ⟨_, fun _ => rfl⟩

theorem vac_merge_append (key k₁ k₂ n₁ n₂ P : ℕ) (l₁ l₂ : List RItem) :
    (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems (l₁ ++ l₂) =
      (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems l₁ ++ (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems l₂ := by
  simp [NormStep.applyItems, List.filterMap_append]

/-! ## Records with the same diagram -/

theorem vacLegs_congr {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    Record.markerLeaf Cat r' = Record.markerLeaf Cat r ∧ Record.runStarts Cat K r' = Record.runStarts Cat K r ∧
      Record.markerAux Cat K r' = Record.markerAux Cat K r := by
  have hw : Record.legWords Cat K r' = Record.legWords Cat K r := by
    funext i j; unfold Record.legWords; rw [hp, he]
  refine ⟨?_, ?_, ?_⟩
  · funext e; unfold Record.markerLeaf Record.legLeaf; rw [hp, he]
  · funext i j o; unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hw]
  · funext e; unfold Record.markerAux Record.legAux Record.legLetter; rw [hw]

/-- **Two records with the same program, expressions, contents and readings, and the same crossings, readout leaves
and passages, have the same diagram.** -/
theorem Record.vacSameDiagramM {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (hlen : r'.faces.length = r.faces.length) (hcont : ∀ f, Record.faceContent r' f = Record.faceContent r f)
    (hread : ∀ f, Record.faceReading (r'.faces.getD f ([], [], 0)) = Record.faceReading (r.faces.getD f ([], [], 0)))
    (hcr : ∀ x, x ∈ Record.crossingItems r' ↔ x ∈ Record.crossingItems r)
    (hrd : ∀ x, x ∈ Record.readoutItems r' ↔ x ∈ Record.readoutItems r)
    (hinv : ∀ κ, (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ) :
    Record.SameDiagramM Cat K r r' := by
  obtain ⟨hl, hs, ha⟩ := vacLegs_congr (Cat := Cat) (K := K) hp he
  have hitems : ∀ x, x ∈ Record.itemNodes r → x ∈ Record.itemNodes r' := by
    intro x hx
    unfold Record.itemNodes at hx ⊢
    simp only [List.mem_append, List.mem_map] at hx ⊢
    rcases hx with (⟨it, hit, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · refine .inl (.inl ⟨it, ?_, rfl⟩)
      obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading r it).mp hit
      exact (mem_allItems_reading r' it).mpr ⟨g, by rw [hlen]; exact hg, by rw [hread]; exact hg'⟩
    · exact .inl (.inr ⟨c, (hcr c).mpr hc, rfl⟩)
    · exact .inr ⟨c, (hrd c).mpr hc, rfl⟩
  exact
    { program := hp
      len := hlen
      tag := fun f => by rw [nodeTagged_congr hp he, hcont]
      slots := fun f => by
        unfold Record.readingSlots; rw [hread]; simp only [Record.itemLen, hp]
      crossings := fun κ p => hcr _
      readouts := fun κ p d => hrd _
      sideDualEq := by funext κ c; unfold Record.sideDual; rw [hinv]
      leaf := fun f _ e _ => by rw [hl]
      starts := fun f _ e _ => by rw [hs]
      aux := fun f _ e _ => by rw [ha]
      shared := by
        rintro q ⟨⟨c, o, h1, h2, h3⟩, h4⟩
        refine ⟨⟨c, o, by rw [← hp]; exact h1, h2, fun x hx => ?_⟩, fun x hx => ?_⟩
        · rw [← hp]; exact h3 x (by rw [he]; exact hx)
        · rw [← hp]; exact h4 x (hitems x hx) }

/-! ## The record after the second rotation -/

section Track

variable {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- The face of the record after the second rotation, place by place. -/
def Record.vacFace₄ (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i N : ℕ) (fm fm₂ : BVForm) (k : ℕ) : List ℕ × List (List RItem) × ℕ :=
  if k = r.vacFaceIdx i then
    ((r.faces.getD k ([], [], 0)).1, (r.vacFaceOf i (r.faces.getD k ([], [], 0))).2.1.map (List.flatMap (r.vacUnmerge i)),
      vacDiskNode r.exprs.length fm.right)
  else if k = r.vacFaceIdx (r.graph.vacKb i) then
    ((r.faces.getD k ([], [], 0)).1,
      [(r.vacSplit i (K.wire N)).1 ++ [r.vacMM i] ++ (r.vacSplit i (K.wire N)).2],
      (vacRotStep ops r (r.vacSplit i (K.wire N)).2 (r.vacJ ops i N fm fm₂)).2.node)
  else r.faces.getD k ([], [], 0)

theorem Record.vacTrack₄_parts (C : VacCtx K letters r i kb kz ps)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (N : ℕ) (fm fm₂ : BVForm) :
    (r.vacTrack₄ ops i N fm fm₂).program = (r.vacFull ops i).program ∧
      (r.vacTrack₄ ops i N fm fm₂).exprs = (r.vacFull ops i).exprs ∧
      (r.vacTrack₄ ops i N fm fm₂).forms = r.forms ∧
      (r.vacTrack₄ ops i N fm fm₂).trees = [(r.vacState₃ i).tree] ∧
      (r.vacTrack₄ ops i N fm fm₂).faces.length = r.faces.length ∧
      ∀ k < r.faces.length, (r.vacTrack₄ ops i N fm fm₂).faces.getD k ([], [], 0) = r.vacFace₄ ops i N fm fm₂ k := by
  have hne : r.vacFaceIdx (r.graph.vacKb i) ≠ r.vacFaceIdx i := fun h => C.site.ne h.symm
  have h3 : ∀ k < r.faces.length, (r.vacTrack₃ ops i N fm fm₂).faces.getD k ([], [], 0) =
      r.vacFace₃ ops i N fm fm₂ k (r.faces.getD k ([], [], 0)) := by
    intro k hk
    show (r.faces.mapIdx (r.vacFace₃ ops i N fm fm₂)).getD k ([], [], 0) = _
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_mapIdx, ← List.getD_eq_getElem _ _ hk]
  have hl3 : (r.vacTrack₃ ops i N fm fm₂).faces.length = r.faces.length := by
    show (r.faces.mapIdx _).length = _; simp
  unfold Record.vacTrack₄
  split_ifs with hY
  · refine ⟨rfl, rfl, rfl, rfl, hl3, fun k hk => ?_⟩
    rw [h3 k hk]
    unfold Record.vacFace₃ Record.vacFace₄
    by_cases h₁ : k = r.vacFaceIdx i
    · rw [vac_if_pos h₁, vac_if_pos h₁]
    · by_cases h₂ : k = r.vacFaceIdx (r.graph.vacKb i)
      · have e : vacRotStep ops r (r.vacSplit i (K.wire N)).2 (r.vacJ ops i N fm fm₂) = r.vacJ ops i N fm fm₂ := by
          unfold vacRotStep; rw [vac_if_pos hY]
        rw [vac_if_neg h₁, vac_if_pos h₂, vac_if_neg h₁, vac_if_pos h₂, e]
        simp only [hY, List.nil_append, List.append_nil]
      · rw [vac_if_neg h₁, vac_if_neg h₂, vac_if_neg h₁, vac_if_neg h₂]
  · refine ⟨rfl, rfl, rfl, rfl, by unfold Record.rotWrap; simp [hl3], fun k hk => ?_⟩
    unfold Record.rotWrap
    simp only
    rw [List.getD_eq_getElem _ _ (by simpa [hl3] using hk), List.getElem_set]
    by_cases h₂ : k = r.vacFaceIdx (r.graph.vacKb i)
    · subst h₂
      rw [vac_if_pos rfl]
      unfold Record.vacFace₄
      rw [vac_if_neg hne, vac_if_pos rfl]
      rw [h3 _ C.site.fj_lt]
      unfold Record.vacFace₃
      rw [vac_if_neg hne, vac_if_pos rfl]
    · rw [vac_if_neg (Ne.symm h₂), ← List.getD_eq_getElem _ _ (by simpa [hl3] using hk), h3 k hk]
      unfold Record.vacFace₃ Record.vacFace₄
      by_cases h₁ : k = r.vacFaceIdx i
      · rw [vac_if_pos h₁, vac_if_pos h₁]
      · rw [vac_if_neg h₁, vac_if_neg h₂, vac_if_neg h₁, vac_if_neg h₂]

end Track

/-! ## The merge of the crossing above the leaf with the crossing by `M` -/

section Merge

variable {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- The crossings after the merge of the crossing `κ` above the leaf with the crossing `kM` by `M`: the joined crossing
by the concatenation `n + 1` and the other crossings. -/
def Record.vacState₅ (r : Record) (i κ : ℕ) : NState :=
  ⟨(r.vacFreshKey, r.program.length + 1, false) :: (r.vacState₃ i).cross.filter
      (fun c => decide (c.1 ≠ κ) && decide (c.1 ≠ r.vacFreshKey + 1)),
    Record.readoutItems r, [], r.program, 0⟩

/-- The step of the normal form that merges the crossing `κ` (outer) with `kM` (inner) into the joined crossing. -/
def Record.vacStep (r : Record) (κ : ℕ) : NormStep :=
  .merge r.vacFreshKey κ (r.vacFreshKey + 1) 0 0 (r.program.length + 1)

/-- **The record of the row after the merge.** -/
def Record.vacTrack₅ (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i N : ℕ) (fm fm₂ : BVForm) (κ : ℕ) : Record :=
  (r.withPEOf (r.vacFull ops i)).withState (r.vacState₅ i κ) (stepFaces (r.vacStep κ) (r.vacTrack₄ ops i N fm fm₂).faces)

/-- **The end of the row of the runs of the vacuum step when a crossing stood above the leaf**: from the record
after the second rotation, the merge and the record after the step keep the runs of the diagram and the cover of
the faces. -/
theorem Record.vacTrack₄_vacFull_some (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hP : PlusInv Cat K r) {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv))
    (hR₄ : PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂)) (F₄ : Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂)) :
    PlusRunInvW Cat K (r.vacFull ops i) ∧ FaceCover Cat K (r.vacFull ops i) := by
  have hS := C.stage
  have hinv := vacCross_false C hc
  subst hinv
  set n := r.program.length with hn
  set n₀ := r.exprs.length with hn₀
  set fi := r.vacFaceIdx i with hfi
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfj
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set κQ := r.vacFreshKey with hκQ
  set F := r.vacFull ops i with hFdef
  set s₄ := r.vacTrack₄ ops i N fm fm₂ with hs₄
  set s₅ := r.vacTrack₅ ops i N fm fm₂ κ with hs₅
  set c₄ := (vacRotStep ops r Y₂ (r.vacJ ops i N fm fm₂)).2.node with hc₄
  have hfil : fi < r.faces.length := C.site.fi_lt
  have hfjl : fj < r.faces.length := C.site.fj_lt
  have hne : fi ≠ fj := C.site.ne
  obtain ⟨hp₄, he₄, hfo₄, ht₄, hl₄, hg₄⟩ := Record.vacTrack₄_parts C ops N fm fm₂
  have hsF := vacSame_full ops hfm hL
  rw [← hFdef] at hsF
  have hfr : F = vacBeyondStep ops r N n fj fm₂ Y₁ Y₂
      (vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))) := vacFull_eq ops hfm hL hfm₂
  -- the trees, split at the tree of `φ i`
  obtain ⟨L, R, o, T, h₀, h₁, -, hT, hcT⟩ := vac_trees_lists C (K.wire N)
  have hTe : T = .crossing κ p false (.corner kb) := by
    rcases hT with rfl | ⟨κ', p', rfl⟩
    · rw [hc] at hcT; simp [RTree.crossAt] at hcT
    · rw [hc] at hcT
      simp [RTree.crossAt, RTree.cornerName?] at hcT
      obtain ⟨h1, h2⟩ := hcT
      rw [h1, h2]
  set Lc := L.flatMap RTree.crossT with hLc
  set Oc := o.elim [] RForest.crossT with hOc
  set Rc := R.flatMap RTree.crossT with hRc
  have hXr : r.trees.flatMap RTree.crossT = Lc ++ (κ, p, false) :: (Oc ++ Rc) := by
    rw [h₀, hTe]; simp [List.flatMap_append, vacWrap_crossT, RTree.crossT, hLc, hOc, hRc]
  have hXF : (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT = Lc ++ (κQ, n + 1, false) :: (Oc ++ Rc) := by
    rw [h₁, hc]; simp [List.flatMap_append, vacWrap_crossT, vacTop, vacNode, RTree.crossT, hLc, hOc, hRc, hn, hκQ]
  have hRd : (r.vacTrees i (K.wire N)).trees.flatMap RTree.readoutsKND = r.trees.flatMap RTree.readoutsKND := by
    rw [h₀, h₁, hTe]; simp [List.flatMap_append, vacWrap_readouts, vacTop, RTree.readoutsKND]
  -- the keys
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have hXk : ((r.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.vacCrossT_keys]; exact hkeys
  have hlt : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < κQ := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.vacCrossT_keys]; exact List.mem_map_of_mem hct
    exact Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKeys_sub_keys t _ h1⟩)
  have hnode : ∀ c ∈ r.trees.flatMap RTree.crossT, c.2.1 < n := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : (c.1, c.2.1) ∈ t.crossingsKN := by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct
    exact RTree.crossKN_below t (hS.treesBelow t ht) _ h1
  have hrk : ∀ x ∈ Record.readoutItems r, x.1 < κQ ∧ x.1 ≠ κ := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.readoutKeys := by rw [← RTree.vacReadouts_keys]; exact List.mem_map_of_mem hxt
    have h2 : x.1 ∈ r.readoutKeys := List.mem_flatMap.mpr ⟨t, ht, h1⟩
    refine ⟨Record.key_lt_vacFreshKey ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr
      (List.mem_append_right _ h2)), fun e => (vacCross_key C hc).2 (e ▸ h2)⟩
  have hrn : ∀ x ∈ Record.readoutItems r, x.2.1 < n := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    exact RTree.readKND_below t (hS.treesBelow t ht) _ hxt
  have hκm : (κ, p, false) ∈ r.trees.flatMap RTree.crossT := by rw [hXr]; simp
  have hκlt : κ < κQ := hlt _ hκm
  have hpn : p < n := hnode _ hκm
  have hside : ∀ c ∈ Lc ++ (Oc ++ Rc), c.1 ≠ κ := by
    have h := hXk
    rw [hXr, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at h
    intro c hcm e
    have hm : κ ∈ (Lc ++ (Oc ++ Rc)).map Prod.fst := e ▸ List.mem_map_of_mem hcm
    exact h.1 hm
  have hmemX : ∀ c, c ∈ r.trees.flatMap RTree.crossT ↔ c ∈ Lc ∨ c = (κ, p, false) ∨ c ∈ Oc ++ Rc := by
    intro c; rw [hXr]; simp [or_comm]
  have hmemF : ∀ c, c ∈ (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT ↔
      c ∈ Lc ∨ c = (κQ, n + 1, false) ∨ c ∈ Oc ++ Rc := by
    intro c; rw [hXF]; simp [or_comm]
  -- the records
  have hkM : r.vacKM i = κQ + 1 := by simp [Record.vacKM, hc, hκQ]
  have hσ₃ : (r.vacState₃ i).cross = r.trees.flatMap RTree.crossT ++ [(κQ + 1, n, false)] := by
    simp only [Record.vacState₃, hkM]; rfl
  have hσ₅ : (r.vacState₅ i κ).cross = (κQ, n + 1, false) :: (r.vacState₃ i).cross.filter
      (fun c => decide (c.1 ≠ κ) && decide (c.1 ≠ κQ + 1)) := rfl
  have hcr₄ : Record.crossingItems s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.1) := by
    unfold Record.crossingItems; rw [ht₄]; simp [NState.tree_crossingsKN]
  have hci₄ : Record.crossingInvs s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.2) := by
    unfold Record.crossingInvs; rw [ht₄]; simp [NState.tree_crossingsKI]
  have hrd₄ : Record.readoutItems s₄ = Record.readoutItems r := by
    unfold Record.readoutItems; rw [ht₄]; simp [NState.tree_readouts]; rfl
  have hcr₅ : Record.crossingItems s₅ = (r.vacState₅ i κ).cross.map fun c => (c.1, c.2.1) :=
    Record.withState_cross _ _ _
  have hci₅ : Record.crossingInvs s₅ = (r.vacState₅ i κ).cross.map fun c => (c.1, c.2.2) :=
    Record.withState_invs _ _ _
  have hrd₅ : Record.readoutItems s₅ = Record.readoutItems r := Record.withState_reads _ _ _
  have htF : F.trees = (r.vacTrees i (K.wire N)).trees := by
    simp only [Record.trees, hsF.vertexTrees, hsF.stretches]
  have hcrF : Record.crossingItems F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
    rw [vac_crossingItems_eq, htF]
  have hciF : Record.crossingInvs F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    rw [vac_crossingInvs_eq, htF]
  have hrdF : Record.readoutItems F = Record.readoutItems r := by
    unfold Record.readoutItems; rw [htF, hRd]
  -- the keys of the states
  have hσ₃k : ((r.vacState₃ i).cross.map Prod.fst).Nodup := by
    rw [hσ₃, List.map_append, List.nodup_append]
    refine ⟨hXk, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
    have := hlt c hcm; omega
  have hmem₃ : ∀ c, c ∈ (r.vacState₃ i).cross ↔ c ∈ r.trees.flatMap RTree.crossT ∨ c = (κQ + 1, n, false) := by
    intro c; rw [hσ₃]; simp
  have hmem₅ : ∀ c, c ∈ (r.vacState₅ i κ).cross ↔ c ∈ (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT := by
    intro c
    rw [hσ₅, hmemF, List.mem_cons, List.mem_filter, hmem₃, hmemX]
    constructor
    · rintro (h | ⟨(h | h | h) | h, hd⟩)
      · exact .inr (.inl h)
      · exact .inl h
      · subst h; simp at hd
      · exact .inr (.inr h)
      · subst h; simp at hd
    · rintro (h | h | h)
      · refine .inr ⟨.inl (.inl h), ?_⟩
        have := hside c (List.mem_append_left _ h)
        have := hlt c (by rw [hXr]; exact List.mem_append_left _ h)
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · exact .inl h
      · refine .inr ⟨.inl (.inr (.inr h)), ?_⟩
        have := hside c (List.mem_append_right _ h)
        have := hlt c (by rw [hXr]; simp [h])
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hFk : (((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    have h := hXk
    rw [hXr, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at h
    rw [hXF, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append]
    refine ⟨fun hm => ?_, h.2⟩
    obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
    have := hlt c (by rw [hXr]; rcases List.mem_append.mp hcm with h' | h' <;> simp [h'])
    simp only at e; omega
  have hσ₅k : ((r.vacState₅ i κ).cross.map Prod.fst).Nodup := by
    rw [hσ₅, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, (hσ₃k.sublist ((List.filter_sublist).map Prod.fst))⟩
    obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
    rcases (hmem₃ c).mp (List.mem_filter.mp hcm).1 with h' | rfl
    · have := hlt c h'; simp only at e; omega
    · simp only at e; omega
  -- the program
  set r₂ := vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N)) with hr₂
  obtain ⟨hp₂, -, hfa₂⟩ := vacDiskStep_parts ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))
  have e₂ : r₂.Extends F := by rw [hfr]; exact vacExt_beyondStep ops r N n fj fm₂ Y₁ Y₂ r₂
  obtain ⟨more, hmore⟩ := e₂.program
  have hW : s₄.program = r.program ++ ([.letter (K.wire N).1 (K.wire N).2, .cat n p] ++
      ([.dual n] ++ fm.right.toList.map fun b => .letter (K.wire b).1 (K.wire b).2) ++ more) := by
    rw [hp₄, hmore, hp₂, vacTrees_program, hc]; simp [vacNodes, hn]
  have hWl : n + 3 ≤ s₄.program.length := by rw [hW]; simp [hn]
  have gP : s₄.program.getD (n + 1) .empty = .cat n p := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.add_sub_cancel_left]; rfl
  have hqW : n + 1 < s₄.program.length := by omega
  -- the readings
  obtain ⟨hlenT, hparts, hother, ⟨A, hA₀, hA₁, hAw⟩, ⟨B, hB₂, hBr, hBt, hBw⟩⟩ := vac_readings C (K.wire N)
  have hON : r.vacOldNear i = [⟨κ, some false, p⟩] := by simp [Record.vacOldNear, hc]
  have hOF : r.vacOldFar i = [⟨κ, some true, p⟩] := by simp [Record.vacOldFar, hc]
  have hNear : r.vacNear i = ⟨κQ, some false, n + 1⟩ := by simp [Record.vacNear, hc, vacNode, hκQ, hn]
  have hFar : r.vacFar i = ⟨κQ, some true, n + 1⟩ := by simp [Record.vacFar, hc, vacNode, hκQ, hn]
  have hNM : r.vacNM i = ⟨κQ + 1, some false, n⟩ := by simp [Record.vacNM, hkM, hn]
  have hMM : r.vacMM i = ⟨κQ + 1, some true, n⟩ := by simp [Record.vacMM, hkM, hn]
  rw [hON] at hA₀
  rw [hNear] at hA₁
  rw [hOF] at hB₂ hBr
  rw [hFar] at hBt
  have gmem : ∀ k < r.faces.length, r.faces.getD k ([], [], 0) ∈ r.faces := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have keyLt : ∀ k < r.faces.length, ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)), it.key < κQ :=
    fun k hk it hit => Record.item_lt_vacFreshKey (gmem k hk) ((faceReading_mem_iff _ _).mp hit)
  have awayK : ∀ it, r.VacAway i it → it.key ≠ κ := fun it h => h.2 _ (by rw [hc]; rfl)
  have freeA : ∀ it ∈ A, it.key ≠ κ ∧ it.key < κQ := fun it h =>
    ⟨awayK it (hAw it h), keyLt fi hfil it (by rw [hA₀]; exact List.mem_append_left _ h)⟩
  have freeY : ∀ it ∈ Y₁ ++ B, it.key ≠ κ ∧ it.key < κQ := fun it h => ⟨awayK it (hBw it h), keyLt fj hfjl it (by
    rw [hBr]; rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ h')
    · exact List.mem_append_right _ h')⟩
  have freeO : ∀ k < r.faces.length, k ≠ fi → k ≠ fj → ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)),
      it.key ≠ κ ∧ it.key < κQ := fun k hk h1 h2 it h => ⟨awayK it ((hother k hk h1 h2).2 it h), keyLt k hk it h⟩
  have notouch : ∀ it : RItem, it.key ≠ κ → it.key < κQ → ¬ MergeTouch κ (κQ + 1) it := by
    intro it h1 h2 ht; rcases ht.1 with e | e <;> omega
  have hfreeApp : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < κQ) → (r.vacStep κ).applyItems l = l :=
    fun l h => applyItems_merge_free fun it hit => notouch it (h it hit).1 (h it hit).2
  have hVF : ∀ f : List ℕ × List (List RItem) × ℕ, r.vacFaceOf i f =
      (f.1, f.2.1.map (List.map (RItem.vacRename κ κQ (vacNode n (r.vacCross i)))), f.2.2) := vacFaceOf_some hc
  have hrdT : ∀ k, (r.vacTrees i (K.wire N)).faces.getD k ([], [], 0) = r.vacFaceOf i (r.faces.getD k ([], [], 0)) := by
    intro k; rw [vacTrees_faces_eq]; exact getD_map_self _ _ _ (by rw [hVF]; rfl) k
  have hunm : (A ++ [(⟨κQ, some false, n + 1⟩ : RItem)]).flatMap (r.vacUnmerge i) =
      A ++ [⟨κ, some false, p⟩, ⟨κQ + 1, some false, n⟩] := by
    rw [List.flatMap_append, vac_flatMap_id fun x hx => ?_]
    · simp [Record.vacUnmerge, hNear, hON, hNM]
    · unfold Record.vacUnmerge
      rw [vac_if_neg]
      intro e; rw [hNear] at e
      have := (freeA x hx).2; rw [e] at this; simp at this
  have rd₄ : ∀ k < r.faces.length, Record.faceReading (s₄.faces.getD k ([], [], 0)) =
      if k = fi then A ++ [⟨κ, some false, p⟩, ⟨κQ + 1, some false, n⟩]
      else if k = fj then Y₁ ++ [⟨κQ + 1, some true, n⟩, ⟨κ, some true, p⟩] ++ B
      else Record.faceReading (r.faces.getD k ([], [], 0)) := by
    intro k hk
    rw [hg₄ k hk]
    unfold Record.vacFace₄
    by_cases h1 : k = fi
    · subst h1
      rw [vac_if_pos rfl, vac_if_pos rfl, vac_reading_flatMap, ← hrdT, hA₁, hunm]
    · by_cases h2 : k = fj
      · subst h2
        rw [vac_if_neg h1, vac_if_pos rfl, vac_if_neg h1, vac_if_pos rfl, faceReading_single, hMM, hB₂]; simp [hY₁]
      · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2]
  have rdF : ∀ k < r.faces.length, Record.faceReading (F.faces.getD k ([], [], 0)) =
      if k = fi then A ++ [⟨κQ, some false, n + 1⟩]
      else if k = fj then Y₁ ++ ⟨κQ, some true, n + 1⟩ :: B
      else Record.faceReading (r.faces.getD k ([], [], 0)) := by
    intro k hk
    have e : Record.faceReading (F.faces.getD k ([], [], 0)) =
        Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD k ([], [], 0)) := by
      unfold Record.faceReading; rw [vac_getD_snd_of_map hsF.faces]
    rw [e]
    by_cases h1 : k = fi
    · subst h1; rw [vac_if_pos rfl, hA₁]
    · by_cases h2 : k = fj
      · subst h2; rw [vac_if_neg h1, vac_if_pos rfl, hBt]
      · rw [vac_if_neg h1, vac_if_neg h2, (hother k hk h1 h2).1]
  have hl₅ : s₅.faces.length = r.faces.length := by
    show (stepFaces _ s₄.faces).length = _; unfold stepFaces; rw [List.length_map, hl₄]
  have hlF : F.faces.length = r.faces.length := by
    have := congrArg List.length hsF.faces; simp only [List.length_map] at this; rw [this, hlenT]
  have g₅ : ∀ k, s₅.faces.getD k ([], [], 0) =
      ((s₄.faces.getD k ([], [], 0)).1, (s₄.faces.getD k ([], [], 0)).2.1.map (r.vacStep κ).applyItems,
        (s₄.faces.getD k ([], [], 0)).2.2) := fun k => getD_map_self _ _ _ rfl k
  have rd₅ : ∀ k, Record.faceReading (s₅.faces.getD k ([], [], 0)) =
      (r.vacStep κ).applyItems (Record.faceReading (s₄.faces.getD k ([], [], 0))) := fun k => by
    rw [g₅]; exact vac_reading_step _ _ (vac_merge_filterMap _ _ _ _ _ _)
  have hread : ∀ k, Record.faceReading (F.faces.getD k ([], [], 0)) =
      Record.faceReading (s₅.faces.getD k ([], [], 0)) := by
    intro k
    by_cases hk : k < r.faces.length
    · have app : ∀ u v : List RItem, (r.vacStep κ).applyItems (u ++ v) =
          (r.vacStep κ).applyItems u ++ (r.vacStep κ).applyItems v := fun u v =>
        vac_merge_append r.vacFreshKey κ (r.vacFreshKey + 1) 0 0 (r.program.length + 1) u v
      rw [rd₅, rd₄ k hk, rdF k hk]
      by_cases h1 : k = fi
      · rw [vac_if_pos h1, vac_if_pos h1, app, hfreeApp A freeA]
        simp [Record.vacStep, NormStep.applyItems, ← hκQ, ← hn, show κQ + 1 ≠ κ by omega]
      · by_cases h2 : k = fj
        · rw [vac_if_neg h1, vac_if_pos h2, vac_if_neg h1, vac_if_pos h2, app, app,
            hfreeApp Y₁ (fun it h => freeY it (List.mem_append_left _ h)),
            hfreeApp B (fun it h => freeY it (List.mem_append_right _ h))]
          simp [Record.vacStep, NormStep.applyItems, ← hκQ, ← hn, show κQ + 1 ≠ κ by omega]
        · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2, hfreeApp _ (freeO k hk h1 h2)]
    · rw [List.getD_eq_default _ _ (by rw [hlF]; omega), List.getD_eq_default _ _ (by rw [hl₅]; omega)]
  -- the contents
  have hcF : ∀ k < r.faces.length, Record.faceContent F k =
      if k = fi then vacDiskNode n₀ fm.right else if k = fj then c₄ else Record.faceContent r k := by
    intro k hk
    have hrf := vacRotStep_parts ops r Y₂ (vacJuxtStep ops N n (vacRotStep ops r Y₁ (r₂, fm₂)))
    have hjf := vacJuxtStep_parts ops N n (vacRotStep ops r Y₁ (r₂, fm₂))
    have h1f := vacRotStep_parts ops r Y₁ (r₂, fm₂)
    have hFf : F.faces = (r₂.faces).modify fj (fun f => (f.1, f.2.1, c₄)) := by
      rw [hfr]; unfold vacBeyondStep
      simp only [Record.vacSetForm, Record.vacSetContent]
      rw [hrf.1, hjf.1, h1f.1]; rfl
    have hl₂ : r₂.faces.length = r.faces.length := by rw [hfa₂, List.length_modify, hlenT]
    unfold Record.faceContent
    rw [hFf, vac_getD_modify (by rw [hl₂]; exact hk), hfa₂, vac_getD_modify (by rw [hlenT]; exact hk)]
    by_cases h2 : k = fj
    · rw [h2]; simp [Ne.symm hne]
    · by_cases h1 : k = fi
      · rw [h1]; simp [hne]; rfl
      · simp only [h1, h2, ↓reduceIte]; exact (hparts k).2.1
  have hc₅ : ∀ k, Record.faceContent s₅ k = Record.faceContent F k := by
    intro k
    by_cases hk : k < r.faces.length
    · have e : Record.faceContent s₅ k = Record.faceContent s₄ k := by unfold Record.faceContent; rw [g₅]
      rw [e, hcF k hk]
      unfold Record.faceContent; rw [hg₄ k hk]; unfold Record.vacFace₄
      by_cases h1 : k = fi
      · rw [vac_if_pos h1, vac_if_pos h1]
      · by_cases h2 : k = fj
        · rw [vac_if_neg h1, vac_if_pos h2, vac_if_neg h1, vac_if_pos h2]
        · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2]
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by rw [hl₅]; omega), List.getD_eq_default _ _ (by rw [hlF]; omega)]
  -- the merge
  have hκ₃ : (κ, p, false) ∈ (r.vacState₃ i).cross := (hmem₃ _).mpr (.inl hκm)
  have hM₃ : (κQ + 1, n, false) ∈ (r.vacState₃ i).cross := (hmem₃ _).mpr (.inr rfl)
  have look₁ : (Record.crossingInvs s₄).lookup κ = some false := by
    rw [hci₄]; exact lookup_of_mem_cross hσ₃k hκ₃
  have look₂ : (Record.crossingInvs s₄).lookup (κQ + 1) = some false := by
    rw [hci₄]; exact lookup_of_mem_cross hσ₃k hM₃
  have lookK : (Record.crossingInvs s₅).lookup κQ = some false := by
    rw [hci₅, hσ₅]; simp
  have hO := mergeOcc_same (Cat := Cat) (r := s₄) (r' := s₅) (key := κQ) (k₁ := κ) (k₂ := κQ + 1) (p₁ := p) (p₂ := n) (P := n + 1) hFC F₄.backward
    false ⟨by omega, by omega, hqW⟩ (by rw [gP]; rfl) look₁ look₂ lookK
  have hfree := Record.vacFull_free C hF ops hCat hNew hK hFR hP.covered hfm hL hfm₂ hc (R := s₄) hp₄ he₄
    F₄.backward
  have hfl : r.faces ≠ [] := fun h => by rw [h] at hfil; simp at hfil
  have hcross₄ : ∀ x ∈ Record.crossingItems s₄, x.2 < n + 1 := by
    intro x hx
    rw [hcr₄] at hx
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
    rcases (hmem₃ c).mp hcm with h | rfl
    · have := hnode c h; simp only; omega
    · simp
  have habs : (∀ p' x, ¬ Record.WOcc Cat K s₄ (n + 1) p' x) ∧ ∀ X, ¬ Record.WBlockAt Cat K s₄ (n + 1) X := by
    refine Record.absent_of_ports (fun f hf => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · rw [hl₄] at hf
      have e : Record.faceContent s₄ f = (r.vacFace₄ ops i N fm fm₂ f).2.2 := by
        unfold Record.faceContent; rw [hg₄ f hf]
      rw [e]
      unfold Record.vacFace₄
      by_cases h1 : f = fi
      · rw [vac_if_pos h1]; exact hfree.2.1.tagged hqW
      · by_cases h2 : f = fj
        · rw [vac_if_neg h1, vac_if_pos h2]; exact hfree.2.2.tagged hqW
        · rw [vac_if_neg h1, vac_if_neg h2]
          have hlt' : Record.faceContent r f < n₀ := (stageInv_faceContent_lt hS f).resolve_right hfl
          exact (hfree.1 _ hlt').tagged hqW
    · exact (hFC s₄.program F₄.backward x.2 (by have := hcross₄ x hx; omega) (n + 1) hqW).2.2 (hcross₄ x hx)
    · rw [hrd₄] at hx
      have := hrn x hx
      exact (hFC s₄.program F₄.backward x.2.1 (by omega) (n + 1) hqW).2.2 (by omega)
  have hseg : ∀ f ∈ s₄.faces, ∀ its ∈ f.2.1, MergeSegs κ (κQ + 1) p n its := by
    intro f hf its hits
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    have hk' : k < r.faces.length := by rw [← hl₄]; exact hk
    rw [← List.getD_eq_getElem _ ([], [], 0) hk, hg₄ k hk'] at hits
    unfold Record.vacFace₄ at hits
    by_cases h1 : k = fi
    · subst h1
      rw [vac_if_pos rfl] at hits
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hits
      refine ⟨e.map (r.vacUnmerge i), rfl, fun g hg => ?_⟩
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hg
      have hr : it ∈ A ++ [⟨κQ, some false, n + 1⟩] := by
        rw [← hA₁, hrdT]; exact (faceReading_mem_iff _ _).mpr (List.mem_flatten.mpr ⟨e, he, hit⟩)
      rcases List.mem_append.mp hr with hA | hQ
      · have e' : r.vacUnmerge i it = [it] := by
          unfold Record.vacUnmerge; rw [vac_if_neg]
          intro h; rw [hNear] at h
          have := (freeA it hA).2; rw [h] at this; simp at this
        rw [e']
        refine .inl fun x hx => ?_
        rw [List.mem_singleton] at hx; subst hx
        exact notouch x (freeA x hA).1 (freeA x hA).2
      · rw [List.mem_singleton] at hQ; subst hQ
        refine .inr (.inl ?_)
        simp [Record.vacUnmerge, hNear, hON, hNM]
    · by_cases h2 : k = fj
      · rw [vac_if_neg h1, vac_if_pos h2, List.mem_singleton] at hits
        subst hits
        refine ⟨[Y₁, [⟨κQ + 1, some true, n⟩, ⟨κ, some true, p⟩], B], ?_, fun g hg => ?_⟩
        · rw [hMM, hB₂]; simp [hY₁]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact .inl fun it h => notouch it (freeY it (List.mem_append_left _ h)).1
              (freeY it (List.mem_append_left _ h)).2
          · exact .inr (.inr rfl)
          · exact .inl fun it h => notouch it (freeY it (List.mem_append_right _ h)).1
              (freeY it (List.mem_append_right _ h)).2
      · rw [vac_if_neg h1, vac_if_neg h2] at hits
        refine ⟨[its], by simp, fun g hg => ?_⟩
        rw [List.mem_singleton] at hg; subst hg
        refine .inl fun it h => ?_
        have hr : it ∈ Record.faceReading (r.faces.getD k ([], [], 0)) :=
          (faceReading_mem_iff _ _).mpr (List.mem_flatten.mpr ⟨_, hits, h⟩)
        exact notouch it (freeO k hk' h1 h2 it hr).1 (freeO k hk' h1 h2 it hr).2
  have hMI : Record.MergeItems Cat K s₄ s₅ κQ κ (κQ + 1) 0 0 p n (n + 1) (n + 1) :=
    { program := hp₄.symm
      exprs := he₄.symm
      forms := hfo₄.symm
      faces := rfl
      segs := hseg
      ne₁ := by omega
      ne₂ := by omega
      ne₁₂ := by omega
      itemFresh := fun it hit => by
        obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading s₄ it).mp hit
        rw [hl₄] at hg
        rw [rd₄ g hg] at hg'
        split_ifs at hg' with h1 h2
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with h | rfl | rfl
          · have := (freeA it h).2; omega
          · show κ ≠ κQ; omega
          · show κQ + 1 ≠ κQ; omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with (h | rfl | rfl) | h
          · have := (freeY it (List.mem_append_left _ h)).2; omega
          · show κQ + 1 ≠ κQ; omega
          · show κ ≠ κQ; omega
          · have := (freeY it (List.mem_append_right _ h)).2; omega
        · have := keyLt g hg it hg'; omega
      crossFresh := fun p' hp' => by
        rw [hcr₄] at hp'
        obtain ⟨c, hcm, e⟩ := List.mem_map.mp hp'
        rcases (hmem₃ c).mp hcm with h | rfl
        · have h1 := hlt c h
          have h2 := congrArg Prod.fst e
          simp only at h2; omega
        · simp at e
      readFresh := fun κ' p' d h => by
        rw [hrd₄] at h
        obtain ⟨h1, h2⟩ := hrk _ h
        simp only at h1 h2
        exact ⟨by omega, h2, by omega⟩
      cross₁ := by rw [hcr₄]; exact List.mem_map.mpr ⟨_, hκ₃, rfl⟩
      cross₂ := by rw [hcr₄]; exact List.mem_map.mpr ⟨_, hM₃, rfl⟩
      uniq₁ := fun p' hp' => by
        rw [hcr₄] at hp'
        obtain ⟨⟨k, q, v⟩, hcm, e⟩ := List.mem_map.mp hp'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hσ₃k hcm hκ₃ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      uniq₂ := fun p' hp' => by
        rw [hcr₄] at hp'
        obtain ⟨⟨k, q, v⟩, hcm, e⟩ := List.mem_map.mp hp'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hσ₃k hcm hM₃ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      crossings := fun x => by
        rw [hcr₅, hcr₄, hσ₅]
        simp only [List.map_cons, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩
        · rintro (rfl | ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩)
          · exact .inl rfl
          · exact .inr ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩
      readouts := fun x => by rw [hrd₄, hrd₅]
      invs := fun κ' h0 h1 h2 => by
        rw [hci₅, hci₄, hσ₅]
        simp only [List.map_cons, List.lookup]
        rw [show (κ' == κQ) = false by simpa using h0]
        exact lookup_filter fun c _ hc' => by simp [hc', h1, h2]
      inProg := ⟨by omega, by omega, hqW, hqW⟩
      lenP := hO.lenP
      nodeP := ⟨n, p, gP⟩
      nodeD := .inl rfl
      reachP := fun q hq _ => by
        rw [progReach_cat_iff gP]
        simp only [hq, false_or]
        exact or_comm
      occNear := hO.occNear
      occFar := hO.occFar
      newAbsent := fun q hq => by rcases hq with rfl | rfl <;> exact habs
      newKey := hO.newKey }
  have hR₅ : PlusRunInvW Cat K s₅ := (Record.RunLink.merge hMI).plusRunInvW hR₄
  have hC₅ : FaceCover Cat K s₅ := faceCover_merge hMI F₄.cover
  have SD : Record.SameDiagramM Cat K s₅ F := Record.vacSameDiagramM rfl rfl (by rw [hlF, hl₅])
    (fun f => (hc₅ f).symm) hread
    (fun x => by
      rw [hcrF, hcr₅]
      simp only [List.mem_map]
      constructor
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem₅ c).mpr hc', rfl⟩
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem₅ c).mp hc', rfl⟩)
    (fun x => by rw [hrdF, hrd₅])
    (fun κ' => by rw [hciF, hci₅]; exact vacLookup_mem hFk hσ₅k (fun c => (hmem₅ c).symm) κ')
  exact ⟨SD.plusRunInvWM hR₅, SD.faceCoverM (fun f => by rw [← hc₅ f]; rfl) hC₅⟩

/-- **The end of the row of the runs of the vacuum step when no crossing stood above the leaf**: the crossing `kM`
by `(K.wire N)` is the joined crossing, and the record after the second rotation has the diagram of the record after the step. -/
theorem Record.vacTrack₄_vacFull_none (C : VacCtx K letters r i kb kz ps)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hc : r.vacCross i = none)
    (hR₄ : PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂)) (F₄ : Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂)) :
    PlusRunInvW Cat K (r.vacFull ops i) ∧ FaceCover Cat K (r.vacFull ops i) := by
  have hS := C.stage
  set n := r.program.length with hn
  set n₀ := r.exprs.length with hn₀
  set fi := r.vacFaceIdx i with hfi
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfj
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set κQ := r.vacFreshKey with hκQ
  set F := r.vacFull ops i with hFdef
  set s₄ := r.vacTrack₄ ops i N fm fm₂ with hs₄
  set c₄ := (vacRotStep ops r Y₂ (r.vacJ ops i N fm fm₂)).2.node with hc₄
  have hfil : fi < r.faces.length := C.site.fi_lt
  have hfjl : fj < r.faces.length := C.site.fj_lt
  have hne : fi ≠ fj := C.site.ne
  obtain ⟨hp₄, he₄, -, ht₄, hl₄, hg₄⟩ := Record.vacTrack₄_parts C ops N fm fm₂
  have hsF := vacSame_full ops hfm hL
  rw [← hFdef] at hsF
  have hfr : F = vacBeyondStep ops r N n fj fm₂ Y₁ Y₂
      (vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))) := vacFull_eq ops hfm hL hfm₂
  obtain ⟨L, R, o, T, h₀, h₁, -, hT, hcT⟩ := vac_trees_lists C (K.wire N)
  have hTe : T = .corner kb := by
    rcases hT with rfl | ⟨κ', p', rfl⟩
    · rfl
    · rw [hc] at hcT; simp [RTree.crossAt, RTree.cornerName?] at hcT
  set Lc := L.flatMap RTree.crossT with hLc
  set Oc := o.elim [] RForest.crossT with hOc
  set Rc := R.flatMap RTree.crossT with hRc
  have hXr : r.trees.flatMap RTree.crossT = Lc ++ (Oc ++ Rc) := by
    rw [h₀, hTe]; simp [List.flatMap_append, vacWrap_crossT, RTree.crossT, hLc, hOc, hRc]
  have hXF : (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT = Lc ++ (κQ, n, false) :: (Oc ++ Rc) := by
    rw [h₁, hc]; simp [List.flatMap_append, vacWrap_crossT, vacTop, vacNode, RTree.crossT, hLc, hOc, hRc, hn, hκQ]
  have hRd : (r.vacTrees i (K.wire N)).trees.flatMap RTree.readoutsKND = r.trees.flatMap RTree.readoutsKND := by
    rw [h₀, h₁, hTe]; simp [List.flatMap_append, vacWrap_readouts, vacTop, RTree.readoutsKND]
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have hXk : ((r.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.vacCrossT_keys]; exact hkeys
  have hlt : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < κQ := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.vacCrossT_keys]; exact List.mem_map_of_mem hct
    exact Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKeys_sub_keys t _ h1⟩)
  have hkM : r.vacKM i = κQ := by simp [Record.vacKM, hc, hκQ]
  have hσ₃ : (r.vacState₃ i).cross = r.trees.flatMap RTree.crossT ++ [(κQ, n, false)] := by
    simp only [Record.vacState₃, hkM]; rfl
  have hmem : ∀ c, c ∈ (r.vacState₃ i).cross ↔ c ∈ (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT := by
    intro c; rw [hσ₃, hXF, hXr]; simp only [List.mem_append, List.mem_cons]; tauto
  have hσ₃k : ((r.vacState₃ i).cross.map Prod.fst).Nodup := by
    rw [hσ₃, List.map_append, List.nodup_append]
    refine ⟨hXk, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
    have := hlt c hcm; omega
  have hFk : (((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [hXF, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append]
    rw [hXr] at hXk hlt
    refine ⟨fun hm => ?_, hXk⟩
    obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
    have := hlt c hcm; simp only at e; omega
  have hcr₄ : Record.crossingItems s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.1) := by
    unfold Record.crossingItems; rw [ht₄]; simp [NState.tree_crossingsKN]
  have hci₄ : Record.crossingInvs s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.2) := by
    unfold Record.crossingInvs; rw [ht₄]; simp [NState.tree_crossingsKI]
  have hrd₄ : Record.readoutItems s₄ = Record.readoutItems r := by
    unfold Record.readoutItems; rw [ht₄]; simp [NState.tree_readouts]; rfl
  have htF : F.trees = (r.vacTrees i (K.wire N)).trees := by
    simp only [Record.trees, hsF.vertexTrees, hsF.stretches]
  have hcrF : Record.crossingItems F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
    rw [vac_crossingItems_eq, htF]
  have hciF : Record.crossingInvs F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    rw [vac_crossingInvs_eq, htF]
  have hrdF : Record.readoutItems F = Record.readoutItems r := by
    unfold Record.readoutItems; rw [htF, hRd]
  -- the readings
  obtain ⟨hlenT, hparts, hother, -, ⟨B, hB₂, -, hBt, -⟩⟩ := vac_readings C (K.wire N)
  have hOF : r.vacOldFar i = [] := by simp [Record.vacOldFar, hc]
  have hMM : r.vacMM i = r.vacFar i := by simp [Record.vacMM, Record.vacFar, hkM, hc, vacNode, hκQ]
  have hunm : ∀ x, r.vacUnmerge i x = [x] := by
    intro x
    unfold Record.vacUnmerge
    split_ifs with h
    · subst h; simp [Record.vacOldNear, Record.vacNM, Record.vacNear, hc, hkM, vacNode, hκQ]
    · rfl
  have hrdT : ∀ k, (r.vacTrees i (K.wire N)).faces.getD k ([], [], 0) = r.vacFaceOf i (r.faces.getD k ([], [], 0)) := by
    intro k; rw [vacTrees_faces_eq]
    exact getD_map_self _ _ _ (by rw [vacFaceOf_none hc]; exact vacInsert_of_not_mem _ _ _ _ (by simp) (by simp)) k
  have hreadF : ∀ k, Record.faceReading (F.faces.getD k ([], [], 0)) =
      Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD k ([], [], 0)) := fun k => by
    unfold Record.faceReading; rw [vac_getD_snd_of_map hsF.faces]
  have hlF : F.faces.length = r.faces.length := by
    have := congrArg List.length hsF.faces; simp only [List.length_map] at this; rw [this, hlenT]
  have hread : ∀ k, Record.faceReading (F.faces.getD k ([], [], 0)) =
      Record.faceReading (s₄.faces.getD k ([], [], 0)) := by
    intro k
    rw [hreadF]
    by_cases hk : k < r.faces.length
    · rw [hg₄ k hk]
      unfold Record.vacFace₄
      by_cases h1 : k = fi
      · subst h1
        rw [vac_if_pos rfl, vac_reading_flatMap, vac_flatMap_id fun x _ => hunm x, hrdT]
      · by_cases h2 : k = fj
        · subst h2
          rw [vac_if_neg h1, vac_if_pos rfl, faceReading_single, hBt, hMM, hB₂, hOF]; simp
        · rw [vac_if_neg h1, vac_if_neg h2, (hother k hk h1 h2).1]
    · rw [List.getD_eq_default _ _ (by rw [hlenT]; omega), List.getD_eq_default _ _ (by rw [hl₄]; omega)]
  -- the contents
  set r₂ := vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N)) with hr₂
  obtain ⟨-, -, hfa₂⟩ := vacDiskStep_parts ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))
  have hcF : ∀ k < r.faces.length, Record.faceContent F k =
      if k = fi then vacDiskNode n₀ fm.right else if k = fj then c₄ else Record.faceContent r k := by
    intro k hk
    have hrf := vacRotStep_parts ops r Y₂ (vacJuxtStep ops N n (vacRotStep ops r Y₁ (r₂, fm₂)))
    have hjf := vacJuxtStep_parts ops N n (vacRotStep ops r Y₁ (r₂, fm₂))
    have h1f := vacRotStep_parts ops r Y₁ (r₂, fm₂)
    have hFf : F.faces = (r₂.faces).modify fj (fun f => (f.1, f.2.1, c₄)) := by
      rw [hfr]; unfold vacBeyondStep
      simp only [Record.vacSetForm, Record.vacSetContent]
      rw [hrf.1, hjf.1, h1f.1]; rfl
    have hl₂ : r₂.faces.length = r.faces.length := by rw [hfa₂, List.length_modify, hlenT]
    unfold Record.faceContent
    rw [hFf, vac_getD_modify (by rw [hl₂]; exact hk), hfa₂, vac_getD_modify (by rw [hlenT]; exact hk)]
    by_cases h2 : k = fj
    · rw [h2]; simp [Ne.symm hne]
    · by_cases h1 : k = fi
      · rw [h1]; simp [hne]; rfl
      · simp only [h1, h2, ↓reduceIte]; exact (hparts k).2.1
  have hc₄' : ∀ k, Record.faceContent F k = Record.faceContent s₄ k := by
    intro k
    by_cases hk : k < r.faces.length
    · rw [hcF k hk]
      unfold Record.faceContent; rw [hg₄ k hk]; unfold Record.vacFace₄
      by_cases h1 : k = fi
      · rw [vac_if_pos h1, vac_if_pos h1]
      · by_cases h2 : k = fj
        · rw [vac_if_neg h1, vac_if_pos h2, vac_if_neg h1, vac_if_pos h2]
        · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2]
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by rw [hlF]; omega), List.getD_eq_default _ _ (by rw [hl₄]; omega)]
  have SD : Record.SameDiagramM Cat K s₄ F := Record.vacSameDiagramM hp₄.symm he₄.symm (by rw [hlF, hl₄]) hc₄' hread
    (fun x => by
      rw [hcrF, hcr₄]
      simp only [List.mem_map]
      constructor
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem c).mpr hc', rfl⟩
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem c).mp hc', rfl⟩)
    (fun x => by rw [hrdF, hrd₄])
    (fun κ' => by rw [hciF, hci₄]; exact vacLookup_mem hFk hσ₃k (fun c => (hmem c).symm) κ')
  have hlegs : ∀ f, F.exprLegs K (Record.faceContent F f) = s₄.exprLegs K (Record.faceContent s₄ f) := by
    intro f; rw [hc₄' f]; unfold Record.exprLegs; rw [hp₄, he₄]
  exact ⟨SD.plusRunInvWM hR₄, SD.faceCoverM hlegs F₄.cover⟩

/-- **The end of the row of the runs of the vacuum step**: from the record after the second rotation, the record after
the vacuum step keeps the runs of the diagram and the cover of the faces. -/
theorem Record.vacTrack₄_vacFull (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hP : PlusInv Cat K r) {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hR₄ : PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂)) (F₄ : Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂)) :
    PlusRunInvW Cat K (r.vacFull ops i) ∧ FaceCover Cat K (r.vacFull ops i) := by
  rcases h : r.vacCross i with _ | ⟨κ, p, inv⟩
  · exact Record.vacTrack₄_vacFull_none C ops hfm hL hfm₂ h hR₄ F₄
  · exact Record.vacTrack₄_vacFull_some C hF ops hCat hNew hK hFC hFR hP hfm hL hfm₂ h hR₄ F₄

end Merge

variable {vac : Letter → ℕ → ℂ}

/-- **The rest of the row of the runs of the vacuum step holds once the addition does**: the addition, the second
rotation (`Record.vacTrack₄_facts`) and the end of the row (`Record.vacTrack₄_vacFull`). -/
theorem vacTailRuns_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hA : VacAddRuns Cat K Kt letters vac ops) : VacTailRuns Cat Kt K letters vac ops := by
  intro r i kb kz ps C hF hK hdim PL M hbl hvac hvacL fm fm₂ N hfm hL hfm₂ hFC hFR hP hFCr hR₂ F₂
  obtain ⟨hR₃, F₃⟩ := hA C hF hK hdim PL M hbl hvac hvacL hfm hL hfm₂ hP hFCr hR₂ F₂
  obtain ⟨hR₄, F₄⟩ := Record.vacTrack₄_facts C hF hK hdim PL ops hrot M hbl hvac hWL hOW hfm hL hfm₂ hR₃ F₃
  exact Record.vacTrack₄_vacFull C hF ops hCat hNew hK hFC hFR hP hfm hL hfm₂ hR₄ F₄

end SymPlGH.Paper.Section14Record
