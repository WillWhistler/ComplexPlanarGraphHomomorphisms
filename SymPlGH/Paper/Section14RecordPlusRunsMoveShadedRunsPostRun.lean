module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStubDrop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsNormFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedStubsUnread
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareFinal
public import SymPlGH.Paper.Section14RecordMoveShadedCornersPieces
public import SymPlGH.Paper.Section14RecordMoveShadedCornersPreFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeReading

/-!
# The normal forms after the merge, on the runs (Lemma 14.40)

After the merge the record carries the crossings and readout leaves of the trees before the normal forms with the
removed crossings taken out (`Record.sbPostMerge`). On these states the normal forms without their removals are a run
of steps (`NRunD.dropStubs`), the record keeps the invariants of the steps (`Record.sbPost_stepInv`) and its readings
are pieces of the contour (`Record.sbPost_pieces`); so the steps are a row of operations that keep the runs of the
diagram (`Record.sbPost_fold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The runs of the contour, with items taken out -/

theorem contourRuns_ne_nil {α β : Type} : ∀ L : List (α ⊕ β), contourRuns L ≠ []
  | [] => by simp [contourRuns]
  | .inl a :: L => by
    unfold contourRuns
    cases contourRuns L <;> simp
  | .inr _ :: L => by simp [contourRuns]

theorem contourRuns_filter {α β : Type} (q : α → Bool) (p : α ⊕ β → Bool) (hp : ∀ a, p (.inl a) = q a)
    (hp' : ∀ b, p (.inr b) = true) : ∀ L : List (α ⊕ β),
    contourRuns (L.filter p) = (contourRuns L).map (List.filter q)
  | [] => by simp [contourRuns]
  | .inl a :: L => by
    have ih := contourRuns_filter q p hp hp' L
    by_cases hq : q a
    · simp only [List.filter_cons, hp, hq, ↓reduceIte]
      simp only [contourRuns]
      rw [ih]
      cases h : contourRuns L with
      | nil => exact absurd h (contourRuns_ne_nil L)
      | cons g gs => simp [hq]
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [contourRuns]
      cases h : contourRuns L with
      | nil => exact absurd h (contourRuns_ne_nil L)
      | cons g gs => simp [hq]
  | .inr c :: L => by
    simp only [List.filter_cons, hp', ↓reduceIte]
    simp only [contourRuns]
    rw [contourRuns_filter q p hp hp' L]
    simp

theorem keepCit_eq (S : List ℕ) : keepCit S = fun x => match x with
    | .inl it => !(decide (it.key ∈ S) && it.side.isSome) | .inr _ => true := by
  funext x; cases x <;> rfl

mutual
/-- **The items of the contour of a tree without a side are its readout leaves.** -/
theorem RTree.citems_none : ∀ (t : RTree) (it : RItem), Sum.inl it ∈ t.citems → it.side = none →
    it.key ∈ t.readoutsKND.map Prod.fst
  | .equality cs, it, h, hs => RForest.citems_none cs it h hs
  | .crossing key p inv c, it, h, hs => by
    simp only [RTree.citems, List.mem_cons, List.mem_append, Sum.inl.injEq] at h
    rcases h with rfl | h | h
    · simp at hs
    · simpa [RTree.readoutsKND] using RTree.citems_none c it h hs
    · simp at h; subst h; simp at hs
  | .readout key w p n, it, h, hs => by
    simp only [RTree.citems, List.mem_singleton, Sum.inl.injEq] at h
    subst h; simp [RTree.readoutsKND]
  | .corner _, it, h, _ => by simp [RTree.citems] at h

/-- The items of the contour of a forest without a side are its readout leaves. -/
theorem RForest.citems_none : ∀ (cs : RForest) (it : RItem), Sum.inl it ∈ cs.citems → it.side = none →
    it.key ∈ cs.readoutsKND.map Prod.fst
  | .nil, it, h, _ => by simp [RForest.citems] at h
  | .cons t rest, it, h, hs => by
    simp only [RForest.citems, List.mem_append] at h
    simp only [RForest.readoutsKND, List.map_append, List.mem_append]
    rcases h with h | h
    · exact .inl (RTree.citems_none t it h hs)
    · exact .inr (RForest.citems_none rest it h hs)
end

theorem mem_of_contourRuns {α β : Type} : ∀ (C : List (α ⊕ β)) {g : List α} {a : α},
    g ∈ contourRuns C → a ∈ g → Sum.inl a ∈ C
  | [], g, a, hg, ha => by simp [contourRuns] at hg; subst hg; simp at ha
  | .inl b :: L, g, a, hg, ha => by
    unfold contourRuns at hg
    cases h : contourRuns L with
    | nil => exact absurd h (contourRuns_ne_nil L)
    | cons g₀ gs =>
      rw [h] at hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_contourRuns L (by rw [h]; exact List.mem_cons_self) ha)
      · exact List.mem_cons_of_mem _ (mem_of_contourRuns L (by rw [h]; exact List.mem_cons_of_mem _ hg) ha)
  | .inr c :: L, g, a, hg, ha => by
    unfold contourRuns at hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp at ha
    · exact List.mem_cons_of_mem _ (mem_of_contourRuns L hg ha)

theorem pieces_flatten {α : Type} {R : List α → Prop} : ∀ (Ls : List (List α)),
    (∀ l ∈ Ls, ∃ ps : List (List α), l = ps.flatten ∧ ∀ g ∈ ps, R g) →
    ∃ ps : List (List α), Ls.flatten = ps.flatten ∧ ∀ g ∈ ps, R g
  | [], _ => ⟨[], rfl, by simp⟩
  | l :: Ls, h => by
    obtain ⟨ps₁, h₁, g₁⟩ := h l List.mem_cons_self
    obtain ⟨ps₂, h₂, g₂⟩ := pieces_flatten Ls fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨ps₁ ++ ps₂, by rw [List.flatten_cons, h₁, h₂, List.flatten_append], fun g hg => ?_⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact g₁ g hg
    · exact g₂ g hg

section Fold

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

theorem Record.mem_sbPostMergeFaces {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.sbPostMergeFaces d ops) :
    f = r.sbPostFace d ops ∨ f ∈ r.sbPreFaces d := by
  unfold Record.sbPostMergeFaces at hf
  split at hf
  · exact List.mem_cons.mp hf
  · rcases List.mem_append.mp hf with h | h
    · exact .inr h
    · exact .inl (List.mem_singleton.mp h)

/-- **The normal forms after the merge are a row of operations that keep the runs of the diagram**, from the record
after the merge to the record with the state of the trees after the move. -/
theorem Record.sbPost_fold (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hRB : Backward (r.sbF d ops).program)
    (hpre : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hmerged : ∀ l ∈ r.sbMPreE d, ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits)
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d))
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbPostMergeFaces d ops)
      (r.sbParts d).sLL.2.length (r.sb d).program.length) :
    ∃ (rs : List Record) (σ' : NState),
      List.IsChain (Record.RunLink Cat K) (r.sbPostMerge d ops :: rs) ∧
      σ'.Eqv ((treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).dropKeys (r.sbStubKeysM d)) ∧
      rs.getLastD (r.sbPostMerge d ops) = (r.sbRX d ops).withState σ'
        (facesAfter (((r.sbStepsT d).filter fun x => !x.isStub).map TStep.step) (r.sbPostMergeFaces d ops)) ∧
      (∀ x ∈ r.sbStepsT d, ∀ κ ∈ x.keysOf, κ ∉ r.sbStubKeysM d) ∧
      (∀ c ∈ (treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).cross, c.1 ∉ r.sbStubKeysM d) ∧
      (∀ it ∈ r.sbMergedRot d, it.key ∈ r.sbStubKeysM d → it.side.isSome) ∧
      (∀ f ∈ r.sbPreFaces d, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key ∉ r.sbStubKeysM d) := by
  set S := r.sbStubKeysM d with hS
  set σ₀ := treesState (r.sbPreTrees d) (r.sbS₀ d) with hσ₀
  set σe := treesState (r.sb d).rtrees (r.sbParts d).ny.2.1 with hσe
  set tr := r.sbStepsT d with htr
  have hrunD : NRunD tr σ₀ σe := Record.sb_runD h hI
  have W := sbW₀_stepInv hI d ops h hCat hNew hK hF hcov hRB
  have hstubS : ∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S := by
    intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs (r.sbParts d).steps := by
      rw [← Record.sbStepsT_step]
      exact List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  have hSstub : ∀ κ ∈ S, ∃ p inv, TStep.stub κ p inv ∈ tr := by
    intro κ hκ
    obtain ⟨⟨k, p, inv⟩, hm, rfl⟩ := List.mem_map.mp hκ
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hm
    rw [← Record.sbStepsT_step] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | stub k' p' i' => simp [TStep.step, NormStep.stubs] at hxe; obtain ⟨rfl, rfl, rfl⟩ := hxe; exact ⟨_, _, hy⟩
    | merge => simp [TStep.step] at hxe
    | absorb => simp [TStep.step] at hxe
  have hSb : ∀ κ ∈ S, κ < σ₀.b := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact (hsu κ p inv hm).1
  have hScross : ∀ κ ∈ S, ∃ q, q ∈ σ₀.cross ∧ q.1 = κ := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact NRunD.stub_mem tr σ₀ σe hrunD κ p inv hm (hSb κ hκ)
  have hdisj := List.nodup_append.mp W.keysNd
  have hSr : ∀ c ∈ σ₀.reads, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨q, hq, hqk⟩ := hScross _ hcS
    exact hdisj.2.2 _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hc) hqk
  obtain ⟨hrun, hkeysT⟩ := NRunD.dropStubs S tr σ₀ σe hrunD (fun c hc => (W.crossLt c hc).1) hSb hSr
    (fun κ hκ => .inl (hSstub κ hκ)) hstubS
  -- the invariants at the start
  have hItems : ∀ f ∈ r.sbPostMergeFaces d ops, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key < σ₀.b := by
    intro f hf its hits it hit
    have hf' := Record.mem_sbPostMergeFaces ops hf
    rcases hf' with rfl | hf'
    · simp only [Record.sbPostFace, List.mem_singleton] at hits
      subst hits
      rw [stubsFilter_eq] at hit
      have hit' := (List.mem_filter.mp hit).1
      rw [Record.sbMergedRot_eq hI d h hFS] at hit'
      unfold Record.sbReading₀ at hit'
      simp only [Record.faceReading, List.mem_flatten, List.mem_reverse, List.mem_map] at hit'
      obtain ⟨l', ⟨l, hl, rfl⟩, hit'⟩ := hit'
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit'
      exact Record.sbMPreE_keys hI hFS l hl it₀ hit₀
    · exact W.itemsLt f hf' its hits it hit
  have hIB : Record.StepInvB Cat K (r.sbRX d ops) (σ₀.dropKeys S) (r.sbPostMergeFaces d ops) (r.sb d).program.length :=
    { pre := W.pre
      backward := W.backward
      keysNd := W.keysNd.sublist ((List.filter_sublist).map _ |>.append (List.Sublist.refl _))
      crossLt := fun c hc => W.crossLt c (List.mem_filter.mp hc).1
      readLt := W.readLt
      itemsLt := hItems
      absentNew := hab _ (fun c hc => (W.crossLt c (List.mem_filter.mp hc).1).2) (fun c hc => (W.readLt c hc).2)
        (le_refl _) }
  have hcitems : ∀ it, Sum.inl it ∈ σ₀.cits → it.key ∈ S → it.side.isSome := by
    intro it hit hk
    cases hs : it.side with
    | some b => rfl
    | none =>
      exfalso
      obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨t₀, ht₀, ht'⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl
      · have hr := RTree.citems_none t it hit hs
        obtain ⟨c, hc, hck⟩ := List.mem_map.mp hr
        exact hSr c (List.mem_flatMap.mpr ⟨t, ht₀, hc⟩) (hck ▸ hk)
      · simp [RTree.citems] at hit
  have hpc : PiecesOK (σ₀.dropKeys S).cits (r.sbPostMergeFaces d ops) := by
    have hruns : contourRuns (σ₀.dropKeys S).cits =
        (contourRuns σ₀.cits).map (List.filter fun it => !(decide (it.key ∈ S) && it.side.isSome)) := by
      show contourRuns (σ₀.cits.filter (keepCit S)) = _
      exact contourRuns_filter _ (keepCit S) (fun _ => rfl) (fun _ => rfl) σ₀.cits
    intro f hf its hits
    have hf' := Record.mem_sbPostMergeFaces ops hf
    rcases hf' with rfl | hf'
    · simp only [Record.sbPostFace, List.mem_singleton] at hits
      subst hits
      obtain ⟨ps, hps, hg⟩ := pieces_flatten (R := fun g => g ∈ contourRuns σ₀.cits)
        ((r.sbMPreE d).map (List.map (r.sbRR d))).reverse (fun l hl => by
          obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
          exact hmerged l₀ hl₀)
      refine ⟨ps.map (List.filter fun it => decide (it.key ∉ S)), ?_, fun g hg' => ?_⟩
      · rw [stubsFilter_eq, Record.sbMergedRot_eq hI d h hFS]
        show (((r.sbMPreE d).map (List.map (r.sbRR d))).reverse.flatten).filter _ = _
        rw [hps, List.filter_flatten]; rfl
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
        rw [hruns]
        refine List.mem_map.mpr ⟨g₀, hg g₀ hg₀, ?_⟩
        refine List.filter_congr fun it hit => ?_
        have hc := mem_of_contourRuns σ₀.cits (hg g₀ hg₀) hit
        by_cases hk : it.key ∈ S
        · simp [hk, hcitems it hc hk]
        · simp [hk]
    · obtain ⟨ps, hps, hg⟩ := hpre f hf' its hits
      refine ⟨ps, hps, fun g hg' => ?_⟩
      rw [hruns]
      refine List.mem_map.mpr ⟨g, hg g hg', ?_⟩
      refine List.filter_eq_self.mpr fun it hit => ?_
      have hk : it.key ∉ S := fun hk => by
        obtain ⟨p, inv, hm⟩ := hSstub _ hk
        exact (hsu _ p inv hm).2 f hf' its hits it (by rw [hps]; exact List.mem_flatten.mpr ⟨g, hg', hit⟩) rfl
      simp [hk]
  obtain ⟨rs, σ', hEq, -, hch, hl⟩ := runs_foldB hF _ (σ₀.dropKeys S) (σe.dropKeys S) (r.sbPostMergeFaces d ops)
    hrun (by obtain ⟨m, hm⟩ := Record.sbRX_pre (r := r) (d := d) ops; exact ⟨m, hm⟩) (le_refl _) hab hIB
    (le_refl _) hpc
  refine ⟨rs, σ', hch, hEq, hl, hkeysT, fun c hc hcS => ?_, fun it hit hk => ?_, fun f hf its hits it hit hk => ?_⟩
  · obtain ⟨p, inv, hm⟩ := hSstub _ hcS
    exact NRunD.stub_gone tr σ₀ σe hrunD _ p inv hm (hSb _ hcS) c hc rfl
  · rw [Record.sbMergedRot_eq hI d h hFS] at hit
    unfold Record.sbReading₀ at hit
    simp only [Record.faceReading, List.mem_flatten, List.mem_reverse, List.mem_map] at hit
    obtain ⟨l', ⟨l₀, hl₀, rfl⟩, hit'⟩ := hit
    obtain ⟨ps, hps, hg⟩ := hmerged l₀ hl₀
    rw [hps] at hit'
    obtain ⟨g, hgm, hitg⟩ := List.mem_flatten.mp hit'
    exact hcitems it (mem_of_contourRuns σ₀.cits (hg g hgm) hitg) hk
  · obtain ⟨p, inv, hm⟩ := hSstub _ hk
    exact (hsu _ p inv hm).2 f hf its hits it hit rfl

end Fold

end SymPlGH.Paper.Section14Record
