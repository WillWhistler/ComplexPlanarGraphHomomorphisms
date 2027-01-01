module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostFinal
public import SymPlGH.Paper.Section14RecordWiringShadedLeafPost

/-!
# The normal forms after the merge of the shaded bigon send the old occurrences back (Lemma 14.39 (b), (d))

From the record after the merge (`Record.sbPostMerge`) the steps of the normal forms without their removals send the
occurrences of the old nodes back (`Record.sbPost_fold_oldOccs`), and the record they reach has the diagram of the
record after the shaded bigon (`Record.sbPost_same`), so the normal forms send them back (`Record.sbPost_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Fold

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The normal forms after the merge send the old occurrences back**, from the record after the merge to the record
with the state of the trees after the move, below every bound `N` up to the program of the strings before them. -/
theorem Record.sbPost_fold_oldOccs (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hRB : Backward (r.sbF d ops).program)
    (hpre : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hmerged : ∀ l ∈ r.sbMPreE d, ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits)
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d))
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbPostMergeFaces d ops)
      (r.sbParts d).sLL.2.length (r.sb d).program.length) {N : ℕ} (hN : N ≤ (r.sbParts d).sLL.2.length) :
    ∃ σ' : NState,
      σ'.Eqv ((treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).dropKeys (r.sbStubKeysM d)) ∧
      Record.OldOccs Cat K N (r.sbPostMerge d ops) ((r.sbRX d ops).withState σ'
        (facesAfter (((r.sbStepsT d).filter fun x => !x.isStub).map TStep.step) (r.sbPostMergeFaces d ops))) ∧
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
  obtain ⟨σ', hEq, -, hO⟩ := oldOccs_foldB hF _ (σ₀.dropKeys S) (σe.dropKeys S) (r.sbPostMergeFaces d ops)
    hrun (by obtain ⟨m, hm⟩ := Record.sbRX_pre (r := r) (d := d) ops; exact ⟨m, hm⟩) (le_refl _) hab hIB
    (le_refl _) hpc hN
  refine ⟨σ', hEq, hO, hkeysT, fun c hc hcS => ?_, fun it hit hk => ?_, fun f hf its hits it hit hk => ?_⟩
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

namespace Record

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The normal forms after the merge of the shaded bigon send the old occurrences back**, from the record after
the merge to the record after the move, below every bound `N` up to the program of the strings before them. -/
theorem sbPost_oldOccs (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hRB : Backward (r.sbF d ops).program)
    (hpre : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hmerged : ∀ l ∈ r.sbMPreE d, ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits)
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d))
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbPostMergeFaces d ops)
      (r.sbParts d).sLL.2.length (r.sb d).program.length) {N : ℕ} (hN : N ≤ (r.sbParts d).sLL.2.length) :
    Record.OldOccs Cat K N (r.sbPostMerge d ops) (r.sbF d ops) := by
  obtain ⟨σ', hEq, hO, hkT, hcS, hmS, hpS⟩ :=
    Record.sbPost_fold_oldOccs ops hI h hFS hCat hNew hK hF hcov hRB hpre hmerged hsu hab hN
  have SD := sbPost_same (Cat := Cat) ops hI h hFS hEq hcS hkT hmS hpS
  exact hO.trans fun q _ p x hx => ⟨x, by rw [SD.wOccM] at hx; exact hx⟩

end Record

end SymPlGH.Paper.Section14Record
