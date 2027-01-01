module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPost
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsNormFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareStart

/-!
# The occurrences of the old nodes along the normal form of the hub of the shaded doubled leaf (Lemma 14.39 (d),
proof of Lemma 14.23)

Along a run of steps of the normal forms without removals, each merging of two crossings and each absorption of a
crossing into a readout leaf renames the letters of the diagram, the nodes it writes being new; so the old nodes occur
only where they occurred (`oldOccs_foldB`). Away from the final digon, from the record after the merge of `W` with the
box (`Record.slPostMerge`) the normal form of the hub without its removals leads to a record with the diagram of the
record after the move; so from the record after the merge to the record after the move the old nodes, those below the
program of the record before the move, occur only where they occurred (`Record.slPost_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section FoldB

variable {R : Record} {lo B : ℕ} (hF : Cat.FlatCat)
include hF

/-- **Along a run of steps without removals, the old nodes occur only where they occurred**: from the record with the
crossings and readout leaves of the first state to that of the last, the nodes below `n` taken as old, `n` at most the
length of the program of the first state. -/
theorem oldOccs_foldB {n : ℕ} : ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → (∃ more, R.program = σe.ws ++ more) → σe.ws.length ≤ B →
    Record.AbsentAbove (Cat := Cat) (K := K) R L lo B → Record.StepInvB Cat K R σ L B → lo ≤ σ.ws.length →
    PiecesOK σ.cits L → n ≤ σ.ws.length →
    ∃ σ' : NState, σ'.Eqv σe ∧ Record.StepInvB Cat K R σ' (facesAfter (tr.map TStep.step) L) B ∧
      Record.OldOccs Cat K n (R.withState σ L) (R.withState σ' (facesAfter (tr.map TStep.step) L))
  | [], σ, _, L, h, _, _, _, hI, _, _, _ =>
    ⟨σ, h, by rw [List.map_nil, facesAfter_nil]; exact hI,
      by rw [List.map_nil, facesAfter_nil]; exact Record.OldOccs.refl n _⟩
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hBe, hab, hI, hle, hpc, hn => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    obtain ⟨m', hm'⟩ := hRe
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩
    have hBd : (x.apply σ).ws.length ≤ B := by
      have := congrArg List.length hm; rw [List.length_append] at this; omega
    have hRl : σ.ws.length ≤ R.program.length := by
      obtain ⟨k, hk⟩ := hI.pre; rw [hk, List.length_append]; omega
    obtain ⟨m₁, hm₁⟩ := NRun.ws_prefix (tr := [x]) (σ := σ) (σ' := x.apply σ) ⟨hp, NState.Eqv.refl _⟩
    have hn' : n ≤ (x.apply σ).ws.length := by rw [hm₁, List.length_append]; omega
    rw [List.map_cons, facesAfter_cons]
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      have hM := mergeItems_of_stepB hF hI hp hpre hBd (mergeSegs_of_pieces hp.2.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_merge hab hI hp hpre hle
      obtain ⟨σ', hEq, hI'', hO⟩ := oldOccs_foldB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle'
        (piecesOK_step _ hpc) hn'
      have hws : ws = σ.ws := hp.1
      have hPge : ws.length ≤ (mergeNodes ws p₁ inv₁ p₂ inv₂).1 := by
        unfold mergeNodes; split_ifs <;> simp
      refine ⟨σ', hEq, hI'', Record.OldOccs.trans ?_ hO⟩
      refine (runIso_merge hM).oldOccs fun q hq => ⟨?_, ?_, ?_⟩
      · show q < R.program.length; omega
      · subst hws; omega
      · subst hws; omega
    | absorb key kc kr pc inv z d ws =>
      have hA := absorbItems_of_stepB hF hI hp hpre hBd (absorbSegs_of_pieces hp.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_absorb hab hI hp hpre hle
      obtain ⟨σ', hEq, hI'', hO⟩ := oldOccs_foldB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle'
        (piecesOK_step _ hpc) hn'
      have hws : ws = σ.ws := hp.1
      refine ⟨σ', hEq, hI'', Record.OldOccs.trans ?_ hO⟩
      refine (runIso_absorb hA).oldOccs fun q hq => ⟨?_, ?_, ?_, ?_⟩
      · show q < R.program.length; omega
      all_goals subst hws; omega

end FoldB

section Post

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **From the record after the merge to the record after the move the old nodes occur only where they occurred**,
away from the final digon, the nodes below `n` taken as old, `n` at most the length of the program at the start of
the normal form of the hub: the normal form of the hub without its removals is a row of renamings of the letters
(`oldOccs_foldB`), ending at a record with the diagram of the record after the move. -/
theorem Record.slPost_oldOccs (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hstepO : ∀ i < r.faces.length, i ≠ SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) →
      ∀ e ∈ (r.faces.getD i ([], [], 0)).2.1,
        NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)) = NormStep.applyAll (r.slHubNS d) (e.map (r.slRR d)))
    (hstepM : ∀ e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast,
      (NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        NormStep.applyAll (r.slHubNS d) ((e.map (r.slRR d)).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst))))
    (hi : r.slIh d < r.vertexTrees.length) (hk : r.slIl d < r.vertexTrees.length) (hne : r.slIh d ≠ r.slIl d)
    (hnd : ((r.slPostTrees d).flatMap RTree.keys).Nodup)
    (hlt : ∀ κ ∈ (r.slPostTrees d).flatMap RTree.keys, κ < (r.slHubS d).2)
    (hSb : ∀ κ ∈ r.slHubStubKeys d, κ < (r.slHubS d).2)
    (hnd' : ((r'.trees.flatMap RTree.crossT).map Prod.fst).Nodup) (hF : Cat.FlatCat) {lo B : ℕ}
    (hRe : ∃ more, (r.slCl ops scale d N).1.program = ((r.slHubPre d).norm (r.slHubS d)).2.1.1 ++ more)
    (hBe : ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length ≤ B)
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N) lo B)
    (hIB : Record.StepInvB Cat K (r.slPostX d ops scale N)
      ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)) (r.slPostFaces d ops scale N) B)
    (hlo : lo ≤ (r.slHubS d).1.length)
    (hpc : PiecesOK ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cits
      (r.slPostFaces d ops scale N))
    {n : ℕ} (hn : n ≤ (r.slHubS d).1.length) :
    Record.OldOccs Cat K n (r.slPostMerge d ops scale N) r' := by
  obtain ⟨A, Bt, hAB⟩ := Record.slTreesWithHub_split r d hi hk hne
  set S := r.slHubStubKeys d with hS
  set s₀ := r.slHubS d with hs₀
  set tr := r.slHubT d with htr
  set σ₀ := treesState (r.slPostTrees d) s₀ with hσ₀
  set σe := treesState (A ++ ((r.slHubPre d).norm s₀).1 :: Bt) ((r.slHubPre d).norm s₀).2.1 with hσe
  have hpre : r.slPostTrees d = A ++ r.slHubPre d :: Bt := hAB _
  have hrunD : NRunD tr σ₀ σe := by
    rw [hσ₀, hpre]; rw [hpre] at hnd hlt
    exact norm_runD_mid A Bt (r.slHubPre d) s₀ hnd hlt
  have hstubS : ∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S := by
    intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs (tr.map TStep.step) :=
      List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  have hSstub : ∀ κ ∈ S, ∃ p inv, TStep.stub κ p inv ∈ tr := by
    intro κ hκ
    obtain ⟨⟨k, p, inv⟩, hm, rfl⟩ := List.mem_map.mp hκ
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | stub k' p' i' => simp [TStep.step] at hxe; obtain ⟨rfl, rfl, rfl⟩ := hxe; exact ⟨_, _, hy⟩
    | merge => simp [TStep.step] at hxe
    | absorb => simp [TStep.step] at hxe
  have hScross : ∀ κ ∈ S, ∃ q, q ∈ σ₀.cross ∧ q.1 = κ := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact NRunD.stub_mem tr σ₀ σe hrunD κ p inv hm (hSb κ hκ)
  have hdisj : (σ₀.cross.map Prod.fst ++ σ₀.reads.map Prod.fst).Nodup :=
    (keys_perm_flat (r.slPostTrees d)).nodup_iff.mp hnd
  have hSr : ∀ c ∈ σ₀.reads, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨q, hq, hqk⟩ := hScross _ hcS
    exact (List.nodup_append.mp hdisj).2.2 _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hc) hqk
  have hcb : ∀ c ∈ σ₀.cross, c.1 < σ₀.b := fun c hc => hlt c.1 (by
    have := (keys_perm_flat (r.slPostTrees d)).symm.subset
      (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hc))
    exact this)
  obtain ⟨hrun, -⟩ := NRunD.dropStubs S tr σ₀ σe hrunD hcb hSb hSr (fun κ hκ => .inl (hSstub κ hκ)) hstubS
  set X : Record := r.slPostX d ops scale N with hX
  obtain ⟨σ', hEq, -, hO⟩ := oldOccs_foldB (Cat := Cat) (K := K) (R := X) hF _ (σ₀.dropKeys S) (σe.dropKeys S)
    (r.slPostFaces d ops scale N) hrun hRe hBe hab hIB hlo hpc hn
  -- the record after the move
  obtain ⟨N', hN', hpr, hex, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
  rw [hN] at hN'; cases hN'
  have htrees : r'.trees = A ++ ((r.slHubPre d).norm s₀).1 :: Bt := by
    rw [trees_eq_rtrees, shadedLeafOpAt_nonfinal_rtrees ops test scale hop hf, ← Record.slHubPre_norm]
    exact hAB _
  have hgone : ∀ c ∈ σe.cross, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨p, inv, hm⟩ := hSstub _ hcS
    exact NRunD.stub_gone tr σ₀ σe hrunD _ p inv hm (hSb _ hcS) c hc rfl
  have hSD : Record.SameDiagramM Cat K (X.withState σ' (facesAfter (r.slHubNS d) (r.slPostFaces d ops scale N))) r' := by
    refine Record.sameDiagramM_withState hpr hex
      (Record.slPost_faces ops test scale hop hf hN hstepO hstepM) (fun c => ?_) hnd' (fun x => ?_)
    · rw [(hEq.1 c), htrees]
      show c ∈ σe.cross ↔ c ∈ σe.cross.filter _
      rw [List.mem_filter]
      constructor
      · intro hc; exact ⟨hc, by simpa using hgone c hc⟩
      · exact fun h => h.1
    · rw [(hEq.2.1 x)]
      show x ∈ r'.trees.flatMap RTree.readoutsKND ↔ x ∈ σe.reads
      rw [htrees]; rfl
  exact hO.trans fun q _ p x hx => ⟨x, by rw [hSD.wOccM] at hx; exact hx⟩

/-- **From the record after the merge to the record after the move the old nodes occur only where they occurred**,
away from the final digon, the nodes below `n` taken as old, `n` at most the length of the program of the record
before the move. -/
theorem Record.slPost_oldOccs_of_run (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d N : ℕ} (hI : RunInv K r)
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hstepO : ∀ i < r.faces.length, i ≠ SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) →
      ∀ e ∈ (r.faces.getD i ([], [], 0)).2.1,
        NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)) = NormStep.applyAll (r.slHubNS d) (e.map (r.slRR d)))
    (hstepM : ∀ e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast,
      (NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        NormStep.applyAll (r.slHubNS d) ((e.map (r.slRR d)).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst))))
    (hi : r.slIh d < r.vertexTrees.length) (hk : r.slIl d < r.vertexTrees.length) (hne : r.slIh d ≠ r.slIl d)
    (hnd : ((r.slPostTrees d).flatMap RTree.keys).Nodup)
    (hlt : ∀ κ ∈ (r.slPostTrees d).flatMap RTree.keys, κ < (r.slHubS d).2)
    (hSb : ∀ κ ∈ r.slHubStubKeys d, κ < (r.slHubS d).2)
    (hnd' : ((r'.trees.flatMap RTree.crossT).map Prod.fst).Nodup) (hF : Cat.FlatCat) {lo B : ℕ}
    (hRe : ∃ more, (r.slCl ops scale d N).1.program = ((r.slHubPre d).norm (r.slHubS d)).2.1.1 ++ more)
    (hBe : ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length ≤ B)
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N) lo B)
    (hIB : Record.StepInvB Cat K (r.slPostX d ops scale N)
      ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)) (r.slPostFaces d ops scale N) B)
    (hlo : lo ≤ (r.slHubS d).1.length)
    (hpc : PiecesOK ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cits
      (r.slPostFaces d ops scale N))
    {n : ℕ} (hn : n ≤ r.program.length) :
    Record.OldOccs Cat K n (r.slPostMerge d ops scale N) r' := by
  refine Record.slPost_oldOccs ops test scale hop hf hN hstepO hstepM hi hk hne hnd hlt hSb hnd' hF hRe hBe hab hIB
    hlo hpc ?_
  have h₁ := Record.sb_le_sLL (d := d) hI
  obtain ⟨⟨m, hm⟩, -⟩ := Record.slHubS_prog r d
  have h₂ : (r.sbParts d).sLL.2.length ≤ (r.slHubS d).1.length := by rw [hm, List.length_append]; omega
  exact le_trans hn (le_trans h₁ h₂)

end Post

end SymPlGH.Paper.Section14Record
