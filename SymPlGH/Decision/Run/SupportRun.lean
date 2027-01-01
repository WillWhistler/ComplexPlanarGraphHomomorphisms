module

public import SymPlGH.Decision.Run.SupportBlocks
public import SymPlGH.Decision.Run.SupportProg

/-!
# The computed run from a block algorithm

Section 40 and Theorem 2.2 (the support step).

A `BlockAlgorithm` treats one zero-free block, given by its code: it either
rejects, and then the block is hard, or returns the code of a sheet with
transfers both ways. This is the statement of Theorem 40.1 for one support component.
From it, `runWith` satisfies the two correctness properties of the field
`DecisionFrontier.run`:

* `runWith_reject`: a rejection means hardness. Either a support component
  is not basic (Theorem 2.2, `supportRigidity_isTuringHard_of_nonbasic`) or
  a block is hard, and hardness of a support block passes to the matrix
  (`supportBlock_isTuringHard`);
* `runWith_sheets`: on success the codes denote sheets, polynomial time for
  all of them gives polynomial time for the matrix
  (`supportBlocks_publicFP_iff`, the omitted single loopless colours being
  in polynomial time by `hasPolynomialTimeAlgorithm_of_domain_le_one`), and
  hardness of one of them gives hardness of the matrix.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement
  SymPlGH.Decision PlanarHom.RootedRestriction

/-- **A block algorithm**: Theorem 40.1 for one zero-free
support block, as a computable map on block codes. -/
structure BlockAlgorithm where
  /-- The algorithm. -/
  run : SheetCode → Option SheetCode
  computable : Computable run
  /-- A rejection means hardness of the block. -/
  reject : ∀ (b : SheetCode) (S : EdgeProblem), Denotes b S → S.Inhabited → S.ZeroFree →
    run b = none → SymPlGH.GHStatement.IsTuringHard S.member.2
  /-- A success is the code of a sheet with transfers both ways. -/
  sheet : ∀ (b : SheetCode) (S : EdgeProblem), Denotes b S → S.Inhabited → S.ZeroFree →
    ∀ c, run b = some c → ∃ T : EdgeProblem, Denotes c T ∧ T.IsSheet ∧ Transfers S T

/-! ### Lists -/

/-- Sequencing optional values succeeds exactly when every entry is `some` of the corresponding
    value. -/
theorem optSeq_eq_some {α : Type} : ∀ {l : List (Option α)} {xs : List α},
    optSeq l = some xs ↔ List.Forall₂ (fun o x => o = some x) l xs
  | [], xs => by cases xs <;> simp [optSeq]
  | o :: l, xs => by
    cases o with
    | none => cases xs <;> simp [optSeq]
    | some a =>
      cases xs with
      | nil => simp [optSeq]
      | cons x xs =>
        simp only [optSeq, Option.bind_some, List.forall₂_cons, Option.some.injEq]
        rw [← optSeq_eq_some]
        cases optSeq l <;> simp [eq_comm]

/-- When sequencing optional values fails, some entry is `none`. -/
theorem optSeq_eq_none {α : Type} : ∀ {l : List (Option α)}, optSeq l = none → none ∈ l
  | [], h => by simp [optSeq] at h
  | o :: l, h => by
    cases o with
    | none => simp
    | some a =>
      simp only [optSeq, Option.bind_some, Option.map_eq_none_iff] at h
      exact List.mem_cons_of_mem _ (optSeq_eq_none h)

/-- Pointwise choices along a related list give a list related to both. -/
theorem forall₂_choose {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop} {U : α → γ → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      (∀ x y, x ∈ xs → R x y → ∃ z, S y z ∧ U x z) →
      ∃ zs : List γ, List.Forall₂ S ys zs ∧ List.Forall₂ U xs zs
  | [], [], .nil, _ => ⟨[], .nil, .nil⟩
  | x :: xs, y :: ys, .cons hxy h, hc => by
    obtain ⟨z, hS, hU⟩ := hc x y (by simp) hxy
    obtain ⟨zs, h1, h2⟩ := forall₂_choose h fun x' y' hx' => hc x' y' (by simp [hx'])
    exact ⟨z :: zs, .cons hS h1, .cons hU h2⟩

/-- Under a pointwise relation every member of the first list is related to a member of the second. -/
theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hxy h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, hxy⟩
    · obtain ⟨y, hy, r⟩ := forall₂_mem_left h x hx
      exact ⟨y, by simp [hy], r⟩

/-- If two lists are related entrywise, every member of the second is related to some member of the
    first. -/
theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hxy h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, by simp, hxy⟩
    · obtain ⟨x, hx, r⟩ := forall₂_mem_right h y hy
      exact ⟨x, by simp [hx], r⟩

/-! ### The blocks at a presentation -/

section Presentation

variable {q : ℕ} (P : Presentation q)


/-- The zero pattern at `(a, b)` is set exactly when the interaction table of the selected
    presentation vanishes there. -/
theorem hzp (a b : Fin q) : zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a b = true ↔ (selected P).interaction.table a b = 0 := zget_zeroPattern P a b

/-- The facts about the block of a representative. -/
theorem block_facts (ht : transB (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) = true) (a : Fin q) {b : Block}
    (h : classify (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a = some (some b)) :
    Denotes (blockCode (selectEmbedding (matrixCode P)) (matrixCode P) b)
        (blockEdge (selected P) b) ∧
      (blockEdge (selected P) b).Inhabited ∧ (blockEdge (selected P) b).ZeroFree ∧
      (SymPlGH.GHStatement.IsTuringHard ((selected P).restrictToFinset
          (supportBlockFinset (selected P) ((graph (selected P).interaction.table (selected P).interaction.symmetric).connectedComponentMk a))) ↔
        SymPlGH.GHStatement.IsTuringHard (blockEdge (selected P) b).member.2) ∧
      (SymPlGH.GHStatement.HasPolynomialTimeAlgorithm ((selected P).restrictToFinset
          (supportBlockFinset (selected P) ((graph (selected P).interaction.table (selected P).interaction.symmetric).connectedComponentMk a))) ↔
        SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (blockEdge (selected P) b).member.2) := by
  have hlen := length_zeroPattern P
  have hz := hzp P
  set C := compOf (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a
  have ltq : ∀ j ∈ C, j < q := fun j hj => hlen ▸ lt_of_mem_compOf hj
  have hmemS : ∀ j, j ∈ C ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈
      supportBlockFinset (selected P) ((graph (selected P).interaction.table (selected P).interaction.symmetric).connectedComponentMk a) := fun j => by
    rw [mem_compOf (selected P).interaction.table (selected P).interaction.symmetric hlen hz ht a j]
    simp only [mem_supportBlockFinset]
  have aC : (a : ℕ) ∈ C := self_mem_compOf (by rw [hlen]; exact a.isLt)
  have tabz : ∀ u ∈ C, ∀ v ∈ C, (zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) u v = true ↔ tab (selected P) u v = 0) := by
    intro u hu v hv
    have := hz ⟨u, ltq u hu⟩ ⟨v, ltq v hv⟩
    simpa [tab, ltq u hu, ltq v hv] using this
  have sel : ∀ x : (selected P).field.K, (selected P).field.complexEmbedding x = 0 ↔ x = 0 :=
    fun x => map_eq_zero _
  rcases classify_some_some h with ⟨rfl, hnz⟩ | ⟨rfl, hR, hbip⟩
  · refine ⟨denotes_blockCode P _ ltq ltq (fun _ => rfl), ⟨List.length_pos_of_mem aC,
      List.length_pos_of_mem aC⟩, ?_, ordinaryBlock_relabel _ _ C (compOf_nodup _) hmemS⟩
    intro x y h0
    have hx : C.getD x 0 ∈ C := by rw [List.getD_eq_getElem _ _ x.isLt]; exact List.getElem_mem _
    have hy : C.getD y 0 ∈ C := by rw [List.getD_eq_getElem _ _ y.isLt]; exact List.getElem_mem _
    have h1 := (tabz _ hx _ hy).2 ((sel _).1 h0)
    rw [hnz _ hx _ hy] at h1
    cases h1
  · set Lf := C.filter fun j => zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a j
    set Rt := C.filter fun j => !zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a j
    have aL : (a : ℕ) ∈ Lf := by
      refine List.mem_filter.2 ⟨aC, ?_⟩
      have := hbip a aC a aC
      revert this; cases zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a a <;> simp
    have Lsub : ∀ j ∈ Lf, j ∈ C ∧ zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a j = true := fun j hj => by
      simpa [Lf] using hj
    have Rsub : ∀ j ∈ Rt, j ∈ C ∧ zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a j = false := fun j hj => by
      simpa [Rt] using hj
    have hperm : (Lf ++ Rt).Perm C := List.filter_append_perm _ _
    refine ⟨denotes_blockCode P _ (fun j hj => ltq j (Lsub j hj).1)
        (fun j hj => ltq j (Rsub j hj).1) (fun h => by cases h),
      ⟨List.length_pos_of_mem aL, List.length_pos_iff_ne_nil.2 hR⟩, ?_,
      sortedBlock_relabel _ _ Lf Rt (hperm.nodup_iff.2 (compOf_nodup _))
        (fun j => by rw [hperm.mem_iff]; exact hmemS j) ?_ ?_⟩
    · intro x y h0
      have hx : Lf.getD x 0 ∈ Lf := by
        rw [List.getD_eq_getElem _ _ x.isLt]; exact List.getElem_mem _
      have hy : Rt.getD y 0 ∈ Rt := by
        rw [List.getD_eq_getElem _ _ y.isLt]; exact List.getElem_mem _
      have h1 := (tabz _ (Lsub _ hx).1 _ (Rsub _ hy).1).2
        ((sel _).1 h0)
      rw [hbip _ (Lsub _ hx).1 _ (Rsub _ hy).1, (Lsub _ hx).2, (Rsub _ hy).2] at h1
      cases h1
    · intro u hu v hv
      refine (tabz _ (Lsub _ hu).1 _ (Lsub _ hv).1).1 ?_
      rw [hbip _ (Lsub _ hu).1 _ (Lsub _ hv).1, (Lsub _ hu).2, (Lsub _ hv).2]; rfl
    · intro u hu v hv
      refine (tabz _ (Rsub _ hu).1 _ (Rsub _ hv).1).1 ?_
      rw [hbip _ (Rsub _ hu).1 _ (Rsub _ hv).1, (Rsub _ hu).2, (Rsub _ hv).2]; rfl

/-- An omitted class is a single colour: its support block is in polynomial
time. -/
theorem omitted_fp (ht : transB (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) = true) (a : Fin q) (h : classify (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a = some none) :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm ((selected P).restrictToFinset
      (supportBlockFinset (selected P) ((graph (selected P).interaction.table (selected P).interaction.symmetric).connectedComponentMk a))) := by
  have hlen := length_zeroPattern P
  have hz := hzp P
  apply hasPolynomialTimeAlgorithm_of_domain_le_one
  have hmemS : ∀ j, j ∈ compOf (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈
      supportBlockFinset (selected P) ((graph (selected P).interaction.table (selected P).interaction.symmetric).connectedComponentMk a) := fun j => by
    rw [mem_compOf (selected P).interaction.table (selected P).interaction.symmetric hlen hz ht a j]
    simp only [mem_supportBlockFinset]
  rw [← Fintype.card_congr (listEquiv _ _ (compOf_nodup _) hmemS), Fintype.card_fin,
    classify_some_none h]

end Presentation

/-! ### The two properties -/

variable (A : BlockAlgorithm)

/-- A successful support plan has transitive nearness and classifies every representative. -/
theorem supportPlan_some {Z : List (List Bool)} {bs : List Block} (h : supportPlan Z = some bs) :
    transB Z = true ∧ ∃ os, optSeq (((List.range Z.length).filter (isRep Z)).map (classify Z)) =
      some os ∧ bs = os.reduceOption := by
  unfold supportPlan at h
  cases ht : transB Z
  · rw [ht] at h; cases h
  · rw [ht] at h
    simp only [Bool.cond_true, Option.map_eq_some_iff] at h
    obtain ⟨os, h1, h2⟩ := h
    exact ⟨rfl, os, h1, h2.symm⟩

/-- **Rejection means hardness** (`DecisionFrontier.run_reject`). -/
theorem runWith_reject {q : ℕ} (P : Presentation q) (h : runWith A.run (matrixCode P) = none) :
    SymPlGH.GHStatement.IsTuringHard P := by
  rw [← isTuringHard_reembed P (selHom P)]
  change SymPlGH.GHStatement.IsTuringHard (selected P)
  have hlen := length_zeroPattern P
  have hz := hzp P
  let M := (selected P).interaction.table
  let hs := (selected P).interaction.symmetric
  unfold runWith at h
  cases hplan : supportPlan (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) with
  | none =>
    unfold supportPlan at hplan
    cases ht : transB (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P))
    · obtain ⟨c, hc⟩ := exists_nonbasic_of_transB_false M hs hlen hz ht
      exact supportRigidity_isTuringHard_of_nonbasic (selected P) ⟨c, hc⟩
    · rw [ht] at hplan
      simp only [Bool.cond_true, Option.map_eq_none_iff] at hplan
      obtain ⟨o, ho, hnone⟩ := List.mem_map.1 (optSeq_eq_none hplan)
      obtain ⟨hi, -⟩ := List.mem_filter.1 ho
      rw [List.mem_range, hlen] at hi
      exact supportRigidity_isTuringHard_of_nonbasic (selected P)
        ⟨_, classify_none M hs hlen hz ht ⟨o, hi⟩ hnone⟩
  | some bs =>
    rw [hplan] at h
    simp only [Option.bind_some] at h
    obtain ⟨o, ho, hnone⟩ := List.mem_map.1 (optSeq_eq_none h)
    obtain ⟨ht, os, hos, rfl⟩ := supportPlan_some hplan
    obtain ⟨x, hx, hxo⟩ := forall₂_mem_right (optSeq_eq_some.1 hos) _ (List.reduceOption_mem_iff.1 ho)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hi := (List.mem_filter.1 ha).1
    rw [List.mem_range, hlen] at hi
    obtain ⟨hD, hInh, hZF, hhard, -⟩ := block_facts P ht ⟨a, hi⟩ hxo
    exact supportBlock_isTuringHard (selected P) _ (hhard.2 (A.reject _ _ hD hInh hZF hnone))

/-- **Success gives sheets with transfers** (`DecisionFrontier.run_sheets`). -/
theorem runWith_sheets {q : ℕ} (P : Presentation q) (cs : List SheetCode)
    (h : runWith A.run (matrixCode P) = some cs) :
    ∃ L : List EdgeProblem, List.Forall₂ Denotes cs L ∧ (∀ S ∈ L, S.IsSheet) ∧
      ((∀ S ∈ L, SymPlGH.GHStatement.HasPolynomialTimeAlgorithm S.member.2) →
        SymPlGH.GHStatement.HasPolynomialTimeAlgorithm P) ∧
      (∀ S ∈ L, SymPlGH.GHStatement.IsTuringHard S.member.2 → SymPlGH.GHStatement.IsTuringHard P) := by
  have hlen := length_zeroPattern P
  have hz := hzp P
  let M := (selected P).interaction.table
  let hs := (selected P).interaction.symmetric
  unfold runWith at h
  cases hplan : supportPlan (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) with
  | none => rw [hplan] at h; cases h
  | some bs =>
  rw [hplan] at h
  simp only [Option.bind_some] at h
  obtain ⟨ht, os, hos, rfl⟩ := supportPlan_some hplan
  have hos' := optSeq_eq_some.1 hos
  -- each block comes from a representative
  have fromRep : ∀ b ∈ os.reduceOption, ∃ a : Fin q,
      classify (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a = some (some b) := by
    intro b hb
    obtain ⟨x, hx, hxo⟩ := forall₂_mem_right hos' _ (List.reduceOption_mem_iff.1 hb)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hi := (List.mem_filter.1 ha).1
    rw [List.mem_range, hlen] at hi
    exact ⟨⟨a, hi⟩, hxo⟩
  have hmap := (optSeq_eq_some.1 h)
  rw [List.forall₂_map_left_iff] at hmap
  obtain ⟨L, hden, htr⟩ := forall₂_choose (γ := EdgeProblem) hmap (S := Denotes)
    (U := fun b (T : EdgeProblem) => T.IsSheet ∧ Transfers (blockEdge (selected P) b) T) fun b c hb hbc => by
      obtain ⟨a, ha⟩ := fromRep b hb
      obtain ⟨hD, hInh, hZF, -⟩ := block_facts P ht a ha
      obtain ⟨T, hT, hsheet, htrans⟩ := A.sheet _ _ hD hInh hZF c hbc
      exact ⟨T, hT, hsheet, htrans⟩
  refine ⟨L, hden, fun S hS => (forall₂_mem_right htr S hS).choose_spec.2.1, ?_, ?_⟩
  · intro fp
    change SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (selected P)
    apply (supportBlocks_publicFP_iff (selected P)).2
    intro k
    obtain ⟨a, hrep, rfl⟩ := exists_rep M hs hlen hz k
    have ha : (a : ℕ) ∈ (List.range (zeroPattern (selectEmbedding (matrixCode P))
        (matrixCode P)).length).filter (isRep _) :=
      List.mem_filter.2 ⟨List.mem_range.2 (by rw [hlen]; exact a.isLt), hrep⟩
    obtain ⟨o, ho, hco⟩ := forall₂_mem_left hos' _ (List.mem_map_of_mem ha)
    cases o with
    | none => exact omitted_fp P ht a hco
    | some b =>
      have hb : b ∈ os.reduceOption := List.reduceOption_mem_iff.2 ho
      obtain ⟨T, hT, hsheet, htrans⟩ := forall₂_mem_left htr b hb
      obtain ⟨-, -, -, -, hfp⟩ := block_facts P ht a hco
      exact hfp.2 (htrans.1 (fp T hT))
  · intro S hS hard
    change SymPlGH.GHStatement.IsTuringHard (selected P)
    obtain ⟨b, hb, -, htrans⟩ := forall₂_mem_right htr S hS
    obtain ⟨a, ha⟩ := fromRep b hb
    obtain ⟨-, -, -, hhard, -⟩ := block_facts P ht a ha
    exact supportBlock_isTuringHard (selected P) _ (hhard.2 (htrans.2 hard))

/-- Every code output by the run is an output of the block algorithm. -/
theorem runWith_outputs {q : ℕ} (P : Presentation q) (cs : List SheetCode)
    (h : runWith A.run (matrixCode P) = some cs) : ∀ c ∈ cs, ∃ b, A.run b = some c := by
  unfold runWith at h
  cases hplan : supportPlan (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) with
  | none => rw [hplan] at h; cases h
  | some bs =>
  rw [hplan] at h
  simp only [Option.bind_some] at h
  have hmap := optSeq_eq_some.1 h
  rw [List.forall₂_map_left_iff] at hmap
  intro c hc
  obtain ⟨b, -, hb⟩ := forall₂_mem_right hmap c hc
  exact ⟨_, hb⟩

end SymPlGH.Decision.Run

namespace SymPlGH.Decision.Run

open SymPlGH.Assembly

/-- **The decision frontier** from a block algorithm, a gate on sheet codes
passed by every output of the block algorithm, and a test for finite raw
type on the codes passing the gate (Lemma 45.3 and Theorem 43.4). The
test decides physical finite raw type `EdgeProblem.FRT`, the predicate of
the frontier `H`. -/
noncomputable def decisionFrontierOf (H : Frontier) (hFRT : ∀ S, H.FRT S ↔ S.FRT)
    (A : BlockAlgorithm) (gate : SheetCode → Bool)
    (gate_run : ∀ b c, A.run b = some c → gate c = true) (test : SheetCode → Bool)
    (test_computable : Computable test)
    (test_correct : ∀ c S, gate c = true → Denotes c S → S.IsSheet → (test c = true ↔ S.FRT)) :
    DecisionFrontier H where
  SheetCode := SheetCode
  Denotes := Denotes
  Admissible := fun c => gate c = true
  test := test
  test_computable := test_computable
  test_correct := fun c S hg hc hS => (test_correct c S hg hc hS).trans (hFRT S).symm
  run := runWith A.run
  run_computable := runWith_computable A.run A.computable
  run_reject := fun P h => runWith_reject A P h
  run_sheets := fun P cs h => ⟨fun c hc => by
      obtain ⟨b, hb⟩ := runWith_outputs A P cs h c hc
      exact gate_run b c hb, runWith_sheets A P cs h⟩

end SymPlGH.Decision.Run
