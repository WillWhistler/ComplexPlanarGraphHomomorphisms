module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPost
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetireRow

/-!
# The runs of the shaded doubled leaf: the keys of the trees after the merge (Lemma 14.40)

The trees after the merge (`Record.slPostTrees`) are those before the normal forms (`Record.slPreTrees`) without the
closed tree of the leaf (`Record.slPostTrees_sublist`); so their keys are distinct and lie below the first fresh key
of the normal form of the hub (`Record.slPostTrees_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {r : Record} {d : ℕ}

/-- **The trees after the merge are those before the normal forms without the closed tree of the leaf.** -/
theorem slPostTrees_sublist (h : SLShape r d) : (r.slPostTrees d).Sublist (r.slPreTrees d) := by
  unfold slPostTrees slTreesWithHub slPreTrees sbTreesWith slHubRoot slIh slIl
  refine List.Sublist.append ?_ (List.Sublist.refl _)
  unfold slHubPre
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    rw [List.set_comm _ _ h.ix_ne]
    have e := List.eraseIdx_set_eq (l := r.vertexTrees.set (r.sbParts d).iy ((r.slParts d).vy.1.1, r.slTy d))
      (i := (r.sbParts d).ix) (a := ((r.sbParts d).vx.1.1, r.slTx d))
    rw [← e]
    exact (List.eraseIdx_sublist _ _).map _
  · simp only [ite_true]
    have e := List.eraseIdx_set_eq (l := r.vertexTrees.set (r.sbParts d).ix ((r.slParts d).vx.1.1, r.slTx d))
      (i := (r.sbParts d).iy) (a := ((r.sbParts d).vy.1.1, r.slTy d))
    rw [← e]
    exact (List.eraseIdx_sublist _ _).map _

variable {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hI h hcnt

/-- **The keys of the trees after the merge are distinct and below the first fresh key of the normal form of the
hub.** -/
theorem slPostTrees_keys : ((r.slPostTrees d).flatMap RTree.keys).Nodup ∧
    ∀ κ ∈ (r.slPostTrees d).flatMap RTree.keys, κ < (r.slHubS d).2 := by
  obtain ⟨hnd, hlt⟩ := slPre_keys hI h hcnt
  have hsub := (slPostTrees_sublist h).flatMap RTree.keys
  refine ⟨hsub.nodup hnd, fun κ hκ => ?_⟩
  have h₀ := hlt κ (hsub.subset hκ)
  unfold slHubS
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    have hix := slTreesWith_ix_lt h (r.slTx d) (r.slTy d)
    obtain ⟨-, -, hb⟩ := (norm_runD_at (r.slPreTrees d) (r.sbParts d).ix hix (r.sbS₀ d) hnd hlt).2
    have hgx : (r.slPreTrees d)[(r.sbParts d).ix] = r.slTx d := slTreesWith_getElem_x h _ _ hix
    rw [hgx] at hb
    have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
    rw [hnx]; omega
  · exact h₀

omit hI h hcnt in
/-- The keys removed by the normal form of the hub are its dead crossings. -/
theorem slHubStubKeys_eq (r : Record) (d : ℕ) : r.slHubStubKeys d = (r.slHubPre d).deadCross.map Prod.fst := by
  unfold slHubStubKeys slHubT
  rw [RTree.normT_step, RTree.stubs_norm]

/-- **The keys removed by the normal form of the hub lie below its first fresh key.** -/
theorem slHub_stub_lt : ∀ κ ∈ r.slHubStubKeys d, κ < (r.slHubS d).2 := by
  intro κ hκ
  rw [slHubStubKeys_eq] at hκ
  obtain ⟨A, B, hAB⟩ := slTreesWithHub_split r d (by unfold slIh; split <;> [exact h.ix_lt; exact h.iy_lt])
    (by unfold slIl; split <;> [exact h.iy_lt; exact h.ix_lt])
    (by unfold slIh slIl; split <;> [exact h.ix_ne; exact h.ix_ne.symm])
  refine (slPostTrees_keys hI h hcnt).2 κ (List.mem_flatMap.mpr ⟨r.slHubPre d, ?_, RTree.mem_deadCross_keys hκ⟩)
  show r.slHubPre d ∈ r.slTreesWithHub d (r.slHubPre d)
  rw [hAB]; simp

end Record

/-! ## The programs of the pipeline -/

section Prog

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

theorem slCloseItems_prog (i₀ : ℕ) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    ∃ more, (slCloseItems i₀ xs rf).1.program = rf.1.program ++ more
  | [], rf => ⟨[], by simp [slCloseItems]⟩
  | x :: xs, rf => by
    obtain ⟨m₁, h₁⟩ := slNearNode_extends_sl rf.1.program x.1 x.2
    obtain ⟨m₂, h₂⟩ := slCloseItems_prog i₀ xs (closeStep (i₀ + slLetters rf.1.program xs)
      (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))
    refine ⟨m₁ ++ m₂, ?_⟩
    show (slCloseItems i₀ xs _).1.program = _
    rw [h₂, (closeStep_facts (forms₀ := []) _ _ _ (fun _ h => by cases h)).2.2]
    show (slNearNode rf.1.program x.1 x.2).2 ++ m₂ = _
    rw [h₁, List.append_assoc]

theorem slStubCloses_prog : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    ∃ more, (slStubCloses l its rf).1.program = rf.1.program ++ more
  | [], _, rf => ⟨[], by simp [slStubCloses]⟩
  | (key, p, inv) :: rest, its, rf => by
    obtain ⟨m₁, h₁⟩ := slNearNode_extends_sl rf.1.program p inv
    obtain ⟨m₂, h₂⟩ := slStubCloses_prog rest (its.filter fun it => decide (it.key ≠ key))
      (closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))
    refine ⟨m₁ ++ m₂, ?_⟩
    show (slStubCloses rest _ _).1.program = _
    rw [h₂, (closeStep_facts (forms₀ := []) _ _ _ (fun _ h => by cases h)).2.2]
    show (slNearNode rf.1.program p inv).2 ++ m₂ = _
    rw [h₁, List.append_assoc]

theorem slRetire_prog (σ : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool))
    (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    ∃ more, (slRetire ops scale σ t t₀ N stubs V nX cf rf).1.program = rf.1.program ++ more := by
  rw [slRetire_eq]
  have E₂B : rf.1.Extends (slRetBox ops scale σ t t₀ N stubs V cf rf).1 :=
    slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _)
      (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ _ _)))
  obtain ⟨mV, hmV⟩ := slRegroupNodes_prog (slRetBox ops scale σ t t₀ N stubs V cf rf).1.program V
  have EBV := extends_program_sl (slRetBox ops scale σ t t₀ N stubs V cf rf).1 ⟨mV, hmV⟩
  have EJ := slJuxtStep_ext ops (slRetBox ops scale σ t t₀ N stubs V cf rf).2
    (({ (slRetBox ops scale σ t t₀ N stubs V cf rf).1 with
      program := (slRetNV ops scale σ t t₀ N stubs V cf rf).2 } : Record), rf.2)
  have ER := slRotItems_extends ops ((slRetNV ops scale σ t t₀ N stubs V cf rf).1.map fun q => (q, true))
    (slRetJ ops scale σ t t₀ N stubs V cf rf)
  obtain ⟨mc, hmc⟩ := slCloseItems_prog (slRetI₀ t₀ V nX rf)
    ((slRetNV ops scale σ t t₀ N stubs V cf rf).1.map fun q => (q, true))
    (slRotItems ops ((slRetNV ops scale σ t t₀ N stubs V cf rf).1.map fun q => (q, true))
      (slRetJ ops scale σ t t₀ N stubs V cf rf))
  obtain ⟨m, hm⟩ := (slExt_trans E₂B (slExt_trans EBV (slExt_trans EJ ER))).program
  exact ⟨m ++ mc, by rw [hmc, hm, List.append_assoc]⟩

/-- **The program of the merged content extends the program of the normal forms.** -/
theorem slCl_prog (r : Record) (d N : ℕ) :
    ∃ more, (r.slCl ops scale d N).1.program = r.slProgram d ++ more := by
  obtain ⟨m₂, h₂⟩ := (slRotItems_extends ops ((r.slA d).map r.slItemFlag)
    (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d))).program
  obtain ⟨m₁, h₁⟩ := (slRotItems_extends ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)).program
  obtain ⟨m₃, h₃⟩ := slRetire_prog ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
    (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)
  obtain ⟨m₄, h₄⟩ := (slRotItems_extends ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)).program
  obtain ⟨m₅, h₅⟩ := slStubCloses_prog (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N)
  refine ⟨m₁ ++ m₂ ++ m₃ ++ m₄ ++ m₅, ?_⟩
  show (slStubCloses _ _ (r.slRf₄ ops scale d N)).1.program = _
  rw [h₅, show (r.slRf₄ ops scale d N).1.program = _ from h₄, show (r.slRf₃ ops scale d N).1.program = _ from h₃,
    show (r.slRf₂ ops d).1.program = _ from h₂, h₁]
  simp [Record.slRf₀, List.append_assoc]

/-- **The program of the merged content extends the program after the normal form of the hub.** -/
theorem slCl_prog_hub (r : Record) (d N : ℕ) :
    ∃ more, (r.slCl ops scale d N).1.program = ((r.slHubPre d).norm (r.slHubS d)).2.1.1 ++ more := by
  obtain ⟨m, hm⟩ := slCl_prog ops scale r d N
  unfold Record.slHubPre Record.slHubS
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨m, hm⟩
  · obtain ⟨m', hm'⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
    simp only [ite_true]
    refine ⟨m' ++ m, ?_⟩
    rw [hm, show r.slProgram d = (r.slParts d).ny.2.1.1 from rfl,
      show (r.slParts d).ny = (r.slTy d).norm (r.slParts d).nx.2.1 from rfl, hm']
    have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
    rw [hnx, List.append_assoc]

end Prog

end SymPlGH.Paper.Section14Record
