module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubSteps

/-!
# The final digon: the nodes of the fresh crossings of the hub (Lemma 14.39(d))

At a record of the run in the final digon, the content left by the leaf and the box of the hub are nodes of their
records; the nodes of the fresh crossings of the hub (the nodes of the regrouping along the contour of `th₀`,
`slRegroupNodes_lt_sl`) lie in the program of the box and in the program of the record after the move; and each of
them is the port of a closing of the last retirement, which closes the block against its dual item by item through
these nodes (`slCloseItems_roots`), so it is reached from the expressions of the record after the move
(`slHubFacts_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The nodes of a regrouping lie in the program it writes**, for entries in the program. -/
theorem slRegroupNodes_lt_sl : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)), (∀ x ∈ cs, x.1 < ws.length) →
    ∀ q ∈ (slRegroupNodes ws cs).1, q < (slRegroupNodes ws cs).2.length
  | _, [], _, q, hq => by simp [slRegroupNodes] at hq
  | ws, x :: xs, h, q, hq => by
    obtain ⟨m₀, hm₀⟩ := slNearNode_grow ws x.1 x.2
    obtain ⟨m, hm⟩ := slRegroupNodes_grow (slNearNode ws x.1 x.2).2 xs
    have hx := h x List.mem_cons_self
    simp only [slRegroupNodes, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · rw [hm, List.length_append]
      have : (slNearNode ws x.1 x.2).1 < (slNearNode ws x.1 x.2).2.length := by
        unfold slNearNode; split
        · exact hx
        · simp
      omega
    · refine slRegroupNodes_lt_sl _ xs (fun y hy => ?_) q hq
      have := h y (List.mem_cons_of_mem _ hy)
      rw [hm₀, List.length_append]; omega

/-- **The closings of a block against its dual have the nodes of the block as ports**, keeping the old expressions. -/
theorem slCloseItems_roots (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    (∀ e ∈ rf.1.exprs, e ∈ (slCloseItems i₀ l rf).1.exprs) ∧
      ∀ x ∈ l, x.2 = true → ∃ e ∈ (slCloseItems i₀ l rf).1.exprs, x.1 ∈ e.portRoots
  | [], rf => ⟨fun _ h => h, fun _ h => by cases h⟩
  | x :: xs, rf => by
    obtain ⟨ih₁, ih₂⟩ := slCloseItems_roots i₀ xs (closeStep (i₀ + slLetters rf.1.program xs)
      (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))
    have hpush : ∀ e ∈ rf.1.exprs, e ∈ (closeStep (i₀ + slLetters rf.1.program xs)
        (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 },
          rf.2)).1.exprs := by
      intro e he
      unfold closeStep
      rw [Record.pushExprs_exprs]
      exact List.mem_append_left _ he
    refine ⟨fun e he => ih₁ e (hpush e he), fun y hy hy2 => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨.close rf.2.node (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program y.1 y.2).1,
        ih₁ _ ?_, ?_⟩
      · unfold closeStep
        rw [Record.pushExprs_exprs]
        simp
      · simp [ENode.portRoots, slNearNode, hy2]
    · exact ih₂ y hy hy2

section Nodes

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
/-- **The nodes of the record before the last retirement of the final digon** (see the head of the file). -/
theorem slHubFacts_nodes (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    {x : Input D} {r r' : Record} {d N N' : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length ∧
      (r.slBoxH ops scale d N N').2.node < (r.slBoxH ops scale d N N').1.exprs.length ∧
      (∀ x ∈ r.slPsH ops scale r' d N N', x.2 < (r.slNVH ops scale d N N').2.length) ∧
      (∀ x ∈ r.slPsH ops scale r' d N N', x.2 < r'.program.length) ∧
      ∀ x ∈ r.slPsH ops scale r' d N N', ∃ p₀ ∈ r'.exprs.flatMap ENode.portRoots, ProgReach r'.program p₀ x.2 := by
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, hbox, -, hc₀⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  have hmem : ∀ y ∈ r.slPsH ops scale r' d N N', y.2 ∈ (r.slNVH ops scale d N N').1 := fun y hy => by
    rw [← Record.slPsH_snd ops scale r r' d N N']; exact List.mem_map_of_mem hy
  have hVp : ∀ y ∈ r.slPsH ops scale r' d N N', y.2 < (r.slNVH ops scale d N N').2.length :=
    fun y hy => slRegroupNodes_lt_sl _ _ hc₀ _ (hmem y hy)
  obtain ⟨-, ⟨more, hmore⟩⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
    (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  refine ⟨hok.sound.1, hbox.sound.1, hVp, fun y hy => ?_, fun y hy => ?_⟩
  · have e : r'.program = (r.slNVH ops scale d N N').2 ++ more := by rw [hp']; exact hmore
    rw [e, List.length_append]; have := hVp y hy; omega
  · have hroots := (slCloseItems_roots (slRetI₀ (r.slTh₀ d) (r.slTh₀ d).contour 0 (r.slRf₃ ops scale d N))
      ((r.slNVH ops scale d N N').1.map fun q => (q, true))
      (slRotItems ops ((r.slNVH ops scale d N N').1.map fun q => (q, true))
        (slRetJ ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour none
          (r.slRf₃ ops scale d N)))).2 (y.2, true) (List.mem_map_of_mem (hmem y hy)) rfl
    obtain ⟨e, he, hr⟩ := hroots
    refine ⟨y.2, List.mem_flatMap.mpr ⟨e, ?_, hr⟩, .refl _⟩
    rw [he']
    exact he

end Nodes

end SymPlGH.Paper.Section14Record
