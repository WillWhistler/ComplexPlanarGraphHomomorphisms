module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearRuns
public import SymPlGH.Even.Direct.Bigon.BigonSideReplay

/-!
# The record clauses of the steps of the clearing

Lemma 14.7, Theorem 14.10 and Lemma 14.23. Reading a COPY node from
another leg is a run without slots or events (`rotateD_record`). A strip on the empty word is a run of one step without
events: its two junctions read the empty word, its ribbons carry the empty word (`insertRootD_record`). A bundling of a
chain carrying old words is a run of one step: its two junctions read the concatenated word of the crossings, their
ports read the `Y` ribbons of the chain and the two bundles, and its events write the bundles and auxiliary ribbons of
the slots of the step (`bundleChainD_record`, for the chain read from the root, `bundleRootD_record`, or from the
corner, `bundleCornerD_record`). A clearing through a COPY node is a run of one step of the same kind, its moved chain
in the slots of the step (`clearRootD_record`). A corner pass is a run of one step: its two junctions read the
concatenated word of the crossings of the passed leaves, their ports read the old ribbons of the leaves, their renamed
parts and the two bundles (`clearPassD_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The `Y` ribbons of a chain carrying old words carry old letters. -/
theorem chainYs_old {word : ℕ → Word} {letters : List ℕ} {lp : ℕ → ℕ × ℕ} {x prev : ℕ} {links : List StripLink}
    (cw : ChainWords word letters lp x prev links) : ∀ y ∈ chainYs links, ∀ a ∈ word y, a.1 ∈ letters := by
  intro y hy a ha
  obtain ⟨l, hl, hy'⟩ := List.mem_flatMap.mp hy
  obtain ⟨wl, ol, -⟩ := cw.2 l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
  rcases hy' with rfl | rfl
  · exact ol a ha
  · rw [wl] at ha; exact ol a ha

/-- The ports of the two junctions of a bundling are the `Y` ribbons of the chain and the two bundles. -/
theorem bundleJunctions_ports (m : Macro) (links : List StripLink) (B B' e₀ : ℕ) (nd : (links.map linkOuter).Nodup) :
    ∀ v ∈ bundleJunctions m links B B' e₀, ∀ p ∈ v.2, p.1 ∈ chainYs links ∨ p.1 = B ∨ p.1 = B' := by
  have outerY : ∀ l ∈ links, linkOuter l ∈ chainYs links := fun l hl => by
    refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
    rcases linkOuter_mem l with h | h <;> rw [h] <;> simp
  have innerY : ∀ l ∈ links, linkInner l ∈ chainYs links := fun l hl => by
    refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
    rcases linkInner_mem l with h | h <;> rw [h] <;> simp
  intro v hv p hp
  simp only [bundleJunctions, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      exact Or.inl (outerY l hl)
  · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      left
      show chainPartner links (linkOuter l) ∈ chainYs links
      rw [chainPartner_outer links nd l hl]
      exact innerY l hl
    · exact Or.inr (Or.inl rfl)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Reading a COPY node from another leg is a run without slots or events.** -/
theorem rotateD_record (M : LiveMap) (D : ClearData) (hW : D.Written T M) {v : ℕ} (hv : v ∈ M.vertexReps)
    (l' : List ℕ) (rot : (D.legs v).IsRotated l') (ws : WordProgram) (e₀ b k : ℕ) :
    T.StepsRecord ws e₀ b k k D (T.rotateD D v l') [] := by
  obtain ⟨-, -, names, words, prog, -⟩ := T.rotateCopy_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hv l' rot
  have hn := WrittenData.copy_layout T hW hv
  have sub : [copyNode T.L (D.legs v)].Subperm D.m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have inD : ∀ e ∈ (T.permCopy D.m (D.legs v) l').2.1.map Prod.fst, e ∈ D.m.2.1.map Prod.fst := fun e he => by
    rwa [names] at he
  have based : T.OldBased D.m → T.OldBased (T.permCopy D.m (D.legs v) l') := by
    intro h e he hold
    rw [words e] at hold ⊢
    exact h e (inD e he) hold
  exact
    { kept := fun e he => Or.inl ⟨inD e he, words e⟩
      olds := ⟨[], by simp [rotateD], fun _ hv => absurd hv List.not_mem_nil⟩
      prog := ⟨[], by rw [List.append_nil]; exact prog, fun _ h => absurd h List.not_mem_nil⟩
      opposite := fun opp => T.oldOpposite_permCopy D.m opp (D.legs v) l' sub fun x hx => rot.perm.subset hx
      based := based
      wf := wiringWellFormed_nil
      names := fun _ hev => absurd hev List.not_mem_nil
      outputs := fun _ hev => absurd hev List.not_mem_nil
      replay := fun L rep fresh => ⟨T.replaysOn_permCopy D.m (D.legs v) l' rep, fresh⟩ }

/-- **A strip on the empty word is a run of one step without events** (Section 14). -/
theorem insertRootD_record (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (others : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: others) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m)
    (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) (ws : WordProgram) :
    T.StepsRecord ws e₀ b kk (kk + 1) D (T.insertRootD M D i others b kk e₀) [] := by
  have new : ∀ e ∈ [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2], e ∉ D.m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact slots.fresh _
  have nd : [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, by simp⟩⟩ <;> have := (sweepName_injective b e).2 <;> omega
  obtain ⟨-, -, keep, names, wra', wy, wy', prog⟩ := T.insertRoot_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi others hl (sweepName b kk 0)
    (sweepName b kk 1) (sweepName b kk 2) e₀ new nd empty helen
  have vi : M.vertex i ∈ M.vertexReps := hW.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  have hn := WrittenData.copy_layout T hW vi
  rw [hl] at hn
  have sub : [copyNode T.L (D.root i :: others)].Subperm D.m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have wra : macroWord D.m (D.root i) = [(T.L.strand (M.shore i),false)] :=
    (hW.chains i hi).1 _ (head_mem_linkLegs _ _)
  have based : T.OldBased D.m → T.OldBased (T.insertStrip D.m (M.shore i) (D.root i) (sweepName b kk 0)
      (sweepName b kk 1) (sweepName b kk 2) e₀ others) := by
    intro h e he hold
    rcases names e he with hm | hm
    · rw [(keep e hm).2] at hold ⊢
      exact h e hm hold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · rw [wra'] at hold
        exact absurd (hold _ (List.mem_singleton_self _)) (T.strand_notOld _)
      · rw [wy]; exact rfl
      · rw [wy']; exact rfl
  refine
    { kept := fun e he => ?_
      olds := ⟨stripJ e₀ (sweepName b kk 1) (sweepName b kk 2), rfl, fun v hv => ?_⟩
      prog := ⟨[], by rw [List.append_nil]; exact prog, fun _ h => absurd h List.not_mem_nil⟩
      opposite := fun opp => T.oldOpposite_insertStrip D.m opp (M.shore i) (D.root i) _ _ _ e₀ others sub
        ⟨_, by rw [wra']; exact List.mem_singleton_self _, T.strand_notOld _⟩
      based := based
      wf := wiringWellFormed_nil
      names := fun _ hev => absurd hev List.not_mem_nil
      outputs := fun _ hev => absurd hev List.not_mem_nil
      replay := fun L rep fresh => ⟨T.replaysOn_insertStrip D.m hW.wf (M.shore i) (D.root i) _ _ _ e₀ others _ hn
        wra new nd empty helen rep (fresh kk 1 le_rfl) (fresh kk 2 le_rfl), fun k j hk => fresh k j (by omega)⟩ }
  · rcases names e he with h | h
    · exact Or.inl ⟨h, (keep e h).2⟩
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨kk, 0, le_rfl, by omega, rfl⟩
      · exact ⟨kk, 1, le_rfl, by omega, rfl⟩
      · exact ⟨kk, 2, le_rfl, by omega, rfl⟩
  · have lt : e₀ < (T.insertRootD M D i others b kk e₀).m.1.length := by
      show e₀ < (T.insertStrip D.m (M.shore i) (D.root i) _ _ _ e₀ others).1.length
      rw [prog]; exact helen
    have em : (T.insertRootD M D i others b kk e₀).m.1.word e₀ = [] := by
      show (T.insertStrip D.m (M.shore i) (D.root i) _ _ _ e₀ others).1.word e₀ = []
      rw [prog]; exact empty
    simp only [stripJ, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · refine ⟨T.oldJunction_empty e₀ _ _ rfl lt em, fun p hp x hx => ?_⟩
      simp only [bundleNode, List.reverse_nil, List.map_nil, List.mem_singleton] at hp
      subst hp
      have : x ∈ macroWord (T.insertStrip D.m (M.shore i) (D.root i) (sweepName b kk 0) (sweepName b kk 1)
          (sweepName b kk 2) e₀ others) (sweepName b kk 2) := hx
      rw [wy'] at this
      exact absurd this List.not_mem_nil
    · refine ⟨T.oldJunction_empty e₀ _ _ rfl lt em, fun p hp x hx => ?_⟩
      simp only [unbundleNode, List.map_nil, List.nil_append, List.mem_singleton] at hp
      subst hp
      have : x ∈ macroWord (T.insertStrip D.m (M.shore i) (D.root i) (sweepName b kk 0) (sweepName b kk 1)
          (sweepName b kk 2) e₀ others) (sweepName b kk 1) := hx
      rw [wy] at this
      exact absurd this List.not_mem_nil

set_option maxHeartbeats 800000 in
/-- **A bundling of a chain carrying old words is a run of one step** (Section 14). -/
theorem bundleChainD_record (M : LiveMap) (D D' : ClearData) (hW : D.Written T M) (hW' : D'.Written T M)
    (s : Bool) (root : ℕ) (links : List StripLink) (b kk e₀ : ℕ)
    (hm : D'.m = T.bundleChainStep D.m s root links (sweepName b kk 3) (sweepName b kk 4) e₀)
    (hold : D'.old = D.old ++ bundleJunctions D.m links (sweepName b kk 3) (sweepName b kk 4) e₀)
    (cw : ChainWords (macroWord D.m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (ysIn : ∀ y ∈ chainYs links, y ∈ D.m.2.1.map Prod.fst) (ndY : (chainYs links).Nodup)
    (sub : (linkNodes (T.strip s) root links).Subperm D.m.2.2) (slots : SlotsBelow b kk D.m)
    (helen : e₀ < D.m.1.length) (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    T.StepsRecord ws e₀ b kk (kk + 1) D D' (bundleEventsD D.m links b kk) := by
  set B := sweepName b kk 3 with hB
  set B' := sweepName b kk 4 with hB'
  have h := NamesOK.of_wellFormed hW.wf
  have pos : 0 < D.m.1.length := by omega
  have BNew : B ∉ D.m.2.1.map Prod.fst := slots.fresh 3
  have B'New : B' ∉ D.m.2.1.map Prod.fst := slots.fresh 4
  have BB' : B ≠ B' := fun e => by have := (sweepName_injective b e).2; omega
  have inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ D.m.2.1.map Prod.fst := fun e he =>
    ysIn e (chainCross_ys links e he)
  have oldCross := chainCross_old cw
  have ndOuter := outer_nodup links ndY
  obtain ⟨-, words⟩ := T.bundleChainStep_words D.m h s root links B B' e₀ inCross BNew B'New BB'
  rw [← hm] at words
  have hle : ws.length ≤ D.m.1.length := by
    obtain ⟨more, hmore⟩ := pre
    rw [hmore, List.length_append]; omega
  -- the words at the ports of the junctions
  have portOld : ∀ y, (y ∈ chainYs links ∨ y = B ∨ y = B') → y ∈ D'.m.2.1.map Prod.fst →
      ∀ x ∈ macroWord D'.m y, x.1 ∈ T.oldLetters := by
    intro y hy hy' x hx
    rcases words y hy' with ⟨hm', hw⟩ | ⟨hb, hw⟩
    · rcases hy with hy | rfl | rfl
      · rw [hw] at hx; exact chainYs_old cw y hy x hx
      · exact absurd hm' BNew
      · exact absurd hm' B'New
    · rw [hw] at hx; exact crossWord_old _ _ _ oldCross x hx
  have kept : ∀ e ∈ D'.m.2.1.map Prod.fst, (e ∈ D.m.2.1.map Prod.fst ∧ macroWord D'.m e = macroWord D.m e) ∨
      ∃ k j, kk ≤ k ∧ k < kk + 1 ∧ e = sweepName b k j := by
    intro e he
    rcases words e he with h | ⟨hb, -⟩
    · exact Or.inl h
    · right
      rcases hb with rfl | rfl
      · exact ⟨kk, 3, le_rfl, by omega, rfl⟩
      · exact ⟨kk, 4, le_rfl, by omega, rfl⟩
  have junc : ∀ v ∈ bundleJunctions D.m links B B' e₀, T.OldJunction e₀ D'.m v := by
    intro v hv
    have hr : v.1 = .inr (junctionRecipe e₀ (D.m.crossAt (chainCross links))) := by
      simp only [bundleJunctions, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    refine ⟨_, hr, by rw [hm]; exact D.m.crossAt_lt _, fun a ha => ?_⟩
    rw [hm] at ha
    change a ∈ (D.m.withCross (chainCross links)).1.word (D.m.crossAt (chainCross links)) at ha
    rw [word_crossAt_pos D.m h pos] at ha
    exact crossWord_old _ _ _ oldCross a ha
  have ports : ∀ v ∈ bundleJunctions D.m links B B' e₀, ∀ p ∈ v.2, ∀ x ∈ macroWord D'.m p.1,
      x.1 ∈ T.oldLetters := by
    intro v hv p hp x hx
    have vIn : v ∈ D'.m.2.2 := hW'.nodes.symm.subset (List.mem_append_right _
      (by rw [hold]; exact List.mem_append_right _ hv))
    exact portOld p.1 (bundleJunctions_ports D.m links B B' e₀ ndOuter v hv p hp) (hW'.wf.ports v vIn p hp) x hx
  have based : T.OldBased D.m → T.OldBased D'.m := by
    intro hb e he hold
    rcases words e he with ⟨hm', hw⟩ | ⟨-, hw⟩
    · rw [hw] at hold ⊢
      exact hb e hm' hold
    · rw [hw]
      exact pathChain_crossWord _ _ _ fun x hx => hb x (inCross x hx) (oldCross x hx)
  have ev := bundleEvents_oneStep D.m links b kk fun p hp => slots p.1 (inCross p.1 (List.mem_map_of_mem hp))
  have replay : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters D.m L → (∀ k j, kk ≤ k → L (sweepName b k j) = []) →
      ReplaysOn T.oldLetters D'.m (replayRecord L (bundleEventsD D.m links b kk)) ∧
      ∀ k j, kk + 1 ≤ k → replayRecord L (bundleEventsD D.m links b kk) (sweepName b k j) = [] := by
    intro L rep fresh
    have ne : ∀ k j, kk + 1 ≤ k → ∀ j', sweepName b k j ≠ sweepName b kk j' := fun k j hk j' e => by
      have := (sweepName_injective b e).1; omega
    obtain ⟨r, off⟩ := T.replaysOn_bundleChainStep D.m h s root links B B' e₀ inCross BNew B'New BB' oldCross
      (fun j => sweepName b kk (5 + j)) (fun a c e => by have := (sweepName_injective b e).2; omega) L rep
      (fun j => fresh kk _ le_rfl) (fresh kk 3 le_rfl) (fresh kk 4 le_rfl)
      (fun j => ⟨slots.fresh _, fun e => by have := (sweepName_injective b e).2; omega,
        fun e => by have := (sweepName_injective b e).2; omega⟩)
    rw [← hm] at r
    refine ⟨r, fun k j hk => ?_⟩
    show replayRecord L (clearEvents (fun e => (macroWord D.m e).length) (fun j => sweepName b kk (5 + j)) links []
      B B') (sweepName b k j) = []
    rw [off _ (ne k j hk 3) (ne k j hk 4) (fun j' => ne k j hk _)]
    exact fresh k j (by omega)
  exact
    { kept := kept
      olds := ⟨bundleJunctions D.m links B B' e₀, hold, fun v hv => ⟨junc v hv, ports v hv⟩⟩
      prog := ⟨crossNodes D.m.address D.m.1.length (chainCross links), by rw [hm]; rfl, fun n hn =>
        crossNodes_letters ws T.LetterOK D.m.address (chainCross links)
          (fun e he => T.refLetters_of_old pre (oldCross e he)) D.m.1.length hle n hn⟩
      opposite := fun opp => by
        rw [hm]; exact T.oldOpposite_bundleChainStep D.m h opp s root links B B' e₀ sub ndOuter
      based := based
      wf := ev.1
      names := ev.2.1
      outputs := ev.2.2
      replay := replay }

/-- **A bundling from the root is a run of one step.** -/
theorem bundleRootD_record (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    T.StepsRecord ws e₀ b kk (kk + 1) D (T.bundleRootD M D i b kk e₀) (bundleEventsD D.m (D.stem i) b kk) := by
  have BNew := slots.fresh 3
  have B'New := slots.fresh 4
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨-, W', -⟩ := T.bundleRoot_written M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old
    D.root D.stem D.fringe hW hi ne _ _ e₀ BNew B'New BB' empty helen
  exact T.bundleChainD_record M D (T.bundleRootD M D i b kk e₀) hW W' (M.shore i) (D.root i) (D.stem i) b kk e₀ rfl rfl
    (hW.chains i hi)
    (fun y hy => (hW.stem_in hi).1 y (List.mem_append_right _ hy)) (hW.stemYs i hi)
    ((List.sublist_append_left _ _).subperm.trans (hW.bundleLayout hi).symm.subperm) slots helen ws pre

/-- **A bundling from the corner is a run of one step.** -/
theorem bundleCornerD_record (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    T.StepsRecord ws e₀ b kk (kk + 1) D (T.bundleCornerD M D i b kk e₀)
      (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) := by
  have BNew := slots.fresh 3
  have B'New := slots.fresh 4
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨-, W', -⟩ := T.bundleCorner_written M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old
    D.root D.stem D.fringe hW hi ne _ _ e₀ BNew B'New BB' empty helen
  have hend : linkEnd (D.root i) (D.stem i) = legName (M.name i) := hW.ends i hi
  have cw := revLinks_chainWords (hW.chains i hi)
  rw [hend] at cw
  have ysRev := revLinks_ys (D.root i) (D.stem i)
  have nodesRev := (linkNodes_revLinks (T.strip (M.shore i)) (D.root i) (D.stem i)).1
  rw [hend] at nodesRev
  have sub : (linkNodes (T.strip (M.shore i)) (legName (M.name i)) (revLinks (D.root i) (D.stem i))).Subperm
      D.m.2.2 := by
    rw [nodesRev]
    exact (List.reverse_perm _).subperm.trans
      ((List.sublist_append_left _ _).subperm.trans (hW.bundleLayout hi).symm.subperm)
  exact T.bundleChainD_record M D (T.bundleCornerD M D i b kk e₀) hW W' (M.shore i) (legName (M.name i))
    (revLinks (D.root i) (D.stem i)) b kk e₀ rfl rfl cw (fun y hy => (hW.stem_in hi).1 y (List.mem_append_right _
        (ysRev.subset hy)))
    (ysRev.nodup_iff.mpr (hW.stemYs i hi)) sub slots helen ws pre

set_option maxHeartbeats 1600000 in
/-- **A clearing through a COPY node is a run of one step** (Section 14): its two junctions read the
concatenated word of the crossings of the cleared stem, their ports read the `Y` ribbons of the stem and the two
bundles, and its events write the moved chain and the auxiliary ribbons in the slots of the step. -/
theorem clearRootD_record (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ds : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: ds.map D.root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (dsne : ds ≠ [])
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    T.StepsRecord ws e₀ b kk (kk + 1) D (T.clearRootD M D i ds b kk e₀)
      (clearStepEvents D.m b kk (ds.map D.root) (D.stem i)) := by
  by_cases hs : D.stem i = []
  · have e : T.clearRootD M D i ds b kk e₀ = D := by simp [clearRootD, hs]
    have ev : clearStepEvents D.m b kk (ds.map D.root) (D.stem i) = [] := by simp [clearStepEvents, hs]
    rw [e, ev]
    exact StepsRecord.widen T (StepsRecord.refl T ws e₀ b kk D) le_rfl (Nat.le_succ kk)
  set ts := clearChain b kk (ds.map D.root) 0 with hts
  have dmne : ds.map D.root ≠ [] := by simpa using dsne
  have sc := stepChain_clearChain b kk (ds.map D.root) dmne
  obtain ⟨tsne, tsFst, outNe, apartB, ndts, tsNames, jo, hjo⟩ := clearChain_props b kk (ds.map D.root) dmne
  have BNew := slots.fresh 0
  have B'New : chainOut (sweepName b kk 0) ts ∉ D.m.2.1.map Prod.fst := by rw [hjo]; exact slots.fresh jo
  have tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ D.m.2.1.map Prod.fst ∧ x ≠ sweepName b kk 0 ∧
      x ≠ chainOut (sweepName b kk 0) ts := by
    intro x hx
    obtain ⟨j, hj⟩ := tsNames x hx
    exact ⟨by rw [hj]; exact slots.fresh j, (apartB x hx).1, (apartB x hx).2⟩
  obtain ⟨-, W', -, -, words, -, -, X, hn, nd, wO⟩ := T.clearRoot_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi ds hl hds hs ts tsne tsFst
    (sweepName b kk 0) _ e₀ rfl BNew B'New (Ne.symm outNe) tsFresh ndts empty helen
  set m' := T.clearOpt D.m (M.shore i) (D.root i) (D.stem i) ts (sweepName b kk 0) (chainOut (sweepName b kk 0) ts) e₀
    with hm'
  have h := NamesOK.of_wellFormed hW.wf
  have pos : 0 < D.m.1.length := by omega
  have cw := hW.chains i hi
  have oldCross := chainCross_old cw
  have ndOuter := outer_nodup (D.stem i) (hW.stemYs i hi)
  have ysIn : ∀ y ∈ chainYs (D.stem i), y ∈ D.m.2.1.map Prod.fst := fun y hy =>
    (hW.stem_in hi).1 y (List.mem_append_right _ hy)
  have prog : m'.1 = (D.m.withCross (chainCross (D.stem i))).1 :=
    T.clearOpt_prog D.m (M.shore i) (D.root i) (D.stem i) ts _ _ e₀ hs
  -- the ribbons after the step: kept with their words, or in the slots of the step
  have kept : ∀ e ∈ m'.2.1.map Prod.fst, (e ∈ D.m.2.1.map Prod.fst ∧ macroWord m' e = macroWord D.m e) ∨
      ∃ k j, kk ≤ k ∧ k < kk + 1 ∧ e = sweepName b k j := by
    intro e he
    rcases words e he with hk | ⟨-, hb, -⟩ | ⟨-, hb, -⟩
    · exact Or.inl hk
    · right
      rcases hb with rfl | rfl | hb
      · exact ⟨kk, 0, le_rfl, by omega, rfl⟩
      · exact ⟨kk, jo, le_rfl, by omega, hjo⟩
      · obtain ⟨j, hj⟩ := tsNames e (List.mem_append_right _ hb)
        exact ⟨kk, j, le_rfl, by omega, hj⟩
    · obtain ⟨j, hj⟩ := tsNames e (List.mem_append_left _ hb)
      exact Or.inr ⟨kk, j, le_rfl, by omega, hj⟩
  -- the two junctions read the concatenated word of the crossings, of old letters
  have junc : ∀ v ∈ bundleJunctions D.m (D.stem i) (sweepName b kk 0) (chainOut (sweepName b kk 0) ts) e₀,
      T.OldJunction e₀ m' v := by
    intro v hv
    have hr : v.1 = .inr (junctionRecipe e₀ (D.m.crossAt (chainCross (D.stem i)))) := by
      simp only [bundleJunctions, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    refine ⟨_, hr, by rw [prog]; exact D.m.crossAt_lt _, fun a ha => ?_⟩
    rw [prog, word_crossAt_pos D.m h pos] at ha
    exact crossWord_old _ _ _ oldCross a ha
  have ports : ∀ v ∈ bundleJunctions D.m (D.stem i) (sweepName b kk 0) (chainOut (sweepName b kk 0) ts) e₀,
      ∀ p ∈ v.2, ∀ x ∈ macroWord m' p.1, x.1 ∈ T.oldLetters := by
    intro v hv p hp x hx
    have vIn : v ∈ m'.2.2 := W'.nodes.symm.subset (List.mem_append_right _ (List.mem_append_right _ hv))
    have hy := bundleJunctions_ports D.m (D.stem i) _ _ e₀ ndOuter v hv p hp
    rcases words p.1 (W'.wf.ports v vIn p hp) with ⟨hm, hw⟩ | ⟨-, -, hw⟩ | ⟨-, hb, -⟩
    · rw [hw] at hx
      rcases hy with hy | hy | hy
      · exact chainYs_old cw p.1 hy x hx
      · exact (BNew (hy ▸ hm)).elim
      · exact (B'New (hy ▸ hm)).elim
    · rw [hw] at hx
      exact crossWord_old _ _ _ oldCross x hx
    · exfalso
      have fr := tsFresh p.1 (List.mem_append_left _ hb)
      rcases hy with hy | hy | hy
      · exact fr.1 (ysIn p.1 hy)
      · exact fr.2.1 hy
      · exact fr.2.2 hy
  -- the events of the step
  have cross : ∀ p ∈ chainCross (D.stem i), p.1 < b ∨ ∃ k' j, k' < kk ∧ p.1 = sweepName b k' j := fun p hp =>
    slots p.1 (ysIn p.1 (chainCross_ys (D.stem i) p.1 (List.mem_map_of_mem hp)))
  have replay : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters D.m L → (∀ k j, kk ≤ k → L (sweepName b k j) = []) →
      ReplaysOn T.oldLetters m' (replayRecord L (clearStepEvents D.m b kk (ds.map D.root) (D.stem i))) ∧
      ∀ k j, kk + 1 ≤ k →
        replayRecord L (clearStepEvents D.m b kk (ds.map D.root) (D.stem i)) (sweepName b k j) = [] := by
    intro L rep fresh
    have ev : clearStepEvents D.m b kk (ds.map D.root) (D.stem i) = clearEvents (fun e => (macroWord D.m e).length)
        (clearAux b kk (ds.map D.root)) (D.stem i) ts (sweepName b kk 0) (chainOut (sweepName b kk 0) ts) :=
      ite_eq_right hs
    rw [ev]
    obtain ⟨r, off⟩ := T.clearChainGen_replays D.m hW.wf (M.shore i) (D.root i) (ds.map D.root) (D.stem i) X b kk
      e₀ hs ts sc hn nd cw slots (clearAux b kk (ds.map D.root)) (clearAux_injective b kk _) (fun j => ⟨_, rfl⟩)
      (clearAux_apart_chain b kk _) L rep (fun j => fresh kk j le_rfl)
    exact ⟨r, fun k j hk => (off _ fun j' e => by have := (sweepName_injective b e).1; omega).trans
      (fresh k j (by omega))⟩
  have based : T.OldBased D.m → T.OldBased m' := by
    intro hb e he hold
    rcases words e he with ⟨hm, hw⟩ | ⟨-, -, hw⟩ | ⟨-, -, hw⟩
    · have hw' : macroWord m' e = macroWord D.m e := hw
      rw [hw'] at hold ⊢
      exact hb e hm hold
    · have hw' : macroWord m' e = crossWord (macroWord D.m) (chainCross (D.stem i)) := hw
      rw [hw']
      exact pathChain_crossWord _ _ _ fun x hx => hb x (ysIn x (chainCross_ys _ x hx)) (oldCross x hx)
    · have hw' : macroWord m' e = macroWord D.m (D.root i) := hw
      rw [hw', cw.1 _ (head_mem_linkLegs _ _)] at hold
      exact absurd (hold _ (List.mem_singleton_self _)) (T.strand_notOld _)
  have oS := T.oldSteps_clearOpt ws D.m pre h pos (M.shore i) (D.root i) (D.stem i) ts (sweepName b kk 0)
    (chainOut (sweepName b kk 0) ts) e₀ oldCross
  simp only [clearRootD, hs, ↓reduceIte]
  exact
    { kept := kept
      olds := ⟨_, rfl, fun v hv => ⟨junc v hv, ports v hv⟩⟩
      prog := oS.2
      opposite := fun opp => T.clearChainGen_opposite D.m hW.wf (M.shore i) (D.root i) (ds.map D.root) (D.stem i) X
        b kk e₀ ts sc hn nd cw wO slots empty helen opp
      based := based
      wf := clearStepEvents_wf D.m b kk _ _ dmne cross
      names := clearStepEvents_names D.m b kk _ _ dmne cross
      outputs := clearStepEvents_outputs D.m b kk _ _ dmne
      replay := replay }

set_option maxHeartbeats 1600000 in
/-- **A corner pass is a run of one step** (Section 14): its two junctions read the concatenated word
of the crossings of the passed leaves, their ports read the old ribbons of the leaves, their renamed parts and the two
bundles, and its events write the slots of the step. -/
theorem clearPassD_record (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    T.StepsRecord ws e₀ b kk (kk + 1) D (T.clearPassD M D i b kk e₀) (passEventsD D i b kk) := by
  by_cases hfs : D.fringe i = []
  · have e : T.clearPassD M D i b kk e₀ = D := by simp [clearPassD, hfs]
    have ev : passEventsD D i b kk = [] := by simp [passEventsD, hfs]
    rw [e, ev]
    exact StepsRecord.widen T (StepsRecord.refl T ws e₀ b kk D) le_rfl (Nat.le_succ kk)
  simp only [clearPassD, passEventsD, hfs, ↓reduceIte]
  set olds := (D.fringe i).flatMap leafOld with holds
  set σ := passName b kk 3 olds with hσ
  have ndOlds : olds.Nodup := (List.nodup_flatMap.mp hW.leafOlds).1 i hi
  obtain ⟨freshNew, ndFresh⟩ := passFresh_slots slots ndOlds
  obtain ⟨-, W', words, -, -, -, progEq, opp, replay, -⟩ := T.passCorner_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi hfs σ (sweepName b kk 0)
    (sweepName b kk 1) (sweepName b kk 2) e₀ freshNew ndFresh empty helen
  set ξ := pathCrossings (D.fringe i) with hξ
  set m' := (T.passOpt D.m (M.shore i) σ (D.fringe i) (legName (M.name i)) (D.hostIn i) (D.hostIn (M.face i))
    (hostName (M.name i)) (sweepName b kk 0) (sweepName b kk 1) (sweepName b kk 2) e₀).rename
    (passSwap (sweepName b kk 0) (legName (M.name i)) (hostName (M.name i)) (D.hostIn (M.face i))) with hm'
  have inj : ∀ {a c d e : ℕ}, sweepName b a c = sweepName b d e → a = d ∧ c = e := fun h => sweepName_injective b h
  have h := NamesOK.of_wellFormed hW.wf
  have pos : 0 < D.m.1.length := by omega
  have oldOld := hW.leafOld_old hi
  have oldsIn : ∀ e ∈ olds, e ∈ D.m.2.1.map Prod.fst := (hW.passSep hi).2.2.2.2.2.1
  have crossMem : ∀ q ∈ ξ, q.1 ∈ olds := fun q hq => (pathCrossings_perm _).subset (List.mem_map_of_mem hq)
  have oldCross : ∀ e ∈ ξ.map Prod.fst, ∀ x ∈ macroWord D.m e, x.1 ∈ T.oldLetters := fun e he =>
    oldOld e ((pathCrossings_perm _).subset he)
  have σlt : ∀ e ∈ olds, olds.idxOf e < olds.length := fun e he => List.idxOf_lt_length_of_mem he
  have prog_w : m'.1 = (D.m.withCross ξ).1 := progEq
  -- the ribbons after the step: kept with their words, or in the slots of the step
  have kept : ∀ e ∈ m'.2.1.map Prod.fst, (e ∈ D.m.2.1.map Prod.fst ∧ macroWord m' e = macroWord D.m e) ∨
      ∃ k j, kk ≤ k ∧ k < kk + 1 ∧ e = sweepName b k j := by
    intro e he
    rcases words e he with hk | ⟨e', -, rfl, -⟩ | ⟨rfl, -⟩ | ⟨hb, -⟩
    · exact Or.inl hk
    · exact Or.inr ⟨kk, 3 + olds.idxOf e', le_rfl, by omega, rfl⟩
    · exact Or.inr ⟨kk, 0, le_rfl, by omega, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨kk, 1, le_rfl, by omega, rfl⟩
      · exact Or.inr ⟨kk, 2, le_rfl, by omega, rfl⟩
  -- the two junctions read the concatenated word of the crossings, of old letters
  have junc : ∀ v ∈ [bundleNode e₀ (D.m.crossAt ξ) (sweepName b kk 2) ξ,
      unbundleNode e₀ (D.m.crossAt ξ) (sweepName b kk 1) σ ξ], T.OldJunction e₀ m' v := by
    intro v hv
    have hr : v.1 = .inr (junctionRecipe e₀ (D.m.crossAt ξ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    refine ⟨_, hr, by rw [prog_w]; exact D.m.crossAt_lt ξ, fun a ha => ?_⟩
    rw [prog_w, word_crossAt_pos D.m h pos] at ha
    exact crossWord_old _ _ _ oldCross a ha
  have portOld : ∀ y, (y = sweepName b kk 1 ∨ y = sweepName b kk 2 ∨ y ∈ olds ∨ ∃ e ∈ olds, y = σ e) →
      y ∈ m'.2.1.map Prod.fst → ∀ x ∈ macroWord m' y, x.1 ∈ T.oldLetters := by
    intro y hy hin x hx
    rcases words y hin with ⟨hm, hw⟩ | ⟨e', he', -, hw⟩ | ⟨hg, -⟩ | ⟨-, hw⟩
    · rw [hw] at hx
      rcases hy with rfl | rfl | hy | ⟨e, he, rfl⟩
      · exact (freshNew _ (by simp) hm).elim
      · exact (freshNew _ (by simp) hm).elim
      · exact oldOld _ hy x hx
      · exact (freshNew _ (List.mem_append_left _ (List.mem_map_of_mem he)) hm).elim
    · rw [hw] at hx
      exact oldOld e' he' x hx
    · exfalso
      rcases hy with rfl | rfl | hy | ⟨e, he, rfl⟩
      · have := (inj hg).2; omega
      · have := (inj hg).2; omega
      · exact freshNew (sweepName b kk 0) (by simp) (hg ▸ oldsIn y hy)
      · have := (inj hg).2; omega
    · rw [hw] at hx
      exact crossWord_old _ _ _ oldCross x hx
  have ports : ∀ v ∈ [bundleNode e₀ (D.m.crossAt ξ) (sweepName b kk 2) ξ,
      unbundleNode e₀ (D.m.crossAt ξ) (sweepName b kk 1) σ ξ], ∀ p ∈ v.2, ∀ x ∈ macroWord m' p.1,
      x.1 ∈ T.oldLetters := by
    intro v hv p hp
    have vIn : v ∈ m'.2.2 := W'.nodes.symm.subset (List.mem_append_right _ (List.mem_append_right _ hv))
    refine portOld p.1 ?_ (W'.wf.ports v vIn p hp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (crossMem q hq)))
    · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨q.1, crossMem q hq, rfl⟩))
      · exact Or.inl rfl
  have based : T.OldBased D.m → T.OldBased m' := by
    intro hb e he hold
    rcases words e he with ⟨hm, hw⟩ | ⟨e', he', -, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩
    · have hw' : macroWord m' e = macroWord D.m e := hw
      rw [hw'] at hold ⊢
      exact hb e hm hold
    · have hw' : macroWord m' e = macroWord D.m e' := hw
      rw [hw'] at hold ⊢
      exact hb e' (oldsIn e' he') hold
    · have hw' : macroWord m' e = macroWord D.m (legName (M.name i)) := hw
      rw [hw', hW.legWord T hi] at hold
      exact absurd (hold _ (List.mem_singleton_self _)) (T.strand_notOld _)
    · have hw' : macroWord m' e = crossWord (macroWord D.m) ξ := hw
      rw [hw']
      exact pathChain_crossWord _ _ _ fun x hx => hb x (oldsIn x ((pathCrossings_perm _).subset hx)) (oldCross x hx)
  -- the events of the step
  have hle : ws.length ≤ D.m.1.length := by
    obtain ⟨more, hmore⟩ := pre
    rw [hmore, List.length_append]; omega
  have ev := passEvents_oneStep (fun e => (macroWord D.m e).length) b kk (D.fringe i) ndOlds
    (fun e he => slots e (oldsIn e he))
  have rep' : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters D.m L → (∀ k j, kk ≤ k → L (sweepName b k j) = []) →
      ReplaysOn T.oldLetters m' (replayRecord L (passEvents (fun e => (macroWord D.m e).length)
        (fun j => sweepName b kk (3 + olds.length + j)) σ (D.fringe i) (sweepName b kk 1) (sweepName b kk 2))) ∧
      ∀ k j, kk + 1 ≤ k → replayRecord L (passEvents (fun e => (macroWord D.m e).length)
        (fun j => sweepName b kk (3 + olds.length + j)) σ (D.fringe i) (sweepName b kk 1) (sweepName b kk 2))
          (sweepName b k j) = [] := by
    intro L rep fresh
    obtain ⟨r, off⟩ := replay (fun j => sweepName b kk (3 + olds.length + j))
      (fun a c e => by have := (inj e).2; omega) L rep (fun j => fresh kk _ le_rfl) (fresh kk 1 le_rfl)
      (fresh kk 2 le_rfl) (fun e _ => fresh kk (3 + olds.idxOf e) le_rfl)
      (fun j => ⟨slots.fresh _, fun e => by have := (inj e).2; omega, fun e => by have := (inj e).2; omega,
        fun e he h => by have := (inj h).2; have := σlt e he; omega⟩)
    refine ⟨r, fun k j hk => ?_⟩
    have ne : ∀ j', sweepName b k j ≠ sweepName b kk j' := fun j' e => by have := (inj e).1; omega
    have notσ : sweepName b k j ∉ olds.map σ := fun hσ' => by
      obtain ⟨e, -, h'⟩ := List.mem_map.mp hσ'
      exact ne _ h'.symm
    exact (off _ (ne 1) (ne 2) notσ fun j' h' => ne _ h').trans (fresh k j (by omega))
  exact
    { kept := kept
      olds := ⟨_, rfl, fun v hv => ⟨junc v hv, ports v hv⟩⟩
      prog := ⟨_, progEq, fun n hn => crossNodes_letters ws T.LetterOK D.m.address ξ
        (fun e he => T.refLetters_of_old pre (oldCross e he)) D.m.1.length hle n hn⟩
      opposite := opp
      based := based
      wf := ev.1
      names := ev.2.1
      outputs := ev.2.2
      replay := rep' }

end ReplayTable

end SymPlGH.Record.Direct
