module

public import SymPlGH.Even.Direct.Tag0StateLabels
public import SymPlGH.Even.Direct.ClearChainCarries
public import SymPlGH.Even.Direct.Degree.DegreeTwoStepsA
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateA

/-!
# The labels through the degree-two move of case A

Lemmas 14.8, 14.23 and 14.34. The move of
case A appends the empty word, lists the COPY legs of `x` and `x'` from their corners, contracts the stem of `z`, passes
the corner of `x` over the joined path, clears the stems of `x` and `x'`, and fuses the two corners. Each step carries
the labels: the listings (`permCopy_carries`), the contraction (`mergeStem_carriesOwners`), the pass
(`passOpt_carriesOwners`), the clearings named at one step (`clearStepOpt_carriesOwners`, also for a bare stem) and the
fusion, a region step on coupons with physical ports followed by a listing and the exchange of the two legs
(`fuseCopies_carriesOwners`). The writers compose along the hypotheses of the clearing and fusion, of the connection and
of the degree-two move (`ClearFuseHyps.carriesOwners`, `ConnectHyps.carriesOwners`, `DegreeTwoHyps.carriesOwners`), and
on a written shape the move carries the labels on states whose strips carry equal replays, and the owner labels
(`tag0StateA_carriesOwners`). The events read the words of their crossed and passed ribbons only
(`clearStepEvents_congr`, `passEventsOpt_congr`); the move keeps these words until it reads them, so the events are read
off the drawing before the move (`clearFuseEvents`, `ReplayTable.connectEvents`, `ReplayTable.degreeTwoEvents`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## The events read the lengths of their crossed and passed ribbons only -/

/-- The crossing steps depend only on the lengths of the crossing ribbons. -/
theorem crossSteps_congr {len len' : ℕ → ℕ} (tmp : ℕ → ℕ) (B : ℕ) :
    ∀ (i acc c : ℕ) (ξ : List (ℕ × Bool)), (∀ p ∈ ξ, len p.1 = len' p.1) →
      crossSteps len tmp B i acc c ξ = crossSteps len' tmp B i acc c ξ
  | _, _, _, [], _ => rfl
  | i, acc, c, p :: ξ, h => by
      have hp := h p List.mem_cons_self
      have ih := fun acc' c' => crossSteps_congr tmp B (i + 1) acc' c' ξ fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [crossSteps, turnPart, hp, ih]

/-- The bundle events depend only on the lengths of the crossing ribbons. -/
theorem bundleEvents_congr {len len' : ℕ → ℕ} (tmp : ℕ → ℕ) (B : ℕ) :
    ∀ (ξ : List (ℕ × Bool)), (∀ p ∈ ξ, len p.1 = len' p.1) → bundleEvents len tmp B ξ = bundleEvents len' tmp B ξ
  | [], _ => rfl
  | p :: ξ, h => by
      have hp := h p List.mem_cons_self
      simp only [bundleEvents, turnPart, hp,
        crossSteps_congr tmp B 1 _ _ ξ fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- The crossing length depends only on the lengths of the crossing ribbons. -/
theorem crossLength_congr {len len' : ℕ → ℕ} {ξ : List (ℕ × Bool)} (h : ∀ p ∈ ξ, len p.1 = len' p.1) :
    crossLength len ξ = crossLength len' ξ := by
  unfold crossLength
  rw [List.map_congr_left h]

/-- **The events of a clearing read the lengths of the crossings of the chain only.** -/
theorem clearEvents_congr {len len' : ℕ → ℕ} (tmp : ℕ → ℕ) {links : List StripLink} (ts : List (ℕ × ℕ × ℕ))
    (B B' : ℕ) (h : ∀ p ∈ chainCross links, len p.1 = len' p.1) :
    clearEvents len tmp links ts B B' = clearEvents len' tmp links ts B B' := by
  unfold clearEvents
  rw [bundleEvents_congr tmp B _ h, crossLength_congr h]

/-- **The events of a corner pass read the lengths of the crossings and of the old ribbons of the path only.** -/
theorem passEvents_congr {len len' : ℕ → ℕ} (tmp σ : ℕ → ℕ) {fs : List FringeLeaf} (B B' : ℕ)
    (h : ∀ p ∈ pathCrossings fs, len p.1 = len' p.1) (h' : ∀ e ∈ fs.flatMap leafOld, len e = len' e) :
    passEvents len tmp σ fs B B' = passEvents len' tmp σ fs B B' := by
  unfold passEvents
  rw [bundleEvents_congr tmp B _ h, crossLength_congr h, List.map_congr_left fun e he => by rw [h' e he]]

/-- **The events of a clearing step read the words of the `Y` ribbons of the chain only.** -/
theorem clearStepEvents_congr {m m' : Macro} (base k : ℕ) (os : List ℕ) (links : List StripLink)
    (h : ∀ y ∈ chainYs links, macroWord m y = macroWord m' y) :
    clearStepEvents m base k os links = clearStepEvents m' base k os links := by
  unfold clearStepEvents
  split_ifs
  · rfl
  · refine clearEvents_congr _ _ _ _ fun p hp => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have hy : linkOuter l ∈ chainYs links := by
      rcases linkOuter_mem l with h' | h' <;> rw [h'] <;> exact List.mem_flatMap.mpr ⟨l, hl, by simp⟩
    exact congrArg List.length (h _ hy)

/-- **The events of an optional corner pass read the words of the old ribbons of the path only.** -/
theorem passEventsOpt_congr {m m' : Macro} (tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ)
    (h : ∀ e ∈ fs.flatMap leafOld, macroWord m e = macroWord m' e) :
    (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ fs B B') =
      (if fs = [] then [] else passEvents (fun e => (macroWord m' e).length) tmp σ fs B B') := by
  split_ifs
  · rfl
  · exact passEvents_congr tmp σ B B'
      (fun p hp => congrArg List.length (h p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hp))))
      (fun e he => congrArg List.length (h e he))

/-- The events of the clearings of the stems of `x` and `x'` (Section 14), at the steps `2` and `3`
of the base `b`, read
off the drawing before the clearings. -/
def clearFuseEvents (m : Macro) (Ox : List ℕ) (Lx : List StripLink) (Ox' : List ℕ) (Lx' : List StripLink) (b : ℕ) :
    List WiringEvent :=
  clearStepEvents m b 2 Ox Lx ++ clearStepEvents m b 3 Ox' Lx'

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A clearing named at one step carries the labels and the owner labels and keeps the replay facts**, also when the
stem is bare (Lemmas 14.7, 14.23 and 14.34): a bare stem keeps the drawing and writes no event. -/
theorem clearStepOpt_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) root links)
    (wO : ∀ o ∈ others, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ clearStepEvents st.1 base K others links))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.clearOpt st.1 t root links (clearChain base K others 0)
        (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K others 0)) e₀)
        (clearStepEvents st.1 base K others links)) ∧
      LabelReplay T (st.afterMove (T.clearOpt st.1 t root links (clearChain base K others 0) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChain base K others 0)) e₀) (clearStepEvents st.1 base K others links))
        (replayRecord L (clearStepEvents st.1 base K others links)) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) → replayRecord L (clearStepEvents st.1 base K others links) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.clearOpt st.1 t root links (clearChain base K others 0)
        (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K others 0)) e₀)
        (clearStepEvents st.1 base K others links)) := by
  by_cases hl : links = []
  · subst hl
    have e₁ : T.clearOpt st.1 t root [] (clearChain base K others 0) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChain base K others 0)) e₀ = st.1 := by simp [clearOpt]
    have e₂ : clearStepEvents st.1 base K others [] = [] := by simp [clearStepEvents]
    rw [e₁, e₂]
    rw [e₂, List.append_nil] at rec
    obtain ⟨c, lr'⟩ := T.sameDrawing_carries listOne tsrc st rec wf lr
    exact ⟨⟨c, lr', fun _ _ => rfl⟩, fun _ hs => T.sameDrawing_owners listOne tsrc st rec wf hs⟩
  · unfold clearStepEvents at rec ⊢
    simp only [hl, ↓reduceIte] at rec ⊢
    exact T.clearChainGen_carriesOwners listOne tsrc st wf t root others links Y base K e₀ hl
      (clearChain base K others 0) (stepChain_clearChain base K others one) hn nd cw wO fresh empty helen mates
      (clearAux base K others) (clearAux_injective base K others) (fun j => ⟨_, rfl⟩)
      (clearAux_apart_chain base K others) (clearAux_newLegs base K others) rec lr emptyL

variable {T} in
/-- **A renaming that moves only ribbons without old letters keeps the replay facts**: every ribbon of old letters is
fixed with its word. -/
theorem LabelReplay.rename_physical {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) (σ : ℕ ≃ ℕ)
    (moved : ∀ e ∈ st.1.ribbonNames, σ e ≠ e → macroWord st.1 e ≠ [] ∧ ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) :
    LabelReplay T (st.afterMove (st.1.rename σ) []) Lw :=
  h.rename σ rfl rfl (by rw [MacroState.wiring_afterMove, List.append_nil]) fun e he old => by
    have he' : e ∈ (st.1.2.1.map Prod.fst).map σ := by
      have h2 : e ∈ (st.1.rename σ).2.1.map Prod.fst := he
      simpa [Macro.rename, List.map_map, Function.comp_def] using h2
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
    have hw : macroWord (st.afterMove (st.1.rename σ) []).1 (σ e₀) = macroWord st.1 e₀ :=
      macroWord_rename σ.injective st.1 e₀
    rw [hw] at old ⊢
    have hfix : σ e₀ = e₀ := by
      by_contra hmv
      obtain ⟨hne, phys⟩ := moved e₀ he₀ hmv
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      exact phys a ha (old a ha)
    rw [hfix]
    exact h.replays e₀ he₀ old

/-- **The fusion of two cleared corners carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.8, 14.23 and 14.34): the two COPY nodes and the two corners are replaced by one of each, a region step on
coupons whose ports carry no old letter; then the legs of the fused COPY node are listed in the order of the drawing,
and the two legs are exchanged, a renaming of ribbons without old letters. -/
theorem fuseCopies_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (lx lx' cin bx hx' : ℕ)
    (O O' : List ℕ) (X : List MacroVertex)
    (hn : st.1.2.2.Perm ([copyNode T.L (lx :: O), copyNode T.L (lx' :: O'), cornerNode (T.L.corner s) lx cin bx,
      cornerNode (T.L.corner s) lx' bx hx'] ++ X))
    (distinct : [lx, lx', bx, cin, hx'].Nodup) (apart : ∀ e ∈ O ++ O', e ∉ [lx, lx', bx])
    (wl : macroWord st.1 lx = [(T.L.strand s,false)]) (wO : ∀ o ∈ O ++ O', macroWord st.1 o = [(T.L.strand s,false)])
    (wcin : macroWord st.1 cin = [(T.L.host,false)]) (whx' : macroWord st.1 hx' = [(T.L.host,false)])
    (rec : WiringWellFormed st.wiring) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabels T listOne tsrc st (st.afterMove ((T.permCopy (st.1.replaceRegion
        [copyNode T.L (lx :: O), copyNode T.L (lx' :: O'), cornerNode (T.L.corner s) lx cin bx,
          cornerNode (T.L.corner s) lx' bx hx']
        [copyNode T.L (lx :: (O ++ O')), cornerNode (T.L.corner s) lx cin hx'] [lx, lx', bx]
        [(lx, (st.1.2.1.lookup lx).getD 0)]) (lx :: (O ++ O')) (lx :: (O' ++ O))).rename (Equiv.swap lx lx')) []) ∧
      LabelReplay T (st.afterMove ((T.permCopy (st.1.replaceRegion
        [copyNode T.L (lx :: O), copyNode T.L (lx' :: O'), cornerNode (T.L.corner s) lx cin bx,
          cornerNode (T.L.corner s) lx' bx hx']
        [copyNode T.L (lx :: (O ++ O')), cornerNode (T.L.corner s) lx cin hx'] [lx, lx', bx]
        [(lx, (st.1.2.1.lookup lx).getD 0)]) (lx :: (O ++ O')) (lx :: (O' ++ O))).rename (Equiv.swap lx lx')) []) L) ∧
      CarriesOwners T listOne tsrc st (st.afterMove ((T.permCopy (st.1.replaceRegion
        [copyNode T.L (lx :: O), copyNode T.L (lx' :: O'), cornerNode (T.L.corner s) lx cin bx,
          cornerNode (T.L.corner s) lx' bx hx']
        [copyNode T.L (lx :: (O ++ O')), cornerNode (T.L.corner s) lx cin hx'] [lx, lx', bx]
        [(lx, (st.1.2.1.lookup lx).getD 0)]) (lx :: (O ++ O')) (lx :: (O' ++ O))).rename (Equiv.swap lx lx')) []) := by
  set R := [copyNode T.L (lx :: O), copyNode T.L (lx' :: O'), cornerNode (T.L.corner s) lx cin bx,
    cornerNode (T.L.corner s) lx' bx hx'] with hR
  set R' := [copyNode T.L (lx :: (O ++ O')), cornerNode (T.L.corner s) lx cin hx'] with hR'
  set m₄ := st.1.replaceRegion R R' [lx, lx', bx] [(lx, (st.1.2.1.lookup lx).getD 0)] with hm₄
  have distinct₀ := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    at distinct
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨m1, m2, m3⟩, ⟨k1, k2⟩, l1⟩ := distinct
  have sub : R.Subperm st.1.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have wf₄ : m₄.WellFormed := T.wellFormed_fuse st.1 wf s lx lx' bx cin hx' O O' sub distinct₀ apart
  -- the words after the region step
  have wordLx : macroWord m₄ lx = macroWord st.1 lx := by
    unfold macroWord
    simp only [hm₄, Macro.replaceRegion]
    rw [lookup_append_of_none _ _ lx (lookup_eq_none_of_not_mem _ lx (by simp))]
    simp [List.lookup]
  have word₄ : ∀ e, e ∉ [lx, lx', bx] → macroWord m₄ e = macroWord st.1 e := by
    intro e he
    refine macroWord_replaceRegion st.1 R R' _ _ e he ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    exact fun h => he (by simp [h])
  have notOldStrand : ∀ a ∈ [(T.L.strand s,false)], (a : Letter).1 ∉ T.oldLetters := fun a ha => by
    rw [List.mem_singleton.mp ha]
    exact T.strand_not_old s
  have notOldHost : ∀ a ∈ [(T.L.host,false)], (a : Letter).1 ∉ T.oldLetters := fun a ha => by
    rw [List.mem_singleton.mp ha]
    exact T.host_not_old
  have legPhys : ∀ e ∈ lx :: (O ++ O'), ∀ a ∈ macroWord m₄ e, a.1 ∉ T.oldLetters := by
    intro e he a ha
    rcases List.mem_cons.mp he with rfl | he
    · rw [wordLx, wl] at ha
      exact notOldStrand a ha
    · rw [word₄ e (apart e he), wO e he] at ha
      exact notOldStrand a ha
  -- the region step
  have outside : ∀ v ∈ st.1.2.2, v ∉ R → ∀ q ∈ v.2, q.1 ∉ [lx, lx', bx] := by
    intro v hv hvR q hq hqI
    have hk := T.fuseRegion_count s lx lx' bx cin hx' O O' distinct₀ apart q.1 hqI
    exact eraseAll_away st.1 wf R sub q.1 hk v (mem_eraseAll_keep _ _ hv hvR) (List.mem_map_of_mem hq)
  have h : RegionStep st (st.afterMove m₄ []) [] [] R R' [lx, lx', bx] [(lx, (st.1.2.1.lookup lx).getD 0)] :=
    { drawing := by rw [Macro.extendWords_nil]; rfl
      strands := rfl
      wiring := rfl
      record := by rw [List.append_nil]; exact rec
      once := by simp [WritesOnce]
      wf := wf
      wf' := wf₄
      nodes := fun v hv => sub.subset hv
      outside := outside
      outputs := fun ev hev => absurd hev List.not_mem_nil
      inputs := fun ev hev => absurd hev List.not_mem_nil
      ports := by
        intro v hv q hq hqI
        simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · simp only [copyNode, List.mem_map] at hq
          obtain ⟨o, ho, rfl⟩ := hq
          rcases List.mem_cons.mp ho with rfl | ho
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_self, by simp [copyNode, ho]⟩
        · simp only [copyNode, List.mem_map] at hq
          obtain ⟨o, ho, rfl⟩ := hq
          rcases List.mem_cons.mp ho with rfl | ho
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_self, by simp [copyNode, ho]⟩
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
          · exact absurd (by simp) hqI
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd (by simp) hqI
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
      new := fun r hr => Or.inr ⟨by rw [List.mem_singleton.mp hr]; rfl, fun ev hev => absurd hev List.not_mem_nil⟩ }
  have portsNoOld : ∀ v ∈ R', ∀ q ∈ v.2, ∀ a ∈ macroWord (st.afterMove m₄ []).1 q.1, a.1 ∉ T.oldLetters := by
    intro v hv q hq a ha
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp only [copyNode, List.mem_map] at hq
      obtain ⟨e, he, rfl⟩ := hq
      exact legPhys e he a ha
    · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact legPhys lx List.mem_cons_self a ha
      · have ha' : a ∈ macroWord m₄ cin := ha
        rw [word₄ cin (by simp [Ne.symm n3, Ne.symm m2, Ne.symm k1]), wcin] at ha'
        exact notOldHost a ha'
      · have ha' : a ∈ macroWord m₄ hx' := ha
        rw [word₄ hx' (by simp [Ne.symm n4, Ne.symm m3, Ne.symm k2]), whx'] at ha'
        exact notOldHost a ha'
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc portsNoOld fun e he a ha => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
    rw [he] at ha
    exact legPhys lx List.mem_cons_self a ha
  have strips := fun (hs : StripLabels T st) => h.stripLabels hs fun v hv _ sh legIn yIn yOut legOut hvs => by
    exfalso
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _ hvs
    · exact ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _ hvs
  have c₁ : CarriesLabels T listOne tsrc st (st.afterMove m₄ []) := CarriesLabels.of_items ⟨h, j, o, n, strips⟩
  have o₁ : CarriesOwners T listOne tsrc st (st.afterMove m₄ []) := fun _ hs => h.ownerLabels_of_inl hs fun v hv => by
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨T.L.copy, rfl⟩
    · exact ⟨T.L.corner s, rfl⟩
  -- the replay facts after the region step: the kept ribbons keep their words, and the leg `lx` has no old letter
  have rep₄ : ReplaysOn T.oldLetters m₄ L := by
    intro e he old
    rcases (mem_names_replaceRegion st.1 R R' _ _ e).mp he with ⟨heS, heI⟩ | hf
    · rw [word₄ e heI] at old ⊢
      exact lr.replays e heS old
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hf
      subst e
      exfalso
      rw [wordLx, wl] at old
      exact T.strand_not_old s (old _ List.mem_cons_self)
  have lr₁ : LabelReplay T (st.afterMove m₄ []) L := lr.step h rep₄
    (fun v hv recipe hr => by
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> cases hr)
    (fun v hv sh legIn yIn yOut legOut hvs => by
      exfalso
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ne_stripNode_of_unflagged (fun q hq => by
          simp only [copyNode, List.mem_map] at hq
          obtain ⟨_, _, rfl⟩ := hq
          rfl) _ _ _ _ _ hvs
      · exact ne_stripNode_of_unflagged (fun q hq => by
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _ hvs)
  -- the listing of the legs of the fused COPY node
  have hn₄ : m₄.2.2.Perm ([copyNode T.L (lx :: (O ++ O'))] ++ (eraseAll st.1.2.2 R ++
      [cornerNode (T.L.corner s) lx cin hx'])) := by
    show (eraseAll st.1.2.2 R ++ R').Perm _
    rw [List.perm_iff_count]
    intro v
    simp only [hR', List.count_append, List.count_cons, List.count_nil, List.cons_append, List.nil_append]
    omega
  have rec₁ : WiringWellFormed (st.afterMove m₄ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using rec
  obtain ⟨c₂, lr₂⟩ := T.permCopy_carries listOne tsrc (st.afterMove m₄ []) (lx :: (O ++ O')) (lx :: (O' ++ O))
    (List.Perm.cons _ List.perm_append_comm) rec₁ wf₄ _ hn₄ legPhys lr₁
  have o₂ : CarriesOwners T listOne tsrc (st.afterMove m₄ []) ((st.afterMove m₄ []).afterMove
      (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) []) := fun _ hs =>
    T.permCopy_owners listOne tsrc (st.afterMove m₄ []) (lx :: (O ++ O')) (lx :: (O' ++ O))
      (List.Perm.cons _ List.perm_append_comm) rec₁ wf₄ _ hn₄ legPhys hs
  -- the exchange of the two legs
  obtain ⟨-, wf₅, -⟩ := T.permCopy_spec m₄ wf₄ (lx :: (O ++ O')) (lx :: (O' ++ O))
    (List.Perm.cons _ List.perm_append_comm) _ hn₄
  have moved : ∀ e ∈ ((st.afterMove m₄ []).afterMove (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O)))
        []).1.ribbonNames, Equiv.swap lx lx' e ≠ e →
      macroWord ((st.afterMove m₄ []).afterMove (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) []).1 e ≠ [] ∧
        ∀ a ∈ macroWord ((st.afterMove m₄ []).afterMove (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O)))
          []).1 e, a.1 ∉ T.oldLetters := by
    intro e he hmv
    have he₄ : e ∈ m₄.2.1.map Prod.fst := T.permCopy_names' m₄ _ _ e he
    rcases (mem_names_replaceRegion st.1 R R' _ _ e).mp he₄ with ⟨-, heI⟩ | hf
    · exfalso
      apply hmv
      exact Equiv.swap_apply_of_ne_of_ne (fun h => heI (by simp [h])) fun h => heI (by simp [h])
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hf
      have hw : macroWord (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) e = [(T.L.strand s,false)] := by
        rw [(T.permCopy_names m₄ _ _ e he₄).2, hf, wordLx, wl]
      show macroWord (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) e ≠ [] ∧
        ∀ a ∈ macroWord (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) e, a.1 ∉ T.oldLetters
      rw [hw]
      exact ⟨List.cons_ne_nil _ _, notOldStrand⟩
  have c₃ := T.renamePhysical_carriesOwners listOne tsrc ((st.afterMove m₄ []).afterMove
      (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) []) (Equiv.swap lx lx') wf₅ lr₂ moved
  have hst : ((st.afterMove m₄ []).afterMove (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) []).afterMove
      (((st.afterMove m₄ []).afterMove (T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))) []).1.rename
        (Equiv.swap lx lx')) [] =
      st.afterMove ((T.permCopy m₄ (lx :: (O ++ O')) (lx :: (O' ++ O))).rename (Equiv.swap lx lx')) [] := by
    rw [MacroState.afterMove_afterMove, MacroState.afterMove_afterMove]
    rfl
  have lr₃ := lr₂.rename_physical (Equiv.swap lx lx') moved
  exact ⟨⟨((c₁.trans c₂).trans c₃.1).of_eq hst, lr₃.of_eq hst⟩,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ o₁ o₂) c₃.2).of_eq hst⟩


/-- **The other legs of a cleared COPY node carry the strand letter** (Section 14): the old other legs if the stem is
bare, else the new legs, which take the word of the root. -/
theorem clearOpt_otherWords (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (X : List MacroVertex)
    (H : T.ClearOptHyps m s root others links X B B' e₀ ts) :
    ∀ o ∈ clearOthers links others ts, macroWord (T.clearOpt m s root links ts B B' e₀) o = [(T.L.strand s,false)] := by
  intro o ho
  by_cases hl : links = []
  · subst hl
    have e₁ : T.clearOpt m s root [] ts B B' e₀ = m := by simp [clearOpt]
    simp only [clearOthers, ↓reduceIte] at ho
    rw [e₁]
    exact H.wOthers o ho
  · simp only [clearOthers, hl, ↓reduceIte] at ho
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    have rootIn : root ∈ m.2.1.map Prod.fst := wf.ports _ (H.hn.symm.subset (List.mem_append_left _
      List.mem_cons_self)) (root, false) (by simp [copyNode])
    have rootNd : (linkLegs root links).Nodup :=
      ((List.nodup_append.mp H.nd).2.1).sublist (List.sublist_append_left _ _)
    rw [T.clearOpt_newLegs m wf s root links hl ts B B' e₀ rootNd H.BNew H.B'New rootIn H.tsFresh H.ndts t ht]
    exact H.cw.1 root (head_mem_linkLegs root links)

/-- **The clearing and fusion of the connection carry the labels and the owner labels and keep the replay facts**
(Lemmas 14.8, 14.23 and 14.34), with the clearings named at the steps `2` and `3` of the base `b`: on a drawing
whose names are below the base or sweep names of the steps `0` and `1`, with the labelled letters empty on the names
of the steps from `2` on. -/
theorem ClearFuseHyps.carriesOwners {st : MacroState} {s : Bool} {rx : ℕ} {Ox : List ℕ} {Lx : List StripLink}
    {cin bx rx' : ℕ} {Ox' : List ℕ} {Lx' : List StripLink} {hx' b e₀ : ℕ} {X : List MacroVertex}
    (H : T.ClearFuseHyps st.1 s rx Ox Lx cin bx rx' Ox' Lx' hx' (clearChain b 2 Ox 0) (sweepName b 2 0)
      (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
      (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀ X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < b ∨ ∃ k' j, k' < 2 ∧ e = sweepName b k' j)
    (rec : WiringWellFormed (st.wiring ++ clearFuseEvents st.1 Ox Lx Ox' Lx' b))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k j, 2 ≤ k → L (sweepName b k j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.clearFuse st.1 s rx Ox Lx cin bx rx' Ox' Lx' hx'
        (clearChain b 2 Ox 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0))
        (clearChain b 3 Ox' 0) (sweepName b 3 0) (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (clearFuseEvents st.1 Ox Lx Ox' Lx' b)) ∧
      LabelReplay T (st.afterMove (T.clearFuse st.1 s rx Ox Lx cin bx rx' Ox' Lx' hx'
        (clearChain b 2 Ox 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0))
        (clearChain b 3 Ox' 0) (sweepName b 3 0) (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (clearFuseEvents st.1 Ox Lx Ox' Lx' b))
        (replayRecord L (clearFuseEvents st.1 Ox Lx Ox' Lx' b))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.clearFuse st.1 s rx Ox Lx cin bx rx' Ox' Lx' hx'
        (clearChain b 2 Ox 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0))
        (clearChain b 3 Ox' 0) (sweepName b 3 0) (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (clearFuseEvents st.1 Ox Lx Ox' Lx' b)) := by
  unfold clearFuseEvents at rec ⊢
  set tx := clearChain b 2 Ox 0 with htx
  set tx' := clearChain b 3 Ox' 0 with htx'
  set m₂ := T.clearOpt st.1 s rx Lx tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) e₀ with hm₂
  set m₃ := T.clearOpt m₂ s rx' Lx' tx' (sweepName b 3 0) (chainOut (sweepName b 3 0) tx') e₀ with hm₃
  set E₁ := clearStepEvents st.1 b 2 Ox Lx with hE₁
  set E₂ := clearStepEvents m₂ b 3 Ox' Lx' with hE₂
  obtain ⟨H₁, H₂, hn₃, distinct, apart, w₁, -, wTri, -⟩ := T.clearFuse_hyps H mates
  have oneX : Ox ≠ [] := fun h => H.txne (by rw [← List.map_eq_nil_iff (f := (·.1)), H.txO, h])
  have oneX' : Ox' ≠ [] := fun h => H.txne' (by rw [← List.map_eq_nil_iff (f := (·.1)), H.txO', h])
  have scx := stepChain_clearChain b 2 Ox oneX
  -- the first clearing
  obtain ⟨-, wf₂, -, keep₂, names₂, -, -⟩ := T.clearOpt_spec st.1 H.wf s rx Ox Lx _ H₁.hn H₁.nd H₁.cw H₁.wOthers _ _
    e₀ H₁.BNew H₁.B'New H₁.BB' H₁.empty H₁.helen mates tx H₁.tsne H₁.tsOthers H₁.tsOut H₁.tsFresh H₁.ndts
  -- the second clearing reads the words of the `Y` ribbons of `x'`, which the first keeps
  have subX' : (copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx').Subperm st.1.2.2 :=
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm.trans H.hn.symm.subperm
  have hE : E₂ = clearStepEvents st.1 b 3 Ox' Lx' := clearStepEvents_congr b 3 Ox' Lx' fun y hy => by
    refine (keep₂ y (T.stemNames st.1 H.wf s rx' Ox' Lx' subX' y
      (List.mem_append_right _ (List.mem_append_right _ hy))) fun hr => ?_).2
    have hrL : y ∈ linkLegs rx Lx := by
      by_cases hl : Lx = []
      · simp [clearRemoved, hl] at hr
      · simp only [clearRemoved, hl, ↓reduceIte] at hr
        rcases List.mem_cons.mp hr with h | h
        · rw [h]; exact head_mem_linkLegs _ _
        · exact List.mem_of_mem_tail (List.dropLast_subset _ h)
    exact H.ysOut y hy hrL
  rw [← hE] at rec ⊢
  have rec₁ : WiringWellFormed (st.wiring ++ E₁) := by
    rw [← List.append_assoc] at rec
    exact wiringWellFormed_of_append_left rec
  obtain ⟨⟨c₁, lr₁, off₁⟩, o₁⟩ := T.clearStepOpt_carriesOwners listOne tsrc st H.wf s rx Ox Lx _ b 2 e₀ oneX H₁.hn
    H₁.nd H₁.cw H₁.wOthers fresh H₁.empty H₁.helen mates rec₁ lr fun j => emptyL 2 j le_rfl
  -- the second clearing
  have fresh₂ : ∀ e ∈ m₂.2.1.map Prod.fst, e < b ∨ ∃ k' j, k' < 3 ∧ e = sweepName b k' j := by
    intro e he
    rcases names₂ e he with he | he
    · rcases fresh e he with h | ⟨k', j, hk, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨k', j, by omega, rfl⟩
    · by_cases hl : Lx = []
      · simp [clearFresh, hl] at he
      · simp only [clearFresh, hl, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact Or.inr ⟨2, 0, by omega, rfl⟩
        · obtain ⟨j, e⟩ := scx.out
          exact Or.inr ⟨2, j, by omega, e⟩
        · obtain ⟨j, e⟩ := scx.names _ he
          exact Or.inr ⟨2, j, by omega, e⟩
  have rec₂ : WiringWellFormed ((st.afterMove m₂ E₁).wiring ++ E₂) := by
    rw [MacroState.wiring_afterMove, List.append_assoc]
    exact rec
  obtain ⟨-, wf₃, -, keep₃', -, -, -⟩ := T.clearOpt_spec m₂ H₂.wf s rx' Ox' Lx' _ H₂.hn H₂.nd H₂.cw H₂.wOthers _ _ e₀
    H₂.BNew H₂.B'New H₂.BB' H₂.empty H₂.helen mates tx' H₂.tsne H₂.tsOthers H₂.tsOut H₂.tsFresh H₂.ndts
  obtain ⟨⟨c₂, lr₂, -⟩, o₂⟩ := T.clearStepOpt_carriesOwners listOne tsrc (st.afterMove m₂ E₁) wf₂ s rx' Ox' Lx' _ b 3
    e₀ oneX' H₂.hn H₂.nd H₂.cw H₂.wOthers fresh₂ H₂.empty H₂.helen mates rec₂ lr₁ fun j => by
      rw [off₁ _ fun j' h => by have := (sweepName_injective b h).1; omega]
      exact emptyL 3 j (by omega)
  -- the words of the legs of the fused COPY node
  have wO₂ := T.clearOpt_otherWords st.1 H.wf s rx Ox Lx tx _ _ e₀ _ H₁
  have wO₃ := T.clearOpt_otherWords m₂ wf₂ s rx' Ox' Lx' tx' _ _ e₀ _ H₂
  have keep₃ : ∀ o ∈ clearOthers Lx Ox tx, macroWord m₃ o = macroWord m₂ o := by
    intro o ho
    have hin : o ∈ m₂.2.1.map Prod.fst := wf₂.ports _ (H₂.hn.symm.subset (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))))
      (o, false) (by simp [copyNode, ho])
    refine (keep₃' o hin fun hr => ?_).2
    by_cases hl' : Lx' = []
    · simp [clearRemoved, hl'] at hr
    simp only [clearRemoved, hl', ↓reduceIte] at hr
    have hrL : o ∈ linkLegs rx' Lx' := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact head_mem_linkLegs _ _
      · exact List.mem_of_mem_tail (List.dropLast_subset _ hr)
    by_cases hl : Lx = []
    · simp only [clearOthers, hl, ↓reduceIte] at ho
      exact (List.nodup_append.mp (List.nodup_append.mp H.phys).1).2.2 o (List.mem_append_left _ ho) o
        (List.mem_append_right _ hrL) rfl
    · simp only [clearOthers, hl, ↓reduceIte] at ho
      obtain ⟨j, rfl⟩ := scx.names _ (List.mem_append_left _ ho)
      obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip s) rx' Lx' hl' _ hrL)
      obtain ⟨q, hq', hqe⟩ := List.mem_map.mp hq
      have hin1 : sweepName b 2 j ∈ st.1.2.1.map Prod.fst := by
        rw [← hqe]
        exact H.wf.ports v (H.hn.symm.subset (List.mem_append_right _ (List.mem_append_left _
          (List.mem_cons_of_mem _ hv)))) q hq'
      rcases fresh _ hin1 with h | ⟨k', j', hk, e⟩
      · have := sweepName_ge b 2 j
        omega
      · have := (sweepName_injective b e).1
        omega
  have wO : ∀ o ∈ clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx', macroWord m₃ o = [(T.L.strand s,false)] := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · rw [keep₃ o ho]
      exact wO₂ o ho
    · exact wO₃ o ho
  -- the fusion
  have rec₃ : WiringWellFormed ((st.afterMove m₂ E₁).afterMove m₃ E₂).wiring := by
    rw [MacroState.wiring_afterMove, MacroState.wiring_afterMove, List.append_assoc]
    exact rec
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := T.fuseCopies_carriesOwners listOne tsrc ((st.afterMove m₂ E₁).afterMove m₃ E₂) wf₃ s
    (linkEnd rx Lx) (linkEnd rx' Lx') cin bx hx' (clearOthers Lx Ox tx) (clearOthers Lx' Ox' tx') _ hn₃ distinct apart
    w₁ wO ((wTri cin (by simp)).trans H.wcin) ((wTri hx' (by simp)).trans H.whx') rec₃ lr₂
  have e : ((st.afterMove m₂ E₁).afterMove m₃ E₂).afterMove ((T.permCopy
      ((((st.afterMove m₂ E₁).afterMove m₃ E₂).1).replaceRegion
        [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx),
          copyNode T.L (linkEnd rx' Lx' :: clearOthers Lx' Ox' tx'),
          cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx, cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx']
        [copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx')),
          cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx'] [linkEnd rx Lx, linkEnd rx' Lx', bx]
        [(linkEnd rx Lx, ((((st.afterMove m₂ E₁).afterMove m₃ E₂).1).2.1.lookup (linkEnd rx Lx)).getD 0)])
        (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx'))
        (linkEnd rx Lx :: (clearOthers Lx' Ox' tx' ++ clearOthers Lx Ox tx))).rename
          (Equiv.swap (linkEnd rx Lx) (linkEnd rx' Lx'))) [] =
      st.afterMove (T.clearFuse st.1 s rx Ox Lx cin bx rx' Ox' Lx' hx' tx (sweepName b 2 0)
        (chainOut (sweepName b 2 0) tx) tx' (sweepName b 3 0) (chainOut (sweepName b 3 0) tx') e₀) (E₁ ++ E₂) := by
    rw [MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, List.append_nil]
    rfl
  refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq e, ?_⟩,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ o₁ o₂) o₃).of_eq e⟩
  rw [replayRecord_append]
  exact lr₃.of_eq e

/-- The events of the connection (Section 14): those of the corner pass at the step `0` of the base `b`, with its
auxiliary ribbons at the step `1`, if the path is not empty; then those of the two clearings, the clearing of `x'` read
off the drawing before the pass. -/
def connectEvents (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (σ : ℕ → ℕ) (b e₀ : ℕ) :
    List WiringEvent :=
  (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j)) σ fs
      (sweepName b 0 1) (sweepName b 0 2)) ++
    (clearStepEvents (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) e₀) b 2 Ox (passLinks fs Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEvents m b 3 Ox' Lx')

/-- **The connection carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.8, 14.23 and 14.34), named at the steps `0` to `3` of a base above every ribbon of the
drawing: the corner pass, whose renamed
old ribbons are named at the step `0`, then the clearings and the fusion, on replay facts whose labelled letters are
empty on the names of the move. -/
theorem ConnectHyps.carriesOwners {st : MacroState} {s : Bool} {rx : ℕ} {Ox : List ℕ} {Lx : List StripLink}
    {ax hx : ℕ} {fs : List FringeLeaf} {bx rx' : ℕ} {Ox' : List ℕ} {Lx' : List StripLink} {hx' : ℕ}
    {σ : ℕ → ℕ} {b e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.ConnectHyps st.1 s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0))
      (clearChain b 3 Ox' 0) (sweepName b 3 0) (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters st.1)
    (hb : ∀ e ∈ st.1.2.1.map Prod.fst, e < b) (σname : ∀ e, ∃ j, σ e = sweepName b 0 j)
    (rec : WiringWellFormed (st.wiring ++ T.connectEvents st.1 s rx Ox Lx ax hx fs bx Ox' Lx' σ b e₀))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.connectWrite st.1 s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
        (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (T.connectEvents st.1 s rx Ox Lx ax hx fs bx Ox' Lx' σ b e₀)) ∧
      LabelReplay T (st.afterMove (T.connectWrite st.1 s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
        (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (T.connectEvents st.1 s rx Ox Lx ax hx fs bx Ox' Lx' σ b e₀))
        (replayRecord L (T.connectEvents st.1 s rx Ox Lx ax hx fs bx Ox' Lx' σ b e₀))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.connectWrite st.1 s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
        (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (T.connectEvents st.1 s rx Ox Lx ax hx fs bx Ox' Lx' σ b e₀)) := by
  obtain ⟨-, -, ⟨ℓOld, aOld⟩, HF⟩ := T.connect_clearFuseHyps st.1 s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ _ _ _ _ _ _
    _ _ _ e₀ X₀ H mates
  obtain ⟨inI, ndFresh⟩ := H.passNodup
  set P := (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) (fun j => sweepName b 1 (3 + j))
    σ fs (sweepName b 0 1) (sweepName b 0 2)) with hP
  set m₁ := T.passOpt st.1 s σ fs (linkEnd rx Lx) ax bx hx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
    with hm₁
  -- ribbons of the corner of `x` and of the leaves
  have sub : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans H.hn.symm.subperm
  have leafIn : ∀ f ∈ fs, ∀ x ∈ leafRibbons f, x ∈ st.1.2.1.map Prod.fst := fun f hf x hx₁ => by
    refine st.1.portList_mem H.wf sub ?_
    rw [portList_cons]
    refine List.mem_append_right _ ?_
    obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx₁)
    exact List.mem_flatMap.mpr ⟨v, List.mem_flatMap.mpr ⟨f, hf, hv⟩, hp⟩
  have oldIn : ∀ e ∈ fs.flatMap leafOld, e ∈ st.1.2.1.map Prod.fst := fun e he => by
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp he
    exact leafIn f hf e (leafOld_mem_ribbons f e he)
  have ℓIn : linkEnd rx Lx ∈ st.1.2.1.map Prod.fst := st.1.portList_mem H.wf sub (by
    rw [portList_cons]; exact List.mem_append_left _ (by simp [cornerNode]))
  have oldOld := leafOld_old T (macroWord st.1) fs H.shapes
  have wℓ : macroWord st.1 (linkEnd rx Lx) = [(T.L.strand s,false)] := H.cwx.1 _ (linkEnd_mem _ _)
  -- the auxiliary names of the events of the pass and the renamed old ribbons
  have tmpInj : Function.Injective fun j => sweepName b 1 (3 + j) := fun a c h => by
    have := (sweepName_injective b h).2; omega
  have tmpNew : ∀ j, sweepName b 1 (3 + j) ∉ st.1.ribbonNames := fun j h => by
    have := hb _ h; have := sweepName_ge b 1 (3 + j); omega
  have tmpNe : ∀ j, sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 0 ∧ ∀ x ∈ fs.flatMap leafOld, sweepName b 1 (3 + j) ≠ σ x :=
    fun j => ⟨fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun x _ h => by
        obtain ⟨j', hj'⟩ := σname x
        rw [hj'] at h
        have := (sweepName_injective b h).1; omega⟩
  have freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = [] := fun e _ => by
    obtain ⟨j, hj⟩ := σname e
    rw [hj]; exact emptyL 0 j
  -- the pass
  obtain ⟨rep₁, off₁⟩ := T.replaysOn_passOpt st.1 (NamesOK.of_wellFormed H.wf) s σ fs (linkEnd rx Lx) ax bx hx
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ (fun x hx₁ => H.freshOut x (List.mem_append_left _ hx₁))
    ndFresh inI oldIn ℓIn ⟨_, by rw [wℓ]; exact List.mem_cons_self, T.strand_not_old s⟩ oldOld
    (fun j => sweepName b 1 (3 + j)) tmpInj L lr.replays (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) freshσ
    (fun j => ⟨tmpNew j, (tmpNe j).1, (tmpNe j).2.1, (tmpNe j).2.2.2⟩)
  have hostsIn : ∀ f ∈ fs, macroWord st.1 f.hostIn = [(T.L.host,false)] := fun f hf => by
    rcases hostPath_hostIn_outs fs _ _ H.path f hf with h | h
    · rw [h]; exact H.whx
    · obtain ⟨g, hg, hgo⟩ := List.mem_map.mp h
      rw [← hgo]; exact H.hostsOld g hg
  have inputs : ∀ f ∈ fs, (f.input, true) ∈ st.1.2.2.flatMap Prod.snd := fun f hf =>
    (opp f.input (leafIn f hf f.input (by simp [leafRibbons])) (H.shapes f hf).oldInput).2
  have rec₀ : WiringWellFormed (st.wiring ++ P) := by
    have r := rec
    unfold connectEvents at r
    rw [← List.append_assoc] at r
    exact wiringWellFormed_of_append_left r
  obtain ⟨⟨c₁, lr₁⟩, o₁⟩ := T.passOpt_carriesOwners listOne tsrc st s σ fs (linkEnd rx Lx) ax bx hx
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ (fun j => sweepName b 1 (3 + j)) _ H.wf H.hn H.path
    H.ndPath H.shapes H.hostsOld hostsIn H.whx H.wax ℓOld aOld (fun x hx₁ => H.freshOut x (List.mem_append_left _ hx₁))
    ndFresh wℓ H.empty H.helen (fun e he => mates _ (oldOld e he)) tmpInj tmpNew tmpNe rec₀ inputs lr
    (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) freshσ rep₁
  -- the clearings and the fusion
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < b ∨ ∃ k' j, k' < 2 ∧ e = sweepName b k' j := by
    intro e he
    rcases T.passOpt_names_sub st.1 s σ fs (linkEnd rx Lx) ax bx hx _ _ _ e₀ e he with h | h | h | h
    · exact Or.inl (hb e h)
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨j, hj⟩ := σname x
      exact Or.inr ⟨0, j, by omega, hj⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr ⟨0, 0, by omega, rfl⟩
      · exact Or.inr ⟨0, 1, by omega, rfl⟩
      · exact Or.inr ⟨0, 2, by omega, rfl⟩
    · exact Or.inl (hb e (inI e h))
  have emptyL₁ : ∀ k j, 2 ≤ k → replayRecord L P (sweepName b k j) = [] := fun k j hk => by
    rw [off₁ _ (fun h => by have := (sweepName_injective b h).1; omega)
      (fun h => by have := (sweepName_injective b h).1; omega)
      (fun h => by
        obtain ⟨x, -, hx₁⟩ := List.mem_map.mp h
        obtain ⟨j', hj'⟩ := σname x
        rw [hj'] at hx₁
        have := (sweepName_injective b hx₁).1; omega)
      (fun j' h => by have := (sweepName_injective b h).1; omega)]
    exact emptyL k j
  -- the clearing of `x'` reads the words of its `Y` ribbons, which the pass keeps
  have subX' : (copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx').Subperm st.1.2.2 :=
    (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).subperm.trans H.hn.symm.subperm
  obtain ⟨-, WV⟩ := T.passOpt_words st.1 (NamesOK.of_wellFormed H.wf) s σ fs (linkEnd rx Lx) ax bx hx
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ (fun x hx₁ => H.freshOut x (List.mem_append_left _ hx₁))
    ndFresh inI oldIn ℓIn
  have hE' : clearStepEvents m₁ b 3 Ox' Lx' = clearStepEvents st.1 b 3 Ox' Lx' :=
    clearStepEvents_congr b 3 Ox' Lx' fun y hy => by
      have yIn : y ∈ st.1.2.1.map Prod.fst :=
        T.stemNames st.1 H.wf s rx' Ox' Lx' subX' y (List.mem_append_right _ (List.mem_append_right _ hy))
      have yOut : y ∉ hx :: pathInternal fs := fun h =>
        H.ysPhys y (List.mem_append_right _ hy) (List.mem_append_right _ h)
      have yIn₁ : y ∈ m₁.2.1.map Prod.fst :=
        (T.passOpt_names st.1 s σ fs (linkEnd rx Lx) ax bx hx _ _ _ e₀).1 y yIn yOut
      rcases WV y yIn₁ with ⟨-, hw⟩ | hF
      · exact hw
      · exfalso
        rcases hF with ⟨e', he', hy', -⟩ | ⟨hy', -⟩ | ⟨hy' | hy', -⟩ <;> rw [hy'] at yIn
        · exact H.freshOut _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he'))) yIn
        all_goals exact H.freshOut _ (by simp) yIn
  have rec₁ : WiringWellFormed ((st.afterMove m₁ P).wiring ++ clearFuseEvents m₁ Ox
      (passLinks fs Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) Ox' Lx' b) := by
    rw [MacroState.wiring_afterMove, List.append_assoc]
    unfold clearFuseEvents
    rw [hE']
    exact rec
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := ClearFuseHyps.carriesOwners T listOne tsrc (st := st.afterMove m₁ P) HF mates fresh₁ rec₁
    lr₁ emptyL₁
  have hEv : P ++ clearFuseEvents m₁ Ox (passLinks fs Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) Ox'
      Lx' b = T.connectEvents st.1 s rx Ox Lx ax hx fs bx Ox' Lx' σ b e₀ := by
    unfold clearFuseEvents connectEvents
    rw [hE']
  have e := MacroState.afterMove_afterMove st m₁ (T.clearFuse m₁ s rx Ox
    (passLinks fs Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) (passIn fs ax hx) bx rx' Ox' Lx' hx'
    (clearChain b 2 Ox 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0)
    (sweepName b 3 0) (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀) P
    (clearFuseEvents m₁ Ox (passLinks fs Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) Ox' Lx' b)
  rw [hEv] at e
  refine ⟨⟨(c₁.trans c₂).of_eq e, ?_⟩, (CarriesOwners.trans c₁ o₁ o₂).of_eq e⟩
  have lr₃ := lr₂.of_eq e
  rw [← replayRecord_append] at lr₃
  exact congrArg (replayRecord L) hEv ▸ lr₃

/-- The events of the degree-two move (for Lemma 14.13): those of the connection after the
contraction of the stem of `z`, the
corner pass and the clearing of `x'` read off the drawing before the contraction. -/
def degreeTwoEvents (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz rx : ℕ) (Ox : List ℕ)
    (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ) (Ox' : List ℕ) (Lx' : List StripLink)
    (σ : ℕ → ℕ) (b e₀ : ℕ) : List WiringEvent :=
  (if fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz))) = [] then [] else
      passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j)) σ
        (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (sweepName b 0 1)
        (sweepName b 0 2)) ++
    (clearStepEvents (T.passOpt (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz))
      s σ (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (linkEnd rx Lx) ax
      (mergeRename (stemPairs az bz Lz) bx) hx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀) b 2 Ox
      (passLinks (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) Lx (sweepName b 0 0)
        (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEvents m b 3 Ox' Lx')

/-- **The degree-two move carries the labels on states whose strips carry equal replays, and the owner labels, and
keeps the replay facts** (for Lemma 14.13), when both neighbours keep other edges, named at the steps `0` to
`3` of a base above every ribbon of the drawing: the contraction of the stem of `z`, then the connection. -/
theorem DegreeTwoHyps.carriesOwners {st : MacroState} {s : Bool} {rz : ℕ} {Lz : List StripLink} {az bz : ℕ}
    {rx : ℕ} {Ox : List ℕ} {Lx : List StripLink} {ax hx : ℕ} {fx fz : List FringeLeaf} {bx rx' : ℕ}
    {Ox' : List ℕ} {Lx' : List StripLink} {hx' : ℕ} {σ : ℕ → ℕ} {b e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.DegreeTwoHyps st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
      (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
      (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters st.1)
    (hb : ∀ e ∈ st.1.2.1.map Prod.fst, e < b) (σname : ∀ e, ∃ j, σ e = sweepName b 0 j)
    (rec : WiringWellFormed (st.wiring ++
      T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.degreeTwoWrite st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx rx'
        Ox' Lx' hx' σ (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
        (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀)) ∧
      LabelReplay T (st.afterMove (T.degreeTwoWrite st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx rx'
        Ox' Lx' hx' σ (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
        (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀))
        (replayRecord L (T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.degreeTwoWrite st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx rx'
        Ox' Lx' hx' σ (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
        (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀)
        (T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀)) := by
  set mz := st.1.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz) with hmz
  obtain ⟨⟨c₁, lr₁⟩, o₁⟩ := T.mergeStem_carriesOwners listOne tsrc st H.wf (!s) rz az bz Lz _ H.hn H.ndz H.cwz H.waz
    H.wbz lr
  have HC := (T.degreeTwo_connectHyps st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ _ _ _ _ _ _ _ _ _ e₀
    X₀ H).2
  have opp₁ : OldOpposite T.oldLetters mz :=
    mergeStem_opposite T st.1 H.wf (!s) rz az bz Lz _ H.hn H.ndz H.cwz H.waz opp
  have hb₁ : ∀ e ∈ mz.2.1.map Prod.fst, e < b := fun e he => hb e ((Macro.mem_names_mergeRegion _ _ _ _ e).mp he).1
  -- the corner pass and the clearing of `x'` read words that the contraction keeps
  have fixE : ∀ e ∈ (fx ++ fz).flatMap leafRibbons, e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd :=
    fun e he => H.fixed e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))))
  have oldRib : ∀ e ∈ (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))).flatMap leafOld,
      e ∈ (fx ++ fz).flatMap leafRibbons := by
    intro e he
    obtain ⟨f', hf', he'⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact List.mem_flatMap.mpr ⟨f', List.mem_append_left _ hf', leafOld_mem_ribbons f' e he'⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      have hfix : ∀ x ∈ leafRibbons f, mergeRename (stemPairs az bz Lz) x = x := fun x hx₁ =>
        mergeRename_off_snd _ x (fixE x (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hf, hx₁⟩)).2
      rw [FringeLeaf.renameAll_eq_hostIn _ f hfix] at he'
      exact List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hf, leafOld_mem_ribbons f e he'⟩
  have hP := passEventsOpt_congr (m := mz) (m' := st.1) (fun j => sweepName b 1 (3 + j)) σ
    (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (sweepName b 0 1) (sweepName b 0 2)
    fun e he => Macro.macroWord_mergeRegion st.1 _ _ _ e (fixE e (oldRib e he)).1 (fixE e (oldRib e he)).2
  have hC : clearStepEvents mz b 3 Ox' Lx' = clearStepEvents st.1 b 3 Ox' Lx' :=
    clearStepEvents_congr b 3 Ox' Lx' fun y hy => by
      have hF := H.fixed y (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ hy))))
      exact Macro.macroWord_mergeRegion st.1 _ _ _ y hF.1 hF.2
  have hEv : T.connectEvents mz s rx Ox Lx ax hx
      (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (mergeRename (stemPairs az bz Lz) bx)
      Ox' Lx' σ b e₀ = T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀ := by
    unfold connectEvents degreeTwoEvents
    rw [hP, hC]
  have rec₁ : WiringWellFormed ((st.afterMove mz []).wiring ++ T.connectEvents mz s rx Ox Lx ax hx
      (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (mergeRename (stemPairs az bz Lz) bx)
      Ox' Lx' σ b e₀) := by
    rw [MacroState.wiring_afterMove, List.append_nil, hEv]
    exact rec
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := ConnectHyps.carriesOwners T listOne tsrc (st := st.afterMove mz []) HC mates opp₁ hb₁
    σname rec₁ lr₁ emptyL
  have hEv' : T.connectEvents (st.afterMove mz []).1 s rx Ox Lx ax hx
      (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (mergeRename (stemPairs az bz Lz) bx)
      Ox' Lx' σ b e₀ = T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀ := hEv
  rw [hEv'] at c₂ lr₂ o₂
  have e := MacroState.afterMove_afterMove st mz (T.connectWrite mz s rx Ox Lx ax hx
    (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (mergeRename (stemPairs az bz Lz) bx) rx'
    Ox' Lx' hx' σ (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
    (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
    (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) e₀) []
    (T.degreeTwoEvents st.1 s rz Lz az bz rx Ox Lx ax hx fx fz bx Ox' Lx' σ b e₀)
  rw [List.nil_append] at e
  exact ⟨⟨(c₁.trans c₂.on).of_eq e, lr₂.of_eq e⟩, (CarriesOwners.trans_on c₁ o₁ o₂).of_eq e⟩

/-- **The degree-two move of case A carries the labels on states whose strips carry equal replays, and the owner
labels** (for Lemma 14.13): on a written shape whose neighbours `x` and `x'` of `z` keep other legs. The move
appends the empty word, lists the legs of the COPY nodes of `x` and `x'` from their corners, and makes the degree-two
move named above the fresh base; its events read the words of the drawing before the move. -/
theorem tag0StateA_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) :
    CarriesLabelsOn T listOne tsrc s (T.tag0StateA M hostIn legs root stem fringe d s) ∧
      CarriesOwners T listOne tsrc s (T.tag0StateA M hostIn legs root stem fringe d s) := by
  obtain ⟨Wh, -, -, lr, emptyB⟩ := shape.labelReplay
  have hb : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have emptyL : ∀ k j, replayRecord (entranceLabel Wh) s.wiring (sweepName s.freshBase k j) = [] := fun k j =>
    emptyB _ (sweepName_ge _ k j)
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-, dxB, dx'B, -⟩ := D
  obtain ⟨fresh, freshOut, ne, ne'⟩ := T.tag0WriteASwept_fresh M s.1 hostIn legs physical old root stem fringe W d z
    h₁ h₂ s.freshBase hb
  obtain ⟨sZ, sPath, sX, sX', sPhys, sYs, sFixed, -, -, -, -⟩ := degreeTwo_separation T M s.1 W.wf hostIn legs
    physical old root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs
    W.stemsApart W.leafOlds d z
  obtain ⟨shZ, shX', shAt⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M s.1 hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  obtain ⟨-, -, sub₀, p₀, sub₁, p₁, X₀, H⟩ := T.tag0WriteA_degreeTwoHyps M s.1 W.wf hostIn legs physical old root stem
    fringe W.nodes W.phys W.ends W.copyLegs W.paths W.chains W.leaves W.hostWord hostIn' W.hostOutWord W.coloured d z
    shZ shX' shAt (z.vertices W.coloured) (tag0Rename M hostIn stem fringe d s.freshBase) (sweepName s.freshBase 0 0)
    (sweepName s.freshBase 0 1) (sweepName s.freshBase 0 2) (clearChain s.freshBase 2 Ox 0) (sweepName s.freshBase 2 0)
    (chainOut (sweepName s.freshBase 2 0) (clearChain s.freshBase 2 Ox 0)) (clearChain s.freshBase 3 Ox' 0)
    (sweepName s.freshBase 3 0) (chainOut (sweepName s.freshBase 3 0) (clearChain s.freshBase 3 Ox' 0)) sZ sPath sX
    sX' sPhys sYs sFixed fresh freshOut ne (clearChain_fst s.freshBase 2 Ox 0) rfl ne'
    (clearChain_fst s.freshBase 3 Ox' 0) rfl
  set m₀ := s.1.extendWords [.empty] with hm₀
  set m₁ := T.permCopy m₀ (legs (M.vertex dx)) (root dx :: Ox) with hm₁
  set m₂ := T.permCopy m₁ (legs (M.vertex dx')) (root dx' :: Ox') with hm₂
  -- the words and names of the drawing are kept by the empty word and the two listings
  have word₁ : ∀ e, macroWord m₁ e = macroWord m₀ e := fun e =>
    macroWord_replaceRegion m₀ _ _ [] [] e List.not_mem_nil List.not_mem_nil
  have word₂ : ∀ e, macroWord m₂ e = macroWord m₁ e := fun e =>
    macroWord_replaceRegion m₁ _ _ [] [] e List.not_mem_nil List.not_mem_nil
  have wordsKept : ∀ e, macroWord m₂ e = macroWord s.1 e := fun e => by
    rw [word₂, word₁]
    exact macroWord_extendEmpty s.1 W.wf e
  have hb₂ : ∀ e ∈ m₂.2.1.map Prod.fst, e < s.freshBase := fun e he =>
    hb e (T.permCopy_names' m₀ _ _ e (T.permCopy_names' m₁ _ _ e he))
  -- the empty word
  have wf₀ : m₀.WellFormed := s.1.wellFormed_extendWords W.wf _
  obtain ⟨c₁, lr₁⟩ := T.extendWords_carries listOne tsrc s [.empty] shape.wiring W.wf lr
  have o₁ : CarriesOwners T listOne tsrc s (s.afterMove m₀ []) := fun _ hs =>
    T.extendWords_owners listOne tsrc s [.empty] shape.wiring W.wf hs
  have rec₀ : WiringWellFormed (s.afterMove m₀ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using shape.wiring
  -- the listing of the legs of the COPY node of `x`
  have mem₀ : copyNode T.L (legs (M.vertex dx)) ∈ m₀.2.2 := sub₀.subset (List.mem_singleton_self _)
  have phys₀ : ∀ e ∈ legs (M.vertex dx), ∀ a ∈ macroWord m₀ e, a.1 ∉ T.oldLetters := fun e he a ha => by
    rw [macroWord_extendEmpty s.1 W.wf e, W.copy_leg_word dxB e he, List.mem_singleton] at ha
    rw [ha]
    exact T.strand_not_old _
  obtain ⟨c₂, lr₂⟩ := T.permCopy_carries listOne tsrc (s.afterMove m₀ []) (legs (M.vertex dx)) (root dx :: Ox) p₀ rec₀
    wf₀ (m₀.2.2.erase (copyNode T.L (legs (M.vertex dx)))) (List.perm_cons_erase mem₀) phys₀ lr₁
  have o₂ : CarriesOwners T listOne tsrc (s.afterMove m₀ []) ((s.afterMove m₀ []).afterMove m₁ []) := fun _ hs =>
    T.permCopy_owners listOne tsrc (s.afterMove m₀ []) (legs (M.vertex dx)) (root dx :: Ox) p₀ rec₀ wf₀
      (m₀.2.2.erase (copyNode T.L (legs (M.vertex dx)))) (List.perm_cons_erase mem₀) phys₀ hs
  -- the listing of the legs of the COPY node of `x'`
  have wf₁ : m₁.WellFormed := (T.permCopy_spec m₀ wf₀ (legs (M.vertex dx)) (root dx :: Ox) p₀ _
    (List.perm_cons_erase mem₀)).2.1
  have rec₁ : WiringWellFormed ((s.afterMove m₀ []).afterMove m₁ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using shape.wiring
  have mem₁ : copyNode T.L (legs (M.vertex dx')) ∈ m₁.2.2 := sub₁.subset (List.mem_singleton_self _)
  have phys₁ : ∀ e ∈ legs (M.vertex dx'), ∀ a ∈ macroWord m₁ e, a.1 ∉ T.oldLetters := fun e he a ha => by
    rw [word₁, macroWord_extendEmpty s.1 W.wf e, W.copy_leg_word dx'B e he, List.mem_singleton] at ha
    rw [ha]
    exact T.strand_not_old _
  obtain ⟨c₃, lr₃⟩ := T.permCopy_carries listOne tsrc ((s.afterMove m₀ []).afterMove m₁ []) (legs (M.vertex dx'))
    (root dx' :: Ox') p₁ rec₁ wf₁ (m₁.2.2.erase (copyNode T.L (legs (M.vertex dx')))) (List.perm_cons_erase mem₁)
    phys₁ lr₂
  have o₃ : CarriesOwners T listOne tsrc ((s.afterMove m₀ []).afterMove m₁ [])
      (((s.afterMove m₀ []).afterMove m₁ []).afterMove m₂ []) := fun _ hs =>
    T.permCopy_owners listOne tsrc ((s.afterMove m₀ []).afterMove m₁ []) (legs (M.vertex dx')) (root dx' :: Ox') p₁
      rec₁ wf₁ (m₁.2.2.erase (copyNode T.L (legs (M.vertex dx')))) (List.perm_cons_erase mem₁) phys₁ hs
  -- the two ends of the old ribbons
  have opp₀ : OldOpposite T.oldLetters m₀ :=
    OldOpposite.extendWords (m := s.1) shape.opposite (NamesOK.of_wellFormed W.wf) _
  have opp₁ := T.oldOpposite_permCopy m₀ opp₀ (legs (M.vertex dx)) (root dx :: Ox) sub₀ fun x hx => p₀.subset hx
  have opp₂ := T.oldOpposite_permCopy m₁ opp₁ (legs (M.vertex dx')) (root dx' :: Ox') sub₁ fun x hx => p₁.subset hx
  -- the events of the move read the words of the drawing before it
  have hEv : T.degreeTwoEvents m₂ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) (root dx) Ox
      (stem dx) (hostIn dx) (hostName (M.name dx)) (fringe dx) (fringe dz) (hostIn dx') Ox' (stem dx')
      (tag0Rename M hostIn stem fringe d s.freshBase) s.freshBase s.1.1.length =
      T.tag0EventsA M hostIn legs root stem fringe d s.freshBase s.1 := by
    have e₁ := passEventsOpt_congr (m := m₂) (m' := s.1) (fun j => sweepName s.freshBase 1 (3 + j))
      (tag0Rename M hostIn stem fringe d s.freshBase)
      (fringe dx ++ (fringe dz).map (FringeLeaf.renameAll (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz))
        (stem dz))))) (sweepName s.freshBase 0 1) (sweepName s.freshBase 0 2) fun e _ => wordsKept e
    have e₃ := clearStepEvents_congr (m := m₂) (m' := s.1) s.freshBase 3 Ox' (stem dx') fun y _ => wordsKept y
    unfold degreeTwoEvents
    rw [e₁, e₃, ← List.append_assoc]
    rfl
  have rec₂ : WiringWellFormed ((((s.afterMove m₀ []).afterMove m₁ []).afterMove m₂ []).wiring ++
      T.degreeTwoEvents m₂ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) (root dx) Ox
        (stem dx) (hostIn dx) (hostName (M.name dx)) (fringe dx) (fringe dz) (hostIn dx') Ox' (stem dx')
        (tag0Rename M hostIn stem fringe d s.freshBase) s.freshBase s.1.1.length) := by
    have r := (tag0StateA_record M hostIn legs physical old root stem fringe d z s W h₁ h₂ shape.wiring).1
    rw [tag0StateA_wiring] at r
    rw [hEv]
    simpa only [MacroState.wiring_afterMove, List.append_nil] using r
  -- the degree-two move
  obtain ⟨⟨c₄, -⟩, o₄⟩ := DegreeTwoHyps.carriesOwners T listOne tsrc
    (st := ((s.afterMove m₀ []).afterMove m₁ []).afterMove m₂ []) H T.matesOn_old opp₂ hb₂ (fun _ => ⟨_, rfl⟩) rec₂
    lr₃ emptyL
  refine ⟨(((c₁.trans c₂).trans c₃).on.trans c₄).of_eq ?_,
    (CarriesOwners.trans_on ((c₁.trans c₂).trans c₃).on
      (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ o₁ o₂) o₃) o₄).of_eq ?_⟩
  all_goals
    rw [MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, MacroState.afterMove_afterMove,
      List.nil_append, List.nil_append, List.nil_append]
    unfold tag0StateA
    congr 1

end ReplayTable

end SymPlGH.Record.Direct
