module

public import SymPlGH.Even.Direct.CornerPassLabels
public import SymPlGH.Even.Direct.StepOptLabels
public import SymPlGH.Even.Direct.LabelCarry
public import SymPlGH.Even.Direct.LabelReplayFacts
public import SymPlGH.Even.Direct.OwnerCarry
public import SymPlGH.Even.Direct.StepOwnersAt

/-!
# The labels through the corner pass when the path may be empty

Lemmas 14.8, 14.9, 14.23 and 14.34. The writers pass a corner over a host
path only when the path has leaves (`ReplayTable.passOpt`), with the events of the pass only then. Either way the step
carries the label invariants and keeps the replay facts the label lemmas read (`ReplayTable.passOpt_carries`): an empty
path keeps the drawing and writes no event, a move that carries everything (`ReplayTable.sameDrawing_carries`, the case
without words of `ReplayTable.extendWords_carries`), and a path with leaves is the corner pass
(`ReplayTable.passStep_labels`), whose two grouping junctions read ribbons of old letters
(`ReplayTable.passStep_newOwners`). The step also carries the owner labels (`ReplayTable.passOpt_carriesOwners`): the
new owners of the pass are typed by the labels of their ports (`ReplayTable.passStep_newOwnersTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

variable {T} in
/-- **The new owners of a corner pass read ribbons of old letters**: its two grouping junctions read the concatenated
word of the crossings of the passed leaves, the crossed ribbons and their renamed copies. -/
theorem passStep_newOwners {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf}
    {ℓ a b h₀ g B B' e₀ : ℕ} {tmp : ℕ → ℕ}
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (oldsOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord st.1 e, x.1 ∈ T.oldLetters)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e) :
    ∀ v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)), ∀ recipe,
      v.1 = .inr recipe → ∀ q ∈ v.2, ∀ x ∈ macroWord st'.1 q.1, x.1 ∈ T.oldLetters := by
  obtain ⟨kept, wB, wB'⟩ := T.passStep_bundleWords h BNew B'New
  have bundleOld : ∀ x ∈ crossWord (macroWord st.1) (pathCrossings fs), x.1 ∈ T.oldLetters :=
    old_crossWord _ _ _ fun e he => oldsOld e ((pathCrossings_perm fs).subset he)
  intro v hv recipe hr q hq x hx
  simp only [bundlePassNodes, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | hv | rfl
  · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hq
    rcases hq with rfl | ⟨p, hp, rfl⟩
    · exact bundleOld x (by rw [← wB']; exact hx)
    · have he : p.1 ∈ fs.flatMap leafOld := (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
      exact oldsOld p.1 he x (by rw [← (kept p.1 he).2.2.1]; exact hx)
  · exact absurd hr (by simp [stripNode])
  · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨p, hp, rfl⟩ | rfl
    · have he : p.1 ∈ fs.flatMap leafOld := (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
      exact oldsOld p.1 he x (by rw [← σWord p.1 he]; exact hx)
    · exact bundleOld x (by rw [← wB]; exact hx)
  · obtain ⟨f, -, hf⟩ := List.mem_flatMap.mp hv
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | hf | rfl
    · exact absurd hr (by simp [decoderNode])
    · rw [linkNodes_label _ _ _ v hf] at hr
      exact absurd hr (by simp)
    · exact absurd hr (by simp [cornerNode])
  · exact absurd hr (by simp [cornerNode])

variable {T} in
/-- **The new strips of a corner pass read old letters on their `Y` ribbons**: the strip of the bundled wires reads the
concatenated word of the crossings, and the strips of the passed leaves read the renamed copies of old ribbons. -/
theorem passStep_newStripYs {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf}
    {ℓ a b h₀ g B B' e₀ : ℕ} {tmp : ℕ → ℕ}
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (oldsOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord st.1 e, x.1 ∈ T.oldLetters)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e) :
    ∀ v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)), ∀ (sh : Bool)
      (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ x ∈ macroWord st'.1 yIn, x.1 ∈ T.oldLetters) ∧ ∀ x ∈ macroWord st'.1 yOut, x.1 ∈ T.oldLetters := by
  obtain ⟨-, wB, wB'⟩ := T.passStep_bundleWords h BNew B'New
  have bundleOld : ∀ x ∈ crossWord (macroWord st.1) (pathCrossings fs), x.1 ∈ T.oldLetters :=
    old_crossWord _ _ _ fun e he => oldsOld e ((pathCrossings_perm fs).subset he)
  have renamedOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord st'.1 (σ e), x.1 ∈ T.oldLetters :=
    fun e he x hx => oldsOld e he x (by rw [← σWord e he]; exact hx)
  intro v hv sh legIn yIn yOut legOut hst
  unfold bundlePassNodes at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (rfl | rfl | rfl) | hv | rfl
  · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    exact ⟨fun x hx => bundleOld x (by rw [← wB]; exact hx), fun x hx => bundleOld x (by rw [← wB']; exact hx)⟩
  · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])
  · obtain ⟨f', hf', hvf⟩ := List.mem_flatMap.mp hv
    have fields := congrArg (fun L => (f'.shore, f'.decoder, f'.input, f'.leg, f'.links) ∈ L)
      (shiftPath_fields h₀ (fs.map (renameLeaf σ)) a)
    simp only [eq_iff_iff] at fields
    obtain ⟨f₁, hf₁, e₁⟩ := List.mem_map.mp (fields.mp (List.mem_map_of_mem hf'))
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf₁
    simp only [renameLeaf, Prod.mk.injEq] at e₁
    obtain ⟨es, -, -, el, elk⟩ := e₁
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hvf
    rcases hvf with rfl | hvs | rfl
    · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl) _ _ _ _ _)
    · rw [← es, ← el, ← elk] at hvs
      obtain ⟨l, hl, lI, lO, rfl, -⟩ := linkNodes_renamed_strip (T.strip f.shore) σ f.leg f.links v hvs
      simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
      obtain ⟨-, -, rfl, -, rfl⟩ := hst
      have h₁ : l.1 ∈ fs.flatMap leafOld :=
        List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩)⟩
      have h₂ : l.2.1 ∈ fs.flatMap leafOld := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩
      exact ⟨renamedOld _ h₁, renamedOld _ h₂⟩
    · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)

variable {T} in
/-- **The new owners of a corner pass are typed by the labels of their ports** (Lemmas 14.8 and 14.34): its two grouping
junctions read the concatenated word of the crossings of the passed leaves, the crossed ribbons and their renamed
copies (`passJunctions_ownerLabels`); its other new nodes are coupons. -/
theorem passStep_newOwnersTyped {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf}
    {ℓ a b h₀ g B B' e₀ : ℕ} {tmp : ℕ → ℕ}
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (oldsIn : ∀ e ∈ fs.flatMap leafOld, e ∈ st.1.ribbonNames)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ st.1.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ≠ g ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e)
    (lens : ∀ e ∈ fs.flatMap leafOld,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length)
    (freshT : ∀ j, replayRecord (startsLabelled st.strands) st.wiring (tmp j) = [])
    (freshB : replayRecord (startsLabelled st.strands) st.wiring B = [])
    (freshB' : replayRecord (startsLabelled st.strands) st.wiring B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (startsLabelled st.strands) st.wiring (σ e) = []) :
    ∀ v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)), ∀ recipe,
      v.1 = .inr recipe → OwnerTyped st'.1.1 listOne tsrc recipe (v.2.flatMap (portLabels st')) := by
  have hpl : portLabels (st.afterMove st'.1 (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')) =
      portLabels st' := funext (portLabels_congr h.strands.symm h.wiring.symm)
  have emptyD : st'.1.1.word e₀ = [] := (h.word_cross_old helen).trans empty
  have hw : (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length =
      (crossWord (macroWord st.1) (pathCrossings fs)).length := by
    rw [h.word_crossAt (by omega)]
  have ndσ : ((fs.flatMap leafOld).map σ).Nodup := ndFresh.sublist (List.sublist_append_left _ _)
  have nd₂ : (g :: B :: B' :: (h₀ :: pathInternal fs)).Nodup := ndFresh.sublist (List.sublist_append_right _ _)
  have BB' : B ≠ B' := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd₂).2).1 (by rw [e]; exact List.mem_cons_self)
  have BNew : B ∉ st.1.ribbonNames := freshNew B (by simp)
  have B'New : B' ∉ st.1.ribbonNames := freshNew B' (by simp)
  have σNew : ∀ e ∈ fs.flatMap leafOld, σ e ∉ st.1.ribbonNames := fun e he =>
    freshNew _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have σB : ∀ e ∈ fs.flatMap leafOld, σ e ≠ B ∧ σ e ≠ B' := fun e he =>
    ⟨(List.nodup_append.mp ndFresh).2.2 _ (List.mem_map_of_mem he) _ (by simp),
      (List.nodup_append.mp ndFresh).2.2 _ (List.mem_map_of_mem he) _ (by simp)⟩
  have tmpNe' : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e := fun j =>
    ⟨(tmpNe j).1, (tmpNe j).2.1, fun e he => ⟨fun e' => tmpNew j (e' ▸ oldsIn e he), (tmpNe j).2.2.2 e he⟩⟩
  have outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e' := fun e he =>
    ⟨fun e' => BNew (e' ▸ oldsIn e he), fun e' => B'New (e' ▸ oldsIn e he), (σB e he).1.symm, (σB e he).2.symm,
      fun e' he' h' => σNew e he (h' ▸ oldsIn e' he')⟩
  have junctions := passJunctions_ownerLabels listOne tsrc st st'.1 tmp σ inj fs B B' e₀
    (st.1.crossAt (pathCrossings fs)) emptyD hw lens freshT freshB freshB' freshσ BB' ndσ tmpNe' outNe
  intro v hv recipe hr
  rw [← hpl]
  simp only [bundlePassNodes, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | hv | rfl
  · exact junctions _ List.mem_cons_self recipe hr
  · exact absurd hr (by simp [stripNode])
  · exact junctions _ (by simp) recipe hr
  · obtain ⟨f, -, hf⟩ := List.mem_flatMap.mp hv
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | hf | rfl
    · exact absurd hr (by simp [decoderNode])
    · rw [linkNodes_label _ _ _ v hf] at hr
      exact absurd hr (by simp)
    · exact absurd hr (by simp [cornerNode])
  · exact absurd hr (by simp [cornerNode])

/-- **A move that extends the word program and writes no event carries the labels and keeps the replay facts.** -/
theorem extendWords_carries (st : MacroState) (more : WordProgram) (rec : WiringWellFormed st.wiring)
    (wf : st.1.WellFormed) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    CarriesLabels T listOne tsrc st (st.afterMove (st.1.extendWords more) []) ∧
      LabelReplay T (st.afterMove (st.1.extendWords more) []) (replayRecord L []) := by
  have items := T.extendWords_labels listOne tsrc st more rec wf
  exact ⟨CarriesLabels.of_items items, lr.step items.1 (lr.replays.extendWords (NamesOK.of_wellFormed wf) more)
    (fun _ h => absurd h List.not_mem_nil) fun _ h => absurd h List.not_mem_nil⟩

/-- **A move that keeps the drawing and writes no event carries the labels and keeps the replay facts**: the extension
by no words. -/
theorem sameDrawing_carries (st : MacroState) (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    CarriesLabels T listOne tsrc st (st.afterMove st.1 []) ∧
      LabelReplay T (st.afterMove st.1 []) (replayRecord L []) := by
  have h := T.extendWords_carries listOne tsrc st [] rec wf lr
  rwa [Macro.extendWords_nil] at h

/-- **The corner pass of a path that may be empty carries the label invariants and the owner labels and keeps the
replay facts** (Lemmas 14.8, 14.23 and 14.34): the hypotheses of the corner pass, the labelled letters empty on the
names its events write, and the replay of the new drawing, with the events of the pass when the path has leaves; the
new owners of the pass are typed by the labels of their ports (`passStep_newOwnersTyped`). -/
theorem passOpt_carriesOwners (st : MacroState) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex)
    (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord st.1) f)
    (hostsOld : ∀ f ∈ fs, macroWord st.1 f.hostOut = [(T.L.host,false)])
    (hostsIn : ∀ f ∈ fs, macroWord st.1 f.hostIn = [(T.L.host,false)])
    (wh₀ : macroWord st.1 h₀ = [(T.L.host,false)]) (wa : macroWord st.1 a = [(T.L.host,false)])
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ st.1.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)]) (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ e ∈ fs.flatMap leafOld, T.MatesOn (macroWord st.1 e))
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ≠ g ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e)
    (rec : WiringWellFormed (st.wiring ++
      if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
    (opp : ∀ f ∈ fs, (f.input, true) ∈ st.1.2.2.flatMap Prod.snd)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = [])
    (replays : ReplaysOn T.oldLetters (T.passOpt st.1 s σ fs ℓ a b h₀ g B B' e₀)
      (replayRecord L (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.passOpt st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')) ∧
      LabelReplay T (st.afterMove (T.passOpt st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
        (replayRecord L (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.passOpt st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')) := by
  by_cases hfs : fs = []
  · subst hfs
    simp only [↓reduceIte] at rec replays ⊢
    rw [List.append_nil] at rec
    rw [show T.passOpt st.1 s σ [] ℓ a b h₀ g B B' e₀ = st.1 by simp [passOpt]]
    exact ⟨T.sameDrawing_carries listOne tsrc st rec wf lr, fun _ ho => T.sameDrawing_owners listOne tsrc st rec wf ho⟩
  · simp only [hfs, ↓reduceIte] at rec replays ⊢
    have hp : T.passOpt st.1 s σ fs ℓ a b h₀ g B B' e₀ = T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀ := by
      simp [passOpt, hfs]
    rw [hp] at replays ⊢
    -- the old ribbons of the passed leaves
    have hv : ∀ v ∈ cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T), v ∈ st.1.2.2 :=
      fun v hv => hn.symm.subset (List.mem_append_left _ hv)
    have oldsIn : ∀ e ∈ fs.flatMap leafOld, e ∈ st.1.ribbonNames := fun e he => by
      obtain ⟨v, hv', q, hq, rfl⟩ := T.leafOld_port fs he
      exact wf.ports v (hv v (List.mem_cons_of_mem _ hv')) q hq
    have oldsOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord st.1 e, x.1 ∈ T.oldLetters :=
      T.leafOld_old (macroWord st.1) fs shapes
    have lens : ∀ e ∈ fs.flatMap leafOld,
        (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length :=
      fun e he => lr.lens (oldsIn e he) (oldsOld e he)
    have fT := fun j => lr.nil (freshT j)
    have fB := lr.nil freshB
    have fB' := lr.nil freshB'
    have fσ := fun e he => lr.nil (freshσ e he)
    have items := T.passStep_labels listOne tsrc st s σ fs ℓ a b h₀ g B B' e₀ tmp X wf hn hfs pathOld ndOld shapes
      hostsOld hostsIn wh₀ wa ℓOld aOld freshNew ndFresh wℓ empty helen mates inj tmpNew tmpNe rec lens fT fB fB' fσ
      (lr.hlen_owners wf) opp
    have ℓIn : ℓ ∈ st.1.ribbonNames := wf.ports _ (hv _ List.mem_cons_self) (ℓ, false) (by simp [cornerNode])
    obtain ⟨-, σw, -, -⟩ := T.passStep_words st.1 wf s σ fs ℓ a b h₀ g B B' e₀ ndFresh freshNew
      (T.passStep_internalIn st.1 wf s ℓ a h₀ fs hv) ℓIn oldsIn
    exact ⟨⟨CarriesLabels.of_items items, lr.step items.1 replays
      (passStep_newOwners items.1 (freshNew B (by simp)) (freshNew B' (by simp)) oldsOld σw)
      (passStep_newStripYs items.1 (freshNew B (by simp)) (freshNew B' (by simp)) oldsOld σw)⟩,
      fun _ ho => items.1.ownerLabels ho (passStep_newOwnersTyped listOne tsrc items.1 empty helen oldsIn freshNew
        ndFresh inj tmpNew tmpNe lens fT fB fB' fσ)⟩

end ReplayTable

end SymPlGH.Record.Direct
