module

public import SymPlGH.Even.Direct.LabelCarrySteps
public import SymPlGH.Even.Direct.BundleChainLabels
public import SymPlGH.Even.Direct.Tag3.Tag3Clear

/-!
# The labels through the steps of the clearing of a white bigon

Lemma 14.7, Theorem 14.10 and Lemmas 14.23 and 14.34. On the
data of a written drawing, each step of the clearing of a white bigon carries the labels from a state whose drawing is
that of the data, with labelled letters empty on the names of the steps from it on: the reading of a COPY node from
another leg (`ReplayTable.rotateD_labelStep`), the clearing through a COPY node (`ReplayTable.clearRootD_labelStep`) and
the strip on the empty word (`ReplayTable.insertRootD_labelStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The legs of a COPY node of written data carry no old letter**: they are roots of stems, whose words are the
strand letter of the shore. -/
theorem WrittenData.legs_phys {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {v : ℕ} (hv : v ∈ M.vertexReps) :
    ∀ e ∈ legs v, ∀ a ∈ macroWord m e, a.1 ∉ T.oldLetters := by
  intro e he a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((W.copyLegs v hv).subset he)
  have hkB := (List.mem_filter.mp hk).1
  rw [(W.chains k hkB).1 (root k) (head_mem_linkLegs _ _), List.mem_singleton] at ha
  rw [ha]
  exact T.strand_notOld _

/-- **Reading a COPY node from another leg carries the labels**, with the same labelled letters (Theorem 14.10). -/
theorem rotateD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {v : ℕ} (hv : v ∈ M.vertexReps)
    (l' : List ℕ) (rot : (D.legs v).IsRotated l') (st : MacroState) (hst : st.1 = D.m)
    (rec : WiringWellFormed st.wiring) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    LabelStep T listOne tsrc st (st.afterMove (T.rotateD D v l').m []) L := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D.m := hst
  have hn := WrittenData.copy_layout T W hv
  have phys := WrittenData.legs_phys T W hv
  obtain ⟨c, lr'⟩ := T.permCopy_carries listOne tsrc (D.m, r) (D.legs v) l' rot.perm rec W.wf _ hn phys lr
  exact ⟨⟨c, lr'⟩, fun _ ho => T.permCopy_owners listOne tsrc (D.m, r) (D.legs v) l' rot.perm rec W.wf _ hn phys ho⟩

/-- Three names of distinct slots of one step are distinct. -/
theorem sweepName_three_nodup (b kk : ℕ) {i j l : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    [sweepName b kk i, sweepName b kk j, sweepName b kk l].Nodup := by
  have inj : ∀ {x y : ℕ}, sweepName b kk x = sweepName b kk y → x = y := fun h => (sweepName_injective b h).2
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hij (inj h), fun h => hil (inj h)⟩
  · simp only [List.mem_singleton]
    exact fun h => hjl (inj h)

/-- **The strip on the empty word at the root of `i` carries the labels**, with the same labelled letters, when they
are empty on the names of its step (Section 14). -/
theorem insertRootD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (others : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: others) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m)
    (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) (st : MacroState) (hst : st.1 = D.m)
    (rec : WiringWellFormed st.wiring) {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (emp : ∀ j, L (sweepName b kk j) = []) :
    LabelStep T listOne tsrc st (st.afterMove (T.insertRootD M D i others b kk e₀).m []) L := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D.m := hst
  have vi : M.vertex i ∈ M.vertexReps := W.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  have hn := WrittenData.copy_layout T W vi
  rw [hl] at hn
  have phys : ∀ e ∈ others, ∀ a ∈ macroWord D.m e, a.1 ∉ T.oldLetters := fun e he =>
    WrittenData.legs_phys T W vi e (by rw [hl]; exact List.mem_cons_of_mem _ he)
  have wra : macroWord D.m (D.root i) = [(T.L.strand (M.shore i),false)] :=
    (W.chains i hi).1 _ (head_mem_linkLegs _ _)
  have new : ∀ e ∈ [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2], e ∉ D.m.ribbonNames := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact slots.fresh _
  have nd := sweepName_three_nodup b kk (i := 0) (j := 1) (l := 2) (by omega) (by omega) (by omega)
  obtain ⟨c, lr'⟩ := T.insertStrip_carries listOne tsrc (D.m, r) (M.shore i) (D.root i) _ _ _ e₀ others rec W.wf _ hn
    wra new nd empty helen phys lr (emp 1) (emp 2)
  exact ⟨⟨c, lr'⟩, fun _ ho => T.insertStrip_owners listOne tsrc (D.m, r) (M.shore i) (D.root i) _ _ _ e₀ others rec
    W.wf _ hn wra new nd empty helen phys (lr.nil (emp 1)) (lr.nil (emp 2)) ho⟩

/-- **The clearing through a COPY node carries the labels**, the labelled letters replayed along its events, when they
are empty on the names of its step (Section 14); nothing when the stem is bare. -/
theorem clearRootD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ds : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: ds.map D.root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (dsne : ds ≠ [])
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (st : MacroState) (hst : st.1 = D.m)
    (rec : WiringWellFormed (st.wiring ++ clearStepEvents D.m b kk (ds.map D.root) (D.stem i)))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emp : ∀ j, L (sweepName b kk j) = []) :
    LabelStep T listOne tsrc st
      (st.afterMove (T.clearRootD M D i ds b kk e₀).m (clearStepEvents D.m b kk (ds.map D.root) (D.stem i)))
      (replayRecord L (clearStepEvents D.m b kk (ds.map D.root) (D.stem i))) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D.m := hst
  by_cases hs : D.stem i = []
  · have eD : (T.clearRootD M D i ds b kk e₀).m = D.m := by simp [clearRootD, hs]
    have eE : clearStepEvents D.m b kk (ds.map D.root) (D.stem i) = [] := by simp [clearStepEvents, hs]
    rw [eD, eE]
    rw [eE, List.append_nil] at rec
    obtain ⟨c, lr'⟩ := T.sameDrawing_carries listOne tsrc (D.m, r) rec W.wf lr
    exact ⟨⟨c, lr'⟩, fun _ ho => T.sameDrawing_owners listOne tsrc (D.m, r) rec W.wf ho⟩
  have dmne : ds.map D.root ≠ [] := by simpa using dsne
  obtain ⟨tsne, tsFst, outNe, apartB, ndts, tsNames, outName⟩ := clearChain_props b kk (ds.map D.root) dmne
  obtain ⟨jo, hjo⟩ := outName
  have BNew := slots.fresh 0
  have B'New : chainOut (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0) ∉ D.m.2.1.map Prod.fst := by
    rw [hjo]; exact slots.fresh jo
  have tsFresh : ∀ x ∈ (clearChain b kk (ds.map D.root) 0).map (·.2.1) ++
      chainMiddles (clearChain b kk (ds.map D.root) 0), x ∉ D.m.2.1.map Prod.fst ∧ x ≠ sweepName b kk 0 ∧
      x ≠ chainOut (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0) := by
    intro x hx
    obtain ⟨j, hj⟩ := tsNames x hx
    exact ⟨by rw [hj]; exact slots.fresh j, (apartB x hx).1, (apartB x hx).2⟩
  obtain ⟨-, -, -, -, -, -, -, X, hn, nd, wO⟩ := T.clearRoot_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe hW hi ds hl hds hs _ tsne tsFst
    (sweepName b kk 0) _ e₀ rfl BNew B'New (Ne.symm outNe) tsFresh ndts empty helen
  have dsOne : ds.map D.root ≠ [] := dmne
  obtain ⟨⟨c, lr', -⟩, o⟩ := T.clearStepOpt_carriesOwners listOne tsrc (D.m, r) W.wf (M.shore i) (D.root i)
    (ds.map D.root) (D.stem i) X b kk e₀ dsOne hn nd (W.chains i hi) wO slots empty helen
    (fun W' h => T.matesOn_old W' h) rec lr emp
  have eD : (T.clearRootD M D i ds b kk e₀).m = T.clearOpt D.m (M.shore i) (D.root i) (D.stem i)
      (clearChain b kk (ds.map D.root) 0) (sweepName b kk 0)
      (chainOut (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0)) e₀ := by
    simp [clearRootD, hs]
  rw [eD]
  exact ⟨⟨c, lr'⟩, o⟩

/-- **The corner of a black dart and its fringe leaves first among the nodes of written data.** -/
theorem WrittenData.pass_layout {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    ∃ Y : List MacroVertex, m.2.2.Perm ((cornerNode (T.L.corner (M.shore i)) (legName (M.name i)) (hostIn i)
      (hostName (M.name i)) :: (fringe i).flatMap (FringeLeaf.nodes T)) ++ Y) :=
  ⟨_, W.nodes_perm_corner_first T hi⟩

/-- A renaming by the identity is no renaming. -/
theorem Macro.rename_self (m : Macro) : m.rename (fun e => e) = m := by
  obtain ⟨ws, rs, vs⟩ := m
  have hv : vs.map (renameNode fun e => e) = vs := by
    conv_rhs => rw [← List.map_id vs]
    exact List.map_congr_left fun v _ => by
      obtain ⟨l, ps⟩ := v
      simp [renameNode]
  simp [Macro.rename, hv]

/-- An exchange of names maps a list holding both names and a third into itself. -/
theorem swap_apply_mem {S : List ℕ} {a b x : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) : Equiv.swap a b x ∈ S := by
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact hb
  · exact ha
  · exact hx

/-- **The corner pass of the clearing carries the labels**, the labelled letters replayed along its events, when they
are empty on the names of its step and the ribbons of old letters have ends of both flags (Section 14): the
pass of the corner over its fringe leaves, then the exchange of the new leg with the corner leg and of the host ribbon
written by the corner with the end of the passed path, which moves ribbons without old letters only. -/
theorem clearPassD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (st : MacroState) (hst : st.1 = D.m) (opp : OldOpposite T.oldLetters D.m)
    (rec : WiringWellFormed (st.wiring ++ passEventsD D i b kk)) {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (emp : ∀ j, L (sweepName b kk j) = []) :
    LabelStep T listOne tsrc st (st.afterMove (T.clearPassD M D i b kk e₀).m (passEventsD D i b kk))
      (replayRecord L (passEventsD D i b kk)) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D.m := hst
  by_cases hfs : D.fringe i = []
  · have eD : (T.clearPassD M D i b kk e₀).m = D.m := by simp [clearPassD, hfs]
    have eE : passEventsD D i b kk = [] := by simp [passEventsD, hfs]
    rw [eD, eE]
    rw [eE, List.append_nil] at rec
    obtain ⟨c, lr'⟩ := T.sameDrawing_carries listOne tsrc (D.m, r) rec W.wf lr
    exact ⟨⟨c, lr'⟩, fun _ ho => T.sameDrawing_owners listOne tsrc (D.m, r) rec W.wf ho⟩
  set fs := D.fringe i with hfs'
  set olds := fs.flatMap leafOld with holds
  set σ := passName b kk 3 olds with hσ
  set tmp : ℕ → ℕ := fun j => sweepName b kk (3 + olds.length + j) with htmp
  set g := sweepName b kk 0 with hg
  set B := sweepName b kk 1 with hB
  set B' := sweepName b kk 2 with hB'
  set ℓ := legName (M.name i) with hℓ
  set a := D.hostIn i with ha
  set bb := D.hostIn (M.face i) with hbb
  set h₀ := hostName (M.name i) with hh₀
  set E := passEvents (fun e => (macroWord D.m e).length) tmp σ fs B B' with hE
  have hEv : passEventsD D i b kk = E := by
    unfold passEventsD
    exact ite_eq_right hfs
  rw [hEv] at rec ⊢
  -- the facts of the pass from the written data
  obtain ⟨ndPath, ℓOld, aOld, -, inI, inOld, inℓ⟩ := W.passSep hi
  have hend : linkEnd (D.root i) (D.stem i) = ℓ := W.ends i hi
  rw [hend] at ℓOld inℓ
  obtain ⟨Y, hn⟩ := WrittenData.pass_layout T W hi
  have path : HostPath h₀ fs bb := W.paths i hi
  have shapes : ∀ f ∈ fs, T.LeafShape (macroWord D.m) f := fun f hf =>
    ⟨(W.leaves i hi f hf).1, (W.leaves i hi f hf).2.1, (W.leaves i hi f hf).2.2.1, (W.leaves i hi f hf).2.2.2.1⟩
  have hostsIn : ∀ f ∈ fs, macroWord D.m f.hostIn = [(T.L.host,false)] := fun f hf => by
    rcases hostPath_hostIn_outs fs _ _ path f hf with h | h
    · rw [h]; exact W.hostWord i hi
    · obtain ⟨f', hf', hfo⟩ := List.mem_map.mp h
      rw [← hfo]; exact W.hostOutWord i hi f' hf'
  have wa : macroWord D.m a = [(T.L.host,false)] :=
    hostInWord_of T M D.m D.hostIn D.fringe W.coloured W.paths W.hostWord W.hostOutWord i hi
  have ndOlds : olds.Nodup := (List.nodup_flatMap.mp W.leafOlds).1 i hi
  obtain ⟨freshNew, ndFresh₀⟩ := passFresh_slots slots ndOlds
  have ndFresh : (olds.map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup := by
    have ndC := ndPath.sublist ((pathInternal_sublist fs).cons_cons _)
    have e : (olds.map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))) =
        ((olds.map σ ++ [g, B, B'])) ++ (h₀ :: pathInternal fs) := by simp
    rw [e]
    refine List.nodup_append.mpr ⟨ndFresh₀, ndC, fun x hx y hy e => ?_⟩
    subst e
    exact freshNew x hx (inI x hy)
  have wℓ : macroWord D.m ℓ = [(T.L.strand (M.shore i),false)] := by
    rw [← hend]; exact (W.chains i hi).1 _ (linkEnd_mem _ _)
  have oldsOld := T.leafOld_old (macroWord D.m) fs shapes
  have mates : ∀ e ∈ olds, T.MatesOn (macroWord D.m e) := fun e he => T.matesOn_old _ (oldsOld e he)
  have inj : Function.Injective tmp := fun x y h => by
    have := (sweepName_injective b h).2
    omega
  have tmpNew : ∀ j, tmp j ∉ D.m.ribbonNames := fun j => slots.fresh _
  have idx : ∀ e ∈ olds, olds.idxOf e < olds.length := fun e he => List.idxOf_lt_length_of_mem he
  have tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ≠ g ∧ ∀ e ∈ olds, tmp j ≠ σ e := fun j =>
    ⟨fun h => by have := (sweepName_injective b h).2; omega,
      fun h => by have := (sweepName_injective b h).2; omega,
      fun h => by have := (sweepName_injective b h).2; omega,
      fun e he h => by have := (sweepName_injective b h).2; have := idx e he; omega⟩
  have oppF : ∀ f ∈ fs, (f.input, true) ∈ D.m.2.2.flatMap Prod.snd := fun f hf => by
    have hx : f.input ∈ olds := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
    exact (opp f.input (inOld _ hx) (oldsOld _ hx)).2
  have freshσ : ∀ e ∈ olds, L (σ e) = [] := fun e _ => emp _
  -- the drawing after the pass and the exchange
  obtain ⟨-, W', via, -, -, -, -, -, rp, -⟩ := T.passCorner_written M D.m D.hostIn D.legs
    (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem D.fringe W hi hfs σ g B B' e₀ freshNew ndFresh₀
    empty helen
  have rep' := (rp tmp inj L lr.replays (fun j => emp _) (emp 1) (emp 2) freshσ
    fun j => ⟨tmpNew j, (tmpNe j).1, (tmpNe j).2.1, (tmpNe j).2.2.2⟩).1
  -- the exchange of names after the pass moves ribbons without old letters
  set m₁ := T.passOpt D.m (M.shore i) σ fs ℓ a bb h₀ g B B' e₀ with hm₁
  let ρ : ℕ ≃ ℕ := (Equiv.swap g ℓ).trans (Equiv.swap h₀ bb)
  have hρ : passSwap g ℓ h₀ bb = ⇑ρ := by
    funext x
    rfl
  have movedSet : ∀ x, ρ x ≠ x → x ∈ [g, ℓ, h₀, bb] := by
    intro x hx
    by_contra hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    apply hx
    show Equiv.swap h₀ bb (Equiv.swap g ℓ x) = x
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1, Equiv.swap_apply_of_ne_of_ne hc.2.2.1 hc.2.2.2]
  have closed : ∀ x ∈ [g, ℓ, h₀, bb], ρ x ∈ [g, ℓ, h₀, bb] := fun x hx =>
    swap_apply_mem (by simp) (by simp) (swap_apply_mem (by simp) (by simp) hx)
  have gNot : g ∉ D.m.ribbonNames := freshNew g (List.mem_append_right _ List.mem_cons_self)
  have strandW : ∀ w : Word, w = [(T.L.strand (M.shore i), false)] →
      w ≠ [] ∧ ∀ z ∈ w, z.1 ∉ T.oldLetters := by
    rintro w rfl
    exact ⟨by simp, fun z hz => by rw [List.mem_singleton.mp hz]; exact T.strand_notOld _⟩
  have hostW : ∀ w : Word, w = [(T.L.host, false)] → w ≠ [] ∧ ∀ z ∈ w, z.1 ∉ T.oldLetters := by
    rintro w rfl
    exact ⟨by simp, fun z hz => by rw [List.mem_singleton.mp hz]; exact T.host_not_old⟩
  have physM' : ∀ y ∈ [g, ℓ, h₀, bb], y ∈ (m₁.rename (passSwap g ℓ h₀ bb)).ribbonNames →
      macroWord (m₁.rename (passSwap g ℓ h₀ bb)) y ≠ [] ∧
        ∀ z ∈ macroWord (m₁.rename (passSwap g ℓ h₀ bb)) y, z.1 ∉ T.oldLetters := by
    intro y hy hym
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rcases via _ hym with ⟨hg', -⟩ | hF
      · exact absurd hg' gNot
      · rcases hF with ⟨e', he', hge, -⟩ | ⟨-, hw⟩ | ⟨hgB, -⟩
        · exfalso
          have := (sweepName_injective b hge).2
          omega
        · exact strandW _ (hw.trans wℓ)
        · exfalso
          rcases hgB with h | h <;> (have := (sweepName_injective b h).2; omega)
    · have hc := (W'.chains i hi).1 _ (linkEnd_mem _ _)
      rw [W'.ends i hi] at hc
      exact strandW _ hc
    · exact hostW _ (W'.hostWord i hi)
    · have hc := hostInWord_of T M _ _ _ W'.coloured W'.paths W'.hostWord W'.hostOutWord i hi
      simp only [passedHostIn, ↓reduceIte] at hc
      exact hostW _ hc
  have nameMove : ∀ e ∈ m₁.ribbonNames, ρ e ∈ (m₁.rename (passSwap g ℓ h₀ bb)).ribbonNames := by
    intro e he
    obtain ⟨⟨e₁, k⟩, hr, rfl⟩ := List.mem_map.mp he
    rw [hρ]
    exact List.mem_map.mpr ⟨(ρ e₁, k), List.mem_map.mpr ⟨(e₁, k), hr, rfl⟩, rfl⟩
  have wordMove : ∀ e, macroWord (m₁.rename (passSwap g ℓ h₀ bb)) (ρ e) = macroWord m₁ e := by
    intro e
    rw [hρ]
    exact macroWord_rename ρ.injective m₁ e
  have moved : ∀ e ∈ m₁.ribbonNames, ρ e ≠ e →
      macroWord m₁ e ≠ [] ∧ ∀ z ∈ macroWord m₁ e, z.1 ∉ T.oldLetters := by
    intro e he hmv
    rw [← wordMove e]
    exact physM' (ρ e) (closed e (movedSet e hmv)) (nameMove e he)
  -- the replay of the record at the drawing of the pass
  have rep₁ : ReplaysOn T.oldLetters m₁ (replayRecord L E) := by
    intro e he hold
    have hfix : ρ e = e := by
      by_contra hmv
      obtain ⟨hne, phys⟩ := moved e he hmv
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
      exact phys z hz (hold z hz)
    have hρe := nameMove e he
    have hw := wordMove e
    rw [hfix] at hρe hw
    rw [← hw] at hold ⊢
    exact rep' e hρe hold
  -- the pass
  have hfsD : ¬ D.fringe i = [] := hfs
  have step₁ : LabelStep T listOne tsrc (D.m, r) (MacroState.afterMove (D.m, r) m₁ E) (replayRecord L E) := by
    have h := T.passOpt_carriesOwners listOne tsrc (D.m, r) (M.shore i) σ fs ℓ a bb h₀ g B B' e₀ tmp Y W.wf hn path
      ndPath shapes (W.hostOutWord i hi) hostsIn (W.hostWord i hi) wa ℓOld aOld freshNew ndFresh wℓ empty helen
      mates inj tmpNew tmpNe (by simp only [hfs, ↓reduceIte]; exact rec) oppF lr (fun j => emp _) (emp 1) (emp 2)
      freshσ (by simp only [hfs, ↓reduceIte]; exact rep₁)
    simp only [hfs, ↓reduceIte] at h
    exact h
  -- the exchange
  have wf₁ : m₁.WellFormed := by
    have h := Macro.wellFormed_rename _ W'.wf ρ.symm ρ.symm.injective
    rw [hρ, Macro.rename_rename] at h
    have e : (fun x => ρ.symm (ρ x)) = fun x => x := funext fun x => ρ.symm_apply_apply x
    rw [e, Macro.rename_self] at h
    exact h
  have step₂ := T.labelStep_renamePhysical listOne tsrc (MacroState.afterMove (D.m, r) m₁ E) ρ wf₁ step₁.1.2 moved
  have eD : (T.clearPassD M D i b kk e₀).m = m₁.rename ρ := by
    rw [← hρ]
    simp only [clearPassD, hfsD, ↓reduceIte]
    rfl
  refine (step₁.trans step₂).of_eq ?_
  rw [MacroState.afterMove_afterMove, List.append_nil, eD]
  rfl

/-- **The bundling of the stem of `i` read from the root carries the labels**, the labelled letters replayed along its
events, when they are empty on the names of its step (Theorem 14.10 and Lemma 14.23). -/
theorem bundleRootD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (st : MacroState) (hst : st.1 = D.m)
    (rec : WiringWellFormed (st.wiring ++ bundleEventsD D.m (D.stem i) b kk)) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) (emp : ∀ k j, kk ≤ k → L (sweepName b k j) = []) :
    LabelStep T listOne tsrc st (st.afterMove (T.bundleRootD M D i b kk e₀).m (bundleEventsD D.m (D.stem i) b kk))
      (replayRecord L (bundleEventsD D.m (D.stem i) b kk)) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D.m := hst
  have R := T.bundleRootD_record M D hW hi ne b kk e₀ slots empty helen D.m.1 ⟨[], by simp⟩
  have rep := (R.replay L lr.replays fun k j hk => emp k j hk).1
  obtain ⟨ndL, LY, -⟩ := W.innerLegs_apart hi
  have nd : (linkLegs (D.root i) (D.stem i) ++ chainYs (D.stem i)).Nodup :=
    List.nodup_append.mpr ⟨ndL, W.stemYs i hi, fun a ha c hc e => LY a ha (e ▸ hc)⟩
  have inj : Function.Injective fun j => sweepName b kk (5 + j) := fun x y h => by
    have := (sweepName_injective b h).2
    omega
  exact T.bundleChainStep_carriesOwners listOne tsrc (D.m, r) (M.shore i) (D.root i) (D.stem i) _ _ e₀
    (fun j => sweepName b kk (5 + j)) _ W.wf ne (W.bundleLayout hi) nd (W.chains i hi) (slots.fresh 3)
    (slots.fresh 4) (fun e => by have := (sweepName_injective b e).2; omega) empty helen inj
    (fun j => slots.fresh _)
    (fun j => ⟨fun e => by have := (sweepName_injective b e).2; omega,
      fun e => by have := (sweepName_injective b e).2; omega⟩)
    rec lr (fun j => emp _ _ le_rfl) (emp _ _ le_rfl) (emp _ _ le_rfl) rep

/-- **The bundling of the stem of `i` read from the corner carries the labels**, the labelled letters replayed along
its events, when they are empty on the names of its step (Theorem 14.10 and Lemma 14.23). -/
theorem bundleCornerD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (st : MacroState) (hst : st.1 = D.m)
    (rec : WiringWellFormed (st.wiring ++ bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emp : ∀ j, L (sweepName b kk j) = []) :
    LabelStep T listOne tsrc st
      (st.afterMove (T.bundleCornerD M D i b kk e₀).m (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk))
      (replayRecord L (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk)) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D.m := hst
  have R := T.bundleCornerD_record M D hW hi ne b kk e₀ slots empty helen D.m.1 ⟨[], by simp⟩
  -- the replay of the new drawing, read from the labelled letters emptied on the later slots
  have rep : ReplaysOn T.oldLetters (T.bundleCornerD M D i b kk e₀).m
      (replayRecord L (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk)) := by
    classical
    let P : ℕ → Prop := fun x => ∃ k j, kk + 1 ≤ k ∧ x = sweepName b k j
    have offP : ∀ x, (x < b ∨ ∃ k j, k < kk + 1 ∧ x = sweepName b k j) → ¬ P x := by
      rintro x hx ⟨k, j, hk, rfl⟩
      exact ne_sweepName_of_before (hx.imp_right fun ⟨k', j', a, e'⟩ => ⟨k', j', by omega, e'⟩) j rfl
    let L' : ℕ → LabelledWord := fun x => if P x then [] else L x
    have rep' : ReplaysOn T.oldLetters D.m L' := fun e he hold => by
      have hP := offP e ((slots e he).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩)
      simp only [L', hP, ↓reduceIte]
      exact lr.replays e he hold
    have fresh' : ∀ k j, kk ≤ k → L' (sweepName b k j) = [] := by
      intro k j hk
      by_cases hP : P (sweepName b k j)
      · simp only [L', hP, ↓reduceIte]
      · simp only [L', hP, ↓reduceIte]
        obtain rfl : k = kk := by
          by_contra hne
          exact hP ⟨k, j, by omega, rfl⟩
        exact emp j
    obtain ⟨r', -⟩ := R.replay L' rep' fresh'
    have in_names : ∀ e ∈ recordNames (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk), ¬ P e := by
      intro e he
      obtain ⟨ev, hev, hm⟩ := List.mem_flatMap.mp he
      obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hm
      exact offP _ (R.names ev hev iv hiv)
    have agree := replayRecord_agree P _ (L := L) (L' := L') (fun x hx => by simp only [L', hx, ↓reduceIte])
      in_names
    intro e he hold
    have slot' : e < b ∨ ∃ k j, k < kk + 1 ∧ e = sweepName b k j := by
      rcases R.kept e he with ⟨he', -⟩ | ⟨k, j, -, hk₂, e'⟩
      · exact (slots e he').imp_right fun ⟨k, j, a, e''⟩ => ⟨k, j, by omega, e''⟩
      · exact Or.inr ⟨k, j, hk₂, e'⟩
    rw [agree e (offP e slot')]
    exact r' e he hold
  have hend : linkEnd (D.root i) (D.stem i) = legName (M.name i) := W.ends i hi
  obtain ⟨ndL, LY, -⟩ := W.innerLegs_apart hi
  have ndY : (chainYs (D.stem i)).Nodup := W.stemYs i hi
  obtain ⟨nodesRev, -⟩ := linkNodes_revLinks (T.strip (M.shore i)) (D.root i) (D.stem i)
  rw [hend] at nodesRev
  have legsRev := revLinks_legs (D.root i) (D.stem i)
  rw [hend] at legsRev
  have ysRev := revLinks_ys (D.root i) (D.stem i)
  have nd : (linkLegs (legName (M.name i)) (revLinks (D.root i) (D.stem i)) ++
      chainYs (revLinks (D.root i) (D.stem i))).Nodup := by
    rw [legsRev]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr ndL, ysRev.nodup_iff.mpr ndY, fun a ha c hc e => ?_⟩
    subst e
    exact LY a (List.mem_reverse.mp ha) (ysRev.subset hc)
  have cw := revLinks_chainWords (W.chains i hi)
  rw [hend] at cw
  have hn : D.m.2.2.Perm (linkNodes (T.strip (M.shore i)) (legName (M.name i)) (revLinks (D.root i) (D.stem i)) ++
      (M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ ((D.fringe i).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k =>
          linkNodes (T.strip (M.shore k)) (D.root k) (D.stem k) ++ (D.fringe k).flatMap (FringeLeaf.nodes T))) ++
        D.old)) := by
    rw [nodesRev]
    exact (W.bundleLayout hi).trans ((List.reverse_perm _).symm.append_right _)
  have inj : Function.Injective fun j => sweepName b kk (5 + j) := fun x y h => by
    have := (sweepName_injective b h).2
    omega
  exact T.bundleChainStep_carriesOwners listOne tsrc (D.m, r) (M.shore i) (legName (M.name i))
    (revLinks (D.root i) (D.stem i)) _ _ e₀ (fun j => sweepName b kk (5 + j)) _ W.wf (revLinks_ne_nil ne) hn nd cw
    (slots.fresh 3) (slots.fresh 4) (fun e => by have := (sweepName_injective b e).2; omega) empty helen inj
    (fun j => slots.fresh _)
    (fun j => ⟨fun e => by have := (sweepName_injective b e).2; omega,
      fun e => by have := (sweepName_injective b e).2; omega⟩)
    rec lr (fun j => emp _) (emp _) (emp _) rep

/-! ## The labels along the clearing -/

/-- **The labels carried along the clearing** from the data `D₀` to the data `D` with the events `E`: from every state
whose drawing is that of `D₀`, whose ribbons of old letters have ends of both flags, whose record stays well formed
with the events and whose labelled letters are empty on the names of the steps, the move to the drawing of `D` with
the events carries the labels, for every list-one flag and table source map. -/
def ClearLabels (D₀ D : ClearData) (b : ℕ) (E : List WiringEvent) : Prop :=
  ∀ (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (st : MacroState) (L : ℕ → LabelledWord),
    st.1 = D₀.m → OldOpposite T.oldLetters D₀.m → WiringWellFormed (st.wiring ++ E) → LabelReplay T st L →
    (∀ k j, L (sweepName b k j) = []) → LabelStep T listOne tsrc st (st.afterMove D.m E) (replayRecord L E)

variable {T}

/-- **The labels are carried along the empty run.** -/
theorem ClearLabels.start {M : LiveMap} {D₀ : ClearData} (hW : D₀.Written T M) (b : ℕ) :
    T.ClearLabels D₀ D₀ b [] := by
  intro listOne tsrc st L hst _ rec lr _
  have W : WrittenData T M D₀.m D₀.hostIn D₀.legs (T.stemPhysical M D₀.root D₀.stem D₀.fringe) D₀.old D₀.root
      D₀.stem D₀.fringe := hW
  obtain ⟨d, r⟩ := st
  obtain rfl : d = D₀.m := hst
  rw [List.append_nil] at rec
  obtain ⟨c, lr'⟩ := T.sameDrawing_carries listOne tsrc (D₀.m, r) rec W.wf lr
  exact ⟨⟨c, lr'⟩, fun _ ho => T.sameDrawing_owners listOne tsrc (D₀.m, r) rec W.wf ho⟩

/-- **A step that carries the labels from the data after the steps before `kk` extends the labels of the run**, from
the facts of the run. -/
theorem ClearLabels.step {ws : WordProgram} {M : LiveMap} {D₀ D D' : ClearData} {b kk e₀ : ℕ}
    {E E' : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) (CL : T.ClearLabels D₀ D b E)
    (hstep : ∀ (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (st₁ : MacroState) (L₁ : ℕ → LabelledWord),
      st₁.1 = D.m → OldOpposite T.oldLetters D.m → WiringWellFormed (st₁.wiring ++ E') → LabelReplay T st₁ L₁ →
      (∀ k j, kk ≤ k → L₁ (sweepName b k j) = []) →
      LabelStep T listOne tsrc st₁ (st₁.afterMove D'.m E') (replayRecord L₁ E')) :
    T.ClearLabels D₀ D' b (E ++ E') := by
  intro listOne tsrc st L hst opp rec lr emp
  have rec₁ : WiringWellFormed (st.wiring ++ E) :=
    wiringWellFormed_of_append_left (by rwa [← List.append_assoc] at rec)
  have h₁ := CL listOne tsrc st L hst opp rec₁ lr emp
  have rp := S.record.replay L (hst ▸ lr.replays) fun k j _ => emp k j
  have h₂ := hstep listOne tsrc (st.afterMove D.m E) (replayRecord L E) rfl (S.record.opposite opp)
    (by rw [MacroState.wiring_afterMove, List.append_assoc]; exact rec) h₁.1.2 rp.2
  exact LabelStep.afterMove h₁ h₂

/-- **A step without events that carries the labels extends the labels of the run.** -/
theorem ClearLabels.stepNil {ws : WordProgram} {M : LiveMap} {D₀ D D' : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) (CL : T.ClearLabels D₀ D b E)
    (hstep : ∀ (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (st₁ : MacroState) (L₁ : ℕ → LabelledWord),
      st₁.1 = D.m → WiringWellFormed st₁.wiring → LabelReplay T st₁ L₁ →
      (∀ k j, kk ≤ k → L₁ (sweepName b k j) = []) → LabelStep T listOne tsrc st₁ (st₁.afterMove D'.m []) L₁) :
    T.ClearLabels D₀ D' b E := by
  have h := ClearLabels.step (E' := []) S CL fun listOne tsrc st₁ L₁ h₁ _ rec lr emp => by
    rw [List.append_nil] at rec
    exact hstep listOne tsrc st₁ L₁ h₁ rec lr emp
  rw [List.append_nil] at h
  exact h

variable (T) in
/-- **The clearing of a white bigon carries the labels** (Theorem 14.10 and Lemmas 14.23 and 14.34): the eight steps of
the
clearing (`tag3ClearD`), each carrying the labels from the data of the facts of the steps before it. -/
theorem tag3ClearD_labels (M : LiveMap) (D₀ : ClearData) (hW : D₀.Written T M) (hF : D₀.Faces T M) {d : ℕ}
    (bg : M.WhiteBigonAt d) (b e₀ : ℕ) (slots : SlotsBelow b 0 D₀.m) (empty : D₀.m.1.word e₀ = [])
    (helen : e₀ < D₀.m.1.length) (dsx bsx : List ℕ)
    (hx : D₀.legs (M.vertex (M.face (M.bigonQ d))) = bsx.map D₀.root)
    (rx : bsx.IsRotated (M.face (M.bigonQ d) :: dsx))
    (hdsx : (M.face (M.bigonQ d) :: dsx).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonQ d))))
    (adjx : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonQ d) :: dsx = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lastx : ∀ z, dsx.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonQ d))
    (dsy bsy : List ℕ) (hy : D₀.legs (M.vertex (M.face (M.bigonP d))) = bsy.map D₀.root)
    (ry : bsy.IsRotated (M.face (M.bigonP d) :: dsy))
    (hdsy : (M.face (M.bigonP d) :: dsy).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonP d))))
    (adjy : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonP d) :: dsy = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lasty : ∀ z, dsy.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonP d)) :
    T.ClearLabels D₀ (T.tag3ClearD M D₀ d b e₀ dsx dsy) b (T.tag3ClearEvents M D₀ d b e₀ dsx dsy) := by
  have col := hW.coloured
  have sh := hW.shored
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, nd4, ⟨vxP, vyQ, vxy⟩⟩ := bg.byShore col sh
  set pD := M.bigonP d with hpD
  set qD := M.bigonQ d with hqD
  set pS := M.face qD with hpS
  set qS := M.face pD with hqS
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at nd4
  obtain ⟨⟨pq, pqS, ppS⟩, ⟨qqS, qpS⟩, qSpS⟩ := nd4
  have jQ : M.pair (M.rotBefore qD) ≠ pD := by
    intro e
    have := (col.face_prev qDB).2
    rw [e] at this
    exact qqS (this.symm ▸ rfl) |>.elim
  have S₀ := StepFacts.start T hW hF slots empty helen (ws := D₀.m.1) ⟨[], by simp⟩
  have CL₀ := ClearLabels.start (T := T) hW b
  -- step 0: the pass of `pD`
  set D₁ := T.clearPassD M D₀ pD b 0 e₀ with hD₁
  have CL₁ := ClearLabels.step S₀ CL₀ fun listOne tsrc st₁ L₁ h opp rec lr emp =>
    T.clearPassD_labelStep listOne tsrc M D₀ S₀.written pDB b 0 e₀ S₀.slots S₀.empty S₀.helen st₁ h opp rec lr
      fun j => emp 0 j le_rfl
  obtain ⟨S₁, fr₁⟩ := StepFacts.pass T S₀ pDB
  rw [List.nil_append] at S₁ CL₁
  -- step 1: the pass of `qD`
  set D₂ := T.clearPassD M D₁ qD b 1 e₀ with hD₂
  have CL₂ := ClearLabels.step S₁ CL₁ fun listOne tsrc st₁ L₁ h opp rec lr emp =>
    T.clearPassD_labelStep listOne tsrc M D₁ S₁.written qDB b 1 e₀ S₁.slots S₁.empty S₁.helen st₁ h opp rec lr
      fun j => emp 1 j le_rfl
  obtain ⟨S₂, fr₂⟩ := StepFacts.pass T S₁ qDB
  have legs₂x : D₂.legs (M.vertex pS) = bsx.map D₂.root := T.clearPassD_legs M D₁ qD b 1 e₀ _ bsx
    (T.clearPassD_legs M D₀ pD b 0 e₀ _ bsx hx)
  have legs₂y : D₂.legs (M.vertex qS) = bsy.map D₂.root := T.clearPassD_legs M D₁ qD b 1 e₀ _ bsy
    (T.clearPassD_legs M D₀ pD b 0 e₀ _ bsy hy)
  -- step 2: the clearing of `pS` at `x`
  have xRep : M.vertex pS ∈ M.vertexReps := col.vertex_mem_reps pS ((M.mem_blackDarts _).mp pSB).1
  have yRep : M.vertex qS ∈ M.vertexReps := col.vertex_mem_reps qS ((M.mem_blackDarts _).mp qSB).1
  set D₂r := T.rotateD D₂ (M.vertex pS) ((pS :: dsx).map D₂.root) with hD₂r
  have rot₂ : (D₂.legs (M.vertex pS)).IsRotated ((pS :: dsx).map D₂.root) := by rw [legs₂x]; exact rx.map _
  have S₂r := StepFacts.rotate T S₂ xRep ((pS :: dsx).map D₂.root) rot₂
  have CL₂r := ClearLabels.stepNil S₂ CL₂ fun listOne tsrc st₁ L₁ h rec lr _ =>
    T.rotateD_labelStep listOne tsrc M D₂ S₂.written xRep _ rot₂ st₁ h rec lr
  have pDdsx : pD ∈ dsx := by
    have := hdsx.symm.subset (List.mem_filter.mpr ⟨pDB, by simp [vxP]⟩)
    rcases List.mem_cons.mp this with h | h
    · exact absurd h ppS
    · exact h
  have dsxne : dsx ≠ [] := List.ne_nil_of_mem pDdsx
  have hl₂ : D₂r.legs (M.vertex pS) = D₂r.root pS :: dsx.map D₂r.root := by
    simp [hD₂r, rotateD]
  set D₃ := T.clearRootD M D₂r pS dsx b 2 e₀ with hD₃
  have CL₃ := ClearLabels.step S₂r CL₂r fun listOne tsrc st₁ L₁ h _ rec lr emp =>
    T.clearRootD_labelStep listOne tsrc M D₂r S₂r.written pSB dsx hl₂ hdsx dsxne b 2 e₀ S₂r.slots S₂r.empty
      S₂r.helen st₁ h rec lr fun j => emp 2 j le_rfl
  obtain ⟨S₃, bareP₃⟩ := StepFacts.clearRoot T S₂r pSB dsx hl₂ hdsx dsxne adjx lastx
  have offX : ∀ k ∈ M.blackDarts, M.vertex k ≠ M.vertex pS →
      D₃.root k = D₂.root k ∧ D₃.stem k = D₂.stem k := by
    intro k hk vk
    obtain ⟨r, s, -⟩ := T.clearRootD_off M D₂r S₂r.written dsx hdsx b 2 e₀ hk vk
    exact ⟨r, s⟩
  have yx : M.vertex qS ≠ M.vertex pS := by rw [← vyQ, ← vxP]; exact Ne.symm vxy
  have legs₃y : D₃.legs (M.vertex qS) = bsy.map D₃.root := by
    obtain ⟨-, -, lg⟩ := T.clearRootD_off M D₂r S₂r.written dsx hdsx b 2 e₀ qSB yx
    rw [lg _ yx]
    show Function.update D₂.legs (M.vertex pS) _ (M.vertex qS) = _
    rw [Function.update_of_ne yx, legs₂y]
    refine List.map_congr_left fun k hk => ?_
    have hkm := ry.perm.subset hk
    have hkf := List.mem_filter.mp (hdsy.subset hkm)
    exact ((offX k hkf.1 (by rw [of_decide_eq_true hkf.2]; exact yx)).1).symm
  -- step 3: the clearing of `qS` at `y`
  set D₃r := T.rotateD D₃ (M.vertex qS) ((qS :: dsy).map D₃.root) with hD₃r
  have rot₃ : (D₃.legs (M.vertex qS)).IsRotated ((qS :: dsy).map D₃.root) := by rw [legs₃y]; exact ry.map _
  have S₃r := StepFacts.rotate T S₃ yRep ((qS :: dsy).map D₃.root) rot₃
  have CL₃r := ClearLabels.stepNil S₃ CL₃ fun listOne tsrc st₁ L₁ h rec lr _ =>
    T.rotateD_labelStep listOne tsrc M D₃ S₃.written yRep _ rot₃ st₁ h rec lr
  have qDdsy : qD ∈ dsy := by
    have := hdsy.symm.subset (List.mem_filter.mpr ⟨qDB, by simp [vyQ]⟩)
    rcases List.mem_cons.mp this with h | h
    · exact absurd h qqS
    · exact h
  have dsyne : dsy ≠ [] := List.ne_nil_of_mem qDdsy
  have hl₃ : D₃r.legs (M.vertex qS) = D₃r.root qS :: dsy.map D₃r.root := by
    simp [hD₃r, rotateD]
  set D₄ := T.clearRootD M D₃r qS dsy b 3 e₀ with hD₄
  have CL₄ := ClearLabels.step S₃r CL₃r fun listOne tsrc st₁ L₁ h _ rec lr emp =>
    T.clearRootD_labelStep listOne tsrc M D₃r S₃r.written qSB dsy hl₃ hdsy dsyne b 3 e₀ S₃r.slots S₃r.empty
      S₃r.helen st₁ h rec lr fun j => emp 3 j le_rfl
  obtain ⟨S₄, -⟩ := StepFacts.clearRoot T S₃r qSB dsy hl₃ hdsy dsyne adjy lasty
  -- the step of the deleted `P`: a strip on the empty word if its stem is bare, then the bundling
  have P₅ : T.StepFacts D₀.m.1 M D₀ (T.tag3ClearP M D₀ d b e₀ dsx dsy) b 6 e₀ (T.tag3ClearEventsP M D₀ d b e₀ dsx dsy) ∧
      T.ClearLabels D₀ (T.tag3ClearP M D₀ d b e₀ dsx dsy) b (T.tag3ClearEventsP M D₀ d b e₀ dsx dsy) := by
    have hP : T.tag3ClearP M D₀ d b e₀ dsx dsy = (if D₄.stem pD = [] then
        T.bundleRootD M (T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))))
          pD (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀) pD b 5 e₀
        else T.bundleRootD M D₄ pD b 5 e₀) := rfl
    rw [hP]
    by_cases hs : D₄.stem pD = []
    · have hE : T.tag3BundleEventsP M D₄ pD b e₀ = bundleEventsD
          (T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)))) pD
            (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀).m
          ((T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)))) pD
            (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀).stem pD) b 5 := ite_eq_left hs
      simp only [hs, ↓reduceIte]
      have vRep : M.vertex pD ∈ M.vertexReps := col.vertex_mem_reps pD ((M.mem_blackDarts _).mp pDB).1
      have rootIn : D₄.root pD ∈ D₄.legs (M.vertex pD) :=
        (S₄.written.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨pDB, by simp⟩))
      set lr := rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)) with hlr
      have Sr := StepFacts.rotate T S₄ vRep lr (rotateAt_isRotated _ _).symm
      have CLr := ClearLabels.stepNil S₄ CL₄ fun listOne tsrc st₁ L₁ h rec lr' _ =>
        T.rotateD_labelStep listOne tsrc M D₄ S₄.written vRep lr (rotateAt_isRotated _ _).symm st₁ h rec lr'
      obtain ⟨mid, hmid⟩ := rotateAt_head rootIn
      have hl : (T.rotateD D₄ (M.vertex pD) lr).legs (M.vertex pD) =
          (T.rotateD D₄ (M.vertex pD) lr).root pD :: lr.tail := by
        simp only [rotateD, Function.update_self]
        rw [hlr, hmid]; rfl
      have CLi := ClearLabels.stepNil Sr CLr fun listOne tsrc st₁ L₁ h rec lr' emp =>
        T.insertRootD_labelStep listOne tsrc M (T.rotateD D₄ (M.vertex pD) lr) Sr.written pDB lr.tail hl b 4 e₀
          Sr.slots Sr.empty Sr.helen st₁ h rec lr' fun j => emp 4 j le_rfl
      obtain ⟨Si, stemi⟩ := StepFacts.insertRoot T Sr pDB lr.tail hl
      have nei : (T.insertRootD M (T.rotateD D₄ (M.vertex pD) lr) pD lr.tail b 4 e₀).stem pD ≠ [] := by
        rw [stemi]; simp
      have CLb := ClearLabels.step Si CLi fun listOne tsrc st₁ L₁ h _ rec lr' emp =>
        T.bundleRootD_labelStep listOne tsrc M _ Si.written pDB nei b 5 e₀ Si.slots Si.empty Si.helen st₁ h rec lr'
          emp
      obtain ⟨Sb, -⟩ := StepFacts.bundleRoot T Si pDB nei
      refine ⟨?_, ?_⟩
      · show T.StepFacts D₀.m.1 M D₀ _ b 6 e₀ (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
        rw [hE]
        exact Sb
      · show T.ClearLabels D₀ _ b (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
        rw [hE]
        exact CLb
    · have hE : T.tag3BundleEventsP M D₄ pD b e₀ = bundleEventsD D₄.m (D₄.stem pD) b 5 := ite_eq_right hs
      simp only [hs, ↓reduceIte]
      have S₄' := StepFacts.mono T S₄ (Nat.le_succ 4)
      have CLb := ClearLabels.step S₄' CL₄ fun listOne tsrc st₁ L₁ h _ rec lr' emp =>
        T.bundleRootD_labelStep listOne tsrc M D₄ S₄'.written pDB hs b 5 e₀ S₄'.slots S₄'.empty S₄'.helen st₁ h rec
          lr' emp
      obtain ⟨Sb, -⟩ := StepFacts.bundleRoot T S₄' pDB hs
      refine ⟨?_, ?_⟩
      · show T.StepFacts D₀.m.1 M D₀ _ b 6 e₀ (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
        rw [hE]
        exact Sb
      · show T.ClearLabels D₀ _ b (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
        rw [hE]
        exact CLb
  obtain ⟨S₅, CL₅⟩ := P₅
  set D₅ := T.tag3ClearP M D₀ d b e₀ dsx dsy with hD₅
  -- the step of the deleted `Q`: a strip on the empty word if its stem is bare, else the bundling from the corner
  have hD : T.tag3ClearD M D₀ d b e₀ dsx dsy = (if D₅.stem qD = [] then
      T.insertRootD M (T.rotateD D₅ (M.vertex qD) (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)))) qD
        (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD))).tail b 6 e₀
      else T.bundleCornerD M D₅ qD b 7 e₀) := rfl
  have hE : T.tag3ClearEvents M D₀ d b e₀ dsx dsy =
      T.tag3ClearEventsP M D₀ d b e₀ dsx dsy ++ tag3BundleEventsQ D₅ qD b := rfl
  have W₅d := S₅.written
  by_cases hq : D₅.stem qD = []
  · have hQ : tag3BundleEventsQ D₅ qD b = [] := ite_eq_left hq
    rw [hD, hE, hQ, List.append_nil]
    simp only [hq, ↓reduceIte]
    have vRep : M.vertex qD ∈ M.vertexReps := col.vertex_mem_reps qD ((M.mem_blackDarts _).mp qDB).1
    have rootIn : D₅.root qD ∈ D₅.legs (M.vertex qD) :=
      (W₅d.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨qDB, by simp⟩))
    set lr := rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)) with hlr
    have Sr := StepFacts.rotate T S₅ vRep lr (rotateAt_isRotated _ _).symm
    have CLr := ClearLabels.stepNil S₅ CL₅ fun listOne tsrc st₁ L₁ h rec lr' _ =>
      T.rotateD_labelStep listOne tsrc M D₅ S₅.written vRep lr (rotateAt_isRotated _ _).symm st₁ h rec lr'
    obtain ⟨mid, hmid⟩ := rotateAt_head rootIn
    have hl : (T.rotateD D₅ (M.vertex qD) lr).legs (M.vertex qD) =
        (T.rotateD D₅ (M.vertex qD) lr).root qD :: lr.tail := by
      simp only [rotateD, Function.update_self]
      rw [hlr, hmid]; rfl
    exact ClearLabels.stepNil Sr CLr fun listOne tsrc st₁ L₁ h rec lr' emp =>
      T.insertRootD_labelStep listOne tsrc M (T.rotateD D₅ (M.vertex qD) lr) Sr.written qDB lr.tail hl b 6 e₀
        Sr.slots Sr.empty Sr.helen st₁ h rec lr' fun j => emp 6 j le_rfl
  · have hQ : tag3BundleEventsQ D₅ qD b = bundleEventsD D₅.m (revLinks (D₅.root qD) (D₅.stem qD)) b 7 :=
      ite_eq_right hq
    rw [hD, hE, hQ]
    simp only [hq, ↓reduceIte]
    have S₅' := StepFacts.mono T S₅ (Nat.le_succ 6)
    exact ClearLabels.step S₅' CL₅ fun listOne tsrc st₁ L₁ h _ rec lr' emp =>
      T.bundleCornerD_labelStep listOne tsrc M D₅ S₅'.written qDB hq b 7 e₀ S₅'.slots S₅'.empty S₅'.helen st₁ h rec
        lr' fun j => emp 7 j le_rfl

end ReplayTable

end SymPlGH.Record.Direct
