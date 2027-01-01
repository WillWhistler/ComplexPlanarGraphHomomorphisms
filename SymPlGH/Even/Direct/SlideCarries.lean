module

public import SymPlGH.Even.Direct.StepCarries
public import SymPlGH.Even.Direct.SlideBeforeLabels
public import SymPlGH.Even.Direct.SweepReplay

/-!
# The slides of the sweep carry the label invariants

Lemmas 14.9 and 14.23. A renaming keeps the replay facts
(`ReplayTable.LabelReplay.rename`). A ribbon with a letter that is not old, such as a host ribbon, is read by coupons
only, since owners read old letters, and at no `Y` port of a strip, since strips read old letters there
(`ReplayTable.LabelReplay.readers`); the replay of the letters comes back through the exchange of two host ribbons
(`ReplayTable.replaysOn_of_swap_hosts`). The grouping junction after a strip carries the label invariants and keeps the
replay facts (`ReplayTable.junctionAfter_carries`): its strip reads the old words of the strip it replaces and its fresh
copy, its junction the fresh copy and the word it copies. A plane slide of a leaf after (before) the corner of `A` is
its region step and the exchange of the host ribbons `b₀` and `bin` (`bout`) (`ReplayTable.slideAfterPlane_carries`,
`ReplayTable.slideBeforePlane_carries`). The three steps also carry the owner labels, from the same derivation
(`ReplayTable.junctionAfter_carriesOwners`, `ReplayTable.slideAfterPlane_carriesOwners`,
`ReplayTable.slideBeforePlane_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A renamed node that is a strip is the renamed strip. -/
theorem renameNode_eq_stripNode {σ : ℕ → ℕ} {v : MacroVertex} {l a y y' c : ℕ}
    (h : renameNode σ v = stripNode l a y y' c) :
    ∃ a₀ y₀ y₀' c₀, v = stripNode l a₀ y₀ y₀' c₀ ∧ σ y₀ = y ∧ σ y₀' = y' := by
  obtain ⟨l₀, ps⟩ := v
  simp only [renameNode, stripNode, Prod.mk.injEq] at h
  obtain ⟨rfl, hps⟩ := h
  obtain ⟨p₁, ps₁, rfl, e₁, h₁⟩ := List.map_eq_cons_iff.mp hps
  obtain ⟨p₂, ps₂, rfl, e₂, h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨p₃, ps₃, rfl, e₃, h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨p₄, ps₄, rfl, e₄, h₄⟩ := List.map_eq_cons_iff.mp h₃
  rw [List.map_eq_nil_iff] at h₄
  subst h₄
  obtain ⟨x₁, b₁⟩ := p₁
  obtain ⟨x₂, b₂⟩ := p₂
  obtain ⟨x₃, b₃⟩ := p₃
  obtain ⟨x₄, b₄⟩ := p₄
  simp only [Prod.mk.injEq] at e₁ e₂ e₃ e₄
  obtain ⟨-, rfl⟩ := e₁
  obtain ⟨hy, rfl⟩ := e₂
  obtain ⟨-, rfl⟩ := e₃
  obtain ⟨hy', rfl⟩ := e₄
  exact ⟨x₁, x₂, x₄, x₃, rfl, hy, hy'⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

variable {T} in
/-- **A renaming keeps the replay facts** when the labelled letters reproduce the ribbons of old letters of the renamed
drawing: it keeps the starts and the record, and moves every node with the words of its ports. -/
theorem LabelReplay.rename {st st' : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) (σ : ℕ ≃ ℕ)
    (hd : st'.1 = st.1.rename σ) (hst : st'.strands = st.strands) (hw : st'.wiring = st.wiring)
    (replays : ReplaysOn T.oldLetters st'.1 Lw) : LabelReplay T st' Lw where
  replays := replays
  lengths := fun e => by rw [hst, hw]; exact h.lengths e
  owners := fun u hu recipe hr q hq a ha => by
    rw [hd] at hu ha
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    have ha' : a ∈ macroWord (st.1.rename σ) (σ q₀.1) := ha
    rw [macroWord_rename σ.injective] at ha'
    exact h.owners u₀ hu₀ recipe hr q₀ hq₀ a ha'
  strip_ys := fun v hv sh legIn yIn yOut legOut hvs => by
    rw [hd] at hv ⊢
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a₀, y₀, y₀', c₀, rfl, rfl, rfl⟩ := renameNode_eq_stripNode hvs
    obtain ⟨o₁, o₂⟩ := h.strip_ys _ hv₀ sh a₀ y₀ y₀' c₀ rfl
    rw [macroWord_rename σ.injective, macroWord_rename σ.injective]
    exact ⟨o₁, o₂⟩

/-- A ribbon of the host letter does not carry old letters only. -/
theorem host_not_allOld {w : Word} (hw : w = [(T.L.host,false)]) : ¬ ∀ a ∈ w, a.1 ∈ T.oldLetters := fun hall =>
  T.host_not_old (hall (T.L.host,false) (by rw [hw]; exact List.mem_singleton_self _))

variable {T} in
/-- **A ribbon whose letters are not all old is read by coupons only, at no `Y` port of a strip**: owners read old
letters, and so do strips at their `Y` ports. -/
theorem LabelReplay.readers {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) {x : ℕ}
    (hx : ¬ ∀ a ∈ macroWord st.1 x, a.1 ∈ T.oldLetters) :
    (∀ v ∈ st.1.2.2, ∀ q ∈ v.2, q.1 = x → ∃ l, v.1 = .inl l) ∧
      ∀ v ∈ st.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
        v = stripNode (T.strip sh) legIn yIn yOut legOut → yIn ≠ x ∧ yOut ≠ x := by
  refine ⟨fun v hv q hq he => ?_, fun v hv sh a y y' c hvs => ?_⟩
  · rcases hv1 : v.1 with l | r
    · exact ⟨l, rfl⟩
    · exact absurd (h.owners v hv r hv1 q hq) (by rw [he]; exact hx)
  · obtain ⟨o₁, o₂⟩ := h.strip_ys v hv sh a y y' c hvs
    exact ⟨fun e => hx (e ▸ o₁), fun e => hx (e ▸ o₂)⟩

/-- **The replay of the letters comes back through the exchange of two ribbons of the host letter**: neither carries
old letters only, so the exchange fixes every ribbon of old letters. -/
theorem replaysOn_of_swap_hosts {m : Macro} {Lw : ℕ → LabelledWord} {a b : ℕ}
    (rep : ReplaysOn T.oldLetters (m.rename (Equiv.swap a b)) Lw)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)]) :
    ReplaysOn T.oldLetters m Lw := by
  rw [← Macro.rename_swap_swap m a b]
  refine rep.rename _ (Equiv.swap a b).injective fun e _ hold => ?_
  rw [macroWord_rename_swap] at hold
  by_cases h₁ : e = a
  · rw [h₁, Equiv.swap_apply_left] at hold
    exact absurd hold (T.host_not_allOld wb)
  by_cases h₂ : e = b
  · rw [h₂, Equiv.swap_apply_right] at hold
    exact absurd hold (T.host_not_allOld wa)
  exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- **The grouping junction after a strip carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.23 and 14.34): the strip on `yIn → y` writes the fresh ribbon `yo`, whose labelled letters are empty, and
the junction passes the word of `y` on to it (`junctionAfter_ownerLabels`); the replay changes no label off `yo`. -/
theorem junctionAfter_carriesOwners (st : MacroState) (sh : Bool) (legIn yIn y legOut yo e₀ : ℕ)
    (rec : WiringWellFormed (st.wiring ++ slideEvents (fun e => (macroWord st.1 e).length) y yo))
    (wf : st.1.WellFormed) (X : List MacroVertex) (hn : st.1.2.2.Perm (stripNode (T.strip sh) legIn yIn y legOut :: X))
    (new : yo ∉ st.1.ribbonNames) (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (wlen : (macroWord st.1 yIn).length = (macroWord st.1 y).length)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L yo = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (st.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord st.1 e).length) y yo)) ∧
      LabelReplay T (st.afterMove (st.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord st.1 e).length) y yo))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y yo)) ∧
      ∀ x, x ≠ yo → replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y yo) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (st.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord st.1 e).length) y yo)) := by
  have hv : stripNode (T.strip sh) legIn yIn y legOut ∈ st.1.2.2 := hn.symm.subset List.mem_cons_self
  have yIn' : y ∈ st.1.ribbonNames := wf.ports _ hv (y, true) (by simp [stripNode])
  have yInIn : yIn ∈ st.1.ribbonNames := wf.ports _ hv (yIn, false) (by simp [stripNode])
  obtain ⟨oldIn, oldY⟩ := lr.strip_ys _ hv sh legIn yIn y legOut rfl
  have ne : y ≠ yo := fun e => new (e ▸ yIn')
  have neIn : yIn ≠ yo := fun e => new (e ▸ yInIn)
  obtain ⟨rep, -, off⟩ := T.replaysOn_junctionAfter st.1 (T.strip sh) legIn yIn y legOut yo e₀ L lr.replays
    (lr.replays y yIn' oldY) new fresh ne
  have hlen := lr.lens yIn' oldY
  have hfresh := lr.nil fresh
  have items := T.junctionAfter_labels listOne tsrc st sh legIn yIn y legOut yo e₀ rec wf X hn new empty helen wlen
    (le_of_eq hlen) hfresh
  have wyo : macroWord (st.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀) yo = macroWord st.1 y :=
    Macro.junctionAfter_word_yo _ _ _ _ _ _ _ _ new
  have wy : macroWord (st.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀) y = macroWord st.1 y :=
    Macro.junctionAfter_word _ _ _ _ _ _ _ _ _ ne
  have wyIn : macroWord (st.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀) yIn = macroWord st.1 yIn :=
    Macro.junctionAfter_word _ _ _ _ _ _ _ _ _ neIn
  refine ⟨⟨CarriesLabels.of_items items, lr.step items.1 rep ?_ ?_, off⟩, fun _ hs => items.1.ownerLabels hs
    (junctionAfter_ownerLabels listOne tsrc st (T.strip sh) legIn yIn y legOut yo e₀ ne empty hlen hfresh)⟩
  · -- the junction reads `yo` and `y`
    intro v hv' recipe hr q hq a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl
    · exact absurd hr (by simp [stripNode])
    · simp only [bundleNode, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact oldY a (by rw [← wyo]; exact ha)
      · exact oldY a (by rw [← wy]; exact ha)
  · -- the strip reads `yIn` and `yo`
    intro v hv' sh' a' b' c' d' hvs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      exact ⟨fun x hx => oldIn x (by rw [← wyIn]; exact hx), fun x hx => oldY x (by rw [← wyo]; exact hx)⟩
    · exact absurd (congrArg Prod.fst hvs) (by simp [bundleNode, stripNode])

/-- **A plane slide of a leaf after the corner of `A` carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.9, 14.23 and 14.34): its region step, whose new nodes are coupons, then the exchange of the host
ribbons `b₀` and `bin`, which no owner reads; the cut piece `ym`, whose labelled letters are empty, receives the
labelled letters of `y₁`. -/
theorem slideAfterPlane_carriesOwners (st : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ) (wf : st.1.WellFormed)
    (sub : (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others).Subperm st.1.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ st.1.ribbonNames) (b₀New : b₀ ∉ st.1.ribbonNames) (gNew : g ∉ st.1.ribbonNames)
    (wℓ : macroWord st.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord st.1 nA = [(T.L.strand s₀,false)])
    (wr : macroWord st.1 rB = [(T.L.strand s₀,false)])
    (whin : macroWord st.1 hin = [(T.L.host,false)]) (whmid : macroWord st.1 hmid = [(T.L.host,false)])
    (whout : macroWord st.1 hout = [(T.L.host,false)]) (wbin : macroWord st.1 bin = [(T.L.host,false)])
    (wbout : macroWord st.1 bout = [(T.L.host,false)])
    (wy₁ : macroWord st.1 y₁ = W) (wy₂ : macroWord st.1 y₂ = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord st.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (st.wiring ++ slideEvents (fun e => (macroWord st.1 e).length) y₁ ym))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L ym = [])
    (replays : ReplaysOn T.oldLetters
      (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym))) :
    (CarriesLabels T listOne tsrc st
      (st.afterMove (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) ∧
      LabelReplay T
        (st.afterMove (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
          (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) ∧
      macroWord (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) y₁ = W ∧
      macroWord (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) ym = W) ∧
      CarriesOwners T listOne tsrc st
        (st.afterMove (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) := by
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ st.1.2.2 :=
    sub.subset (T.mem_slideAfterOld.mpr (Or.inr (Or.inl rfl)))
  have vBs : cornerNode (T.L.corner s₀) rB bin bout ∈ st.1.2.2 :=
    sub.subset (T.mem_slideAfterOld.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have y₁In : y₁ ∈ st.1.ribbonNames := wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have y₂In : y₂ ∈ st.1.ribbonNames := wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have binIn : bin ∈ st.1.ribbonNames := wf.ports _ vBs (bin, false) (by simp [cornerNode])
  have oldY₁ : ∀ a ∈ macroWord st.1 y₁, a.1 ∈ T.oldLetters := by rw [wy₁]; exact oldW
  have items := T.slideAfterRegion_labels listOne tsrc st s₀ f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W
    others wf sub fin fout nd othersOut ymNew b₀New gNew wℓ wn wr whin whmid whout wbin wbout wy₁ wy₂ oldW basedW
    member flags chain oldInput rec (le_of_eq (lr.lens y₁In oldY₁)) (lr.nil fresh)
  have h := items.1
  have b₀ym : b₀ ≠ ym := by
    intro e
    have := nodup_of_count_le nd (l' := [ym, b₀]) fun x => by
      simp only [List.count_cons, List.count_nil]; omega
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, and_true,
      not_false_eq_true] at this
    exact this e.symm
  -- the host ribbon `bin` is read by coupons only, at no `Y` port of a strip
  obtain ⟨binCoupons, binYs⟩ := lr.readers (T.host_not_allOld wbin)
  obtain ⟨o, j, n, strips⟩ := T.slideAfterPlane_exchange' listOne tsrc h
    (s'' := st.afterMove (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) rfl rfl rfl ymNew b₀New b₀ym whmid wbin
    binCoupons binYs
  -- the words after the region step
  set s' := st.afterMove (T.slideAfterRegion st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
    (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym) with hs'
  have inS' : ∀ v ∈ T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others,
      ∀ q ∈ v.2, q.1 ∈ s'.1.ribbonNames := fun v hv q hq =>
    h.wf'.ports v (by rw [h.nodes_eq]; exact List.mem_append_right _ hv) q hq
  have kept : ∀ x ∈ st.1.ribbonNames, x ∈ s'.1.ribbonNames → macroWord s'.1 x = macroWord st.1 x := fun x hx hx' =>
    (h.both_ribbon hx' hx).1
  have wym : macroWord s'.1 ym = macroWord st.1 y₁ := T.slideAfterRegion_ym h ymNew
  obtain ⟨wb₀, wbin'⟩ := T.slideAfterRegion_hosts h b₀New
  have replays' : ReplaysOn T.oldLetters s'.1
      (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) :=
    T.replaysOn_of_swap_hosts (m := s'.1) replays (wb₀.trans whmid) (wbin'.trans wbin)
  -- the new strips read old letters on their `Y` ribbons
  have newYs : ∀ v ∈ T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others,
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord s'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord s'.1 yOut, a.1 ∈ T.oldLetters := by
    intro v hv sh legIn yIn yOut legOut hvs
    have hv' := hv
    rcases T.mem_slideNewNodesAfterPlane.mp hv with rfl | rfl | rfl | rfl | hl | rfl | rfl | rfl
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _)
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [wym, kept y₂ y₂In (inS' _ hv' (y₂, true) (by simp [stripNode])), wy₂]
      exact ⟨oldY₁, oldW⟩
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl) _ _ _ _ _)
    · obtain ⟨l, hl', a₀, c₀, -, -, rfl⟩ := mem_linkNodes (T.strip f.shore) f.leg f.links v hl
      simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      have hvS : stripNode (T.strip f.shore) a₀ l.1 l.2.1 c₀ ∈ st.1.2.2 :=
        sub.subset (T.mem_slideAfterOld.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))
      have k₁ := kept l.1 (wf.ports _ hvS (l.1, false) (by simp [stripNode]))
        (inS' _ hv' (l.1, false) (by simp [stripNode]))
      have k₂ := kept l.2.1 (wf.ports _ hvS (l.2.1, true) (by simp [stripNode]))
        (inS' _ hv' (l.2.1, true) (by simp [stripNode]))
      obtain ⟨wl, ol, -⟩ := chain.2 l hl'
      rw [k₁, k₂, wl]
      exact ⟨ol, ol⟩
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [wym, kept y₁ y₁In (inS' _ hv' (y₁, false) (by simp [stripNode]))]
      exact ⟨oldY₁, oldY₁⟩
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  have lr₁ := lr.step h replays' (newOwners_of_inl T.slideNewNodesAfterPlane_coupons) newYs
  -- the words of `y₁` and of the cut piece after the exchange
  have hsw : ∀ x, x ≠ b₀ → x ≠ bin →
      macroWord (T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) x =
        macroWord s'.1 x := fun x h₁ h₂ => by
    rw [show T.slideAfterPlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others =
      s'.1.rename (Equiv.swap b₀ bin) from rfl, macroWord_rename_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hv₆ : stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g ∈
      T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others :=
    T.mem_slideNewNodesAfterPlane.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine ⟨⟨(CarriesLabels.of_items items).trans (CarriesLabels.of_moves ⟨o, j, n, strips⟩),
    lr₁.rename (Equiv.swap b₀ bin) rfl rfl rfl replays, ?_, ?_⟩,
    fun _ ho => h.ownerLabels_swap T.slideNewNodesAfterPlane_coupons b₀ bin rfl rfl rfl b₀New binCoupons ho⟩
  · rw [hsw y₁ (fun e => b₀New (e ▸ y₁In)) (binYs _ vAs s₀ ℓA y₁ y₂ nA rfl).1,
      kept y₁ y₁In (inS' _ hv₆ (y₁, false) (by simp [stripNode])), wy₁]
  · rw [hsw ym b₀ym.symm (fun e => ymNew (e ▸ binIn)), wym, wy₁]

/-- **A plane slide of a leaf before the corner of `A` carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.9, 14.23 and 14.34): its region step, whose new nodes are coupons, then the exchange of the host
ribbons `b₀` and `bout`, which no owner reads; the cut piece `ym`, whose labelled letters are empty, receives the
labelled letters of `y₂`, and `y₂` keeps its word. -/
theorem slideBeforePlane_carriesOwners (st : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ) (wf : st.1.WellFormed)
    (sub : (T.slideBeforeOldPlane s₀ f ℓA nA rB y₁ y₂ hmid hout bin bout others).Subperm st.1.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ st.1.ribbonNames) (b₀New : b₀ ∉ st.1.ribbonNames) (gNew : g ∉ st.1.ribbonNames)
    (wℓ : macroWord st.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord st.1 nA = [(T.L.strand s₀,false)])
    (wr : macroWord st.1 rB = [(T.L.strand s₀,false)])
    (whin : macroWord st.1 hin = [(T.L.host,false)]) (whmid : macroWord st.1 hmid = [(T.L.host,false)])
    (whout : macroWord st.1 hout = [(T.L.host,false)]) (wbin : macroWord st.1 bin = [(T.L.host,false)])
    (wbout : macroWord st.1 bout = [(T.L.host,false)])
    (wy₁ : macroWord st.1 y₁ = W) (wy₂ : macroWord st.1 y₂ = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord st.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (st.wiring ++ slideEvents (fun e => (macroWord st.1 e).length) y₂ ym))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L ym = [])
    (replays : ReplaysOn T.oldLetters
      (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym))) :
    (CarriesLabels T listOne tsrc st
      (st.afterMove (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) ∧
      LabelReplay T
        (st.afterMove (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
          (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) ∧
      macroWord (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) ym = W ∧
      macroWord (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) y₂ = W) ∧
      CarriesOwners T listOne tsrc st
        (st.afterMove (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) := by
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ st.1.2.2 :=
    sub.subset (T.mem_slideBeforeOldPlane.mpr (Or.inr (Or.inl rfl)))
  have vBs : cornerNode (T.L.corner s₀) rB bin bout ∈ st.1.2.2 :=
    sub.subset (T.mem_slideBeforeOldPlane.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have y₁In : y₁ ∈ st.1.ribbonNames := wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have y₂In : y₂ ∈ st.1.ribbonNames := wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have boutIn : bout ∈ st.1.ribbonNames := wf.ports _ vBs (bout, false) (by simp [cornerNode])
  have oldY₂ : ∀ a ∈ macroWord st.1 y₂, a.1 ∈ T.oldLetters := by rw [wy₂]; exact oldW
  have items := T.slideBeforeRegion_labels listOne tsrc st s₀ f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W
    others wf sub fin fout nd othersOut ymNew b₀New gNew wℓ wn wr whin whmid whout wbin wbout wy₁ wy₂ oldW basedW
    member flags chain oldInput rec (le_of_eq (lr.lens y₂In oldY₂)) (lr.nil fresh)
  have h := items.1
  have b₀ym : b₀ ≠ ym := by
    intro e
    have := nodup_of_count_le nd (l' := [ym, b₀]) fun x => by
      simp only [List.count_cons, List.count_nil]; omega
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, and_true,
      not_false_eq_true] at this
    exact this e.symm
  -- the host ribbon `bout` is read by coupons only, at no `Y` port of a strip
  obtain ⟨boutCoupons, boutYs⟩ := lr.readers (T.host_not_allOld wbout)
  obtain ⟨o, j, n, strips⟩ := T.slideBeforePlane_exchange' listOne tsrc h
    (s'' := st.afterMove (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) rfl rfl rfl ymNew b₀New b₀ym whmid wbout
    boutCoupons boutYs
  -- the words after the region step
  set s' := st.afterMove (T.slideBeforeRegion st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
    (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym) with hs'
  have inS' : ∀ v ∈ T.slideNewNodesPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others,
      ∀ q ∈ v.2, q.1 ∈ s'.1.ribbonNames := fun v hv q hq =>
    h.wf'.ports v (by rw [h.nodes_eq]; exact List.mem_append_right _ hv) q hq
  have kept : ∀ x ∈ st.1.ribbonNames, x ∈ s'.1.ribbonNames → macroWord s'.1 x = macroWord st.1 x := fun x hx hx' =>
    (h.both_ribbon hx' hx).1
  have wym : macroWord s'.1 ym = macroWord st.1 y₂ := T.slideBeforeRegion_ym h ymNew
  obtain ⟨wb₀, wbout'⟩ := T.slideBeforeRegion_hosts h b₀New
  have replays' : ReplaysOn T.oldLetters s'.1
      (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) :=
    T.replaysOn_of_swap_hosts (m := s'.1) replays (wb₀.trans whmid) (wbout'.trans wbout)
  -- the new strips read old letters on their `Y` ribbons
  have hv₇ : stripNode (T.strip f.shore) (linkEnd f.leg f.links) ym y₂ g ∈
      T.slideNewNodesPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others :=
    T.mem_slideNewNodesPlane.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have ky₂ : macroWord s'.1 y₂ = W := by rw [kept y₂ y₂In (inS' _ hv₇ (y₂, true) (by simp [stripNode])), wy₂]
  have oldYm : ∀ a ∈ macroWord s'.1 ym, a.1 ∈ T.oldLetters := by rw [wym]; exact oldY₂
  have newYs : ∀ v ∈ T.slideNewNodesPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others,
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord s'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord s'.1 yOut, a.1 ∈ T.oldLetters := by
    intro v hv sh legIn yIn yOut legOut hvs
    have hv' := hv
    rcases T.mem_slideNewNodesPlane.mp hv with rfl | rfl | rfl | rfl | rfl | hl | rfl | rfl
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _)
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [kept y₁ y₁In (inS' _ hv' (y₁, false) (by simp [stripNode])), wy₁]
      exact ⟨oldW, oldYm⟩
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl) _ _ _ _ _)
    · obtain ⟨l, hl', a₀, c₀, -, -, rfl⟩ := mem_linkNodes (T.strip f.shore) f.leg f.links v hl
      simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      have hvS : stripNode (T.strip f.shore) a₀ l.1 l.2.1 c₀ ∈ st.1.2.2 :=
        sub.subset (T.mem_slideBeforeOldPlane.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))
      have k₁ := kept l.1 (wf.ports _ hvS (l.1, false) (by simp [stripNode]))
        (inS' _ hv' (l.1, false) (by simp [stripNode]))
      have k₂ := kept l.2.1 (wf.ports _ hvS (l.2.1, true) (by simp [stripNode]))
        (inS' _ hv' (l.2.1, true) (by simp [stripNode]))
      obtain ⟨wl, ol, -⟩ := chain.2 l hl'
      rw [k₁, k₂, wl]
      exact ⟨ol, ol⟩
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [ky₂]
      exact ⟨oldYm, oldW⟩
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  have lr₁ := lr.step h replays' (newOwners_of_inl T.slideNewNodesPlane_coupons) newYs
  -- the words of the cut piece and of `y₂` after the exchange
  have hsw : ∀ x, x ≠ b₀ → x ≠ bout →
      macroWord (T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) x =
        macroWord s'.1 x := fun x h₁ h₂ => by
    rw [show T.slideBeforePlane st.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others =
      s'.1.rename (Equiv.swap b₀ bout) from rfl, macroWord_rename_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  refine ⟨⟨(CarriesLabels.of_items items).trans (CarriesLabels.of_moves ⟨o, j, n, strips⟩),
    lr₁.rename (Equiv.swap b₀ bout) rfl rfl rfl replays, ?_, ?_⟩,
    fun _ ho => h.ownerLabels_swap T.slideNewNodesPlane_coupons b₀ bout rfl rfl rfl b₀New boutCoupons ho⟩
  · rw [hsw ym b₀ym.symm (fun e => ymNew (e ▸ boutIn)), wym, wy₂]
  · rw [hsw y₂ (fun e => b₀New (e ▸ y₂In)) (boutYs _ vAs s₀ ℓA y₁ y₂ nA rfl).2, ky₂]

end ReplayTable

end SymPlGH.Record.Direct
