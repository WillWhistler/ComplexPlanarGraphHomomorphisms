module

public import SymPlGH.Even.Direct.Leaf.LeafGraftBeforeLabels
public import SymPlGH.Even.Direct.Leaf.LeafStepOld
public import SymPlGH.Even.Direct.SlideCarries

/-!
# The grafts of a leaf carry the label invariants

Lemmas 14.9, 14.23 and 14.34. The graft of a leaf after
(before) the corner of `A` is a step in region form whose new nodes are coupons, with the items of a writer step
(`ReplayTable.graftAfter_labels`, `ReplayTable.graftBefore_labels`): it carries the labels and the owner labels and
keeps the replay facts, the cut piece `ym`, whose labelled letters are empty, receiving the labelled letters of `y₁`
(`y₂`) and no other label changing (`ReplayTable.graftAfter_carriesOwners`, `ReplayTable.graftBefore_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The graft of a leaf after the corner of `A` carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9, 14.23 and 14.34): its new nodes are coupons; the cut piece `ym`, whose labelled letters are empty,
receives the labelled letters of `y₁`, and no other label changes. -/
theorem graftAfter_carriesOwners (st : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ) (wf : st.1.WellFormed)
    (sub : (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others).Subperm st.1.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ st.1.ribbonNames) (gNew : g ∉ st.1.ribbonNames)
    (wℓ : macroWord st.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord st.1 nA = [(T.L.strand s₀,false)])
    (wO : ∀ o ∈ others, macroWord st.1 o = [(T.L.strand s₀,false)])
    (whin : macroWord st.1 hin = [(T.L.host,false)]) (whmid : macroWord st.1 hmid = [(T.L.host,false)])
    (whout : macroWord st.1 hout = [(T.L.host,false)])
    (wy₁ : macroWord st.1 y₁ = W) (wy₂ : macroWord st.1 y₂ = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord st.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (st.wiring ++ slideEvents (fun e => (macroWord st.1 e).length) y₁ ym))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L ym = []) :
    (CarriesLabels T listOne tsrc st
      (st.afterMove (T.graftAfter st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) ∧
      LabelReplay T
        (st.afterMove (T.graftAfter st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
          (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) ∧
      ∀ x, x ≠ ym → replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym) x = L x) ∧
      CarriesOwners T listOne tsrc st
        (st.afterMove (T.graftAfter st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
          (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym)) := by
  have vCs : copyNode T.L (nA :: others) ∈ st.1.2.2 := sub.subset (T.mem_graftAfterOld.mpr (Or.inl rfl))
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ st.1.2.2 :=
    sub.subset (T.mem_graftAfterOld.mpr (Or.inr (Or.inl rfl)))
  have y₁In : y₁ ∈ st.1.ribbonNames := wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have y₂In : y₂ ∈ st.1.ribbonNames := wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have oldY₁ : ∀ a ∈ macroWord st.1 y₁, a.1 ∈ T.oldLetters := by rw [wy₁]; exact oldW
  have legS : ∀ e ∈ linkLegs f.leg f.links, e ∈ st.1.ribbonNames := by
    intro e he
    have hp := leafRibbons_ports T f e (by simp [leafRibbons, he])
    obtain ⟨v, hv', hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
    exact wf.ports v (sub.subset (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ hv')) q hq'
  have inM : ∀ x ∈ nA :: ℓA :: y₁ :: linkLegs f.leg f.links, x ∈ st.1.2.1.map Prod.fst := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact wf.ports _ vCs (_, false) (by simp [copyNode])
    · exact wf.ports _ vAs (_, false) (by simp [stripNode])
    · exact y₁In
    · exact legS x hx
  have nd' : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have wleg : macroWord st.1 f.leg = [(T.L.strand f.shore,false)] := chain.1 f.leg (head_mem_linkLegs _ _)
  have legNotOld : ∃ a ∈ macroWord st.1 f.leg, a.1 ∉ T.oldLetters :=
    ⟨_, by rw [wleg]; exact List.mem_cons_self, T.strand_not_old f.shore⟩
  obtain ⟨replays, -, off, -⟩ := T.replaysOn_graftAfter st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others nd' inM ymNew
    gNew oldY₁ legNotOld L lr.replays fresh
  have items := T.graftAfter_labels listOne tsrc st s₀ f hs ℓA nA y₁ y₂ ym hin hmid hout g W others wf sub fin fout
    nd othersOut ymNew gNew wℓ wn wO whin whmid whout wy₁ wy₂ oldW member flags chain oldInput rec
    (le_of_eq (lr.lens y₁In oldY₁)) (lr.nil fresh)
  have h := items.1
  set s' := st.afterMove (T.graftAfter st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
    (slideEvents (fun e => (macroWord st.1 e).length) y₁ ym) with hs'
  have inS' : ∀ v ∈ T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others, ∀ q ∈ v.2, q.1 ∈ s'.1.ribbonNames :=
    fun v hv q hq => h.wf'.ports v (by rw [h.nodes_eq]; exact List.mem_append_right _ hv) q hq
  have kept : ∀ x ∈ st.1.ribbonNames, x ∈ s'.1.ribbonNames → macroWord s'.1 x = macroWord st.1 x := fun x hx hx' =>
    (h.both_ribbon hx' hx).1
  have wym : macroWord s'.1 ym = macroWord st.1 y₁ := T.graftAfter_ym h ymNew
  -- the new strips read old letters on their `Y` ribbons
  have newYs : ∀ v ∈ T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others,
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord s'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord s'.1 yOut, a.1 ∈ T.oldLetters := by
    intro v hv sh legIn yIn yOut legOut hvs
    have hv' := hv
    rcases T.mem_graftAfterNew.mp hv with rfl | rfl | rfl | rfl | hl | rfl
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
        sub.subset (T.mem_graftAfterOld.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))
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
  have lr₁ := lr.step h replays (newOwners_of_inl T.graftAfterNew_coupons) newYs
  exact ⟨⟨CarriesLabels.of_items items, lr₁, off⟩, fun _ ho => h.ownerLabels_of_inl ho T.graftAfterNew_coupons⟩

/-- **The graft of a leaf before the corner of `A` carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.9, 14.23 and 14.34): its new nodes are coupons; the cut piece `ym`, whose labelled letters are empty,
receives the labelled letters of `y₂`, and no other label changes. -/
theorem graftBefore_carriesOwners (st : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ) (wf : st.1.WellFormed)
    (sub : (T.graftBeforeOld s₀ f ℓA nA y₁ y₂ hmid hout others).Subperm st.1.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ st.1.ribbonNames) (gNew : g ∉ st.1.ribbonNames)
    (wℓ : macroWord st.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord st.1 nA = [(T.L.strand s₀,false)])
    (wO : ∀ o ∈ others, macroWord st.1 o = [(T.L.strand s₀,false)])
    (whin : macroWord st.1 hin = [(T.L.host,false)]) (whmid : macroWord st.1 hmid = [(T.L.host,false)])
    (whout : macroWord st.1 hout = [(T.L.host,false)])
    (wy₁ : macroWord st.1 y₁ = W) (wy₂ : macroWord st.1 y₂ = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord st.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (st.wiring ++ slideEvents (fun e => (macroWord st.1 e).length) y₂ ym))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L ym = []) :
    (CarriesLabels T listOne tsrc st
      (st.afterMove (T.graftBefore st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) ∧
      LabelReplay T
        (st.afterMove (T.graftBefore st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
          (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) ∧
      ∀ x, x ≠ ym → replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym) x = L x) ∧
      CarriesOwners T listOne tsrc st
        (st.afterMove (T.graftBefore st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
          (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym)) := by
  have vCs : copyNode T.L (nA :: others) ∈ st.1.2.2 := sub.subset (T.mem_graftBeforeOld.mpr (Or.inl rfl))
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ st.1.2.2 :=
    sub.subset (T.mem_graftBeforeOld.mpr (Or.inr (Or.inl rfl)))
  have y₁In : y₁ ∈ st.1.ribbonNames := wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have y₂In : y₂ ∈ st.1.ribbonNames := wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have oldY₁ : ∀ a ∈ macroWord st.1 y₁, a.1 ∈ T.oldLetters := by rw [wy₁]; exact oldW
  have oldY₂ : ∀ a ∈ macroWord st.1 y₂, a.1 ∈ T.oldLetters := by rw [wy₂]; exact oldW
  have legS : ∀ e ∈ linkLegs f.leg f.links, e ∈ st.1.ribbonNames := by
    intro e he
    have hp := leafRibbons_ports T f e (by simp [leafRibbons, he])
    obtain ⟨v, hv', hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
    exact wf.ports v (sub.subset (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_append_left _ hv')) q hq'
  have inM : ∀ x ∈ nA :: ℓA :: y₂ :: linkLegs f.leg f.links, x ∈ st.1.2.1.map Prod.fst := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact wf.ports _ vCs (_, false) (by simp [copyNode])
    · exact wf.ports _ vAs (_, false) (by simp [stripNode])
    · exact y₂In
    · exact legS x hx
  have nd' : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have wleg : macroWord st.1 f.leg = [(T.L.strand f.shore,false)] := chain.1 f.leg (head_mem_linkLegs _ _)
  have legNotOld : ∃ a ∈ macroWord st.1 f.leg, a.1 ∉ T.oldLetters :=
    ⟨_, by rw [wleg]; exact List.mem_cons_self, T.strand_not_old f.shore⟩
  obtain ⟨replays, -, off, -⟩ := T.replaysOn_graftBefore st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others nd' inM
    ymNew gNew oldY₂ legNotOld L lr.replays fresh
  have items := T.graftBefore_labels listOne tsrc st s₀ f hs ℓA nA y₁ y₂ ym hin hmid hout g W others wf sub fin fout
    nd othersOut ymNew gNew wℓ wn wO whin whmid whout wy₁ wy₂ oldW member flags chain oldInput rec
    (le_of_eq (lr.lens y₂In oldY₂)) (lr.nil fresh)
  have h := items.1
  set s' := st.afterMove (T.graftBefore st.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
    (slideEvents (fun e => (macroWord st.1 e).length) y₂ ym) with hs'
  have inS' : ∀ v ∈ T.graftBeforeNew s₀ f ℓA nA y₁ y₂ ym hin hout g others, ∀ q ∈ v.2, q.1 ∈ s'.1.ribbonNames :=
    fun v hv q hq => h.wf'.ports v (by rw [h.nodes_eq]; exact List.mem_append_right _ hv) q hq
  have kept : ∀ x ∈ st.1.ribbonNames, x ∈ s'.1.ribbonNames → macroWord s'.1 x = macroWord st.1 x := fun x hx hx' =>
    (h.both_ribbon hx' hx).1
  have wym : macroWord s'.1 ym = macroWord st.1 y₂ := T.graftBefore_ym h ymNew
  -- the new strips read old letters on their `Y` ribbons
  have newYs : ∀ v ∈ T.graftBeforeNew s₀ f ℓA nA y₁ y₂ ym hin hout g others,
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord s'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord s'.1 yOut, a.1 ∈ T.oldLetters := by
    intro v hv sh legIn yIn yOut legOut hvs
    have hv' := hv
    rcases T.mem_graftBeforeNew.mp hv with rfl | rfl | rfl | rfl | hl | rfl
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _)
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [kept y₁ y₁In (inS' _ hv' (y₁, false) (by simp [stripNode])), wym]
      exact ⟨oldY₁, oldY₂⟩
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
        sub.subset (T.mem_graftBeforeOld.mpr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))
      have k₁ := kept l.1 (wf.ports _ hvS (l.1, false) (by simp [stripNode]))
        (inS' _ hv' (l.1, false) (by simp [stripNode]))
      have k₂ := kept l.2.1 (wf.ports _ hvS (l.2.1, true) (by simp [stripNode]))
        (inS' _ hv' (l.2.1, true) (by simp [stripNode]))
      obtain ⟨wl, ol, -⟩ := chain.2 l hl'
      rw [k₁, k₂, wl]
      exact ⟨ol, ol⟩
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [wym, kept y₂ y₂In (inS' _ hv' (y₂, true) (by simp [stripNode]))]
      exact ⟨oldY₂, oldY₂⟩
  have lr₁ := lr.step h replays (newOwners_of_inl T.graftBeforeNew_coupons) newYs
  exact ⟨⟨CarriesLabels.of_items items, lr₁, off⟩, fun _ ho => h.ownerLabels_of_inl ho T.graftBeforeNew_coupons⟩

end ReplayTable

end SymPlGH.Record.Direct
