module

public import SymPlGH.Even.Direct.Leaf.LeafGraftCarries
public import SymPlGH.Even.Direct.SweepCarries
public import SymPlGH.Even.Direct.Leaf.LeafHubSweepFacts
public import SymPlGH.Even.Direct.OppositePass

/-!
# The sweep of the black leaf petal carries the label invariants

Lemmas 14.9, 14.23 and 14.34. The sweep of a
black leaf petal whose hub has degree at least three slides the leaves of the shore of the hub to the hub, each with
the junction after its visit (`ReplayTable.sweepCore_afterJ_carriesOwners`), and grafts the leaves of the other shore
onto the COPY node of the leaf after their pass (`ReplayTable.sweepCore_pass_carriesOwners`,
`ReplayTable.sweepState2_graft_carriesOwners`). Each step keeps the two ends of the old ribbons
(`ReplayTable.sweepCore_pass_opposite`, `ReplayTable.sweepState2_graft_opposite`), which the next pass reads; by
induction along the interval the sweep carries the labels and the owner labels and keeps the replay facts
(`ReplayTable.sweep2_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The graft of the last leaf of a state of the sweep of the black leaf petal carries the labels and the owner
labels and keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): the cut piece `sweepName base k 0`, whose labelled
letters are empty, receives the labelled letters of the second wire of the strip of the leaf; no other label
changes. -/
theorem sweepState2_graft_carriesOwners (st : MacroState) (s : Bool) (U : SlideSide) (V : GraftSide)
    (uIn uOut vIn : ℕ) (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 st.1 s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s)
    (rec : WiringWellFormed (st.wiring ++
      slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base k 0)))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L (sweepName base k 0) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.graftBefore st.1 (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0)
        f.hostIn vIn uIn (sweepName base k 1) V.others)
        (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base k 0))) ∧
      LabelReplay T (st.afterMove (T.graftBefore st.1 (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0)
          f.hostIn vIn uIn (sweepName base k 1) V.others)
          (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base k 0)))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base k 0))) ∧
      ∀ x, x ≠ sweepName base k 0 →
        replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base k 0)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.graftBefore st.1 (!s) f V.ℓ V.n V.y₁ V.y₂
        (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1) V.others)
        (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base k 0))) := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨nd, othersOut, sub⟩ := T.sweepState2_graft_data st.1 s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem st.1 base k C.fresh
  obtain ⟨wℓ, wn, wy, oldW, -⟩ := St.wordsV
  have shape := (C.leaves f (by simp)).1
  have hin_host : macroWord st.1 f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord st.1) _ _ (fs ++ [f]) uOut C.path (C.hosts uOut (by simp)) C.leafHosts f
      (by simp)
  exact T.graftBefore_carriesOwners listOne tsrc st (!s) f hf V.ℓ V.n V.y₁ V.y₂ _ f.hostIn f.hostOut uIn _
    (macroWord st.1 V.y₁) V.others C.wf sub rfl rfl nd othersOut (new 0) (new 1) wℓ wn St.othersWords hin_host
    (C.hosts _ (by simp)) (C.hosts uIn (by simp)) rfl wy oldW shape.member shape.flags shape.chain shape.oldInput rec
    lr fresh

/-- **The graft of the last leaf of a state of the sweep of the black leaf petal keeps the two ends of the old
ribbons.** -/
theorem sweepState2_graft_opposite (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn
      (sweepName base k 1) V.others) := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨nd, -, sub⟩ := T.sweepState2_graft_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨wℓ, wn, -, -, -⟩ := St.wordsV
  obtain ⟨-, legsW⟩ := C.leafFacts T (List.mem_append_right _ (List.mem_singleton_self f))
  have nd' : (V.n :: V.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have wI : ∀ x ∈ V.n :: V.ℓ :: linkLegs f.leg f.links, ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by rw [wn]; exact List.mem_cons_self, T.strand_notOld _⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by rw [wℓ]; exact List.mem_cons_self, T.strand_notOld _⟩
    · exact legsW x hx
  exact T.graftBefore_opposite m opp (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
    (sweepName base k 1) V.others sub rfl rfl nd' (new 1) wI

/-- **The pass of the first leaf of a state of a sweep over the rest of the interval keeps the two ends of the old
ribbons.** -/
theorem sweepCore_pass_opposite (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (C : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X)
    (hf : f.shore = !s) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) := by
  obtain ⟨hn, ndOld, -, -, freshNew, ndFresh⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k
    X C hf
  exact T.passOpt_opposite m C.wf opp (!s) (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ hn C.path.2 ndOld
    (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => C.leafHosts g (List.mem_cons_of_mem _ hg))
    (C.leafHosts f List.mem_cons_self) freshNew
    (ndFresh.sublist (List.Sublist.append_left (List.sublist_append_left
      [sweepName base k 3, sweepName base k 4, sweepName base k 5] (f.hostOut :: pathInternal rest)) _))
    (by rw [← hf]; exact (C.leaves f List.mem_cons_self).1.chain)

/-- **The sweep of the black leaf petal carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9, 14.23 and 14.34): from a state of the sweep at the step `k` whose old ribbons have their two ends, with
labelled letters that are empty on the names of the steps from `k` on, the sweep of the interval after its events. -/
theorem sweep2_carriesOwners (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (st : MacroState) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex),
      fs.length ≤ n → T.SweepState2 st.1 s U V uIn uOut vIn fs base e₀ k X → OldOpposite T.oldLetters st.1 →
      WiringWellFormed (st.wiring ++ T.sweepEvents2 s base e₀ n k fs st.1 U V uIn vIn) →
      ∀ L : ℕ → LabelledWord, LabelReplay T st L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
        (CarriesLabels T listOne tsrc st (st.afterMove (T.sweep2 s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEvents2 s base e₀ n k fs st.1 U V uIn vIn)) ∧
        LabelReplay T (st.afterMove (T.sweep2 s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEvents2 s base e₀ n k fs st.1 U V uIn vIn))
          (replayRecord L (T.sweepEvents2 s base e₀ n k fs st.1 U V uIn vIn))) ∧
        CarriesOwners T listOne tsrc st (st.afterMove (T.sweep2 s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEvents2 s base e₀ n k fs st.1 U V uIn vIn)) := by
  intro n
  induction n with
  | zero =>
      intro k fs st U V uIn uOut vIn X _ St _ rec L lr _
      have rec' : WiringWellFormed st.wiring := by simpa [sweepEvents2] using rec
      exact ⟨T.sameDrawing_carries listOne tsrc st rec' St.core.wf lr,
        fun _ ho => T.sameDrawing_owners listOne tsrc st rec' St.core.wf ho⟩
  | succ n ih =>
      intro k fs st U V uIn uOut vIn X len St opp rec L lr empty
      rcases fs with _ | ⟨f, rest⟩
      · have rec' : WiringWellFormed st.wiring := by simpa [sweepEvents2] using rec
        exact ⟨T.sameDrawing_carries listOne tsrc st rec' St.core.wf lr,
          fun _ ho => T.sameDrawing_owners listOne tsrc st rec' St.core.wf ho⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      by_cases hf : f.shore = s
      · -- a leaf of the shore of the hub slides to the hub, followed by the junction after its visit
        obtain ⟨fin, -⟩ := C.path
        subst fin
        simp only [sweep2, sweepEvents2, hf, ↓reduceIte] at rec ⊢
        rw [← List.append_assoc] at rec
        obtain ⟨⟨c₁, lr₁, off₁⟩, ow₁⟩ := T.sweepCore_afterJ_carriesOwners listOne tsrc st s U _ _ _ uIn f.hostIn vIn f
          rest base e₀ k X C hf (wiringWellFormed_of_append_left rec) lr (empty k 0 le_rfl) (empty k 3 le_rfl)
        have opp₁ := (T.writerFacts_slideAfterJ st.1.1 (fun _ => True) (fun _ => False) st.1 s U _ _ _ uIn vIn f
          rest base e₀ k X C hf trivial trivial (fun _ h => h.elim)).opposite opp
        obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := ih (k+1) rest (st.afterMove (T.slideAfterJ st.1 s f U uIn base k e₀) _) _ V uIn
          f.hostOut vIn _ lenRest (T.sweepState2_afterJ_next st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St hf)
          opp₁ rec _ lr₁ (fun k' j hk => by
            rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)
              (fun h => by have := (sweepName_injective base h).1; omega)]
            exact empty k' j (by omega))
        refine ⟨⟨(c₁.trans c₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_⟩,
          (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
        rw [replayRecord_append]
        exact lr₂.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [sweep2, sweepEvents2, hf, ↓reduceIte] at rec ⊢
        by_cases ne : rest = []
        · -- the last leaf, of the shore of the leaf, is grafted just before the corner of the leaf
          subst ne
          have hv : vIn = f.hostOut := C.path.2
          subst hv
          have p0 : T.passOpt st.1 (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = st.1 := by
            simp [passOpt]
          simp only [p0, passedLeaf_nil, List.map_nil, shiftPath, ↓reduceIte, List.nil_append] at rec ⊢
          rw [← List.append_assoc] at rec
          have St₁ : T.SweepState2 st.1 s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          obtain ⟨⟨c₁, lr₁, off₁⟩, ow₁⟩ := T.sweepState2_graft_carriesOwners listOne tsrc st s U V uIn uOut f.hostOut
            [] f base e₀ (k+1) X St₁ hf' (wiringWellFormed_of_append_left rec) lr (empty (k+1) 0 (by omega))
          have opp₁ := T.sweepState2_graft_opposite st.1 s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ opp
          have St₂ := T.sweepState2_graft_next st.1 s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := ih (k+2) [] _ U (graftNext V base (k+1)) uIn uOut f.hostIn _ (Nat.zero_le _) St₂
            opp₁ rec _ lr₁ (fun k' j hk => by
              rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)]
              exact empty k' j (by omega))
          refine ⟨⟨(c₁.trans c₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_⟩,
            (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
          rw [replayRecord_append]
          exact lr₂.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
        · -- a leaf of the shore of the leaf passes the rest of the interval, then is grafted
          obtain ⟨fin, -⟩ := C.path
          subst fin
          rw [← List.append_assoc, ← List.append_assoc] at rec
          have p0 : T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt, ne, ↓reduceIte]
          -- the pass
          obtain ⟨rep₁, -, empty10, -, later⟩ :=
            T.sweepCore_pass_replays st.1 s U _ _ _ uIn vIn f rest base e₀ k X C hf' L lr.replays empty
          obtain ⟨⟨c₁, lr₁⟩, ow₁⟩ := T.sweepCore_pass_carriesOwners listOne tsrc st s U _ _ _ uIn vIn f rest base e₀ k
            X C hf' opp mates (wiringWellFormed_of_append_left (wiringWellFormed_of_append_left rec)) lr empty rep₁
          have opp₁ := T.sweepCore_pass_opposite st.1 s U _ _ _ uIn vIn f rest base e₀ k X C hf' opp
          have St₁ := T.sweepState2_pass_next st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          rw [← p0] at St₁
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          -- the graft of the passed leaf
          obtain ⟨⟨c₂, lr₂, off₂⟩, ow₂⟩ := T.sweepState2_graft_carriesOwners listOne tsrc
            (st.afterMove (T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) _) s U V uIn f.hostIn vIn
            _ _ base e₀ (k+1) _ St₁ hfp (wiringWellFormed_of_append_left rec) lr₁ empty10
          have opp₂ := T.sweepState2_graft_opposite _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ opp₁
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          -- the rest of the sweep
          obtain ⟨⟨c₃, lr₃⟩, ow₃⟩ := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _
            (by rw [shiftPath_length, List.length_map]; exact lenRest) St₂ opp₂ rec _ lr₂ (fun k' j hk => by
              rw [off₂ _ (fun h => by have := (sweepName_injective base h).1; omega)]
              exact later k' j (by omega))
          refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc, graftNext]), ?_⟩,
            (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ ow₁ ow₂) ow₃).of_eq (by
              simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc, graftNext])⟩
          rw [replayRecord_append, replayRecord_append]
          exact lr₃.of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc, graftNext])

end ReplayTable

end SymPlGH.Record.Direct
