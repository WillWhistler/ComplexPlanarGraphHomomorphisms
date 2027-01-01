module

public import SymPlGH.Even.Direct.Leaf.LeafGraftCarries
public import SymPlGH.Even.Direct.Leaf.LeafDigonFacts
public import SymPlGH.Even.Direct.PassOptLabels
public import SymPlGH.Even.Direct.OppositePass

/-!
# The sweep of the digon carries the label invariants

Lemmas 14.9, 14.11, 14.23 and 14.34. The sweep of a
black leaf petal whose hub has degree two grafts the leaves of the shore of the hub onto the COPY node of the hub just
after its corner (`ReplayTable.sweepStateT_after_carriesOwners`), and the leaves of the other shore onto the COPY node
of the leaf just before its corner after their pass (`ReplayTable.sweepStateT_graft_carriesOwners`). Each step keeps
the two ends of the old ribbons, which the next pass reads; by induction along the interval the sweep carries the labels
and the owner labels and keeps the replay facts (`ReplayTable.sweepT_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The graft of the first leaf of a state of the sweep of the digon just after the corner of the hub carries the
labels and the owner labels and keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): the cut piece
`sweepName base k 0`, whose labelled letters are empty, receives the labelled letters of the first wire of the strip of
the hub; no other label changes. -/
theorem sweepStateT_after_carriesOwners (st : MacroState) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT st.1 s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s)
    (rec : WiringWellFormed (st.wiring ++
      slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0)))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fresh : L (sweepName base k 0) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.graftAfter st.1 s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn
        f.hostIn f.hostOut (sweepName base k 1) U.others)
        (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0))) ∧
      LabelReplay T (st.afterMove (T.graftAfter st.1 s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut (sweepName base k 1) U.others)
          (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0)))
        (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0))) ∧
      ∀ x, x ≠ sweepName base k 0 →
        replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.graftAfter st.1 s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0)
        uIn f.hostIn f.hostOut (sweepName base k 1) U.others)
        (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0))) := by
  have C := St.core
  obtain ⟨fin, -⟩ := C.path
  subst fin
  obtain ⟨nd, othersOut, sub⟩ := T.sweepStateT_after_data st.1 s U V uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem st.1 base k C.fresh
  obtain ⟨wℓ, wn, wy, oldW, -⟩ := St.wordsU
  have shape := (C.leaves f List.mem_cons_self).1
  exact T.graftAfter_carriesOwners listOne tsrc st s f hf U.ℓ U.n U.y₁ U.y₂ _ uIn f.hostIn f.hostOut _
    (macroWord st.1 U.y₁) U.others C.wf sub rfl rfl nd othersOut (new 0) (new 1) wℓ wn St.othersU St.hostIn
    (C.hosts _ List.mem_cons_self) (C.leafHosts f List.mem_cons_self) rfl wy oldW shape.member shape.flags shape.chain
    shape.oldInput rec lr fresh

/-- **The graft of the first leaf of a state of the sweep of the digon just after the corner of the hub keeps the two
ends of the old ribbons.** -/
theorem sweepStateT_after_opposite (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
      (sweepName base k 1) U.others) := by
  have C := St.core
  obtain ⟨fin, -⟩ := C.path
  subst fin
  obtain ⟨nd, -, sub⟩ := T.sweepStateT_after_data m s U V uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨wℓ, wn, -, -, -⟩ := St.wordsU
  obtain ⟨-, legsW⟩ := St.leafFacts T (List.mem_cons_self (a := f) (l := rest))
  have nd' : (U.n :: U.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have wI : ∀ x ∈ U.n :: U.ℓ :: linkLegs f.leg f.links, ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by rw [wn]; exact List.mem_cons_self, T.strand_notOld _⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by rw [wℓ]; exact List.mem_cons_self, T.strand_notOld _⟩
    · exact legsW x hx
  exact T.graftAfter_opposite m opp s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
    (sweepName base k 1) U.others sub rfl rfl nd' (new 1) wI

/-- **The graft of the last leaf of a state of the sweep of the digon just before the corner of the leaf carries the
labels and the owner labels and keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): the cut piece
`sweepName base k 0`, whose labelled letters are empty, receives the labelled letters of the second wire of the strip
of the leaf; no other label changes. -/
theorem sweepStateT_graft_carriesOwners (st : MacroState) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT st.1 s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s)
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
  obtain ⟨nd, othersOut, sub⟩ := T.sweepStateT_graft_data st.1 s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem st.1 base k C.fresh
  obtain ⟨wℓ, wn, wy, oldW, -⟩ := St.wordsV
  have shape := (C.leaves f (by simp)).1
  have hin_host : macroWord st.1 f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord st.1) _ _ (fs ++ [f]) uOut C.path (C.hosts uOut (by simp)) C.leafHosts f
      (by simp)
  exact T.graftBefore_carriesOwners listOne tsrc st (!s) f hf V.ℓ V.n V.y₁ V.y₂ _ f.hostIn f.hostOut uIn _
    (macroWord st.1 V.y₁) V.others C.wf sub rfl rfl nd othersOut (new 0) (new 1) wℓ wn St.othersV hin_host
    (C.hosts _ (by simp)) St.hostIn rfl wy oldW shape.member shape.flags shape.chain shape.oldInput rec lr fresh

/-- **The graft of the last leaf of a state of the sweep of the digon just before the corner of the leaf keeps the
two ends of the old ribbons.** -/
theorem sweepStateT_graft_opposite (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn
      (sweepName base k 1) V.others) := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨nd, -, sub⟩ := T.sweepStateT_graft_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨wℓ, wn, -, -, -⟩ := St.wordsV
  obtain ⟨-, legsW⟩ := St.leafFacts T (List.mem_append_right _ (List.mem_singleton_self f))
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

/-- **The pass of the first leaf of a state of the sweep of the digon over the rest of the interval carries the labels
and the owner labels and keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): `passOpt_carriesOwners` with its
inputs from the state; the input of a passed leaf, of old letters, is read at its other end by the two ends of the old
ribbons. -/
theorem sweepStateT_pass_carriesOwners (st : MacroState) (s : Bool) (U V : GraftSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT st.1 s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s)
    (opp : OldOpposite T.oldLetters st.1) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let PE := if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
      (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
      (sweepName base k 5)
    let PM := T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    WiringWellFormed (st.wiring ++ PE) →
    ∀ {L : ℕ → LabelledWord}, LabelReplay T st L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
      ReplaysOn T.oldLetters PM (replayRecord L PE) →
      (CarriesLabels T listOne tsrc st (st.afterMove PM PE) ∧ LabelReplay T (st.afterMove PM PE) (replayRecord L PE)) ∧
        CarriesOwners T listOne tsrc st (st.afterMove PM PE) := by
  intro PE PM rec L lr empty replays
  have C := St.core
  obtain ⟨hn, ndOld, ℓOld, aOld, freshNew, ndFresh⟩ :=
    T.sweepEnds_pass_data st.1 (!s) _ _ _ vIn f rest base e₀ k X C hf
  have path := C.path.2
  have hostsIn : ∀ g ∈ rest, macroWord st.1 g.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord st.1) _ vIn rest f.hostOut path (C.leafHosts f List.mem_cons_self)
      fun g hg => C.leafHosts g (List.mem_cons_of_mem _ hg)
  have oldsOld : ∀ x ∈ rest.flatMap leafOld, ∀ a ∈ macroWord st.1 x, a.1 ∈ T.oldLetters :=
    T.leafOld_old (macroWord st.1) rest (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1)
  have oldsIn : ∀ x ∈ rest.flatMap leafOld, x ∈ st.1.2.1.map Prod.fst := fun x hx => by
    obtain ⟨g, hg, hx'⟩ := List.mem_flatMap.mp hx
    exact C.namesIn T x (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨g, List.mem_cons_of_mem _ hg, leafOld_mem_ribbons g x hx'⟩)))
  have newK1 : ∀ j, sweepName base (k+1) j ∉ st.1.2.1.map Prod.fst :=
    sweepName_not_mem st.1 base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have inputs : ∀ g ∈ rest, (g.input, true) ∈ st.1.2.2.flatMap Prod.snd := fun g hg => by
    have hx : g.input ∈ rest.flatMap leafOld := List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_self⟩
    exact (opp g.input (oldsIn _ hx) (oldsOld _ hx)).2
  exact T.passOpt_carriesOwners listOne tsrc st (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn
    vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    (fun j => sweepName base (k+1) (3 + j)) _ C.wf hn path ndOld
    (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => C.leafHosts g (List.mem_cons_of_mem _ hg))
    hostsIn (C.leafHosts f List.mem_cons_self) (C.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndFresh
    (hf ▸ (C.leaves f List.mem_cons_self).1.chain.1 _ (linkEnd_mem _ _)) C.empty.1 C.empty.2
    (fun e he => mates _ (oldsOld e he))
    (fun a c h => by
      have := (sweepName_injective base (show sweepName base (k+1) (3 + a) = sweepName base (k+1) (3 + c) from h)).2
      omega)
    (fun j => newK1 _)
    (fun j => ⟨fun h => by have := (sweepName_injective base h).1; omega,
      fun h => by have := (sweepName_injective base h).1; omega,
      fun h => by have := (sweepName_injective base h).1; omega,
      fun e _ h => by have := (sweepName_injective base h).1; omega⟩)
    rec inputs lr (fun j => empty (k+1) (3 + j) (by omega)) (empty k 4 le_rfl) (empty k 5 le_rfl)
    (fun e _ => empty k _ le_rfl) replays

/-- **The sweep of the digon carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9, 14.23 and 14.34): from a state of the sweep at the step `k` whose old ribbons have their two ends, with
labelled letters that are empty on the names of the steps from `k` on, the sweep of the interval after its events. -/
theorem sweepT_carriesOwners (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (st : MacroState) (U V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex),
      fs.length ≤ n → T.SweepStateT st.1 s U V uIn uOut vIn fs base e₀ k X → OldOpposite T.oldLetters st.1 →
      WiringWellFormed (st.wiring ++ T.sweepEventsT s base e₀ n k fs st.1 U V uIn vIn) →
      ∀ L : ℕ → LabelledWord, LabelReplay T st L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
        (CarriesLabels T listOne tsrc st (st.afterMove (T.sweepT s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEventsT s base e₀ n k fs st.1 U V uIn vIn)) ∧
        LabelReplay T (st.afterMove (T.sweepT s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEventsT s base e₀ n k fs st.1 U V uIn vIn))
          (replayRecord L (T.sweepEventsT s base e₀ n k fs st.1 U V uIn vIn))) ∧
        CarriesOwners T listOne tsrc st (st.afterMove (T.sweepT s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEventsT s base e₀ n k fs st.1 U V uIn vIn)) := by
  intro n
  induction n with
  | zero =>
      intro k fs st U V uIn uOut vIn X _ St _ rec L lr _
      have rec' : WiringWellFormed st.wiring := by simpa [sweepEventsT] using rec
      exact ⟨T.sameDrawing_carries listOne tsrc st rec' St.core.wf lr,
        fun _ ho => T.sameDrawing_owners listOne tsrc st rec' St.core.wf ho⟩
  | succ n ih =>
      intro k fs st U V uIn uOut vIn X len St opp rec L lr empty
      rcases fs with _ | ⟨f, rest⟩
      · have rec' : WiringWellFormed st.wiring := by simpa [sweepEventsT] using rec
        exact ⟨T.sameDrawing_carries listOne tsrc st rec' St.core.wf lr,
          fun _ ho => T.sameDrawing_owners listOne tsrc st rec' St.core.wf ho⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      by_cases hf : f.shore = s
      · -- a leaf of the shore of the hub is grafted just after the corner of the hub
        simp only [sweepT, sweepEventsT, hf, ↓reduceIte] at rec ⊢
        rw [← List.append_assoc] at rec
        obtain ⟨fin, -⟩ := C.path
        subst fin
        obtain ⟨⟨c₁, lr₁, off₁⟩, ow₁⟩ := T.sweepStateT_after_carriesOwners listOne tsrc st s U V uIn f.hostIn vIn f rest
          base e₀ k X St hf (wiringWellFormed_of_append_left rec) lr (empty k 0 le_rfl)
        have opp₁ := T.sweepStateT_after_opposite st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St opp
        have St' := T.sweepStateT_after_next st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := ih (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _ lenRest St' opp₁
          rec _ lr₁ (fun k' j hk => by
            rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)]
            exact empty k' j (by omega))
        refine ⟨⟨(c₁.trans c₂).of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, graftNextAfter]), ?_⟩,
          (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, graftNextAfter])⟩
        rw [replayRecord_append]
        exact lr₂.of_eq (by simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, graftNextAfter])
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        simp only [sweepT, sweepEventsT, hf, ↓reduceIte] at rec ⊢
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
          have St₁ : T.SweepStateT st.1 s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          obtain ⟨⟨c₁, lr₁, off₁⟩, ow₁⟩ := T.sweepStateT_graft_carriesOwners listOne tsrc st s U V uIn uOut f.hostOut
            [] f base e₀ (k+1) X St₁ hf' (wiringWellFormed_of_append_left rec) lr (empty (k+1) 0 (by omega))
          have opp₁ := T.sweepStateT_graft_opposite st.1 s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ opp
          have St₂ := T.sweepStateT_graft_next st.1 s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := ih (k+2) [] _ U (graftNext V base (k+1)) uIn uOut f.hostIn _ (Nat.zero_le _) St₂
            opp₁ rec _ lr₁ (fun k' j hk => by
              rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)]
              exact empty k' j (by omega))
          refine ⟨⟨(c₁.trans c₂).of_eq (by
              simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, graftNext]), ?_⟩,
            (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (by
              simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, graftNext])⟩
          rw [replayRecord_append]
          exact lr₂.of_eq (by simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, graftNext])
        · -- a leaf of the shore of the leaf passes the rest of the interval, then is grafted
          obtain ⟨fin, path⟩ := C.path
          subst fin
          rw [← List.append_assoc, ← List.append_assoc] at rec
          have p0 : T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt, ne, ↓reduceIte]
          obtain ⟨hn, ndOld, ℓOld, aOld, freshNew, ndFresh⟩ :=
            T.sweepEnds_pass_data st.1 (!s) _ _ _ vIn f rest base e₀ k X C hf'
          have newK1 : ∀ j, sweepName base (k+1) j ∉ st.1.2.1.map Prod.fst :=
            sweepName_not_mem st.1 base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ =>
              ⟨k',j,by omega,h⟩
          have Fp := T.writerFacts_passOpt st.1.1 (fun x => ∃ k' j, x = sweepName base k' j ∧ k ≤ k')
            (fun x => ∃ k' j, x = sweepName base k' j ∧ (k + 2 ≤ k' ∨ (k' = k + 1 ∧ j < 3))) st.1 C.wf
            ⟨[], (List.append_nil _).symm⟩ (!s)
            (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn (sweepName base k 3)
            (sweepName base k 4) (sweepName base k 5) e₀ _ hn path ndOld
            (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1)
            (fun g hg => C.leafHosts g (List.mem_cons_of_mem _ hg)) (C.leafHosts f List.mem_cons_self) ℓOld aOld
            freshNew ndFresh (by rw [← hf']; exact (C.leaves f List.mem_cons_self).1.chain) C.empty.2
            (fun j => sweepName base (k+1) (3 + j)) (fun j j' h => by have := (sweepName_injective base h).2; omega)
            (fun j => ⟨newK1 _,fun h => by have := (sweepName_injective base h).1; omega,
              fun h => by have := (sweepName_injective base h).1; omega,
              fun y _ h => by have := (sweepName_injective base h).1; omega⟩)
            ⟨k,4,rfl,le_rfl⟩ ⟨k,5,rfl,le_rfl⟩ (fun y _ => ⟨k,_,rfl,le_rfl⟩) (fun j => ⟨k+1,3 + j,rfl,by omega⟩)
            (by
              rintro x ⟨k',j,rfl,hk⟩
              refine ⟨⟨k',j,rfl,by omega⟩,fun h => ?_,fun h => ?_,fun h => ?_,fun j' h => ?_⟩
              · have := (sweepName_injective base h).1; omega
              · have := (sweepName_injective base h).1; omega
              · obtain ⟨y,-,h⟩ := List.mem_map.mp h
                have := (sweepName_injective base h).1; omega
              · have := sweepName_injective base h; omega)
          obtain ⟨rep₁, off₁⟩ := Fp.replays L lr.replays (fun x ⟨k', j, h, hk⟩ => by rw [h]; exact empty k' j hk)
          -- the pass
          have Fpc := T.sweepStateT_pass_carriesOwners listOne tsrc st s U V uIn vIn f rest base e₀ k X St hf' opp mates
          dsimp only at Fpc
          obtain ⟨⟨c₁, lr₁⟩, ow₁⟩ := Fpc (wiringWellFormed_of_append_left (wiringWellFormed_of_append_left rec)) lr
            empty rep₁
          have opp₁ := Fp.opposite opp
          obtain ⟨-, St₁⟩ := T.sweepStateT_pass_next st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          rw [← p0] at St₁
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          -- the graft of the passed leaf
          obtain ⟨⟨c₂, lr₂, off₂⟩, ow₂⟩ := T.sweepStateT_graft_carriesOwners listOne tsrc
            (st.afterMove (T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) _) s U V uIn f.hostIn vIn
            _ _ base e₀ (k+1) _ St₁ hfp (wiringWellFormed_of_append_left rec) lr₁
            (off₁ _ ⟨k+1, 0, rfl, Or.inr ⟨rfl, by omega⟩⟩)
          have opp₂ := T.sweepStateT_graft_opposite _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ opp₁
          have St₂ := T.sweepStateT_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          -- the rest of the sweep
          obtain ⟨⟨c₃, lr₃⟩, ow₃⟩ := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _
            (by rw [shiftPath_length, List.length_map]; exact lenRest) St₂ opp₂ rec _ lr₂ (fun k' j hk => by
              rw [off₂ _ (fun h => by have := (sweepName_injective base h).1; omega)]
              exact off₁ _ ⟨k', j, rfl, Or.inl hk⟩)
          refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc, graftNext]), ?_⟩,
            (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ ow₁ ow₂) ow₃).of_eq (by
              simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc, graftNext])⟩
          rw [replayRecord_append, replayRecord_append]
          exact lr₃.of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc, graftNext])

end ReplayTable

end SymPlGH.Record.Direct
