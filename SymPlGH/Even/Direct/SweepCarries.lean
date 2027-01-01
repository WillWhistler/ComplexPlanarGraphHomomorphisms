module

public import SymPlGH.Even.Direct.SlideCarries
public import SymPlGH.Even.Direct.PassOptLabels

/-!
# The sweep carries the label invariants

Lemmas 14.9 and 14.23. The slide of the first leaf of
a state to `U` with its junction (`ReplayTable.sweepCore_afterJ_carries`), the pass of the first leaf over the rest of
the interval (`ReplayTable.sweepCore_pass_carries`) and the slide of the passed leaf to `V` with its junction
(`ReplayTable.sweepState_beforeJ_carries`) carry the label invariants and keep the replay facts, with the replays of the
letters of the value layer; the input of a passed leaf is read at its other end, by the two ends of the old ribbons. By
induction along the interval the sweep carries the label invariants and keeps the replay facts
(`ReplayTable.sweep_carries`). Each step and the sweep also carry the owner labels, from the same
derivation (`ReplayTable.sweepCore_afterJ_carriesOwners`, `ReplayTable.sweepCore_pass_carriesOwners`,
`ReplayTable.sweepState_beforeJ_carriesOwners`, `ReplayTable.sweep_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The slide of the first leaf of a state to `U` with its junction carries the labels and the owner labels and
keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): the plane slide, whose cut piece `sweepName base k 0`
receives the labelled letters of `U.y₁`, then the junction after the strip of the visit, whose fresh ribbon
`sweepName base k 3` receives those of the cut piece; no other label changes. -/
theorem sweepCore_afterJ_carriesOwners (st : MacroState) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore st.1 s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s)
    (rec : WiringWellFormed (st.wiring ++
      (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3))))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (empty0 : L (sweepName base k 0) = []) (empty3 : L (sweepName base k 3) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.slideAfterJ st.1 s f U uIn base k e₀)
      (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3))) ∧
    LabelReplay T (st.afterMove (T.slideAfterJ st.1 s f U uIn base k e₀)
      (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3)))
      (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3))) ∧
    ∀ x, x ≠ sweepName base k 0 → x ≠ sweepName base k 3 →
      replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.slideAfterJ st.1 s f U uIn base k e₀)
      (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3))) := by
  obtain ⟨fin, -⟩ := St.path
  subst fin
  obtain ⟨nd, othersOut, sub⟩ := T.sweepCore_after_data st.1 s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  obtain ⟨inM, notOld⟩ := T.sweepCore_after_inputs st.1 s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem st.1 base k St.fresh
  obtain ⟨wℓ, wn, wr, wy, oldW, basedW, wbin, wbout⟩ := St.wordsU
  have shape := (St.leaves f List.mem_cons_self).1
  rw [← List.append_assoc] at rec
  -- the plane slide
  obtain ⟨rep₁, -, o₁, -⟩ := T.replaysOn_slideAfterPlane st.1 s f U uIn base k nd inM new oldW notOld L lr.replays
    empty0
  obtain ⟨⟨c₁, lr₁, wy₁, wym⟩, ow₁⟩ := T.slideAfterPlane_carriesOwners listOne tsrc st s f hf U.ℓ U.n U.r U.y₁ U.y₂
    (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2)
    (macroWord st.1 U.y₁) U.others St.wf sub rfl rfl nd othersOut (new 0) (new 1) (new 2) wℓ wn wr
    (St.hosts uIn (by simp)) (St.hosts f.hostIn (by simp)) (St.leafHosts f List.mem_cons_self) wbin wbout rfl wy oldW
    basedW shape.member shape.flags shape.chain shape.oldInput (wiringWellFormed_of_append_left rec) lr empty0 rep₁
  -- the junction after the visit
  obtain ⟨C, -⟩ := T.sweepCore_after_next st.1 s U VN VNames VOthers uIn f.hostIn vIn f rest base e₀ k X St hf
  have ne03 : sweepName base k 0 ≠ sweepName base k 3 := fun h => by
    have := (sweepName_injective base h).2; omega
  obtain ⟨⟨c₂, lr₂, o₂⟩, ow₂⟩ := T.junctionAfter_carriesOwners listOne tsrc
    (st.afterMove (T.slideAfterPlane st.1 s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
      U.bout (sweepName base k 1) (sweepName base k 2) U.others)
      (slideEvents (fun e => (macroWord st.1 e).length) U.y₁ (sweepName base k 0)))
    f.shore (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀ rec C.wf
    _ (C.junction_perm T _ _ (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2)
      (sweepName base k 1) U.bin (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)))))
    (T.sweepCore_afterJ_new st.1 s U VN VNames VOthers uIn f.hostIn vIn f rest base e₀ k X St) C.empty.1 C.empty.2
    (congrArg List.length (wy₁.trans wym.symm)) lr₁ ((o₁ _ ne03.symm).trans empty3)
  refine ⟨⟨(c₁.trans c₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_, fun x h0 h3 => ?_⟩,
    (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
  · rw [replayRecord_append]
    exact lr₂.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
  · rw [replayRecord_append]
    exact (o₂ x h3).trans (o₁ x h0)

/-- **The pass of the first leaf of a state over the rest of the interval carries the labels and the owner labels and
keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): `passOpt_carriesOwners` with its inputs from the state;
the input of a passed leaf, of old letters, is read at its other end by the two ends of the old ribbons. -/
theorem sweepCore_pass_carriesOwners (st : MacroState) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore st.1 s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X)
    (hf : f.shore = !s) (opp : OldOpposite T.oldLetters st.1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ (if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
      (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
      (sweepName base k 5))))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (empty : ∀ k' j, k ≤ k' → L (sweepName base k' j) = [])
    (replays : ReplaysOn T.oldLetters (T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
        f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀)
      (replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)))) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.passOpt st.1 (!s) (sweepPassName base k rest) rest
        (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        e₀)
      (if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5))) ∧
    LabelReplay T (st.afterMove (T.passOpt st.1 (!s) (sweepPassName base k rest) rest
        (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        e₀)
      (if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)))
      (replayRecord L (if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.passOpt st.1 (!s) (sweepPassName base k rest) rest
        (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        e₀)
      (if rest = [] then [] else passEvents (fun e => (macroWord st.1 e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5))) := by
  obtain ⟨hn, ndOld, ℓOld, aOld, freshNew, ndFresh⟩ :=
    T.sweepCore_pass_data st.1 s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  obtain ⟨-, oldsIn, oldsOld, -, -, inj, tmpOut⟩ :=
    T.sweepCore_pass_inputs st.1 s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have hostsIn : ∀ g ∈ rest, macroWord st.1 g.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord st.1) _ vIn rest f.hostOut St.path.2 (St.leafHosts f List.mem_cons_self)
      fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg)
  have inputs : ∀ g ∈ rest, g.input ∈ rest.flatMap leafOld := fun g hg =>
    List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_self⟩
  exact T.passOpt_carriesOwners listOne tsrc st (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn
    vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    (fun j => sweepName base (k+1) (3 + j)) _ St.wf hn St.path.2 ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    hostsIn (St.leafHosts f List.mem_cons_self)
    (St.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndFresh
    (hf ▸ (St.leaves f List.mem_cons_self).1.chain.1 _ (linkEnd_mem _ _)) St.empty.1 St.empty.2
    (fun e he => mates _ (oldsOld e he)) inj (fun j => (tmpOut j).1) (fun j => (tmpOut j).2) rec
    (fun g hg => (opp g.input (oldsIn _ (inputs g hg)) (oldsOld _ (inputs g hg))).2) lr
    (fun j => empty (k+1) (3 + j) (by omega)) (empty k 4 le_rfl) (empty k 5 le_rfl) (fun e _ => empty k _ le_rfl)
    replays

/-- **The slide of the last leaf of a state to `V` with its junction carries the labels and the owner labels and keeps
the replay facts** (Lemmas 14.9, 14.23 and 14.34): the plane slide at the step `k + 1`, whose cut piece
`sweepName base (k+1) 0` receives the labelled letters of `V.y₂`, then the junction after the strip of the visit, whose
fresh ribbon `sweepName base k 0` receives those of `V.y₂`; no other label changes. -/
theorem sweepState_beforeJ_carriesOwners (st : MacroState) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState st.1 s U V uIn uOut vIn (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (yoNew : sweepName base k 0 ∉ st.1.2.1.map Prod.fst)
    (rec : WiringWellFormed (st.wiring ++
      (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂
          (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
          V.others) e).length) V.y₂ (sweepName base k 0))))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (empty0 : L (sweepName base (k+1) 0) = []) (emptyJ : L (sweepName base k 0) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.slideBeforeJ st.1 s f V uIn vIn base k e₀)
      (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂
          (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
          V.others) e).length) V.y₂ (sweepName base k 0))) ∧
    LabelReplay T (st.afterMove (T.slideBeforeJ st.1 s f V uIn vIn base k e₀)
      (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂
          (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
          V.others) e).length) V.y₂ (sweepName base k 0)))
      (replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂
          (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
          V.others) e).length) V.y₂ (sweepName base k 0))) ∧
    ∀ x, x ≠ sweepName base (k+1) 0 → x ≠ sweepName base k 0 →
      replayRecord L (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂
          (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
          V.others) e).length) V.y₂ (sweepName base k 0)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.slideBeforeJ st.1 s f V uIn vIn base k e₀)
      (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂
          (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
          V.others) e).length) V.y₂ (sweepName base k 0))) := by
  have St' := T.sweepState_before_next st.1 s U V uIn uOut vIn fs f base e₀ (k+1) X St hf
  have new0 := T.sweepState_beforeJ_new st.1 s U V uIn uOut vIn fs f base e₀ k X St yoNew
  obtain ⟨inM, oldY, notOld⟩ := T.sweepState_before_inputs st.1 s U V uIn uOut vIn fs f base e₀ (k+1) X St
  have hin_host : macroWord st.1 f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord st.1) _ vIn (fs ++ [f]) uOut St.path (St.hosts uOut (by simp)) St.leafHosts f
      (by simp)
  have hv : vIn = f.hostOut := ((hostPath_append_single fs f uOut vIn).mp St.path).2
  subst hv
  obtain ⟨nd, othersOut, sub⟩ := T.sweepState_before_data st.1 s U V uIn uOut fs f base e₀ (k+1) X St
  have new := sweepName_not_mem st.1 base (k+1) St.fresh
  obtain ⟨wℓ, wn, wr, wy, oldW, basedW, wbin, wbout⟩ := St.wordsV
  have shape := (St.leaves f (by simp)).1
  rw [← List.append_assoc] at rec
  -- the plane slide
  obtain ⟨rep₁, -, o₁, -⟩ := T.replaysOn_slideBeforePlane st.1 s f V uIn f.hostOut base k nd inM new oldY notOld L
    lr.replays empty0
  obtain ⟨⟨c₁, lr₁, wym, wy₂⟩, ow₁⟩ := T.slideBeforePlane_carriesOwners listOne tsrc st (!s) f hf V.ℓ V.n V.r V.y₁ V.y₂
    (sweepName base (k+1) 0) f.hostIn f.hostOut uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
    (macroWord st.1 V.y₁) V.others St.wf sub rfl rfl nd othersOut (new 0) (new 1) (new 2) wℓ wn wr hin_host
    (St.hosts _ (by simp)) (St.hosts uIn (by simp)) wbin wbout rfl wy oldW basedW shape.member shape.flags shape.chain
    shape.oldInput (wiringWellFormed_of_append_left rec) lr empty0 rep₁
  -- the junction after the visit
  have ne : sweepName base (k+1) 0 ≠ sweepName base k 0 := fun h => by
    have := (sweepName_injective base h).1; omega
  obtain ⟨⟨c₂, lr₂, o₂⟩, ow₂⟩ := T.junctionAfter_carriesOwners listOne tsrc
    (st.afterMove (T.slideBeforePlane st.1 (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn f.hostOut
      uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others)
      (slideEvents (fun e => (macroWord st.1 e).length) V.y₂ (sweepName base (k+1) 0)))
    f.shore (linkEnd f.leg f.links) (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) (sweepName base k 0) e₀ rec
    St'.wf _ ((St'.toCore T).junction_perm T _ _ (slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂
      (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1)
      (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout)))))
    new0 St'.empty.1 St'.empty.2 (congrArg List.length (wym.trans wy₂.symm)) lr₁ ((o₁ _ ne.symm).trans emptyJ)
  refine ⟨⟨(c₁.trans c₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_, fun x h0 hJ => ?_⟩,
    (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
  · rw [replayRecord_append]
    exact lr₂.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
  · rw [replayRecord_append]
    exact (o₂ x hJ).trans (o₁ x h0)

/-- **The sweep carries the label invariants and the owner labels and keeps the replay facts** (for
Lemma 14.13): from a state of the sweep at the step `k` whose old ribbons have their two ends, with
labelled letters that
are empty on the names of the steps from `k` on, the sweep of the interval after its events. -/
theorem sweep_carriesOwners (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (st : MacroState) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState st.1 s U V uIn uOut vIn fs base e₀ k X → OldOpposite T.oldLetters st.1 →
      WiringWellFormed (st.wiring ++ T.sweepEvents s base e₀ n k fs st.1 U V uIn vIn) →
      ∀ L : ℕ → LabelledWord, LabelReplay T st L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
        (CarriesLabels T listOne tsrc st (st.afterMove (T.sweep s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEvents s base e₀ n k fs st.1 U V uIn vIn)) ∧
        LabelReplay T (st.afterMove (T.sweep s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEvents s base e₀ n k fs st.1 U V uIn vIn))
          (replayRecord L (T.sweepEvents s base e₀ n k fs st.1 U V uIn vIn))) ∧
        CarriesOwners T listOne tsrc st (st.afterMove (T.sweep s base e₀ n k fs st.1 U V uIn vIn)
          (T.sweepEvents s base e₀ n k fs st.1 U V uIn vIn)) := by
  intro n
  induction n with
  | zero =>
      intro k fs st U V uIn uOut vIn X _ St _ rec L lr _
      have rec' : WiringWellFormed st.wiring := by simpa [sweepEvents] using rec
      exact ⟨T.sameDrawing_carries listOne tsrc st rec' St.wf lr, fun _ ho => T.sameDrawing_owners listOne tsrc st rec'
        St.wf ho⟩
  | succ n ih =>
      intro k fs st U V uIn uOut vIn X len St opp rec L lr empty
      rcases fs with _ | ⟨f, rest⟩
      · have rec' : WiringWellFormed st.wiring := by simpa [sweepEvents] using rec
        exact ⟨T.sameDrawing_carries listOne tsrc st rec' St.wf lr, fun _ ho => T.sameDrawing_owners listOne tsrc st
          rec' St.wf ho⟩
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨fin, -⟩ := St.path
      subst fin
      by_cases hf : f.shore = s
      · -- a slide to `U`
        rw [T.sweepEvents_after s base e₀ n k f rest st.1 U V uIn vIn hf] at rec ⊢
        rw [T.sweep_after s base e₀ n k f rest st.1 U V uIn vIn hf]
        rw [← List.append_assoc] at rec
        obtain ⟨⟨c₁, lr₁, off₁⟩, ow₁⟩ := T.sweepCore_afterJ_carriesOwners listOne tsrc st s U _ _ _ uIn f.hostIn vIn f
          rest base e₀ k X (St.toCore T) hf (wiringWellFormed_of_append_left rec) lr (empty k 0 le_rfl)
          (empty k 3 le_rfl)
        obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := ih (k+1) rest (st.afterMove (T.slideAfterJ st.1 s f U uIn base k e₀) _) _ V uIn
          f.hostOut vIn _ lenRest
          (T.sweepState_afterJ_next st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St hf)
          (T.slideAfterJ_opposite st.1 s U V uIn vIn f rest base e₀ k X St hf opp) rec _ lr₁ (fun k' j hk => by
            rw [off₁ _ (fun h => by have := (sweepName_injective base h).1; omega)
              (fun h => by have := (sweepName_injective base h).1; omega)]
            exact empty k' j (by omega))
        refine ⟨⟨(c₁.trans c₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _), ?_⟩,
          (CarriesOwners.trans c₁ ow₁ ow₂).of_eq (MacroState.afterMove_afterMove _ _ _ _ _)⟩
        rw [replayRecord_append]
        exact lr₂.of_eq (MacroState.afterMove_afterMove _ _ _ _ _)
      · -- a pass and a slide to `V`
        have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        rw [T.sweepEvents_pass s base e₀ n k f rest st.1 U V uIn vIn hf] at rec ⊢
        rw [T.sweep_pass s base e₀ n k f rest st.1 U V uIn vIn hf]
        rw [← List.append_assoc, ← List.append_assoc] at rec
        -- the pass
        obtain ⟨rep₁, -, empty10, emptyJ, later⟩ :=
          T.sweepCore_pass_replays st.1 s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T) hf' L lr.replays empty
        obtain ⟨⟨c₁, lr₁⟩, ow₁⟩ := T.sweepCore_pass_carriesOwners listOne tsrc st s U _ _ _ uIn vIn f rest base e₀ k X
          (St.toCore T) hf' opp mates (wiringWellFormed_of_append_left (wiringWellFormed_of_append_left rec)) lr empty
          rep₁
        obtain ⟨X₁, St₁⟩ := T.sweepState_passOpt_next st.1 s U V uIn vIn f rest base e₀ k X St hf' mates
        have opp₁ := T.sweepPass_opposite st.1 s U V uIn vIn f rest base e₀ k X St hf' opp
        have yoNew := T.sweepState_pass_yoNew st.1 s U V uIn f.hostIn vIn f rest base e₀ k X St
        -- the slide of the passed leaf with its junction
        obtain ⟨⟨c₂, lr₂, off₂⟩, ow₂⟩ := T.sweepState_beforeJ_carriesOwners listOne tsrc
          (st.afterMove (T.passOpt st.1 (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) _) s U V uIn f.hostIn vIn _ _
          base e₀ k X₁
          St₁ hf' yoNew (wiringWellFormed_of_append_left rec) lr₁ empty10 emptyJ
        -- the rest of the sweep
        obtain ⟨⟨c₃, lr₃⟩, ow₃⟩ := ih (k+2) _
          ((st.afterMove _ _).afterMove (T.slideBeforeJ _ s _ V uIn vIn base k e₀) _) U _ uIn f.hostIn _ _
          (by rw [shiftPath_length, List.length_map]; exact lenRest)
          (T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew)
          (T.slideBeforeJ_opposite _ s U V uIn f.hostIn _ _ base e₀ k X₁ St₁ hf' opp₁) rec _ lr₂ (fun k' j hk => by
            rw [off₂ _ (fun h => by have := (sweepName_injective base h).1; omega)
              (fun h => by have := (sweepName_injective base h).1; omega)]
            exact later k' j (by omega))
        refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq (by
          simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc]), ?_⟩,
          (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ ow₁ ow₂) ow₃).of_eq (by
            simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc])⟩
        rw [replayRecord_append, replayRecord_append]
        exact lr₃.of_eq (by simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_assoc])

end ReplayTable

end SymPlGH.Record.Direct
