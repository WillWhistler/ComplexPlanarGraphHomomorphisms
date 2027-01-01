module

public import SymPlGH.Even.Direct.FuseLabels
public import SymPlGH.Even.Direct.ExitLabels
public import SymPlGH.Even.Direct.Tag3.Tag3ClearLabels
public import SymPlGH.Even.Direct.GatherBigonFuse
public import SymPlGH.Even.Direct.GatherBigonExit

/-!
# The label invariants along the gather of a white bigon

Theorem 14.10 and Lemmas 14.23 and 14.34. On the data of a written drawing, each step of the gather
carries the label invariants of a state: the
fusion of a disk (`ReplayTable.FoldedExtraction.fuseD_routeStep`) given the strand correspondence of the fusion, the
ungluing of a vacuum onto a born wire whose labelled letters stay on it
(`ReplayTable.FoldedExtraction.unglueD_routeStep`), the exit of the vacuum (`ReplayTable.exitD_labelStep`) and the
bundling from the corner (`bundleCornerD_labelStep`).
Along a run of the gather from the data `D₁` (`ReplayTable.GatherLabels`), the states whose labelled letters on the
later slots are the words of the born wires, whose labels stay on these slots, reach the state after the run with the
invariants carried, the labelled letters of the later slots still those of the born wires and their labels on them;
the empty run has this, and each step extends it (`GatherLabels.start`, `GatherLabels.fuse`, `GatherLabels.unglue`,
`GatherLabels.exit`, `GatherLabels.bundleCorner`), the ungluing and exit of the vacuum of a gathered owner together
(`GatherLabels.exitOwner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The tables of a recipe continue every letter at most once over any longer program.** -/
theorem Expr.tablesOnce_append {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    (more : WordProgram) : ∀ r : SymPlGH.Record.Direct.Expr, r.Within ws.length → r.TablesOnce ws listOne tsrc →
      r.TablesOnce (ws ++ more) listOne tsrc
  | .coupon _ _ _, h, hT => fun hl => by
      rw [WordProgram.word_append _ _ h.1, WordProgram.word_append _ _ h.2]
      exact hT hl
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, h, hT => ⟨Expr.tablesOnce_append more f h.1 hT.1, Expr.tablesOnce_append more g h.2 hT.2⟩
  | .tensor f g, h, hT => ⟨Expr.tablesOnce_append more f h.1 hT.1, Expr.tablesOnce_append more g h.2 hT.2⟩

/-- The names of the slots of a sweep from the step `k` on. -/
def BornFrom (b k e : ℕ) : Prop := ∃ k' j, k ≤ k' ∧ e = sweepName b k' j

/-- A name below the base or of a slot before the step `k` is no slot from the step `k` on. -/
theorem not_bornFrom {b k e : ℕ} (h : e < b ∨ ∃ k' j, k' < k ∧ e = sweepName b k' j) : ¬ BornFrom b k e := by
  rintro ⟨k', j, hk, rfl⟩
  exact ne_sweepName_of_before (h.imp_right fun ⟨k'', j', a, e'⟩ => ⟨k'', j', by omega, e'⟩) j rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The exit of a vacuum on the data carries the labels** (Theorem 14.10 and Lemmas 14.23 and 14.34), the labelled
letters replayed along its event, when they are empty on the new wire. -/
theorem exitD_labelStep (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (pre : List StripLink) (y₁ y₂ : ℕ) (hstem : D.stem i = pre ++ [(y₁,y₂,legName (M.name i),false)]) {ω r : ℕ}
    (hω : ω ∈ T.vacua (!M.shore i)) (vac : (.inl ω,[(r,false)]) ∈ D.old)
    (oldR : ∀ a ∈ macroWord D.m r, a.1 ∈ T.oldLetters) {x r'' : ℕ}
    (new : ∀ e ∈ [x,r''], e ∉ D.m.2.1.map Prod.fst) (xr'' : x ≠ r'') (st : MacroState) (hst : st.1 = D.m)
    (rec : WiringWellFormed (st.wiring ++ exitEvents r (macroWord D.m r).length r''))
    (opp : OldOpposite T.oldLetters D.m) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fr'' : L r'' = []) :
    LabelStep T listOne tsrc st
      (st.afterMove (T.exitD M D i pre y₁ y₂ ω r x r'').m (exitEvents r (macroWord D.m r).length r''))
      (replayRecord L (exitEvents r (macroWord D.m r).length r'')) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨hn, wℓ, wprev, wy, -⟩ := T.exitVac_layout M D.m D.hostIn D.legs _ D.old D.root D.stem D.fringe W hi pre
    y₁ y₂ hstem vac
  obtain ⟨d, more⟩ := st
  obtain rfl : d = D.m := hst
  exact T.exitVac_carriesOwners listOne tsrc (D.m, more) (M.shore i) (legName (M.name i)) (linkEnd (D.root i) pre)
    y₁ y₂ ω r x r'' _ rec W.wf hn hω oldR wℓ wprev wy new xr'' opp lr fr''

namespace FoldedExtraction

variable {T} (X : T.FoldedExtraction)

/-- **The fusion of a disk on the data carries the label invariants of a state** (Lemmas 14.23 and 14.34), with
the same labelled letters, given the strand correspondence of the fusion, when the transport continues the letters it
copies, the old labels have no table source and the owner recipes of the disk continue every letter at most once. -/
theorem fuseD_routeStep
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc) {M : LiveMap} {D : ClearData}
    (hW : D.Written T M) {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (H : X.DiskFuse M D O rest IO Bd) (once : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc)
    (st : MacroState) (hst : st.1 = D.m) (rec : WiringWellFormed st.wiring) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) :
    RouteStep T listOne tsrc st (st.afterMove (X.fuseD D O rest IO Bd).m []) L := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨d, more⟩ := st
  obtain rfl : d = D.m := hst
  exact X.fuseWrite_routeStep listOne tsrc htr hold FJ FS (D.m, more) O _ IO Bd rec W.wf (fuseD_nodes M D hW H.hold)
    H.kinds H.recNodes H.ports H.nd H.bd_out H.bdNd (fuseD_inNames M D hW H.hold H.ports) H.oldBased H.plane H.joined
    once lr

/-- **The ungluing of the last factor of an owner on the data carries the label invariants of a state**
(Lemmas 14.23 and 14.34), with the same labelled letters, when the old labels have no table source, the labelled letters
of the born wire `r` read the word of the current of the vacuum and its labels stay on it. -/
theorem unglueD_routeStep (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    {M : LiveMap} {D : ClearData} (hW : D.Written T M) (v : MacroVertex) (rest : List MacroVertex)
    (hv₀ : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y r : ℕ} (f : ℕ)
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hω : ω ∈ T.vacua false)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    (rNew : r ∉ D.m.2.1.map Prod.fst) (st : MacroState) (hst : st.1 = D.m) (rec : WiringWellFormed st.wiring)
    (opp : OldOpposite T.oldLetters D.m) (own : OwnLabels (· = r) st) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) (hLr : (L r).map Prod.fst = D.m.1.word y) :
    RouteStep T listOne tsrc st (st.afterMove (unglueD D v rest vb J (X.currentCup ω) ω x y r f).m []) L := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have hn : D.m.2.2.Perm (v :: ((M.corners T.L D.hostIn ++ M.copies T.L D.legs ++
      ([] : List (List ℕ)).map (copyNode T.L) ++ T.stemPhysical M D.root D.stem D.fringe) ++ rest)) :=
    (W.nodes.trans ((List.Perm.refl _).append hv₀)).trans List.perm_middle
  have vD : v ∈ D.m.2.2 := hn.symm.subset List.mem_cons_self
  have hκ : ∀ u t, Valid T.alphabet.dim (WordNode.dualWord (D.m.1.word y)) u → Valid T.alphabet.dim (D.m.1.word y) t →
      T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord (D.m.1.word y) ++ D.m.1.word y) (u ++ t) [] =
        if t = u.reverse then 1 else 0 := by
    rw [yWord]; exact X.cup_entries hω
  have hone : (D.m.1.word y).length = 1 := by rw [yWord]; rfl
  obtain ⟨-, wf', -⟩ := unglueWriteLast_spec T.alphabet D.m W.wf hn hv hx hb hsrc htgt rNew hκ hone
  have y_old : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters := by
    rw [yWord]
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact X.letterOld false ω hω
  obtain ⟨d, more⟩ := st
  obtain rfl : d = D.m := hst
  exact unglueWriteLast_routeStep T listOne tsrc hold (D.m, more) v vb J (X.currentCup ω) ω x y r rec W.wf wf' vD rNew
    hv (T.vacuaOld false ω hω) (X.cupOld false ω hω).1 hx y_old hone opp own lr hLr

end FoldedExtraction

/-- **The label invariants along a run of the gather** from the data `D₁` to the data `D` with the events `E`, the
labelled words `B` of the born wires, from the step `k₀` to the step `kk`: from every state whose drawing is that of
`D₁`, whose record stays well formed with the events, whose labelled letters on the slots from `k₀` on are the words
of the born wires and whose labels on these slots stay on them, the move to the drawing of `D` carries the label
invariants of a state, keeps the replay facts with the labelled letters replayed along the events, and the labelled
letters of the slots from `kk` on are still the words of the born wires, their labels staying on them. -/
def GatherLabels (D₁ D : ClearData) (b k₀ kk : ℕ) (B : ℕ → LabelledWord) (E : List WiringEvent) : Prop :=
  ∀ (st : MacroState) (L : ℕ → LabelledWord), st.1 = D₁.m → WiringWellFormed (st.wiring ++ E) → LabelReplay T st L →
    (∀ k j, k₀ ≤ k → L (sweepName b k j) = B (sweepName b k j)) → OwnLabels (BornFrom b k₀) st →
    RouteStep T listOne tsrc st (st.afterMove D.m E) (replayRecord L E) ∧
      (∀ k j, kk ≤ k → replayRecord L E (sweepName b k j) = B (sweepName b k j)) ∧
      OwnLabels (BornFrom b kk) (st.afterMove D.m E)

variable {T listOne tsrc}

/-- **The empty run carries the label invariants.** -/
theorem GatherLabels.start {M : LiveMap} {D : ClearData} (hW : D.Written T M) (b k : ℕ) (B : ℕ → LabelledWord) :
    T.GatherLabels listOne tsrc D D b k k B [] := by
  intro st L hst rec lr hB own
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  refine ⟨?_, fun k j hk => hB k j hk, own.afterMove D.m [] fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨d, more⟩ := st
  obtain rfl : d = D.m := hst
  rw [List.append_nil] at rec
  obtain ⟨c, lr'⟩ := T.sameDrawing_carries listOne tsrc (D.m, more) rec W.wf lr
  exact LabelStep.route ⟨⟨c, lr'⟩, fun _ ho => T.sameDrawing_owners listOne tsrc (D.m, more) rec W.wf ho⟩

/-- **A step without events carrying the label invariants extends the run.** -/
theorem GatherLabels.stepNil {D₁ D D' : ClearData} {b k₀ kk kk' : ℕ} {B : ℕ → LabelledWord} {E : List WiringEvent}
    (LG : T.GatherLabels listOne tsrc D₁ D b k₀ kk B E) (hk : kk ≤ kk')
    (hstep : ∀ (st₁ : MacroState) (L₁ : ℕ → LabelledWord), st₁.1 = D.m → WiringWellFormed st₁.wiring →
      LabelReplay T st₁ L₁ → OwnLabels (BornFrom b kk) st₁ →
      (∀ k j, kk ≤ k → L₁ (sweepName b k j) = B (sweepName b k j)) →
      RouteStep T listOne tsrc st₁ (st₁.afterMove D'.m []) L₁) :
    T.GatherLabels listOne tsrc D₁ D' b k₀ kk' B E := by
  intro st L hst rec lr hB own
  obtain ⟨h₁, hB₁, own₁⟩ := LG st L hst rec lr hB own
  have h₂ := hstep (st.afterMove D.m E) (replayRecord L E) rfl rec h₁.2 own₁ hB₁
  have e : (st.afterMove D.m E).afterMove D'.m [] = st.afterMove D'.m E := by
    rw [MacroState.afterMove_afterMove, List.append_nil]
  refine ⟨h₁.trans (h₂.of_eq e), fun k j hk' => hB₁ k j (le_trans hk hk'), ?_⟩
  rw [← e]
  exact (own₁.mono fun p ⟨k', j, hk', hp⟩ => ⟨k', j, le_trans hk hk', hp⟩).afterMove _ []
    fun _ h => absurd h List.not_mem_nil

variable {X : T.FoldedExtraction}

/-- **A fusion of a disk extends the run** (Section 14), given the strand correspondence of the fusion, when the
transport continues the letters it copies, the old labels have no table source and the owner recipes of the disk
continue every letter at most once. -/
theorem GatherLabels.fuse {M : LiveMap} {D₁ D : ClearData} {b k₀ kk : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} (LG : T.GatherLabels listOne tsrc D₁ D b k₀ kk B E) (hW : D.Written T M)
    {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc) :
    T.GatherLabels listOne tsrc D₁ (X.fuseD D O rest IO Bd) b k₀ kk B E :=
  LG.stepNil le_rfl fun st₁ _ h₁ rec lr _ _ =>
    X.fuseD_routeStep listOne tsrc htr hold FJ FS hW H once st₁ h₁ rec lr

/-- **An ungluing of the vacuum of an owner onto the born wire of the slot `j` extends the run** (Section 14), when the
old labels have no table source and the born wire carries the current of the vacuum. -/
theorem GatherLabels.unglue {M : LiveMap} {D₁ D : ClearData} {b k₀ kk : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} (LG : T.GatherLabels listOne tsrc D₁ D b k₀ kk B E) (hW : D.Written T M)
    (slots : SlotsBelow b kk D.m) (opp : OldOpposite T.oldLetters D.m)
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none) (v : MacroVertex)
    (rest : List MacroVertex) (hv₀ : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y : ℕ} (f j : ℕ)
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hω : ω ∈ T.vacua false)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    (bornR : (B (sweepName b kk j)).map Prod.fst = [(X.vacLetter ω,true)]) :
    T.GatherLabels listOne tsrc D₁ (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk j) f) b k₀ (kk + 1)
      B E :=
  LG.stepNil (Nat.le_succ _) fun st₁ L₁ h₁ rec lr own hB =>
    X.unglueD_routeStep listOne tsrc hold hW v rest hv₀ f hv hω hx hb hsrc htgt yWord (slots.fresh j) st₁ h₁ rec opp
      (own.mono fun p hp => ⟨kk, j, le_rfl, hp⟩) lr (by rw [hB kk j le_rfl, bornR, yWord])

/-- **An exit of a vacuum extends the run** (Section 14): the new strand ribbon and the new wire are the
slots `0` and `1` of the step, on which no wire is born. -/
theorem GatherLabels.exit {M : LiveMap} {D₁ D : ClearData} {b k₀ kk : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} (LG : T.GatherLabels listOne tsrc D₁ D b k₀ kk B E) (hW : D.Written T M)
    (slots : SlotsBelow b kk D.m) (opp : OldOpposite T.oldLetters D.m) {i : ℕ} (hi : i ∈ M.blackDarts)
    (pre : List StripLink) (y₁ y₂ : ℕ) (hstem : D.stem i = pre ++ [(y₁,y₂,legName (M.name i),false)]) {ω r : ℕ}
    (hω : ω ∈ T.vacua (!M.shore i)) (vac : (.inl ω,[(r,false)]) ∈ D.old)
    (oldR : ∀ a ∈ macroWord D.m r, a.1 ∈ T.oldLetters) (unbornR'' : B (sweepName b kk 1) = []) :
    T.GatherLabels listOne tsrc D₁ (T.exitD M D i pre y₁ y₂ ω r (sweepName b kk 0) (sweepName b kk 1)) b k₀ (kk + 1) B
      (E ++ exitEvents r (macroWord D.m r).length (sweepName b kk 1)) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  set Ex := exitEvents r (macroWord D.m r).length (sweepName b kk 1) with hEx
  have new : ∀ e ∈ [sweepName b kk 0, sweepName b kk 1], e ∉ D.m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact slots.fresh 0
    · exact slots.fresh 1
  have xr'' : sweepName b kk 0 ≠ sweepName b kk 1 := fun e => by have := (sweepName_injective b e).2; omega
  have rIn : r ∈ D.m.2.1.map Prod.fst :=
    W.wf.ports (.inl ω,[(r,false)]) (W.nodes.symm.subset (List.mem_append_right _ vac)) (r,false) (by simp)
  -- the names of the event: the wire of the vacuum and the new wire
  have names : ∀ ev ∈ Ex, ∀ iv ∈ ev.2, iv.1 < b ∨ ∃ k j, k < kk + 1 ∧ iv.1 = sweepName b k j := by
    intro ev hev iv hiv
    simp only [hEx, exitEvents, contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
    subst hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl
    · exact (slots r rIn).imp_right fun ⟨k, j, hk, e⟩ => ⟨k, j, by omega, e⟩
    · exact Or.inr ⟨kk, 1, by omega, rfl⟩
  have off : ∀ e, BornFrom b (kk + 1) e → e ∉ recordNames Ex := fun e he hm => by
    obtain ⟨ev, hev, iv, hiv, rfl⟩ := mem_recordNames hm
    exact not_bornFrom (names ev hev iv hiv) he
  intro st L hst rec lr hB own
  have rec₁ : WiringWellFormed (st.wiring ++ E) :=
    wiringWellFormed_of_append_left (by rwa [← List.append_assoc] at rec)
  obtain ⟨h₁, hB₁, own₁⟩ := LG st L hst rec₁ lr hB own
  have h₂ := T.exitD_labelStep listOne tsrc M D hW hi pre y₁ y₂ hstem hω vac oldR new xr'' (st.afterMove D.m E) rfl
    (by rw [MacroState.wiring_afterMove, List.append_assoc]; exact rec) opp h₁.2
    (by rw [hB₁ kk 1 le_rfl]; exact unbornR'')
  refine ⟨RouteStep.afterMove h₁ h₂.route, fun k j hk => ?_, ?_⟩
  · rw [replayRecord_append, replayRecord_off _ _ _ (off _ ⟨k, j, hk, rfl⟩)]
    exact hB₁ k j (by omega)
  · rw [← MacroState.afterMove_afterMove st D.m]
    exact (own₁.mono fun p ⟨k', j, hk', hp⟩ => ⟨k', j, by omega, hp⟩).afterMove _ Ex
      fun ev hev iv hiv hb' => not_bornFrom (names ev hev iv hiv) hb'

/-- **A bundling from the corner extends the run** (Theorem 14.10 and Lemma 14.23) when no wire is born on its slots. -/
theorem GatherLabels.bundleCorner {M : LiveMap} {D₁ D : ClearData} {b k₀ kk e₀ : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} (LG : T.GatherLabels listOne tsrc D₁ D b k₀ kk B E) (hW : D.Written T M) {i : ℕ}
    (hi : i ∈ M.blackDarts) (ne : D.stem i ≠ []) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (born : ∀ j, B (sweepName b kk j) = []) :
    T.GatherLabels listOne tsrc D₁ (T.bundleCornerD M D i b kk e₀) b k₀ (kk + 1) B
      (E ++ bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) := by
  set Eb := bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk with hEb
  have R := T.bundleCornerD_record M D hW hi ne b kk e₀ slots empty helen D.m.1 ⟨[], by simp⟩
  have off : ∀ e, BornFrom b (kk + 1) e → e ∉ recordNames Eb := fun e he hm => by
    obtain ⟨ev, hev, iv, hiv, rfl⟩ := mem_recordNames hm
    exact not_bornFrom (R.names ev hev iv hiv) he
  intro st L hst rec lr hB own
  have rec₁ : WiringWellFormed (st.wiring ++ E) :=
    wiringWellFormed_of_append_left (by rwa [← List.append_assoc] at rec)
  obtain ⟨h₁, hB₁, own₁⟩ := LG st L hst rec₁ lr hB own
  have h₂ := T.bundleCornerD_labelStep listOne tsrc M D hW hi ne b kk e₀ slots empty helen (st.afterMove D.m E) rfl
    (by rw [MacroState.wiring_afterMove, List.append_assoc]; exact rec) h₁.2
    (fun j => by rw [hB₁ kk j le_rfl]; exact born j)
  refine ⟨RouteStep.afterMove h₁ h₂.route, fun k j hk => ?_, ?_⟩
  · rw [replayRecord_append, replayRecord_off _ _ _ (off _ ⟨k, j, hk, rfl⟩)]
    exact hB₁ k j (by omega)
  · rw [← MacroState.afterMove_afterMove st D.m]
    exact (own₁.mono fun p ⟨k', j, hk', hp⟩ => ⟨k', j, by omega, hp⟩).afterMove _ Eb
      fun ev hev iv hiv hb' => not_bornFrom (R.names ev hev iv hiv) hb'

end ReplayTable

end SymPlGH.Record.Direct
