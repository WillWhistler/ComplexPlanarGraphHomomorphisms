module

public import SymPlGH.Even.Direct.DeadMoves
public import SymPlGH.Even.Direct.Tag3.Tag3GatherShapes

/-!
# The dead ends and the ports of the owners through the gather of a white bigon

Theorem 14.10 and Lemmas 14.11, 14.23 and 14.34.

The shapes of the owners of the route together with the two invariants of the dead ends and the ports
(`RouteDeadShapes`: the shapes, every owner feeding its dead ends, every owner with a port or a junction) pass along the
steps of the clearing and the gather of a white bigon: the clearing appends grouping junctions
(`ReplayTable.StepsRecord.deadShapes`), the exit of a vacuum writes coupon nodes (`exitD_deadShapes`), the fusion of a
disk writes the owner of the fused node on the boundary of the disk (`ReplayTable.FoldedExtraction.fuseD_deadShapes`),
the ungluing of a vacuum keeps the ports of the owner and adds one
(`ReplayTable.FoldedExtraction.unglueD_deadShapes`), so the clearing and the gather keep them
(`ReplayTable.Shape.tag3Gather_deadShapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Base

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction) (listOne decoder : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (tl : ℕ)

/-- **The shapes of the owners of the route with their dead ends fed and their ports**
(Lemmas 14.20, 14.23 and 14.34): the shapes of the route, every owner feeding its dead ends over
every spelling, every owner with a port or a
grouping junction. -/
def RouteDeadShapes (p : MacroState) : Prop :=
  RouteOwnerShapes T X listOne decoder tsrc rail tl p ∧ DeadFedShapes listOne tsrc rail tl p ∧ PortsJunctionShapes p

variable {T X listOne decoder tsrc rail tl}

/-- **A move keeping the shapes keeps the dead ends fed and the ports** when every owner after it carries the recipe of
an owner before it, with a port when that owner had one, or is a grouping junction, and it appends words to the
program. -/
theorem RouteDeadShapes.of_nodes {s s' : MacroState} (hs : RouteDeadShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    (hprog : s'.1.1 = s.1.1 ++ more) (hR : RouteOwnerShapes T X listOne decoder tsrc rail tl s')
    (hnodes : ∀ v ∈ s'.1.2.2, ∀ r, v.1 = .inr r → (∃ u ∈ s.1.2.2, u.1 = v.1 ∧ (u.2 ≠ [] → v.2 ≠ [])) ∨
      ∃ e₀ w, r = junctionRecipe e₀ w) :
    RouteDeadShapes T X listOne decoder tsrc rail tl s' := by
  refine ⟨hR, hs.2.1.of_owners hwf hprog fun v hv r hr => ?_, fun v hv r hr => ?_⟩
  · rcases hnodes v hv r hr with ⟨u, hu, e, -⟩ | ⟨e₀, w, rfl⟩
    · exact Or.inl ⟨u, hu, e.trans hr⟩
    · exact Or.inr (Expr.deadFedRecipe_junction e₀ w)
  · rcases hnodes v hv r hr with ⟨u, hu, e, hp⟩ | h
    · rcases hs.2.2 u hu r (e.trans hr) with h' | h'
      · exact Or.inl (hp h')
      · exact Or.inr h'
    · exact Or.inr h

/-- A move keeping the nodes and appending words keeps the dead ends fed and the ports. -/
theorem RouteDeadShapes.of_kept {s s' : MacroState} (hs : RouteDeadShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    (hprog : s'.1.1 = s.1.1 ++ more) (hsub : ∀ v ∈ s'.1.2.2, ∀ r, v.1 = .inr r → v ∈ s.1.2.2) :
    RouteDeadShapes T X listOne decoder tsrc rail tl s' :=
  hs.of_nodes hwf hprog (hs.1.of_owners hwf hprog fun v hv r hr => Or.inl ⟨v, hsub v hv r hr, hr⟩)
    fun v hv r hr => Or.inl ⟨v, hsub v hv r hr, rfl, id⟩

/-- The route dead shapes depend only on the first component of the state. -/
theorem RouteDeadShapes.congr_fst {p p' : MacroState} (e : p'.1 = p.1)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) : RouteDeadShapes T X listOne decoder tsrc rail tl p' :=
  ⟨hs.1.congr_fst e, hs.2.1.congr_fst e, hs.2.2.congr_fst e⟩

/-- The route dead shapes are preserved by steps writing junctions on old words. -/
theorem RouteDeadShapes.of_oldSteps {s s' : MacroState} (hs : RouteDeadShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ}
    (h : T.OldSteps ws e₀ σ s.1 s'.1) : RouteDeadShapes T X listOne decoder tsrc rail tl s' :=
  ⟨hs.1.of_oldSteps hwf h, hs.2.1.of_oldSteps hwf h, hs.2.2.of_oldSteps h⟩

end Base

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **A run of steps of the clearing keeps the dead ends fed and the ports** (Section 14): the old nodes are
kept, grouping junctions are appended. -/
theorem ReplayTable.StepsRecord.deadShapes {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {D D' : ClearData}
    {E : List WiringEvent} (R : T.StepsRecord ws e₀ b k₁ k₂ D D' E) {M : LiveMap} (hW : D.Written T M)
    (hW' : D'.Written T M) {p p' : MacroState} (hp : p.1 = D.m) (hp' : p'.1 = D'.m)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) :
    RouteDeadShapes T X listOne decoder tsrc rail tl p' := by
  obtain ⟨J, hJ, junc⟩ := R.olds
  obtain ⟨more, hm, -⟩ := R.prog
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have W' : WrittenData T M D'.m D'.hostIn D'.legs (T.stemPhysical M D'.root D'.stem D'.fringe) D'.old D'.root
      D'.stem D'.fringe := hW'
  refine hs.of_nodes (more := more) (fun v hv r hr => ?_) (by rw [hp', hm, hp])
    (R.ownerShapes hW hW' hp hp' hs.1) fun v hv r hr => ?_
  · rw [hp] at hv ⊢
    exact W.wf.recipes v hv r hr
  · rw [hp'] at hv
    have hvO := W'.owner_mem_old v hv r hr
    rw [hJ] at hvO
    rcases List.mem_append.mp hvO with hvO | hvO
    · exact Or.inl ⟨v, by rw [hp]; exact W.nodes.symm.subset (List.mem_append_right _ hvO), rfl, id⟩
    · obtain ⟨⟨w, hw, -, -⟩, -⟩ := junc v hvO
      rw [hw] at hr
      exact Or.inr ⟨e₀, w, (Sum.inr.inj hr).symm⟩

/-- **A step whose old nodes after it are old nodes before it or grouping junctions keeps the dead ends fed and the
ports**, when it appends words to the program. -/
theorem deadShapes_of_olds {M : LiveMap} {D D' : ClearData} (hW : D.Written T M) (hW' : D'.Written T M)
    {more : WordProgram} (hprog : D'.m.1 = D.m.1 ++ more)
    (holds : ∀ v ∈ D'.old, ∀ r, v.1 = .inr r → v ∈ D.old ∨ ∃ e₀ w, r = junctionRecipe e₀ w)
    {p p' : MacroState} (hp : p.1 = D.m) (hp' : p'.1 = D'.m)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) :
    RouteDeadShapes T X listOne decoder tsrc rail tl p' := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have W' : WrittenData T M D'.m D'.hostIn D'.legs (T.stemPhysical M D'.root D'.stem D'.fringe) D'.old D'.root
      D'.stem D'.fringe := hW'
  refine hs.of_nodes (more := more) (fun v hv r hr => ?_) (by rw [hp', hprog, hp])
    (ownerShapes_of_olds hW hW' hprog holds hp hp' hs.1) fun v hv r hr => ?_
  · rw [hp] at hv ⊢
    exact W.wf.recipes v hv r hr
  · rw [hp'] at hv
    rcases holds v (W'.owner_mem_old v hv r hr) r hr with hvO | h
    · exact Or.inl ⟨v, by rw [hp]; exact W.nodes.symm.subset (List.mem_append_right _ hvO), rfl, id⟩
    · exact Or.inr h

/-- **The exit of a vacuum keeps the dead ends fed and the ports** (Section 14): its new nodes are coupon
nodes. -/
theorem exitD_deadShapes {M : LiveMap} {D : ClearData} (wf : D.m.WellFormed) {i : ℕ} {pre : List StripLink}
    {y₁ y₂ ω r x r'' : ℕ} {p p' : MacroState} (hp : p.1 = D.m)
    (hp' : p'.1 = (T.exitD M D i pre y₁ y₂ ω r x r'').m) (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) :
    RouteDeadShapes T X listOne decoder tsrc rail tl p' := by
  refine hs.of_kept (more := []) (fun v hv r' hr => ?_) (by rw [hp', hp, List.append_nil]; rfl)
    fun v hv r' hr => ?_
  · rw [hp] at hv ⊢
    exact wf.recipes v hv r' hr
  · rw [hp'] at hv
    change v ∈ eraseAll D.m.2.2 _ ++ T.exitNew _ _ _ _ _ _ _ _ _ at hv
    rcases List.mem_append.mp hv with hv | hv
    · rw [hp]
      exact (eraseAll_sublist' _ _).subset hv
    · simp only [exitNew, stripNode, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> cases hr

/-- **The bundling of a stem from its corner keeps the dead ends fed and the ports** (Theorem 14.10 and Lemma 14.23). -/
theorem bundleCornerD_deadShapes {M : LiveMap} {D : ClearData} (hW : D.Written T M) {i b kk e₀ : ℕ}
    (hW' : (T.bundleCornerD M D i b kk e₀).Written T M) {more : WordProgram}
    (hprog : (T.bundleCornerD M D i b kk e₀).m.1 = D.m.1 ++ more) {p p' : MacroState} (hp : p.1 = D.m)
    (hp' : p'.1 = (T.bundleCornerD M D i b kk e₀).m) (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) :
    RouteDeadShapes T X listOne decoder tsrc rail tl p' := by
  refine deadShapes_of_olds hW hW' hprog (fun v hv r hr => ?_) hp hp' hs
  simp only [bundleCornerD, List.mem_append] at hv
  rcases hv with hv | hv
  · exact Or.inl hv
  · simp only [bundleJunctions, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr ⟨_, _, (Sum.inr.inj hr).symm⟩
    · exact Or.inr ⟨_, _, (Sum.inr.inj hr).symm⟩

namespace ReplayTable.FoldedExtraction

/-- **The fusion of a disk keeps the dead ends fed and the ports** (Section 14): the fused owner feeds its dead ends and
sits on the boundary of the disk, which is not empty. -/
theorem fuseD_deadShapes (htc : T.TransportContinues listOne tsrc) (oldNot : ∀ l ∈ T.oldLabels, listOne l = false)
    (decNot : ∀ l ∈ T.oldLabels, decoder l = false) (decTr : decoder T.transportLabel = false)
    (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false) {M : LiveMap}
    {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (H : X.DiskFuse M D O rest IO Bd) {p p' : MacroState} (hp : p.1 = D.m)
    (hp' : p'.1 = (X.fuseD D O rest IO Bd).m)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel p)
    (hBd : Bd ≠ [] := by first | simp | simp_all) :
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel p' := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have hR := X.fuseD_ownerShapes htc oldNot decNot decTr oldOff hW H hp hp' hs.1
  obtain ⟨d, more⟩ := p
  obtain rfl : d = D.m := hp
  have hcl : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels := by
    intro v hv l hl
    rcases H.recNodes v hv with ⟨l', hl', el⟩ | ⟨recipe, hr, -⟩
    · rw [hl] at el
      obtain rfl := Sum.inl.inj el
      exact hl'
    · rw [hl] at hr
      cases hr
  have hn := fuseD_nodes M D hW H.hold
  have hin := fuseD_inNames M D hW H.hold H.ports
  refine ⟨hR, hs.2.1.fuseWrite htc.1 htc.2 (fun L R => oldNot _ (X.productAdjointOld L R).1)
    (fun s ω hω => oldNot _ (T.vacuaOld s ω hω)) hs.1 O IO Bd hp' W.wf hn H.kinds H.ports hin H.oldBased
    (fun v hv l hl => oldNot _ (hcl v hv l hl)), hs.2.2.fuseWrite O IO Bd hp' ?_ hBd⟩
  exact (X.fuseWrite_spec D.m O IO Bd W.wf hn H.kinds H.ports H.nd H.bd_out H.bdNd hin H.oldBased H.plane
    H.joined).2.2.2.2.1

/-- **The ungluing of the vacuum of an owner keeps the dead ends fed and the ports** (Section 14): the vacuum reads the
empty word, and the unglued owner keeps its ports and gains the new one. -/
theorem unglueD_deadShapes (oldNot : ∀ l ∈ T.oldLabels, listOne l = false)
    (decNot : ∀ l ∈ T.oldLabels, decoder l = false) (hdual : ∀ a, rail (dualLetter a) = rail a) {D : ClearData}
    (wf : D.m.WellFormed) (v : MacroVertex) (rest : List MacroVertex) (vD : v ∈ D.m.2.2) {vb J : Expr}
    {ω x y r : ℕ} (f : ℕ) (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J))
    (hω : ω ∈ T.vacua false) (hy : y < D.m.1.length) (hyOff : ∀ a ∈ D.m.1.word y, rail a = false)
    (hx : (unglueD D v rest vb J (X.currentCup ω) ω x y r f).m.1.word x = []) {p p' : MacroState} (hp : p.1 = D.m)
    (hp' : p'.1 = (unglueD D v rest vb J (X.currentCup ω) ω x y r f).m)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) :
    RouteDeadShapes T X listOne decoder tsrc rail tl p' := by
  have hR := X.unglueD_ownerShapes oldNot decNot hdual wf v rest vD f hv hω hy hyOff hx hp hp' hs.1
  obtain ⟨d, more⟩ := p
  obtain rfl : d = D.m := hp
  have hκT := (X.cupOld false ω hω).1
  have hl := oldNot _ (T.vacuaOld false ω hω)
  have hx' : D.m.1.word x = [] := (hs.1 v vD _ hv).2.2.1 (ω, x, y) (by simp [recipeTriples]) hl
  exact ⟨hR, hs.2.1.unglueWriteLast wf vD hv hp' (oldNot _ hκT) hl hy (by rw [hp']; exact hx) hx',
    hs.2.2.unglueWriteLast hp'⟩

/-- **The ungluing of the vacuum of an owner onto a fresh wire, then its exit, keep the dead ends fed and the ports**
(Section 14). -/
theorem exitOwner_deadShapes (oldNot : ∀ l ∈ T.oldLabels, listOne l = false)
    (decNot : ∀ l ∈ T.oldLabels, decoder l = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) {M : LiveMap} {D : ClearData} (hW : D.Written T M)
    (v : MacroVertex) (rest : List MacroVertex) (hv₀ : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hω : ω ∈ T.vacua false)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    {r f : ℕ} (rNew : r ∉ D.m.2.1.map Prod.fst) (i : ℕ) (pre : List StripLink) (y₁ y₂ r' r'' : ℕ)
    {p p' : MacroState} (hp : p.1 = D.m)
    (hp' : p'.1 = (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y r f) i pre y₁ y₂ ω r r' r'').m)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl p) :
    RouteDeadShapes T X listOne decoder tsrc rail tl p' := by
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
  obtain ⟨-, wf', -⟩ := unglueWriteLast_spec T.alphabet D.m W.wf hn hv hx hb hsrc htgt rNew hκ
    (by rw [yWord]; rfl)
  obtain ⟨⟨-, hxlt, hylt⟩, -⟩ := W.wf.recipes v vD _ hv
  have hx' : (unglueD D v rest vb J (X.currentCup ω) ω x y r f).m.1.word x = [] := by
    show (D.m.1 ++ unglueWords D.m y).word x = []
    rw [WordProgram.word_append _ _ hxlt]
    exact hx
  have hyOff : ∀ a ∈ D.m.1.word y, rail a = false := by
    rw [yWord]
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact oldOff _ (X.letterOld false ω hω)
  have s₁ := X.unglueD_deadShapes oldNot decNot hdual W.wf v rest vD f hv hω hylt hyOff hx'
    (p' := ((unglueD D v rest vb J (X.currentCup ω) ω x y r f).m, p.2)) hp rfl hs
  exact exitD_deadShapes wf' rfl hp' s₁

/-- **The gather of the interior of a chord on one disk keeps the dead ends fed and the ports**
(Section 14): the fusion of the disk, and the ungluing of the vacuum of the fused owner and its exit when the
owner has one, when the transport continues the letters it copies, no old label is of list `1` or a decoder, the
transport label is no decoder, the old letters are off the rails, and a letter and its dual are rails together. -/
theorem chordGather_one_deadShapes (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData}
    {b e₀ : ℕ} {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) {q : List WiringEvent × List StrandStart × List Expr × List NestingEntry}
    (hs : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel (D.m, q)) :
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
      ((X.chordGatherPre M D d b u w Oold rest IO).1.m, q) := by
  have H := X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold
  set Bd : List (ℕ × Bool) := [(u,false),(w,true)] with hBd
  set D₁ := X.fuseD D Oold rest IO Bd with hD₁
  set O₁ := X.fusedOwner D.m Oold IO Bd with hO₁
  have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
    fun _ _ _ => entranceLabel_of_nil rfl).fuseDisk H
  have s₁ := X.fuseD_deadShapes htc oldNot decNot decTr oldOff S.written H (p' := (D₁.m, q)) rfl rfl hs
  cases hfa : (X.fusedNode D.m Oold IO Bd).2.fa with
  | none =>
    have hfa' : (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.fa = none := hfa
    have hP : X.chordGatherPre M D d b u w Oold rest IO = (D₁, 8, [O₁]) := by
      simp only [chordGatherPre, link, ↓reduceIte, ownerGatherD, ownerAfter, hfa']
      try rfl
    rw [hP]
    exact s₁
  | some ω =>
    obtain ⟨hv, hx, hb, hsrc, htgt, yWord, hω, -⟩ := H.lastFactor S.written hfa
    have hfa' : (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.fa = some ω := hfa
    have hP : X.chordGatherPre M D d b u w Oold rest IO = (T.exitD M (unglueD D₁ O₁ rest
        (X.vexprE (X.fuseF D.m Oold IO Bd) (X.fusedNode D.m Oold IO Bd).2.fb) (X.fusedNode D.m Oold IO Bd).2.map
        (X.currentCup ω) ω (X.fuseF D.m Oold IO Bd).e₀ ((X.fuseF D.m Oold IO Bd).letter (X.vacLetter ω) true)
        (sweepName b 8 0) (M.pair (M.bigonQ d))) (M.bigonQ d) [] w e₃ ω (sweepName b 8 0) (sweepName b (8 + 1) 0)
        (sweepName b (8 + 1) 1), 8 + 2, [X.ownerAfter D b 8 Oold rest IO Bd]) := by
      simp only [chordGatherPre, link, ↓reduceIte, ownerGatherD, hfa', C.stemQ, lastLinkY₁, lastLinkY₂,
        List.dropLast_singleton, List.getLast?_singleton, Option.map_some, Option.getD_some]
      try rfl
    rw [hP]
    exact X.exitOwner_deadShapes oldNot decNot oldOff hdual G₁.written O₁ rest List.perm_append_comm hv hω hx hb hsrc
      htgt yWord (G₁.slots.fresh 0) (M.bigonQ d) [] w e₃ (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) rfl rfl s₁

/-- **The gather of the interior of a chord on two disks keeps the dead ends fed and the ports**
(Section 14): the fusion of the disk on `w`, the ungluing and the exit of the vacuum of its owner when it has
one, then the same on the disk on `u`, when the transport continues the letters it copies, no old label is of list
`1` or a decoder, the transport label is no decoder, the old letters are off the rails, and a letter and its dual are
rails together. -/
theorem chordGather_two_deadShapes (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData}
    {b e₀ : ℕ} {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hl : ¬ NamesLinked Oold u w) (split : Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u))
    (ioSplit : IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u))
    (portsU : (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])))
    (portsW : (portList (unlinkedPart Oold u)).Perm
      (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])))
    (du : DiskOn (linkedPart Oold u) [u]) (dw : DiskOn (unlinkedPart Oold u) [w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) {q : List WiringEvent × List StrandStart × List Expr × List NestingEntry}
    (hs : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel (D.m, q)) :
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
      ((X.chordGatherPre M D d b u w Oold rest IO).1.m, q) := by
  have hP : X.chordGatherPre M D d b u w Oold rest IO = X.chordGatherTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordGatherPre, hl, ↓reduceIte]
  rw [hP]
  set Ou := linkedPart Oold u with hOu
  set Ow := unlinkedPart Oold u with hOw
  set IOu := linkedNames IO Oold u with hIOu
  set IOw := unlinkedNames IO Oold u with hIOw
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have nd := chordAt_names_nodup T W bg C
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have ndUW : (IOu ++ IOw).Nodup := ioSplit.nodup_iff.mp ndIO
  have apart : ∀ e ∈ IOu ++ [(u,false)].map Prod.fst, e ∉ IOw := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact fun h' => (List.nodup_append.mp ndUW).2.2 e h e h' rfl
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      exact fun h' => uIO (ioSplit.symm.subset (List.mem_append_right _ h'))
  obtain ⟨Hw, Hu⟩ :=
    X.chordFuse_two S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du dw hold
  have Hu₁ := DiskFuse.afterFuse S.written Hw Hu apart
  set D₁ := X.fuseD D Ow (Ou ++ rest) IOw [(w,true)] with hD₁
  set Ow₁ := X.fusedOwner D.m Ow IOw [(w,true)] with hOw₁
  have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
    fun _ _ _ => entranceLabel_of_nil rfl).fuseDisk Hw
  have W₁ : D₁.Written T M := G₁.written
  have stemQ₀ : D.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  have s₁ := X.fuseD_deadShapes htc oldNot decNot decTr oldOff S.written Hw (p' := (D₁.m, q)) rfl rfl hs
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none =>
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] = (D₁, 8) := by
      simp only [ownerGatherD, hfw, hD₁]
    have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] = rest ++ [Ow₁] := by
      simp only [ownerRest, hfw, hOw₁]
    set D₂ := X.fuseD D₁ Ou (rest ++ [Ow₁]) IOu [(u,false)] with hD₂
    set Ou₂ := X.fusedOwner D₁.m Ou IOu [(u,false)] with hOu₂
    have G₂ := G₁.fuseDisk Hu₁
    have s₂ := X.fuseD_deadShapes htc oldNot decNot decTr oldOff W₁ Hu₁ (p' := (D₂.m, q)) rfl rfl s₁
    cases hfu : (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fa with
    | none =>
      have hgu : X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = (D₂, 8) := by
        simp only [ownerGatherD, hfu, hD₂]
      have hP₁ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 = D₂ := by
        simp only [chordGatherTwo, hgw, hrestU, hgu]
      rw [hP₁]
      exact s₂
    | some ωu =>
      obtain ⟨hv, hx, hb, hsrc, htgt, yWord, hω, -⟩ := Hu₁.lastFactor W₁ hfu
      have stem₁ : D₁.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
      have hgu : X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = (T.exitD M (unglueD D₂ Ou₂
          (rest ++ [Ow₁]) (X.vexprE (X.fuseF D₁.m Ou IOu [(u,false)]) (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fb)
          (X.fusedNode D₁.m Ou IOu [(u,false)]).2.map (X.currentCup ωu) ωu (X.fuseF D₁.m Ou IOu [(u,false)]).e₀
          ((X.fuseF D₁.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
          (M.bigonQ d) [] w e₃ ωu (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1), 8 + 2) := by
        simp only [ownerGatherD, hfu, stem₁, lastLinkY₁, lastLinkY₂, List.dropLast_singleton,
          List.getLast?_singleton, Option.map_some, Option.getD_some]
        try rfl
      have hP₁ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 =
          (X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)]).1 := by
        simp only [chordGatherTwo, hgw, hrestU]
      rw [hP₁, hgu]
      exact X.exitOwner_deadShapes oldNot decNot oldOff hdual G₂.written Ou₂ (rest ++ [Ow₁]) List.perm_append_comm hv
        hω hx hb hsrc htgt yWord (G₂.slots.fresh 0) (M.bigonQ d) [] w e₃ (sweepName b (8 + 1) 0)
        (sweepName b (8 + 1) 1) rfl rfl s₂
  | some ωw =>
    set Ow₁' : MacroVertex := (.inr (unglueLast (X.currentCup ωw) (X.fuseF D.m Ow IOw [(w,true)]).e₀
      (D₁.m.1.length + 1) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
      (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map
      ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) D₁.m.1.length),
      Ow₁.2 ++ [(sweepName b 8 0,true)]) with hOw₁'
    set D₃ := T.exitD M (unglueD D₁ Ow₁ (Ou ++ rest) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
      (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map (X.currentCup ωw) ωw
      (X.fuseF D.m Ow IOw [(w,true)]).e₀
      ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
      (M.bigonQ d) [] w e₃ ωw (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) with hD₃
    set rest₃ : List MacroVertex := (rest ++ [Ow₁']) ++ [(.inl ωw,[(sweepName b (8 + 1) 1,false)])] with hrest₃
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] = (D₃, 8 + 2) := by
      simp only [ownerGatherD, hfw, stemQ₀, lastLinkY₁, lastLinkY₂, List.dropLast_singleton, List.getLast?_singleton,
        Option.map_some, Option.getD_some]
      try rfl
    have hOwA : X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)] = Ow₁' := by
      simp only [ownerAfter, hfw]
      try rfl
    have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] = rest₃ := by
      simp only [ownerRest, hfw, hOwA]
      try rfl
    obtain ⟨hvW, hxW, hbW, hsrcW, htgtW, yWordW, hωW, -⟩ := Hw.lastFactor S.written hfw
    have s₃ := X.exitOwner_deadShapes oldNot decNot oldOff hdual W₁ Ow₁ (Ou ++ rest) List.perm_append_comm hvW hωW
      hxW hbW hsrcW htgtW yWordW (G₁.slots.fresh 0) (M.bigonQ d) [] w e₃ (sweepName b (8 + 1) 0)
      (sweepName b (8 + 1) 1) (p' := (D₃.m, q)) rfl rfl s₁
    obtain ⟨W₃, Hu₃, -⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
    simp only [hgw, hrestU] at W₃ Hu₃
    set D₄ := X.fuseD D₃ Ou rest₃ IOu [(u,false)] with hD₄
    set Ou₄ := X.fusedOwner D₃.m Ou IOu [(u,false)] with hOu₄
    have s₄ := X.fuseD_deadShapes htc oldNot decNot decTr oldOff W₃ Hu₃ (p' := (D₄.m, q)) rfl rfl s₃
    have stemQ₃ : D₃.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false),
        (sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
      show Function.update D.stem (M.bigonQ d) _ (M.bigonQ d) = _
      rw [Function.update_self]
      rfl
    cases hfu : (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fa with
    | none =>
      have hgu : X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)] = (D₄, 8 + 2) := by
        simp only [ownerGatherD, hfu, hD₄]
      have hP₁ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 = D₄ := by
        simp only [chordGatherTwo, hgw, hrestU, hgu]
      rw [hP₁]
      exact s₄
    | some ωu =>
      set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ωw,true)] (fun _ => []) with hWb
      obtain ⟨G₃, -⟩ := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw Wb
        (fun k j hk => by rw [hWb, bornWords_off j _ _ (by omega)]) (bornWords_born b 8 _ _)
        (by rw [hWb, bornWords_off 1 _ _ (by omega)])
      simp only [hgw] at G₃
      have G₄ := G₃.fuseDisk Hu₃
      obtain ⟨hv, hx, hb, hsrc, htgt, yWord, hω, -⟩ := Hu₃.lastFactor W₃ hfu
      have hgu : X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)] = (T.exitD M (unglueD D₄ Ou₄ rest₃
          (X.vexprE (X.fuseF D₃.m Ou IOu [(u,false)]) (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fb)
          (X.fusedNode D₃.m Ou IOu [(u,false)]).2.map (X.currentCup ωu) ωu (X.fuseF D₃.m Ou IOu [(u,false)]).e₀
          ((X.fuseF D₃.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) (sweepName b (8 + 2) 0)
          (M.pair (M.bigonQ d))) (M.bigonQ d) [(w,e₃,sweepName b (8 + 1) 0,false)] (sweepName b 8 0)
          (sweepName b (8 + 1) 1) ωu (sweepName b (8 + 2) 0) (sweepName b (8 + 2 + 1) 0)
          (sweepName b (8 + 2 + 1) 1), 8 + 2 + 2) := by
        simp only [ownerGatherD, hfu, stemQ₃, lastLinkY₁, lastLinkY₂, List.dropLast_cons_cons,
          List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.map_some,
          Option.getD_some]
        try rfl
      have hP₁ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 =
          (X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)]).1 := by
        simp only [chordGatherTwo, hgw, hrestU]
      rw [hP₁, hgu]
      exact X.exitOwner_deadShapes oldNot decNot oldOff hdual G₄.written Ou₄ rest₃ List.perm_append_comm hv hω hx hb
        hsrc htgt yWord (G₄.slots.fresh 0) (M.bigonQ d) [(w,e₃,sweepName b (8 + 1) 0,false)] (sweepName b 8 0)
        (sweepName b (8 + 1) 1) (sweepName b (8 + 2 + 1) 0) (sweepName b (8 + 2 + 1) 1) rfl rfl s₄

/-- **The bundling of the stem of `Q` after the gather keeps the dead ends fed and the ports**
(Theorem 14.10 and Lemma 14.23). -/
theorem GatherDone.finishChord_deadShapes {ws : WordProgram} {M : LiveMap} {D₀ : ClearData} {b e₀ : ℕ}
    {E : List WiringEvent} {d e₁ u : ℕ} {Bn : List (ℕ × Word)} {P : ClearData × ℕ × List MacroVertex} {sc : K}
    (done : X.GatherDone ws M D₀ b e₀ E d e₁ u Bn P sc) (bg : M.WhiteBigonAt d)
    {q : List WiringEvent × List StrandStart × List Expr × List NestingEntry}
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl (P.1.m, q)) :
    RouteDeadShapes T X listOne decoder tsrc rail tl ((T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀).m, q) := by
  have W : WrittenData T M P.1.m P.1.hostIn P.1.legs (T.stemPhysical M P.1.root P.1.stem P.1.fringe) P.1.old
      P.1.root P.1.stem P.1.fringe := done.1.written
  obtain ⟨⟨-, qB, -, -⟩, -, -, -⟩ := bg.byShore W.coloured W.shored
  have BB' : sweepName b P.2.1 3 ≠ sweepName b P.2.1 4 := fun e => by
    have := (sweepName_injective b e).2
    omega
  obtain ⟨-, -, ⟨more, hmore⟩, -⟩ := T.bundleCorner_written M P.1.m P.1.hostIn P.1.legs
    (T.stemPhysical M P.1.root P.1.stem P.1.fringe) P.1.old P.1.root P.1.stem P.1.fringe done.1.written qB
    done.2.1.ne (sweepName b P.2.1 3) (sweepName b P.2.1 4) e₀ (done.1.slots.fresh 3) (done.1.slots.fresh 4) BB'
    done.1.empty done.1.helen
  exact bundleCornerD_deadShapes done.1.written (done.finishChord bg).1.written hmore rfl rfl hs

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable (T)

/-- **The clearing and the gather of a white bigon keep the dead ends fed and the ports**
(Section 14): from a route-typed shape with written data and a face assignment of its stems, the state after the
clearing and the gather has owners with the shapes of the route when the state has, for every list `rest`, when the
transport continues the letters it copies, no old label is of list `1` or a decoder, the transport label is no
decoder, the old letters are off the rails, and a letter and its dual are rails together. The typing data take the
physical coupons, the vacua are not of list `1` and are typed at their current only, and the node clauses hold at the
old nodes. -/
theorem Shape.tag3Gather_deadShapes [CharZero K] (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (rest' : List MacroVertex) (hs : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel s) :
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
      (T.tag3GatherState X M (clearData₀ s hostIn legs old root stem fringe rf) d rest' s) := by
  obtain ⟨rest, facts, wf₀, slots₀, C', kinds, recNodes, opp, based, oldP, attached, planar, hold₀⟩ :=
    Shape.tag3Clear_gather T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne vacTypes
      vacPorts cupsOld W F
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  set D := T.tag3ClearedD M D₀ d s.freshBase s.1.1.length with hD
  obtain ⟨W₀, -, -, -, -, -⟩ := T.clearData₀_start (s := s) (rf := rf) W F
  -- the empty word
  have s₀ : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel (D₀.m, s.2) :=
    hs.of_kept shape.wellFormed.recipes (more := [WordNode.empty]) rfl fun v hv _ _ => hv
  -- the clearing
  have s₁ := facts.record.deadShapes W₀ facts.written (p' := (D.m, s.2)) rfl rfl s₀
  -- the gather of the interior and its facts
  have done : X.GatherDone s.1.1 M D₀ s.freshBase s.1.1.length
      (T.tag3ClearEvents M D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
        (M.vertexAfter (M.face (M.bigonP d))) ++ T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest)
      d (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4) (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherScale X M D₀ d s.freshBase s.1.1.length rest) := by
    unfold tag3InteriorEvents tag3Born tag3GatherPre tag3GatherScale
    rw [← hD]
    rcases chordAt_disks_ports T facts.written bg C' attached planar with ⟨link, disk⟩ |
      ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact FoldedExtraction.chordGather_one (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP link disk
        hold₀
    · exact FoldedExtraction.chordGather_two (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP hl split
        ioSplit portsU portsW du dw hold₀
  have s₂ : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
      ((T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).1.m, s.2) := by
    unfold tag3GatherPre
    rw [← hD]
    rcases chordAt_disks_ports T facts.written bg C' attached planar with ⟨link, disk⟩ |
      ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact X.chordGather_one_deadShapes htc oldNot decNot decTr oldOff hdual facts wf₀ slots₀ bg C' kinds recNodes opp
        based oldP link disk hold₀ s₁
    · exact X.chordGather_two_deadShapes htc oldNot decNot decTr oldOff hdual facts wf₀ slots₀ bg C' kinds recNodes opp
        based oldP hl split ioSplit portsU portsW du dw hold₀ s₁
  -- the bundling of the stem of `Q`
  have s₃ := done.finishChord_deadShapes bg s₂
  rw [T.tag3GatherState_eq X M (ClearData.SameCore.refl D₀) d rest' rest s]
  exact s₃.congr_fst rfl

end ReplayTable


end SymPlGH.Record.Direct
