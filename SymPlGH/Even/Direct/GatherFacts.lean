module

public import SymPlGH.Even.Direct.GatherFuseStep
public import SymPlGH.Even.Direct.GatherUnglueStep
public import SymPlGH.Even.Direct.GatherExitStep
public import SymPlGH.Even.Direct.Tag3.Tag3ClearFacts
public import SymPlGH.Even.Direct.Typed.TypedCarried
public import SymPlGH.Even.Direct.White.WhitePetalGather
public import SymPlGH.Even.Direct.OldAnchor

/-!
# The facts of the steps carried along the gather

Theorem 14.10 and Lemma 14.23. The gather of a
white bigon runs after the clearing: it fuses disks of old nodes, unglues the vacua of the bank `false` onto born wires,
moves them out through the stem and bundles the stem again. Its facts (`ReplayTable.FoldedExtraction.GatherFacts`) are
those of the clearing (`StepFacts`) with three changes: the value is kept up to a unit, the product of the scales of the
fusions; the record clauses are those of a run of the gather, with the labelled words `B` of the born wires; and the
steps are typed when the typing data take the fusion and the nodes before the move are typed, every node after the steps
being typed then; and the anchor clauses of the old nodes carry from the data before the steps to the data after them
(`ReplayTable.OldAnchor`). The facts of the clearing are facts of the gather when no wire is born on its slots
(`GatherFacts.of_step_facts`), the empty run from any data has them (`GatherFacts.start`), and each step of the gather
carries them (`GatherFacts.fuse`, `GatherFacts.unglue`, `GatherFacts.exit`, `GatherFacts.bundleCorner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **A typed step keeps every node typed** (Lemma 14.34): the nodes of the drawing after the step are carried or
written at the listed types. -/
theorem TypedStep.nodesTyped {R : RouteTyping} {d d' : Macro} (h : TypedStep T R d d') (wf : d.WellFormed)
    (typed : ∀ v ∈ d.2.2, NodeTypedAt T R d v) : ∀ v ∈ d'.2.2, NodeTypedAt T R d' v := by
  obtain ⟨⟨more, ext⟩, c⟩ := h
  intro v' hv'
  rcases c v' hv' with ⟨v, hv, kind, ports⟩ | new
  · exact nodeTypedAt_carried T R d d' more ext v v' (typed v hv) kind ports fun recipe hr => wf.recipes v hv recipe hr
  · exact new.1

namespace ReplayTable.FoldedExtraction

variable (X : T.FoldedExtraction)

/-- **The facts of the steps carried along the gather**, from the data `D₀` before the step `k₀` to the data `D` after
the steps before `kk`, the events `E` of these steps, the labelled words `B` of the born wires and the product `sc` of
the scales of the fusions, over the word program `ws` of the state before the move; the anchor clauses of the old nodes
of `D₀` give those of `D`. -/
structure GatherFacts (ws : WordProgram) (M : LiveMap) (D₀ D : ClearData) (b k₀ kk e₀ : ℕ) (B : ℕ → LabelledWord)
    (E : List WiringEvent) (sc : K) : Prop where
  value : macroDenote T.alphabet D₀.m = sc * macroDenote T.alphabet D.m
  unit : sc ≠ 0
  written : D.Written T M
  faces : D.Faces T M
  planar : D₀.m.toMap.IsPlanar → D.m.toMap.IsPlanar
  slots : SlotsBelow b kk D.m
  empty : D.m.1.word e₀ = []
  helen : e₀ < D.m.1.length
  pre : ∃ more, D.m.1 = ws ++ more
  record : T.GatherRecord ws e₀ b k₀ kk B D₀ D E
  typed : ∀ R : RouteTyping, T.PhysicalOne R → X.FuseRouteTyped R → (∀ v ∈ D₀.m.2.2, NodeTypedAt T R D₀.m v) →
    TypedStep T R D₀.m D.m ∧ ∀ v ∈ D.m.2.2, NodeTypedAt T R D.m v
  le : k₀ ≤ kk
  anchor : T.OldAnchor D₀.m.1 D₀.old → T.OldAnchor D.m.1 D.old

variable {X}

/-- **The facts of the clearing are facts of the gather** when no wire is born on its slots. -/
theorem GatherFacts.of_step_facts {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) (B : ℕ → LabelledWord) (born : ∀ k j, k < kk → B (sweepName b k j) = []) :
    X.GatherFacts ws M D₀ D b 0 kk e₀ B E 1 where
  value := by rw [one_mul]; exact S.value
  unit := one_ne_zero
  written := S.written
  faces := S.faces
  planar := S.planar
  slots := S.slots
  empty := S.empty
  helen := S.helen
  pre := S.pre
  record := GatherRecord.ofSteps S.record (Nat.zero_le _) S.empty slots₀ S.slots fun k j _ hk => born k j hk
  typed := fun R P _ typed₀ => ⟨S.typed R P, (S.typed R P).nodesTyped wf₀ typed₀⟩
  le := Nat.zero_le _
  anchor := by
    have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
        D.fringe := S.written
    exact S.record.oldAnchor W.wf fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)

/-- **The facts of the gather from the data after the steps before `kk`**: the empty run. -/
theorem GatherFacts.start {ws : WordProgram} {M : LiveMap} {D : ClearData} {b kk e₀ : ℕ} (hW : D.Written T M)
    (hF : D.Faces T M) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (pre : ∃ more, D.m.1 = ws ++ more) (B : ℕ → LabelledWord) : X.GatherFacts ws M D D b kk kk e₀ B [] 1 where
  value := by rw [one_mul]
  unit := one_ne_zero
  written := hW
  faces := hF
  planar := id
  slots := slots
  empty := empty
  helen := helen
  pre := pre
  record := GatherRecord.refl ws e₀ b kk B D
  typed := fun R _ _ typed₀ => ⟨typedStep_refl T R D.m, typed₀⟩
  le := le_rfl
  anchor := id

/-- **A fusion carries the facts of the gather** (Section 14): the scale of the fused node joins the unit. -/
theorem GatherFacts.fuse {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    (O rest : List MacroVertex) (hold : D.old.Perm (O ++ rest)) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (kinds : ∀ v ∈ O, X.FuseNode D.m.1 (macroWord D.m) v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord D.m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord D.m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse]))
    (joined : RowsJoined (O.map Prod.snd) Bd) (disk : DiskOn O (Bd.map Prod.fst))
    (recNodes : ∀ v ∈ O, T.RecordNode D.m v) (bdFace : ∀ q ∈ Bd, ∀ q' ∈ Bd, M.SameFace (D.rf q.1) (D.rf q'.1)) :
    X.GatherFacts ws M D₀ (X.fuseD D O rest IO Bd) b k₀ kk e₀ B E (sc * (X.fusedNode D.m O IO Bd).2.scale) := by
  obtain ⟨val, scale, W', F', P', S', E', H', pre', rec, ty⟩ := X.fuseD_spec M D G.written G.faces O rest hold IO Bd
    kinds ports nd bd_out bdNd oldBased plane joined disk recNodes bdFace ws G.pre e₀ b kk B G.slots G.empty G.helen
  have inO : ∀ v ∈ O, v ∈ D.m.2.2 := fun v hv =>
    G.written.nodes.symm.subset (List.mem_append_right _ (hold.symm.subset (List.mem_append_left _ hv)))
  refine ⟨by rw [G.value, val, mul_assoc], mul_ne_zero G.unit scale, W', F', fun pl => P' (G.planar pl), S', E', H',
    pre', ?_, fun R P FR typed₀ => ?_, G.le, fun h₀ => X.oldAnchor_fuseD D G.written O rest hold IO Bd kinds ports nd
      bd_out bdNd oldBased plane joined recNodes (G.anchor h₀)⟩
  · have := G.record.trans rec G.le le_rfl G.written W' G.slots
    rwa [List.append_nil] at this
  · obtain ⟨step₀, allD⟩ := G.typed R P FR typed₀
    have step := ty R FR fun v hv => allD v (inO v hv)
    exact ⟨step₀.trans T step, step.nodesTyped G.written.wf allD⟩

/-- **An ungluing carries the facts of the gather** (Section 14): the vacuum of the last factor of an owner the gather
wrote stands alone on the born wire, the slot `j` of the step, whose labelled word is that of the current; the leg of
the born wire passes the current cup of the vacuum. -/
theorem GatherFacts.unglue {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    (v : MacroVertex) (rest : List MacroVertex) (hold : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (gv : T.GatherNode D.m v)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    (f : ℕ) (hf : ∀ p ∈ v.2, M.SameFace f (D.rf p.1) ∧ M.SameFace (D.rf p.1) f)
    (fWhite : M.count ≠ 0 → f ∈ M.darts ∧ M.black f = false) (j : ℕ)
    (bornR : (B (sweepName b kk j)).map Prod.fst = [(X.vacLetter ω,true)]) :
    X.GatherFacts ws M D₀ (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk j) f) b k₀ (kk + 1) e₀ B E
      sc := by
  have hω : ω ∈ T.vacua false := (gv.2.2.1 _ hv).vacua_last
  have y_old : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters := by
    rw [yWord]
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact X.letterOld false ω hω
  have yBased : PathChain T.letterPath 1 (D.m.1.word y) := by rw [yWord]; exact X.vacLetter_pathChain hω true
  obtain ⟨val, W', F', P', S', E', H', pre', -, -, rec, ty⟩ := unglueD_spec M D G.written G.faces v rest hold hv gv hx
    hb hsrc (X.cupOld false ω hω).1 (by rw [yWord]; exact X.cup_entries hω) htgt y_old yBased f hf fWhite ws G.pre e₀ b
    kk j B G.slots G.empty G.helen (by rw [bornR, yWord]) (by rw [yWord]; rfl)
  have vD : v ∈ D.m.2.2 :=
    G.written.nodes.symm.subset (List.mem_append_right _ (hold.symm.subset List.mem_cons_self))
  refine ⟨by rw [G.value, val], G.unit, W', F', fun pl => P' (G.planar pl), S', E', H', pre', ?_,
    fun R P FR typed₀ => ?_, G.le.trans (Nat.le_succ _), fun h₀ => oldAnchor_unglueD D v rest hold hv hω
      (X.cupOld false ω hω).1 y_old (sweepName b kk j) f W' (G.anchor h₀)⟩
  · have := G.record.trans rec G.le (Nat.le_succ _) G.written W' G.slots
    rwa [List.append_nil] at this
  · obtain ⟨step₀, allD⟩ := G.typed R P FR typed₀
    have step := ty R (allD v vD) (fun h => by rw [yWord]; exact FR.vac false ω hω h)
      (fun h => by rw [yWord]; exact FR.cup false ω hω h)
    exact ⟨step₀.trans T step, step.nodesTyped G.written.wf allD⟩

/-- **An exit carries the facts of the gather** (Section 14): the new strand ribbon and the new wire are the
slots `0` and `1` of the step, the event of the exit continuing the labelled word of the wire of the vacuum onto the new
wire, on which no wire is born; the drawing stays plane when the exit is plane. -/
theorem GatherFacts.exit {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ} {B : ℕ → LabelledWord}
    {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc) {i : ℕ}
    (hi : i ∈ M.blackDarts) (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : D.stem i = pre ++ [(y₁,y₂,legName (M.name i),false)]) {ω r : ℕ} (hω : ω ∈ T.vacua (!M.shore i))
    (vac : (.inl ω,[(r,false)]) ∈ D.old) (oldR : ∀ a ∈ macroWord D.m r, a.1 ∈ T.oldLetters)
    (basedR : PathChain T.letterPath 1 (macroWord D.m r)) (rStem : ∀ k ∈ M.blackDarts, r ∉ chainYs (D.stem k))
    (rLeaf : ∀ k ∈ M.blackDarts, ∀ f ∈ D.fringe k, r ∉ leafOld f) (rFace : M.SameFace (M.pair i) (D.rf r))
    (unbornR'' : B (sweepName b kk 1) = [])
    (planar : D.m.toMap.IsPlanar →
      (T.exitD M D i pre y₁ y₂ ω r (sweepName b kk 0) (sweepName b kk 1)).m.toMap.IsPlanar) :
    X.GatherFacts ws M D₀ (T.exitD M D i pre y₁ y₂ ω r (sweepName b kk 0) (sweepName b kk 1)) b k₀ (kk + 1) e₀ B
      (E ++ exitEvents r (macroWord D.m r).length (sweepName b kk 1)) sc := by
  obtain ⟨val, W', F', S', E', H', pre', prog', -, rec, ty⟩ := T.exitD_spec M D G.written G.faces hi pre y₁ y₂ hstem hω
    vac oldR basedR rStem rLeaf rFace ws G.pre e₀ b kk B G.slots G.empty G.helen unbornR''
  refine ⟨by rw [G.value, val], G.unit, W', F', fun pl => planar (G.planar pl), S', E', H', pre',
    G.record.trans rec G.le (Nat.le_succ _) G.written W' G.slots, fun R P FR typed₀ => ?_, G.le.trans (Nat.le_succ _),
    fun h₀ => oldAnchor_exitD M D i pre y₁ y₂ ω r (sweepName b kk 0) (sweepName b kk 1) hω prog' (G.anchor h₀)⟩
  · obtain ⟨step₀, allD⟩ := G.typed R P FR typed₀
    have step := ty R P
    exact ⟨step₀.trans T step, step.nodesTyped G.written.wf allD⟩

/-- **A bundling from the corner carries the facts of the gather** when no wire is born on its slots; the stem is one
strip. -/
theorem GatherFacts.bundleCorner {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc) {i : ℕ}
    (hi : i ∈ M.blackDarts) (ne : D.stem i ≠ []) (born : ∀ j, B (sweepName b kk j) = []) :
    X.GatherFacts ws M D₀ (T.bundleCornerD M D i b kk e₀) b k₀ (kk + 1) e₀ B
        (E ++ bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) sc ∧
      (T.bundleCornerD M D i b kk e₀).stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), false)] := by
  obtain ⟨v, W', F', P', S', L', Wd', stem', ty⟩ := T.bundleCornerD_spec M D G.written G.faces hi ne b kk e₀ G.slots
    G.empty G.helen
  have R := T.bundleCornerD_record M D G.written hi ne b kk e₀ G.slots G.empty G.helen ws G.pre
  have empty' : (T.bundleCornerD M D i b kk e₀).m.1.word e₀ = [] := by rw [Wd' e₀ G.helen]; exact G.empty
  have step₁ : T.GatherRecord ws e₀ b kk (kk + 1) B D (T.bundleCornerD M D i b kk e₀)
      (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) :=
    GatherRecord.ofSteps R (Nat.le_succ _) empty' G.slots S' fun k j hk hk' => by
      obtain rfl : k = kk := by omega
      exact born j
  refine ⟨⟨by rw [G.value, v], G.unit, W', F', fun pl => P' (G.planar pl), S', empty', lt_of_lt_of_le G.helen L',
    StepsRecord.pre T R G.pre, G.record.trans step₁ G.le (Nat.le_succ _) G.written W' G.slots,
    fun Rt P FR typed₀ => ?_, G.le.trans (Nat.le_succ _), fun h₀ => R.oldAnchor W'.wf
      (fun v hv => W'.nodes.symm.subset (List.mem_append_right _ hv)) (G.anchor h₀)⟩, stem'⟩
  obtain ⟨step₀, allD⟩ := G.typed Rt P FR typed₀
  have step := ty Rt P
  exact ⟨step₀.trans T step, step.nodesTyped G.written.wf allD⟩

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
