module

public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain

/-!
# The runs of a stored form after a chain of placed cups

A chain of cups placed one after the other on the map and on the node of a stored form alike
(`PlusCatalogue.chainE`, the nested cups of a moved interval) keeps the runs of the form (`formRunsE_chainE`). The
proof runs on the expressions: `FormRunsX r Em Ec` is the runs of a stored form for the expressions `Em`, `Ec` in
place of the expansions of the map and of the node, without the codes of the markers; it passes to `Em ; Q`, `Ec ; Q`
for a part `Q` without joins, crossings and composites (`formRunsX_comp`, as `formRunsE_comp`), hence along a chain
of placed cups, which keeps the markers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Main

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The placed cup has no joins, crossings or composites -/

theorem compPairs_idPorts_nil (ws W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    compPairs W (Cat.idPorts ws ps) o = []
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.idPorts, compPairs, List.nil_append]
      exact compPairs_idPorts_nil ws W (q :: ps) _

theorem compPairs_cupStepM_nil (ws W : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (o : ℕ) : compPairs W (Cat.cupStepM ws A y B) o = [] := by
  simp only [PlusCatalogue.cupStepM, compPairs, compPairs_idPorts_nil, List.nil_append]

theorem cupStepM_leaves_noTable (ws : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    ∀ e ∈ leavesFrom (Cat.cupStepM ws A y B) 0, ∀ l s t, e.2 ≠ CExpr.table l s t := by
  intro e he l s t h
  simp only [PlusCatalogue.cupStepM, leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with he | he | he
  · obtain ⟨w, hw⟩ := PlusCatalogue.leavesFrom_idPorts_tables Cat ws A 0 e he
    rw [hw] at h; cases h
  · rw [he] at h; cases h
  · obtain ⟨w, hw⟩ := PlusCatalogue.leavesFrom_idPorts_tables Cat ws B _ e he
    rw [hw] at h; cases h

/-- **The runs of a stored form on two expressions** `Em`, `Ec` in place of the expansions of its map and its node
(the clauses of `Record.FormRunsE` other than the codes). -/
structure FormRunsX (r : Record) (Em Ec : CExpr P.R.signature) (back fwd : ℕ × ℕ → ℕ × ℕ)
    (bBack bFwd : ℕ → OccBlock → OccBlock) (NewM NewC : ℕ × ℕ → Prop) : Prop where
  newClosedM : ∀ x y, ExprLinked (Cat.plusProgram r.program) Em x y → NewM x → NewM y
  newClosedC : ∀ x y, ExprLinked (Cat.plusProgram r.program) Ec x y →
    NewC x → NewC y
  newSrc : ∀ x, ExprSrc (Cat.plusProgram r.program) Em x → NewM x
  newTgtM : ∀ vb ∈ runTgt (Cat.plusProgram r.program) Em 0, ¬ NewM vb.1
  newTgtC : ∀ vb ∈ runTgt (Cat.plusProgram r.program) Ec 0, ¬ NewC vb.1
  newRuns : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → NewM x →
    ∃ a b : RunEndPt, a ≠ b ∧
      a.Valid (Cat.plusProgram r.program) Em ∧
      b.Valid (Cat.plusProgram r.program) Em ∧
      ExprLinked (Cat.plusProgram r.program) Em x
        (a.letter (Cat.plusProgram r.program) Em) ∧
      ExprLinked (Cat.plusProgram r.program) Em x
        (b.letter (Cat.plusProgram r.program) Em) ∧
      ∀ c : RunEndPt, c.Valid (Cat.plusProgram r.program) Em →
        ExprLinked (Cat.plusProgram r.program) Em x
          (c.letter (Cat.plusProgram r.program) Em) → c = a ∨ c = b
  newStart : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → NewM x →
    ∃! a, ((∃ e ∈ markers Em, a = (e.1, 0) ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
      SrcStart (Cat.plusProgram r.program) Em
        (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a) ∧
      ExprLinked (Cat.plusProgram r.program) Em x a
  letter : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → ¬ NewM x →
    RunLetter (Cat.plusProgram r.program) Ec (back x) ∧ ¬ NewC (back x)
  join : ∀ a b φ, RunJoins (Cat.plusProgram r.program) Ec 0 a b φ → ¬ NewC a →
    ExprLinked (Cat.plusProgram r.program) Em (fwd a) (fwd b)
  join' : ∀ a b φ, RunJoins (Cat.plusProgram r.program) Em 0 a b φ → ¬ NewM a →
    ExprLinked (Cat.plusProgram r.program) Ec (back a) (back b)
  bf : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → ¬ NewM x →
    ExprLinked (Cat.plusProgram r.program) Em x (fwd (back x))
  tgt : (runTgt (Cat.plusProgram r.program) Em 0).map (fun vb => back vb.1) =
    (runTgt (Cat.plusProgram r.program) Ec 0).map Prod.fst
  tgtFwd : ∀ vb ∈ runTgt (Cat.plusProgram r.program) Em 0, fwd (back vb.1) = vb.1
  marker : ∀ e ∈ markers Em, ¬ NewM (e.1, 0) →
    ∃ e₀ ∈ markers Ec, back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧
      Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
      Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
      Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e
  marker' : ∀ e₀ ∈ markers Ec, ¬ NewC (e₀.1, 0) →
    ∃ e ∈ markers Em, ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧
      fwd (e₀.1, 0) = (e.1, 0)
  occ : ∀ q p x, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q →
    OccLetter (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) p x →
    ¬ NewM x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) Ec
      (Cat.flatAddr r.program q) p y ∧ ExprLinked (Cat.plusProgram r.program) Ec y (back x)
  sharedNoOcc : ∀ q p x, Record.SharedLeaf K r q →
    ¬ OccLetter (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) p x
  block : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B,
    OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) (bBack q B)
  step : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B B',
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B' →
    ChainStep (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B B' →
    ChainLinked (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q)
      (bFwd q B) (bFwd q B')
  backFwd : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B,
    OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B →
    ChainLinked (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B
      (bFwd q (bBack q B))
  tgtBlock : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B (ks : ℕ → ℕ),
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B →
    (∀ p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length, ∃ a,
      (runTgt (Cat.plusProgram r.program) Ec 0)[ks p]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p, a)) →
    ∃ D, OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) D ∧
      (∀ p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length, ∃ a,
        (runTgt (Cat.plusProgram r.program) Em 0)[ks p]? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) D p, a)) ∧
      ChainLinked (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q)
        (bFwd q B) D

variable {Cat K}

theorem formRunsX_comp {r : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop} (Q : CExpr P.R.signature)
    (H : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC)
    (hQj : ∀ o x y φ, ¬ RunJoins (Cat.plusProgram r.program) Q o x y φ)
    (hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t)
    (hQc : ∀ o, compPairs (Cat.plusProgram r.program) Q o = [])
    (hQsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) Q (Cat.flatAddr r.program q) p x) :
    ∃ back' fwd' bBack' bFwd' NewM' NewC', FormRunsX Cat K r (.comp Em Q) (.comp Ec Q) back' fwd' bBack' bFwd' NewM' NewC' := by
  classical
  set W := Cat.plusProgram r.program with hW
  have hW0 : Cat.plusProgram r.program = W := rfl
  have hmk : ∀ E : CExpr P.R.signature, markers (.comp E Q) = markers E := fun E => markers_comp0 E Q hQt
  -- the letters of the second arm, moved
  have srcQ : ∀ l, runSrc W Q l = (runSrc W Q 0).map (shiftLB l) := fun l => by
    simpa using runSrc_shift W Q 0 l
  refine ⟨liftPosC (leafCount Em) (leafCount Ec) back, liftPosC (leafCount Ec) (leafCount Em) fwd,
    liftBlk (leafCount Em) (leafCount Ec) bBack,
    fun q B => if (W.word (Cat.flatAddr r.program q)).length = 0 then
      (if h : ∃ D, OccAt W (.comp Em Q) (Cat.flatAddr r.program q) D then h.choose else ⟨0, 0, 0, false⟩)
      else liftBlk (leafCount Ec) (leafCount Em) bFwd q B,
    fun x => x.1 < leafCount Em ∧ NewM x, fun x => x.1 < leafCount Ec ∧ NewC x, ?_⟩
  -- the runs of the displacement letters stay in the first arms
  have clM : ∀ x y, NewM x → x.1 < (leafCount Em) → RunLinked W (.comp Em Q) x y → RunLinked W Em x y ∧ y.1 < (leafCount Em) :=
    fun x y hx hl h => runLinked_comp0_of W Em Q hQj NewM H.newClosedM H.newTgtM hx hl h
  have clC : ∀ x y, NewC x → x.1 < (leafCount Ec) → RunLinked W (.comp Ec Q) x y → RunLinked W Ec x y ∧ y.1 < (leafCount Ec) :=
    fun x y hx hl h => runLinked_comp0_of W Ec Q hQj NewC H.newClosedC H.newTgtC hx hl h
  have tgtGe : ∀ (E : CExpr P.R.signature), ∀ vb ∈ runTgt W (.comp E Q) 0, leafCount E ≤ vb.1.1 := by
    intro E vb hvb
    rw [runTgt_comp0] at hvb
    obtain ⟨vb₀, -, rfl⟩ := List.mem_map.mp hvb
    simp [shiftLB, shiftL]
  have letterE : ∀ {x : ℕ × ℕ}, RunLetter W (.comp Em Q) x → x.1 < (leafCount Em) → RunLetter W Em x := by
    intro x hx hl
    rcases (runLetter_comp0 W Em Q x).mp hx with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  have occE : ∀ {Q' : ℕ} {B : OccBlock}, OccAt W Em Q' B → OccAt W (.comp Em Q) Q' B :=
    fun hB => (occAt_comp0 W Em Q _ _).mpr (Or.inl ⟨occAt_leaf_lt W hB, hB⟩)
  have occC : ∀ {Q' : ℕ} {B : OccBlock}, OccAt W Ec Q' B → OccAt W (.comp Ec Q) Q' B :=
    fun hB => (occAt_comp0 W Ec Q _ _).mpr (Or.inl ⟨occAt_leaf_lt W hB, hB⟩)
  have blkEq : ∀ (B : OccBlock) (a b : ℕ),
      ({ B with leaf := B.leaf - b + a - a } : OccBlock) = { B with leaf := B.leaf - b } := by
    intro B a b; cases B; simp
  have occQ : ∀ (E : CExpr P.R.signature) {Q' : ℕ} {B : OccBlock}, OccAt W Q Q' B →
      OccAt W (.comp E Q) Q' { B with leaf := B.leaf + leafCount E } := by
    intro E Q' B hB
    refine (occAt_comp0 W E Q _ _).mpr (Or.inr ⟨by simp, ?_⟩)
    have : ({ B with leaf := B.leaf + leafCount E } : OccBlock).leaf - leafCount E = B.leaf := by simp
    cases B; simpa using hB
  have hEnd : ∀ (E : CExpr P.R.signature) x, ExprEnd (.comp E Q) x ↔ ExprEnd E x := by
    intro E x; unfold ExprEnd; rw [hmk]
  have hSrc : ∀ (E : CExpr P.R.signature) x, ExprSrc W (.comp E Q) x ↔ ExprSrc W E x := fun _ _ => Iff.rfl
  have hVal : ∀ (E : CExpr P.R.signature) (p : RunEndPt), RunEndPt.Valid W (.comp E Q) p ↔ RunEndPt.Valid W E p :=
    fun E p => runEndPt_valid_comp W (hmk E) p
  have hLet : ∀ (E : CExpr P.R.signature) (p : RunEndPt), RunEndPt.letter W (.comp E Q) p = RunEndPt.letter W E p :=
    fun E p => runEndPt_letter_comp W E Q p
  have tgtE : ∀ k : ℕ, ((runTgt W Em 0)[k]?).map (fun vb : (ℕ × ℕ) × Bool => back vb.1) = ((runTgt W Ec 0)[k]?).map Prod.fst := by
    intro k
    have e := congrArg (fun l => l[k]?) H.tgt
    simpa only [List.getElem?_map] using e
  have tgtIdx : ∀ {k : ℕ} {a : ℕ × ℕ} {α : Bool}, (runTgt W Ec 0)[k]? = some (a, α) →
      ∃ u β, (runTgt W Em 0)[k]? = some (u, β) ∧ back u = a := by
    intro k a α h
    have e := tgtE k
    rw [h] at e
    cases hu : (runTgt W Em 0)[k]? with
    | none => rw [hu] at e; cases e
    | some vb =>
        rw [hu] at e
        simp only [Option.map_some, Option.some.injEq] at e
        exact ⟨vb.1, vb.2, rfl, e⟩
  have tgtIdx' : ∀ {k : ℕ} {a : ℕ × ℕ} {α : Bool}, (runTgt W Em 0)[k]? = some (a, α) →
      ∃ β, (runTgt W Ec 0)[k]? = some (back a, β) := by
    intro k a α h
    have e := tgtE k
    rw [h] at e
    cases hu : (runTgt W Ec 0)[k]? with
    | none => rw [hu] at e; cases e
    | some vb =>
        rw [hu] at e
        simp only [Option.map_some, Option.some.injEq] at e
        exact ⟨vb.2, by rw [e]⟩
  have srcMove : ∀ {k l l' : ℕ} {b : ℕ × ℕ} {β : Bool}, (runSrc W Q l)[k]? = some (b, β) →
      l ≤ b.1 ∧ (runSrc W Q l')[k]? = some ((b.1 - l + l', b.2), β) := by
    intro k l l' b β h
    rw [srcQ l, getElem?_shiftLB_iff] at h
    refine ⟨h.1, ?_⟩
    rw [srcQ l', getElem?_shiftLB_iff]
    refine ⟨by simp, ?_⟩
    simpa using h.2
  refine
    { newClosedM := ?newClosedM, newClosedC := ?newClosedC, newSrc := ?newSrc, newTgtM := ?newTgtM, newTgtC := ?newTgtC, newRuns := ?newRuns,
      newStart := ?newStart, letter := ?letter, join := ?join, join' := ?joinP, bf := ?bf, tgt := ?tgt, tgtFwd := ?tgtFwd, marker := ?marker,
      marker' := ?markerP, occ := ?occ, sharedNoOcc := ?sharedNoOcc, block := ?block, step := ?step, backFwd := ?backFwd,
      tgtBlock := ?tgtBlock }
  all_goals try simp only [hW0, hEnd, hSrc, hVal, hLet, ExprLinked]
  case newClosedM =>
    intro x y hxy hx
    obtain ⟨h1, h2⟩ := clM x y hx.2 hx.1 hxy
    exact ⟨h2, H.newClosedM x y h1 hx.2⟩
  case newClosedC =>
    intro x y hxy hx
    obtain ⟨h1, h2⟩ := clC x y hx.2 hx.1 hxy
    exact ⟨h2, H.newClosedC x y h1 hx.2⟩
  case newSrc =>
    intro x hx
    obtain ⟨b, hb⟩ := hx
    exact ⟨by have := runSrc_bound W Em 0 (x, b) hb; simpa using this, H.newSrc x ⟨b, hb⟩⟩
  case newTgtM =>
    intro vb hvb h
    have := tgtGe Em vb hvb; exact absurd h.1 (by omega)
  case newTgtC =>
    intro vb hvb h
    have := tgtGe Ec vb hvb; exact absurd h.1 (by omega)
  case newRuns =>
    intro x hx hn'
    obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := H.newRuns x (letterE hx hn'.1) hn'.2
    exact ⟨a, b, hab, ha, hb, runLinked_comp0_mono W Em Q hla, runLinked_comp0_mono W Em Q hlb,
      fun c hc hlc => honly c hc (clM x _ hn'.2 hn'.1 hlc).1⟩
  case newStart =>
    intro x hx hn'
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := H.newStart x (letterE hx hn'.1) hn'.2
    have srcE : ∀ {a : ℕ × ℕ}, (a, false) ∈ runSrc W Em 0 → NewM a ∧ a.1 < leafCount Em := fun h =>
      ⟨H.newSrc _ ⟨false, h⟩, by have := runSrc_bound W Em 0 _ h; simpa using this⟩
    refine ⟨a, ⟨?_, runLinked_comp0_mono W Em Q hla⟩, fun a' ⟨ha', hla'⟩ => hu a' ⟨?_, (clM x a' hn'.2 hn'.1 hla').1⟩⟩
    · rcases ha with ha | ⟨hs, hno⟩
      · rw [hmk]; exact .inl ha
      · refine .inr ⟨hs, ?_⟩
        rw [hmk]
        intro e he hst hle
        obtain ⟨h1, h2⟩ := srcE hs
        exact hno e he hst (clM _ _ h1 h2 hle).1
    · rcases ha' with ha' | ⟨hs, hno⟩
      · rw [hmk] at ha'; exact .inl ha'
      · refine .inr ⟨hs, ?_⟩
        intro e he hst hle
        exact hno e (by rw [hmk]; exact he) hst (runLinked_comp0_mono W Em Q hle)
  case letter =>
    intro x hx hnn
    rcases (runLetter_comp0 W Em Q x).mp hx with ⟨hl, hxE⟩ | ⟨hl, hxQ⟩
    · obtain ⟨h1, h2⟩ := H.letter x hxE (fun h => hnn ⟨hl, h⟩)
      simp only [liftPosC_lt hl]
      exact ⟨(runLetter_comp0 W Ec Q _).mpr (Or.inl ⟨runLetter_lt W h1, h1⟩), fun h => h2 h.2⟩
    · simp only [liftPosC_ge hl]
      refine ⟨(runLetter_comp0 W Ec Q _).mpr (Or.inr ⟨by simp, ?_⟩), fun h => by simp at h <;> omega⟩
      have e : x.1 - (leafCount Em) + (leafCount Ec) - (leafCount Ec) = x.1 - (leafCount Em) := by omega
      simpa only [e] using hxQ
  case join =>
    intro a b φ hj hna
    rcases (runJoins_comp0 W Ec Q hQj a b φ).mp hj with hj | ⟨k, α, β, ha, hb, -⟩
    · have hl := runJoins_lt W Ec 0 a b φ hj
      simp only [liftPosC_lt (show a.1 < (leafCount Ec) by omega), liftPosC_lt (show b.1 < (leafCount Ec) by omega)]
      exact runLinked_comp0_mono W Em Q (H.join a b φ hj fun h => hna ⟨by omega, h⟩)
    · obtain ⟨u, γ, hu, hbu⟩ := tgtIdx ha
      have hfu : fwd a = u := by
        rw [← hbu]; exact H.tgtFwd _ (List.mem_of_getElem? hu)
      have hal : a.1 < (leafCount Ec) := by have := runTgt_bound W Ec 0 _ (List.mem_of_getElem? ha); simpa using this
      obtain ⟨hbl, hb'⟩ := srcMove (l' := (leafCount Em)) hb
      simp only [liftPosC_lt hal, liftPosC_ge hbl, hfu]
      exact Relation.EqvGen.rel _ _ ⟨γ != β, (runJoins_comp0 W Em Q hQj _ _ _).mpr (Or.inr ⟨k, γ, β, hu, hb', rfl⟩)⟩
  case joinP =>
    intro a b φ hj hna
    rcases (runJoins_comp0 W Em Q hQj a b φ).mp hj with hj | ⟨k, α, β, ha, hb, -⟩
    · have hl := runJoins_lt W Em 0 a b φ hj
      simp only [liftPosC_lt (show a.1 < (leafCount Em) by omega), liftPosC_lt (show b.1 < (leafCount Em) by omega)]
      exact runLinked_comp0_mono W Ec Q (H.join' a b φ hj fun h => hna ⟨by omega, h⟩)
    · obtain ⟨γ, hc⟩ := tgtIdx' ha
      have hal : a.1 < (leafCount Em) := by have := runTgt_bound W Em 0 _ (List.mem_of_getElem? ha); simpa using this
      obtain ⟨hbl, hb'⟩ := srcMove (l' := (leafCount Ec)) hb
      simp only [liftPosC_lt hal, liftPosC_ge hbl]
      exact Relation.EqvGen.rel _ _ ⟨γ != β, (runJoins_comp0 W Ec Q hQj _ _ _).mpr (Or.inr ⟨k, γ, β, hc, hb', rfl⟩)⟩
  case bf =>
    intro x hx hnn
    rcases (runLetter_comp0 W Em Q x).mp hx with ⟨hl, hxE⟩ | ⟨hl, -⟩
    · have hnn' : ¬ NewM x := fun h => hnn ⟨hl, h⟩
      have hb := (H.letter x hxE hnn').1
      rw [liftPosC_lt hl, liftPosC_lt (show (back x).1 < leafCount Ec from runLetter_lt W hb)]
      exact runLinked_comp0_mono W Em Q (H.bf x hxE hnn')
    · rw [liftPosC_ge hl, liftPosC_ge (show (leafCount Ec) ≤ (x.1 - (leafCount Em) + (leafCount Ec), x.2).1 by simp)]
      have e : (x.1 - (leafCount Em) + (leafCount Ec) - (leafCount Ec) + (leafCount Em), x.2) = x := by ext <;> simp; omega
      rw [e]; exact Relation.EqvGen.refl _
  case tgt =>
    rw [runTgt_comp0, runTgt_comp0, List.map_map, List.map_map]
    apply List.map_congr_left
    intro vb _
    simp only [Function.comp_apply, shiftLB, shiftL]
    rw [liftPosC_ge (show (leafCount Em) ≤ (vb.1.1 + leafCount Em, vb.1.2).1 by simp)]
    ext <;> simp
  case tgtFwd =>
    intro vb hvb
    have h := tgtGe Em vb hvb
    rw [liftPosC_ge h, liftPosC_ge (show (leafCount Ec) ≤ (vb.1.1 - (leafCount Em) + (leafCount Ec), vb.1.2).1 by simp)]
    ext <;> simp; omega
  case marker =>
    intro e he hnn
    rw [hmk] at he
    have hl := markers_lt he
    obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := H.marker e he fun h => hnn ⟨hl, h⟩
    refine ⟨e₀, by rw [hmk]; exact he₀, ?_, ?_, h3, h4, h5⟩
    · simp only [liftPosC_lt (show (e.1, 0).1 < (leafCount Em) from hl)]; exact h1
    · simp only [liftPosC_lt (show (e₀.1, 0).1 < (leafCount Ec) from markers_lt he₀)]; exact h2
  case markerP =>
    intro e₀ he₀ hnn
    rw [hmk] at he₀
    have hl := markers_lt he₀
    obtain ⟨e, he, hn, h1, h2⟩ := H.marker' e₀ he₀ fun h => hnn ⟨hl, h⟩
    refine ⟨e, by rw [hmk]; exact he, fun h => hn h.2, ?_, ?_⟩
    · simp only [liftPosC_lt (show (e.1, 0).1 < (leafCount Em) from markers_lt he)]; exact h1
    · simp only [liftPosC_lt (show (e₀.1, 0).1 < (leafCount Ec) from hl)]; exact h2
  case occ =>
    intro q p x hl hshq hx
    obtain ⟨hp', B, hB, rfl⟩ := (occLetter_iff W _ _ p x).mp hx
    rcases (occAt_comp0 W Em Q _ B).mp hB with ⟨hlt, hBE⟩ | ⟨hge, hBQ⟩
    · obtain ⟨hn, y, hy, hly⟩ := H.occ q p _ hl hshq ((occLetter_iff W _ _ p _).mpr ⟨hp', B, hBE, rfl⟩)
      obtain ⟨hp'', B', hB', rfl⟩ := (occLetter_iff W _ _ p y).mp hy
      refine ⟨fun h => hn h.2, blockLetter W _ B' p, (occLetter_iff W _ _ p _).mpr ⟨hp'', B', occC hB', rfl⟩, ?_⟩
      simp only [liftPosC_lt (show (blockLetter W _ B p).1 < (leafCount Em) from hlt)]
      exact runLinked_comp0_mono W Ec Q hly
    · refine ⟨fun h => by have := h.1; simp only [blockLetter] at this; omega,
        blockLetter W (Cat.flatAddr r.program q) { B with leaf := B.leaf - (leafCount Em) + (leafCount Ec) } p, ?_, ?_⟩
      · refine (occLetter_iff W _ _ p _).mpr ⟨hp', _, (occAt_comp0 W Ec Q _ _).mpr (Or.inr ⟨by simp, ?_⟩), rfl⟩
        rw [blkEq B (leafCount Ec) (leafCount Em)]; exact hBQ
      · simp only [liftPosC_ge (show (leafCount Em) ≤ (blockLetter W _ B p).1 from hge)]
        exact Relation.EqvGen.refl _
  case sharedNoOcc =>
    intro q p x hshq hx
    obtain ⟨hp', B, hB, rfl⟩ := (occLetter_iff W _ _ p x).mp hx
    rcases (occAt_comp0 W Em Q _ B).mp hB with ⟨-, hBE⟩ | ⟨-, hBQ⟩
    · exact H.sharedNoOcc q p _ hshq ((occLetter_iff W _ _ p _).mpr ⟨hp', B, hBE, rfl⟩)
    · exact hQsh q hshq p _ ((occLetter_iff W _ _ p _).mpr ⟨hp', _, hBQ, rfl⟩)
  case block =>
    intro q hq hshq B hB
    rcases (occAt_comp0 W Em Q _ B).mp hB with ⟨hlt, hBE⟩ | ⟨hge, hBQ⟩
    · simp only [liftBlk_lt hlt]
      exact occC (H.block q hq hshq B hBE)
    · simp only [liftBlk_ge hge]
      refine (occAt_comp0 W Ec Q _ _).mpr (Or.inr ⟨by simp, ?_⟩)
      rw [blkEq B (leafCount Ec) (leafCount Em)]; exact hBQ
  case step =>
    intro q hq hshq B B' hB hB' hs
    by_cases h0 : (W.word (Cat.flatAddr r.program q)).length = 0
    · simp only [h0, ↓reduceIte]; exact Relation.EqvGen.refl _
    have hpos : 0 < (W.word (Cat.flatAddr r.program q)).length := Nat.pos_of_ne_zero h0
    simp only [h0, ↓reduceIte]
    -- an old step of the node
    have old : B.leaf < (leafCount Ec) → B'.leaf < (leafCount Ec) → ChainStep W Ec (Cat.flatAddr r.program q) B B' →
        ChainLinked W (.comp Em Q) (Cat.flatAddr r.program q) (liftBlk (leafCount Ec) (leafCount Em) bFwd q B) (liftBlk (leafCount Ec) (leafCount Em) bFwd q B') := by
      intro h1 h2 hsE
      have hBE : OccAt W Ec (Cat.flatAddr r.program q) B := by
        rcases (occAt_comp0 W Ec Q _ B).mp hB with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      have hB'E : OccAt W Ec (Cat.flatAddr r.program q) B' := by
        rcases (occAt_comp0 W Ec Q _ B').mp hB' with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      rw [liftBlk_lt h1, liftBlk_lt h2]
      exact chainLinked_comp0_mono W Em Q (H.step q hq hshq B B' hBE hB'E hsE)
    rcases hs with ⟨l, s', t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, hk⟩
    · rcases (mem_leavesFrom_comp0 Ec Q _).mp hl with ⟨hl', hlt⟩ | ⟨-, hlQ⟩
      · exact old hlt (by rw [h1]; exact hlt) (Or.inl ⟨l, s', t, hl', h1, h2, h3, h4⟩)
      · exact absurd rfl (hQt _ hlQ l s' t)
    rw [compPairs_comp0, hQc, List.append_nil, List.mem_cons] at hT
    rcases hT with hT | hT
    · -- a band from the target of `Ec` into `Q`
      simp only [Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      choose! ks hks using hk
      have hT' : ∀ p < (W.word (Cat.flatAddr r.program q)).length, ∃ a,
          (runTgt W Ec 0)[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) B p, a) := by
        intro p hp
        have h := (hks p hp).1
        rw [List.getElem?_map] at h
        cases hv : (runTgt W Ec 0)[ks p]? with
        | none => rw [hv] at h; cases h
        | some vb =>
            rw [hv] at h; simp only [Option.map_some, Option.some.injEq] at h
            exact ⟨vb.2, by rw [← h]⟩
      have hS' : ∀ p < (W.word (Cat.flatAddr r.program q)).length, ∃ β,
          (runSrc W Q (leafCount Ec))[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) B' p, β) := by
        intro p hp
        have h := (hks p hp).2
        rw [List.getElem?_map] at h
        cases hv : (runSrc W Q (leafCount Ec))[ks p]? with
        | none => rw [hv] at h; cases h
        | some vb =>
            rw [hv] at h; simp only [Option.map_some, Option.some.injEq] at h
            exact ⟨vb.2, by rw [← h]⟩
      obtain ⟨a₀, ha₀⟩ := hT' 0 hpos
      have hBl : B.leaf < (leafCount Ec) := by
        have := runTgt_bound W Ec 0 _ (List.mem_of_getElem? ha₀); simpa [blockLetter] using this
      obtain ⟨β₀, hβ₀⟩ := hS' 0 hpos
      have hB'l : (leafCount Ec) ≤ B'.leaf := (srcMove (l' := (leafCount Em)) hβ₀).1
      have hBE : OccAt W Ec (Cat.flatAddr r.program q) B := by
        rcases (occAt_comp0 W Ec Q _ B).mp hB with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      have hB'Q : OccAt W Q (Cat.flatAddr r.program q) { B' with leaf := B'.leaf - (leafCount Ec) } := by
        rcases (occAt_comp0 W Ec Q _ B').mp hB' with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · exact h
      obtain ⟨D, hD, hDk, hDl⟩ := H.tgtBlock q hq hshq B ks hBE hT'
      rw [liftBlk_lt hBl, liftBlk_ge hB'l]
      refine Relation.EqvGen.trans _ _ _ (chainLinked_comp0_mono W Em Q hDl) (Relation.EqvGen.rel _ _ ⟨occE hD, ?_, ?_⟩)
      · refine (occAt_comp0 W Em Q _ _).mpr (Or.inr ⟨by simp, ?_⟩)
        rw [blkEq B' (leafCount Em) (leafCount Ec)]; exact hB'Q
      · refine Or.inr ⟨(runTgt W Em 0).map Prod.fst, (runSrc W Q (leafCount Em)).map Prod.fst, ?_, fun p hp => ⟨ks p, ?_, ?_⟩⟩
        · rw [compPairs_comp0]; exact List.mem_cons_self
        · obtain ⟨a, ha⟩ := hDk p hp
          rw [List.getElem?_map, ha]; rfl
        · obtain ⟨β, hβ⟩ := hS' p hp
          obtain ⟨-, hβ'⟩ := srcMove (l' := (leafCount Em)) hβ
          rw [List.getElem?_map, hβ']; rfl
    · obtain ⟨k₀, hx₀, hy₀⟩ := hk 0 hpos
      obtain ⟨b1, b2⟩ := compPairs_bound W Ec 0 hT
      have h1 := b1 _ (List.mem_of_getElem? hx₀)
      have h2 := b2 _ (List.mem_of_getElem? hy₀)
      simp only [blockLetter, Nat.zero_add] at h1 h2
      exact old h1 h2 (Or.inr ⟨T, Sr, hT, hk⟩)
  case backFwd =>
    intro q hq hshq B hB
    by_cases h0 : (W.word (Cat.flatAddr r.program q)).length = 0
    · have hex : ∃ D, OccAt W (.comp Em Q) (Cat.flatAddr r.program q) D := ⟨B, hB⟩
      simp only [h0, ↓reduceIte, dif_pos hex]
      refine Relation.EqvGen.rel _ _ ⟨hB, hex.choose_spec, Or.inr ⟨(runTgt W Em 0).map Prod.fst,
        (runSrc W Q (leafCount Em)).map Prod.fst, ?_, fun p hp => absurd hp (by omega)⟩⟩
      rw [compPairs_comp0]; exact List.mem_cons_self
    simp only [h0, ↓reduceIte]
    rcases (occAt_comp0 W Em Q _ B).mp hB with ⟨hlt, hBE⟩ | ⟨hge, -⟩
    · have hb := H.block q hq hshq B hBE
      rw [liftBlk_lt hlt, liftBlk_lt (show (bBack q B).leaf < leafCount Ec from occAt_leaf_lt W hb)]
      exact chainLinked_comp0_mono W Em Q (H.backFwd q hq hshq B hBE)
    · simp only [liftBlk_ge hge]
      rw [liftBlk_ge (show (leafCount Ec) ≤ B.leaf - (leafCount Em) + (leafCount Ec) by simp)]
      have e : ({ B with leaf := B.leaf - (leafCount Em) + (leafCount Ec) - (leafCount Ec) + (leafCount Em) } : OccBlock) = B := by cases B; simp at hge ⊢; omega
      rw [e]; exact Relation.EqvGen.refl _
  case tgtBlock =>
    intro q hq hshq B ks hB hks
    by_cases h0 : (W.word (Cat.flatAddr r.program q)).length = 0
    · have hex : ∃ D, OccAt W (.comp Em Q) (Cat.flatAddr r.program q) D := by
        rcases (occAt_comp0 W Ec Q _ B).mp hB with ⟨-, hBE⟩ | ⟨hge, hBQ⟩
        · obtain ⟨D, hD, -, -⟩ := H.tgtBlock q hq hshq B ks hBE (fun p hp => absurd hp (by simp only [W] at h0; omega))
          exact ⟨D, occE hD⟩
        · exact ⟨_, occQ Em hBQ⟩
      simp only [h0, ↓reduceIte, dif_pos hex]
      exact ⟨hex.choose, hex.choose_spec, fun p hp => absurd hp (by simp only [W] at h0; omega), Relation.EqvGen.refl _⟩
    have hpos : 0 < (W.word (Cat.flatAddr r.program q)).length := Nat.pos_of_ne_zero h0
    simp only [h0, ↓reduceIte]
    obtain ⟨a₀, ha₀⟩ := hks 0 hpos
    rw [runTgt_comp0, getElem?_shiftLB_iff] at ha₀
    have hge : (leafCount Ec) ≤ B.leaf := by simpa [blockLetter] using ha₀.1
    have hBQ : OccAt W Q (Cat.flatAddr r.program q) { B with leaf := B.leaf - (leafCount Ec) } := by
      rcases (occAt_comp0 W Ec Q _ B).mp hB with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    rw [liftBlk_ge hge]
    refine ⟨_, ?_, fun p hp => ?_, Relation.EqvGen.refl _⟩
    · refine (occAt_comp0 W Em Q _ _).mpr (Or.inr ⟨by simp, ?_⟩)
      rw [blkEq B (leafCount Em) (leafCount Ec)]; exact hBQ
    · obtain ⟨a, ha⟩ := hks p hp
      rw [runTgt_comp0, getElem?_shiftLB_iff] at ha
      refine ⟨a, ?_⟩
      rw [runTgt_comp0, getElem?_shiftLB_iff]
      refine ⟨by simp [blockLetter], ?_⟩
      have e : (blockLetter W (Cat.flatAddr r.program q) { B with leaf := B.leaf - (leafCount Ec) + (leafCount Em) } p).1 - (leafCount Em) =
          (blockLetter W (Cat.flatAddr r.program q) B p).1 - (leafCount Ec) := by simp [blockLetter]
      rw [e]; exact ha.2


/-- The runs of a stored form are its runs on the expansions of its map and of its node. -/
theorem formRunsX_of_formRunsE {r : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC) :
    FormRunsX Cat K r (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node) back fwd bBack bFwd NewM
      NewC := by
  cases H
  constructor <;> assumption

/-- **The runs on two expressions give the runs of a stored form** of a record with the same program, markers, starts
and shared leaves whose map and node expand to them, with the codes of its map. -/
theorem formRunsE_of_formRunsX {r r' : Record} {fm' : BVForm} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) (hp : r'.program = r.program)
    (hm : Record.nodeTagged Cat K r' fm'.map = Em) (hn : Record.nodeTagged Cat K r' fm'.node = Ec)
    (hml : Record.markerLeaf Cat r' = Record.markerLeaf Cat r)
    (hrs : Record.runStarts Cat K r' = Record.runStarts Cat K r)
    (hma : Record.markerAux Cat K r' = Record.markerAux Cat K r)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (codes : ∀ e ∈ markers Em, ∀ e' ∈ markers Em, e.2.1 = e'.2.1 → e = e')
    (codesOther : ∀ e ∈ markers Em, ∀ f < r'.faces.length, Record.faceContent r' f ≠ fm'.node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)), e.2.1 ≠ e'.2.1) :
    Record.FormRunsE Cat K r' fm' back fwd bBack bFwd NewM NewC := by
  have eSh : Record.SharedLeaf K r' = Record.SharedLeaf K r := funext fun q => propext (hsh q)
  subst hm hn
  cases X
  constructor <;> (try simp only [hp, hml, hrs, hma, eSh]) <;> first | assumption | exact codes | exact codesOther

/-- **The runs on two expressions pass along a chain of placed cups.** -/
theorem formRunsX_chainE {r : Record} (ws : WordProgram) : ∀ (ss : List PlusCatalogue.CupData)
    {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop}, (∀ s ∈ ss, ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (Cat.cupStepM ws s.1 s.2.1 s.2.2) (Cat.flatAddr r.program q) p x) →
    FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC →
    ∃ back' fwd' bBack' bFwd' NewM' NewC', FormRunsX Cat K r (Cat.chainE ws Em ss) (Cat.chainE ws Ec ss) back' fwd'
      bBack' bFwd' NewM' NewC'
  | [], _, _, back, fwd, bBack, bFwd, NewM, NewC, _, X => ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩
  | s :: ss, _, _, _, _, _, _, _, _, hQ, X => by
      obtain ⟨b, f, bb, bf, nm, nc, X'⟩ := formRunsX_comp (Cat.cupStepM ws s.1 s.2.1 s.2.2) X
        (fun o x y φ => PlusCatalogue.runJoins_cupStepM _ _ _ _ o x y φ)
        (cupStepM_leaves_noTable Cat ws _ _ _) (fun o => compPairs_cupStepM_nil Cat ws _ _ _ _ o)
        (hQ s List.mem_cons_self)
      exact formRunsX_chainE ws ss (fun t ht => hQ t (List.mem_cons_of_mem _ ht)) X'

/-- **The runs of a stored form after a chain of placed cups** on its map and on its node (see the head of the
file). -/
theorem formRunsE_chainE {r r' : Record} {fm fm' : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC) (ws : WordProgram)
    (ss : List PlusCatalogue.CupData) (hp : r'.program = r.program)
    (hm : Record.nodeTagged Cat K r' fm'.map = Cat.chainE ws (Record.nodeTagged Cat K r fm.map) ss)
    (hn : Record.nodeTagged Cat K r' fm'.node = Cat.chainE ws (Record.nodeTagged Cat K r fm.node) ss)
    (hml : Record.markerLeaf Cat r' = Record.markerLeaf Cat r)
    (hrs : Record.runStarts Cat K r' = Record.runStarts Cat K r)
    (hma : Record.markerAux Cat K r' = Record.markerAux Cat K r)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hQsh : ∀ s ∈ ss, ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (Cat.cupStepM ws s.1 s.2.1 s.2.2) (Cat.flatAddr r.program q) p x)
    (hcodes : ∀ f < r'.faces.length, Record.faceContent r' f ≠ fm'.node → ∃ f₀ < r.faces.length,
      Record.faceContent r f₀ ≠ fm.node ∧ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) =
        markers (Record.nodeTagged Cat K r (Record.faceContent r f₀))) :
    Record.FormRuns Cat K r' fm' := by
  obtain ⟨b, f, bb, bf, nm, nc, X⟩ := formRunsX_chainE ws ss hQsh (formRunsX_of_formRunsE H)
  refine ⟨b, f, bb, bf, nm, nc, formRunsE_of_formRunsX X hp hm hn hml hrs hma hsh ?_ ?_⟩
  · rw [PlusCatalogue.markers_chainE]; exact H.codes
  · intro e he f' hf' hne e' he'
    rw [PlusCatalogue.markers_chainE] at he
    obtain ⟨f₀, hf₀, hne₀, heq⟩ := hcodes f' hf' hne
    rw [heq] at he'
    exact H.codesOther e he f₀ hf₀ hne₀ e' he'

end Main

end SymPlGH.Paper.Section14Record
