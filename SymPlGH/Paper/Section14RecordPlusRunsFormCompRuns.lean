module

public import SymPlGH.Paper.Section14RecordPlusRunsFormComp

/-!
# The runs of a stored form after a common part without joins (Lemma 14.39, the stored forms)

A placing of a cup or a closing is made on the map of a stored form and on its node alike: both expansions become
composites `Em ; Q` and `Ec ; Q` with the same part `Q`, the identities around a bend (the two have the same target
items). When `Q` has no joins, no crossings and no composites, the runs of the new map follow those of the new node
(`formRunsE_comp`): the letters, the occurrences and the steps of `Em` and `Ec` correspond as before, those of the two
copies of `Q` correspond by moving their leaves, a band from the target of `Ec` into `Q` goes to a band from the
occurrence at the same places of the target of `Em` (the clause `tgtBlock`), and the new targets are the targets of
the two copies of `Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Helpers

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

theorem runEndPt_valid_comp {E Q : CExpr S} (hmk : markers (.comp E Q) = markers E) (p : RunEndPt) :
    RunEndPt.Valid W (.comp E Q) p ↔ RunEndPt.Valid W E p := by
  rcases p with o | k
  · simp only [RunEndPt.Valid, hmk]
  · exact Iff.rfl

theorem runEndPt_letter_comp (E Q : CExpr S) (p : RunEndPt) :
    RunEndPt.letter W (.comp E Q) p = RunEndPt.letter W E p := by
  rcases p with o | k <;> rfl

theorem runLetter_lt {c : CExpr S} {x : ℕ × ℕ} (h : RunLetter W c x) : x.1 < leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  have := leavesFrom_bound c 0 e he; omega

theorem mem_markers_leaf {c : CExpr S} {e : ℕ × ℕ × (ℕ × Bool)} (h : e ∈ markers c) :
    ∃ l s t, (e.1, CExpr.table l s t) ∈ leavesFrom c 0 := by
  unfold markers at h
  obtain ⟨⟨o, x⟩, hx, he⟩ := List.mem_filterMap.mp h
  cases x with
  | table l s t =>
      simp only at he
      split at he
      · cases he; exact ⟨l, s, t, hx⟩
      · cases he
  | _ => simp at he

theorem markers_lt {c : CExpr S} {e : ℕ × ℕ × (ℕ × Bool)} (h : e ∈ markers c) : e.1 < leafCount c := by
  obtain ⟨l, s, t, hl⟩ := mem_markers_leaf h
  have := leavesFrom_bound c 0 _ hl; omega

/-- **A composite whose second arm has no crossing has the markers of its first arm.** -/
theorem markers_comp0 (f g : CExpr S) (hg : ∀ e ∈ leavesFrom g 0, ∀ l s t, e.2 ≠ CExpr.table l s t) :
    markers (.comp f g) = markers f := by
  unfold markers
  rw [leavesFrom_comp0, List.filterMap_append]
  conv_rhs => rw [← List.append_nil (List.filterMap _ (leavesFrom f 0))]
  congr 1
  rw [List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  cases h : e₀.2 with
  | table l s t => exact absurd h (hg e₀ he₀ l s t)
  | _ => simp [h]

theorem compPairs_bound : ∀ (c : CExpr S) (o : ℕ) {T Sr : List (ℕ × ℕ)}, (T, Sr) ∈ compPairs W c o →
    (∀ x ∈ T, x.1 < o + leafCount c) ∧ ∀ x ∈ Sr, x.1 < o + leafCount c
  | .comp f g, o, T, Sr, h => by
      simp only [compPairs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
      simp only [leafCount]
      rcases h with ⟨rfl, rfl⟩ | h | h
      · constructor
        · intro x hx
          obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hx
          have := runTgt_bound W f o vb hvb; omega
        · intro x hx
          obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hx
          have := runSrc_bound W g _ vb hvb; omega
      · obtain ⟨h1, h2⟩ := compPairs_bound f o h
        exact ⟨fun x hx => by have := h1 x hx; omega, fun x hx => by have := h2 x hx; omega⟩
      · obtain ⟨h1, h2⟩ := compPairs_bound g _ h
        exact ⟨fun x hx => by have := h1 x hx; omega, fun x hx => by have := h2 x hx; omega⟩
  | .tensor f g, o, T, Sr, h => by
      simp only [compPairs, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := compPairs_bound f o h
        exact ⟨fun x hx => by have := h1 x hx; omega, fun x hx => by have := h2 x hx; omega⟩
      · obtain ⟨h1, h2⟩ := compPairs_bound g _ h
        exact ⟨fun x hx => by have := h1 x hx; omega, fun x hx => by have := h2 x hx; omega⟩
  | .occ _, _, _, _, h => by simp [compPairs] at h
  | .read _, _, _, _, h => by simp [compPairs] at h
  | .select _, _, _, _, h => by simp [compPairs] at h
  | .table _ _ _, _, _, _, h => by simp [compPairs] at h
  | .identity _, _, _, _, h => by simp [compPairs] at h
  | .cup _, _, _, _, h => by simp [compPairs] at h
  | .cap _, _, _, _, h => by simp [compPairs] at h

/-- The target of a composite: that of its second arm, moved past the first. -/
theorem runTgt_comp0 (f g : CExpr S) : runTgt W (.comp f g) 0 = (runTgt W g 0).map (shiftLB (leafCount f)) := by
  simp only [runTgt, Nat.zero_add]; rw [runTgt_offset W g (leafCount f)]

theorem runSrc_comp0 (f g : CExpr S) : runSrc W (.comp f g) 0 = runSrc W f 0 := rfl

theorem getElem?_shiftLB_iff {l : List ((ℕ × ℕ) × Bool)} {o k : ℕ} {x : ℕ × ℕ} {a : Bool} :
    (l.map (shiftLB o))[k]? = some (x, a) ↔ o ≤ x.1 ∧ l[k]? = some ((x.1 - o, x.2), a) := by
  rw [List.getElem?_map]
  cases h : l[k]? with
  | none => simp
  | some vb =>
      simp only [Option.map_some, Option.some.injEq, shiftLB, shiftL]
      constructor
      · intro e
        obtain ⟨vb₁, vb₂⟩ := vb
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp
      · rintro ⟨h1, rfl⟩
        simp only [Prod.mk.injEq, and_true]
        ext <;> simp; omega

end Helpers

section Main

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- A letter of the composite `E ; Q` taken to the composite `E' ; Q`: by `g` on the leaves of `E` (`l` of them), by
moving the leaves of `Q` past the `l'` leaves of `E'`. -/
def liftPosC (l l' : ℕ) (g : ℕ × ℕ → ℕ × ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 < l then g x else (x.1 - l + l', x.2)

/-- An occurrence of the composite `E ; Q` taken to the composite `E' ; Q`, as `liftPosC`. -/
def liftBlk (l l' : ℕ) (g : ℕ → OccBlock → OccBlock) (q : ℕ) (B : OccBlock) : OccBlock :=
  if B.leaf < l then g q B else { B with leaf := B.leaf - l + l' }

theorem liftPosC_lt {l l' : ℕ} {g : ℕ × ℕ → ℕ × ℕ} {x : ℕ × ℕ} (h : x.1 < l) : liftPosC l l' g x = g x := by
  simp [liftPosC, h]

theorem liftPosC_ge {l l' : ℕ} {g : ℕ × ℕ → ℕ × ℕ} {x : ℕ × ℕ} (h : l ≤ x.1) :
    liftPosC l l' g x = (x.1 - l + l', x.2) := by
  simp [liftPosC, show ¬ x.1 < l by omega]

theorem liftBlk_lt {l l' : ℕ} {g : ℕ → OccBlock → OccBlock} {q : ℕ} {B : OccBlock} (h : B.leaf < l) :
    liftBlk l l' g q B = g q B := by
  simp [liftBlk, h]

theorem liftBlk_ge {l l' : ℕ} {g : ℕ → OccBlock → OccBlock} {q : ℕ} {B : OccBlock} (h : l ≤ B.leaf) :
    liftBlk l l' g q B = { B with leaf := B.leaf - l + l' } := by
  simp [liftBlk, show ¬ B.leaf < l by omega]

/-- **The runs of a stored form after a common part without joins** (see the head of the file): when the map and the
node of the form become `Em ; Q` and `Ec ; Q` for the same `Q` without joins, crossings or composites, with the same
program, starts, leaf letters and shared leaves, the runs of the new map follow those of the new node. -/
theorem formRunsE_comp {r r' : Record} {fm fm' : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop} (Q : CExpr P.R.signature)
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC)
    (hp : r'.program = r.program)
    (hm : Record.nodeTagged Cat K r' fm'.map = .comp (Record.nodeTagged Cat K r fm.map) Q)
    (hn : Record.nodeTagged Cat K r' fm'.node = .comp (Record.nodeTagged Cat K r fm.node) Q)
    (hQj : ∀ o x y φ, ¬ RunJoins (Cat.plusProgram r.program) Q o x y φ)
    (hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t)
    (hQc : ∀ o, compPairs (Cat.plusProgram r.program) Q o = [])
    (hml : Record.markerLeaf Cat r' = Record.markerLeaf Cat r)
    (hrs : Record.runStarts Cat K r' = Record.runStarts Cat K r)
    (hma : Record.markerAux Cat K r' = Record.markerAux Cat K r)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hQsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) Q (Cat.flatAddr r.program q) p x)
    (hcodes : ∀ f < r'.faces.length, Record.faceContent r' f ≠ fm'.node → ∃ f₀ < r.faces.length,
      Record.faceContent r f₀ ≠ fm.node ∧ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) =
        markers (Record.nodeTagged Cat K r (Record.faceContent r f₀))) :
    ∃ back' fwd' bBack' bFwd' NewM' NewC', Record.FormRunsE Cat K r' fm' back' fwd' bBack' bFwd' NewM' NewC' := by
  classical
  set W := Cat.plusProgram r.program with hW
  set Em := Record.nodeTagged Cat K r fm.map with hEm
  set Ec := Record.nodeTagged Cat K r fm.node with hEc
  have hW' : Cat.plusProgram r'.program = W := by rw [hp]
  have hA : ∀ q, Cat.flatAddr r'.program q = Cat.flatAddr r.program q := fun q => by rw [hp]
  have hSh' : Record.SharedLeaf K r' = Record.SharedLeaf K r := funext fun q => propext (hsh q)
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
      marker' := ?markerP, occ := ?occ, sharedNoOcc := ?sharedNoOcc, block := ?block, step := ?step, backFwd := ?backFwd, codes := ?codes,
      codesOther := ?codesOther, tgtBlock := ?tgtBlock }
  all_goals simp only [hW', hA, hSh', hm, hn, hml, hrs, hma, hEnd, hSrc, hVal, hLet, ExprLinked]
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
    rw [hp] at hl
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
    rw [hp] at hq
    rcases (occAt_comp0 W Em Q _ B).mp hB with ⟨hlt, hBE⟩ | ⟨hge, hBQ⟩
    · simp only [liftBlk_lt hlt]
      exact occC (H.block q hq hshq B hBE)
    · simp only [liftBlk_ge hge]
      refine (occAt_comp0 W Ec Q _ _).mpr (Or.inr ⟨by simp, ?_⟩)
      rw [blkEq B (leafCount Ec) (leafCount Em)]; exact hBQ
  case step =>
    intro q hq hshq B B' hB hB' hs
    rw [hp] at hq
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
    rw [hp] at hq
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
  case codes =>
    intro e he e' he' h
    rw [hmk] at he he'
    exact H.codes e he e' he' h
  case codesOther =>
    intro e he f hf hne e' he' h
    rw [hmk] at he
    obtain ⟨f₀, hf₀, hne₀, heq⟩ := hcodes f hf hne
    rw [heq] at he'
    exact H.codesOther e he f₀ hf₀ hne₀ e' he' h
  case tgtBlock =>
    intro q hq hshq B ks hB hks
    rw [hp] at hq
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

end Main

end SymPlGH.Paper.Section14Record
