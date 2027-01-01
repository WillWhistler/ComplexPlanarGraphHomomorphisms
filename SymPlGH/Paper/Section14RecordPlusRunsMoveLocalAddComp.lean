module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveLocalAdd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTensorRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp
public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-!
# A content replaced through the map of its stored form, with one more target (Lemma 14.39(d))

`MapRunsX W Xm Xc back fwd NewM NewC CE`: the runs of an expression `Xm` (the map of a stored form) follow those of
`Xc` (its node), as `Record.FormRunsE` says at the level of the expressions: the letters of `Xm` away from the new ones
`NewM` (among them the letters of its source) go back to letters of `Xc` away from `NewC`, the joins of either go into
runs of the other, the targets correspond place by place, and so do the markers, their codes related by `CE`.

Then the expression `A ; (Xm ⊗ I)`, where `I` has one target letter `u`, corresponds to `Xc` as a content with one
more target (`localAdd_mapComp`): the letters of `Xm` stay (moved by the leaves of `A`), the letters of `A` and `I` and
the new letters of `Xm` are new.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- **The runs of a map against those of its node**, at the level of the expressions (see the head of the file). -/
structure MapRunsX (W : WordProgram) (Xm Xc : CExpr P.R.signature) (back fwd : ℕ × ℕ → ℕ × ℕ)
    (NewM NewC : ℕ × ℕ → Prop) (CE : ℕ → ℕ → Prop) : Prop where
  newClosedM : ∀ x y, LinkedAt W Xm 0 x y → NewM x → NewM y
  newClosedC : ∀ x y, LinkedAt W Xc 0 x y → NewC x → NewC y
  newSrc : ∀ x b, (x, b) ∈ runSrc W Xm 0 → NewM x
  newTgtM : ∀ vb ∈ runTgt W Xm 0, ¬ NewM vb.1
  newTgtC : ∀ vb ∈ runTgt W Xc 0, ¬ NewC vb.1
  letter : ∀ x, LetterAt W Xm 0 x → ¬ NewM x → LetterAt W Xc 0 (back x) ∧ ¬ NewC (back x)
  join : ∀ a b, JoinsAt W Xc 0 a b → ¬ NewC a → LinkedAt W Xm 0 (fwd a) (fwd b)
  join' : ∀ a b, JoinsAt W Xm 0 a b → ¬ NewM a → LinkedAt W Xc 0 (back a) (back b)
  bf : ∀ x, LetterAt W Xm 0 x → ¬ NewM x → LinkedAt W Xm 0 x (fwd (back x))
  tgt : (runTgt W Xm 0).map (fun vb => back vb.1) = (runTgt W Xc 0).map Prod.fst
  tgtFwd : ∀ vb ∈ runTgt W Xm 0, fwd (back vb.1) = vb.1
  marker : ∀ e ∈ markers Xm, ¬ NewM (e.1, 0) →
    ∃ e₀ ∈ markers Xc, back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧ CE e.2.1 e₀.2.1
  marker' : ∀ e₀ ∈ markers Xc, ¬ NewC (e₀.1, 0) →
    ∃ e ∈ markers Xm, ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0)

section Comp

variable {W : WordProgram} {Xm Xc A I : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
  {NewM NewC : ℕ × ℕ → Prop} {CE : ℕ → ℕ → Prop}

/-- The letters of `Xm` inside `A ; (Xm ⊗ I)`. -/
def inMid (A Xm : CExpr P.R.signature) (x : ℕ × ℕ) : Prop := leafCount A ≤ x.1 ∧ x.1 < leafCount A + leafCount Xm

/-- The new letters of `A ; (Xm ⊗ I)`: away from `Xm`, or new in `Xm`. -/
def newMid (A Xm : CExpr P.R.signature) (NewM : ℕ × ℕ → Prop) (x : ℕ × ℕ) : Prop :=
  ¬ inMid A Xm x ∨ NewM (unshiftL (leafCount A) x)

theorem unshift_shift (s : ℕ) (y : ℕ × ℕ) : unshiftL s (shiftL s y) = y := by
  simp [unshiftL, shiftL]

theorem shift_unshift {s : ℕ} {x : ℕ × ℕ} (h : s ≤ x.1) : shiftL s (unshiftL s x) = x := shiftL_sub h

variable (hM : MapRunsX W Xm Xc back fwd NewM NewC CE)
include hM

/-- **A join of `A ; (Xm ⊗ I)`** is a join of `Xm`, moved, or joins two new letters. -/
theorem MapRunsX.join_cases {a b : ℕ × ℕ} (hj : JoinsAt W (.comp A (.tensor Xm I)) 0 a b) :
    (inMid A Xm a ∧ inMid A Xm b ∧ JoinsAt W Xm 0 (unshiftL (leafCount A) a) (unshiftL (leafCount A) b)) ∨
      (newMid A Xm NewM a ∧ newMid A Xm NewM b) := by
  obtain ⟨φ, h⟩ := hj
  rcases h with h | h | ⟨k, x, y, hx, hy, -⟩
  · obtain ⟨⟨-, ha⟩, ⟨-, hb⟩⟩ := joinsAt_range (ws := W) A 0 ⟨φ, h⟩
    exact .inr ⟨.inl fun hm => by unfold inMid at hm; omega, .inl fun hm => by unfold inMid at hm; omega⟩
  · rw [Nat.zero_add] at h
    rcases h with h | h
    · obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := joinsAt_range (ws := W) Xm _ ⟨φ, h⟩
      rw [← shift_unshift ha, ← shift_unshift hb, runJoins_offset] at h
      exact .inl ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, φ, h⟩
    · obtain ⟨⟨ha, -⟩, ⟨hb, -⟩⟩ := joinsAt_range (ws := W) I _ ⟨φ, h⟩
      exact .inr ⟨.inl fun hm => by unfold inMid at hm; omega, .inl fun hm => by unfold inMid at hm; omega⟩
  · have hal := letterAt_range (runTgt_letter A 0 _ (List.mem_of_getElem? hx))
    refine .inr ⟨.inl fun hm => by unfold inMid at hm; simp only at hal; omega, ?_⟩
    rw [Nat.zero_add] at hy
    have hy' : (runSrc W Xm (leafCount A) ++ runSrc W I (leafCount A + leafCount Xm))[k]? = some (b, y) := hy
    by_cases hk : k < (runSrc W Xm (leafCount A)).length
    · rw [List.getElem?_append_left hk] at hy'
      have hm := List.mem_of_getElem? hy'
      rw [runSrc_offset W Xm (leafCount A), List.mem_map] at hm
      obtain ⟨⟨y₀, b₀⟩, hb₀, he⟩ := hm
      simp only [shiftLB, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact .inr (by rw [unshift_shift]; exact hM.newSrc y₀ b₀ hb₀)
    · rw [List.getElem?_append_right (by omega)] at hy'
      have hbl := letterAt_range (runSrc_letter I _ _ (List.mem_of_getElem? hy'))
      exact .inl fun hm => by unfold inMid at hm; simp only at hbl; omega

theorem MapRunsX.tgtLen_eq : (runTgt W Xc 0).length = (runTgt W Xm 0).length := by
  have := congrArg List.length hM.tgt
  simpa using this.symm

/-- **The expression `A ; (Xm ⊗ I)` corresponds to the node `Xc`**, as a content with one more target. -/
theorem localAdd_mapComp {u : ℕ × ℕ} {bu : Bool}
    (hI : runTgt W I (leafCount A + leafCount Xm) = [(u, bu)]) :
    LocalAdd W Xc (.comp A (.tensor Xm I)) (fun x => back (unshiftL (leafCount A) x))
      (fun y => shiftL (leafCount A) (fwd y)) (newMid A Xm NewM) NewC u CE := by
  set s := leafCount A with hs
  have hT : runTgt W (.comp A (.tensor Xm I)) 0 = (runTgt W Xm 0).map (shiftLB s) ++ [(u, bu)] := by
    show runTgt W Xm (0 + leafCount A) ++ runTgt W I (0 + leafCount A + leafCount Xm) = _
    simp only [Nat.zero_add]
    rw [hI, runTgt_offset W Xm (leafCount A)]
  have hlen := hM.tgtLen_eq
  have hmidT : ∀ vb ∈ runTgt W Xm 0, vb.1.1 < leafCount Xm := fun vb hvb => by
    have := letterAt_range (runTgt_letter Xm 0 vb hvb); omega
  have huR : s + leafCount Xm ≤ u.1 := by
    have := letterAt_range (runTgt_letter I _ (u, bu) (by rw [hI]; simp)); simp only at this; omega
  -- lifting runs of `Xm` into the composite
  have lift : ∀ (a b : ℕ × ℕ), LinkedAt W Xm 0 a b →
      LinkedAt W (.comp A (.tensor Xm I)) 0 (shiftL s a) (shiftL s b) := fun a b hab => by
    have h1 := (linkedAt_offset W Xm s a b).mpr hab
    have h2 : LinkedAt W (.tensor Xm I) s (shiftL s a) (shiftL s b) := LinkedAt.tensor_left h1
    have h3 := LinkedAt.comp_right (f := A) (o := 0) (by rw [Nat.zero_add]; exact h2)
    exact h3
  refine ⟨by rw [hT]; simp [hlen], fun j y' b' hj h => ?_, fun j y b h => ?_, ⟨bu, ?_⟩,
    .inl fun hm => by unfold inMid at hm; omega, fun a b hab => ?_,
    fun a b hab => ⟨fun h' => hM.newClosedC a b (Relation.EqvGen.rel _ _ hab) h',
      fun h' => hM.newClosedC b a (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hab)) h'⟩,
    fun x hx hn => ?_, fun a b hab hn => ?_, fun a b hab hn => ?_, fun x hx hn => ?_,
    fun e he hn => ?_, fun e₀ he₀ hn => ?_⟩
  · -- the old targets
    rw [hT, List.getElem?_append_left (by simpa [hlen] using hj), List.getElem?_map] at h
    obtain ⟨vb, hvb, he⟩ := Option.map_eq_some_iff.mp h
    simp only [shiftLB, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hvbm := List.mem_of_getElem? hvb
    refine ⟨?_, ?_⟩
    · rintro (hm | hm)
      · exact hm ⟨by simp [shiftL, hs], by have := hmidT _ hvbm; simp [shiftL, hs]; omega⟩
      · rw [unshift_shift] at hm; exact hM.newTgtM _ hvbm hm
    · have e := congrArg (fun l => l[j]?) hM.tgt
      simp only [List.getElem?_map, hvb, Option.map_some] at e
      obtain ⟨vb', hvb', he'⟩ := Option.map_eq_some_iff.mp e.symm
      refine ⟨vb'.2, ?_⟩
      rw [hvb', unshift_shift, ← he']
  · -- the new place of an old target
    have hm := List.mem_of_getElem? h
    refine ⟨hM.newTgtC _ hm, ?_⟩
    have hj : j < (runTgt W Xm 0).length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨vb, hvb⟩ : ∃ vb, (runTgt W Xm 0)[j]? = some vb := ⟨_, List.getElem?_eq_getElem hj⟩
    refine ⟨shiftL s vb.1, vb.2, ?_, ?_⟩
    · rw [hT, List.getElem?_append_left (by simpa using hj), List.getElem?_map, hvb]; rfl
    · have e := congrArg (fun l => l[j]?) hM.tgt
      simp only [List.getElem?_map, hvb, h, Option.map_some, Option.some.injEq] at e
      have hf := hM.tgtFwd vb (List.mem_of_getElem? hvb)
      rw [e] at hf
      show LinkedAt W _ 0 (shiftL s vb.1) (shiftL s (fwd y))
      rw [hf]; exact Relation.EqvGen.refl _
  · rw [hT, List.getElem?_append_right (by simp [hlen]), List.length_map, hlen, Nat.sub_self]; rfl
  · -- the new letters are closed
    rcases hM.join_cases hab with ⟨ha, hb, hj⟩ | ⟨ha, hb⟩
    · simp only [newMid, ha, hb, not_true_eq_false, false_or]
      exact ⟨fun h' => hM.newClosedM _ _ (Relation.EqvGen.rel _ _ hj) h',
        fun h' => hM.newClosedM _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj)) h'⟩
    · exact iff_of_true ha hb
  · -- the letters away from the new ones
    have hmid : inMid A Xm x := by by_contra hc; exact hn (.inl hc)
    have hnm : ¬ NewM (unshiftL s x) := fun h' => hn (.inr h')
    rcases letterAt_comp.mp hx with h | h
    · have := letterAt_range h; unfold inMid at hmid; omega
    · rw [Nat.zero_add] at h
      rcases letterAt_tensor.mp h with h | h
      · rw [← shift_unshift hmid.1, letterAt_offset] at h
        exact hM.letter _ h hnm
      · have := letterAt_range h; unfold inMid at hmid; omega
  · -- the joins back
    rcases hM.join_cases hab with ⟨-, -, hj⟩ | ⟨ha, -⟩
    · exact hM.join' _ _ hj (fun h' => hn (.inr h'))
    · exact absurd ha hn
  · -- the joins forward
    exact lift _ _ (hM.join a b hab hn)
  · -- a letter on the run of its image
    have hmid : inMid A Xm x := by by_contra hc; exact hn (.inl hc)
    have hnm : ¬ NewM (unshiftL s x) := fun h' => hn (.inr h')
    have hx' : LetterAt W Xm 0 (unshiftL s x) := by
      rcases letterAt_comp.mp hx with h | h
      · have := letterAt_range h; unfold inMid at hmid; omega
      · rw [Nat.zero_add] at h
        rcases letterAt_tensor.mp h with h | h
        · rw [← shift_unshift hmid.1, letterAt_offset] at h; exact h
        · have := letterAt_range h; unfold inMid at hmid; omega
    have := lift _ _ (hM.bf _ hx' hnm)
    rwa [shift_unshift hmid.1] at this
  · -- the markers
    rw [markers_comp] at he
    rcases List.mem_append.mp he with he | he
    · exfalso; apply hn; left; intro hm; have := markers_lt he; unfold inMid at hm; simp only at hm; omega
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [markers_tensor] at he'
    rcases List.mem_append.mp he' with he' | he'
    · have hnm : ¬ NewM (e'.1, 0) := fun h' => hn (.inr (by simpa [unshiftL] using h'))
      obtain ⟨e₀, he₀, hb, hf, hc⟩ := hM.marker e' he' hnm
      refine ⟨e₀, he₀, ?_, ?_, hc⟩
      · simpa [unshiftL, hs] using hb
      · rw [hf]; simp [shiftL, hs]
    · exfalso
      obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
      apply hn; left; intro hm; unfold inMid at hm; simp only at hm; omega
  · -- the old markers
    obtain ⟨e, he, hnm, hb, hf⟩ := hM.marker' e₀ he₀ hn
    refine ⟨(e.1 + s, e.2), ?_, ?_, ?_, ?_⟩
    · rw [markers_comp]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨e, ?_, rfl⟩)
      rw [markers_tensor]; exact List.mem_append_left _ he
    · have hlt := markers_lt he
      rintro (hm | hm)
      · exact hm ⟨by simp [hs], by simp only; omega⟩
      · simp only [unshiftL, hs, Nat.add_sub_cancel] at hm; exact hnm hm
    · simp only [unshiftL, Nat.add_sub_cancel]; exact hb
    · rw [hf]; simp [shiftL]

end Comp

/-! ## Reassociating the composite -/

section Assoc

variable {W : WordProgram} {B T M : CExpr P.R.signature}

theorem runJoins_comp_assoc (o : ℕ) (x y : ℕ × ℕ) (φ : Bool) :
    RunJoins W (.comp B (.comp T M)) o x y φ ↔ RunJoins W (.comp (.comp B T) M) o x y φ := by
  have key : ∀ p1 p2 p3 e1 e2 : Prop, (p1 ∨ (p2 ∨ p3 ∨ e1) ∨ e2) ↔ ((p1 ∨ p2 ∨ e2) ∨ p3 ∨ e1) := by
    intro p1 p2 p3 e1 e2; tauto
  simp only [RunJoins, runTgt, runSrc, leafCount, Nat.add_assoc]
  exact key _ _ _ _ _

theorem leavesFrom_comp_assoc (o : ℕ) :
    leavesFrom (.comp B (.comp T M)) o = leavesFrom (.comp (.comp B T) M) o := by
  simp [leavesFrom, leafCount, Nat.add_assoc]

/-- **A content corresponding to `X` stays so when its composite is reassociated.** -/
theorem LocalAdd.assoc {X : CExpr P.R.signature} {β φ : ℕ × ℕ → ℕ × ℕ} {NewL GoneL : ℕ × ℕ → Prop} {u : ℕ × ℕ}
    {CE : ℕ → ℕ → Prop} (h : LocalAdd W X (.comp (.comp B T) M) β φ NewL GoneL u CE) :
    LocalAdd W X (.comp B (.comp T M)) β φ NewL GoneL u CE := by
  have hJ : JoinsAt W (.comp B (.comp T M)) 0 = JoinsAt W (.comp (.comp B T) M) 0 := by
    funext a b; unfold JoinsAt; simp only [runJoins_comp_assoc]
  have hL : LinkedAt W (.comp B (.comp T M)) 0 = LinkedAt W (.comp (.comp B T) M) 0 := by
    unfold LinkedAt; rw [hJ]
  have hLe : LetterAt W (.comp B (.comp T M)) 0 = LetterAt W (.comp (.comp B T) M) 0 := by
    funext x; unfold LetterAt; rw [leavesFrom_comp_assoc]
  have hT : runTgt W (.comp B (.comp T M)) 0 = runTgt W (.comp (.comp B T) M) 0 := by
    simp [runTgt, leafCount]
  have hm : markers (.comp B (.comp T M)) = markers (.comp (.comp B T) M) := by
    unfold markers; rw [leavesFrom_comp_assoc]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨by rw [hT]; exact a1, by rw [hT]; exact a2, by rw [hT, hL]; exact a3, by rw [hT]; exact a4, a5,
    by rw [hJ]; exact a6, a7, by rw [hLe]; exact a8, by rw [hJ]; exact a9, by rw [hL]; exact a10,
    by rw [hLe, hL]; exact a11, by rw [hm]; exact a12, by rw [hm]; exact a13⟩

end Assoc

end SymPlGH.Paper.Section14Record
