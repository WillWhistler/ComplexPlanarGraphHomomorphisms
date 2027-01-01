module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwistFold
public import SymPlGH.Evaluation.Odd.Record.Cap.CapVerticesProgram

/-!
# The twisted caps of a cap system as a program

See Section 15.

The twisted cap reading (`CapFold.capStepTw`) as a structured program, with the size envelope of the
vertex reading: the twists are one code per position, multiplied through a finite table
(`capStepTw_prefixBound`). `capVerticesTwProgram_run`: from the token word and the label word of a cap
system, its caps with the twist code at each position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CapFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open TreeFold (Desc Entry VCode moveC freshC tensorDesc leafDesc descOf FoldTables okS okE OkV OkO OkD OkI cS oS
  cE cV cD cO oV TableBound)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "EnB" => prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "StB" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "N3" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

variable (T : TwTables)

/-- The product of twist codes as a program. -/
def mulProgram : Program (ℕ × ℕ) ℕ NN NB := fixedFiniteValueTableProgram NN NB T.mulKeys T.mulVal 0

/-- The multiplication program multiplies in the table. -/
theorem mulProgram_run (a b : ℕ) : (mulProgram T).run (a, b) = T.mulNat a b := by
  rw [mulProgram, fixedFiniteValueTableProgram_run, TreeFold.lookup_table]
  rfl

/-- `(y, (l, (m, g)))` ↦ the position moved past the cap and the twists multiplied by `g` before `l`. -/
def twPos : Program ((ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) (ℕ × List ℕ) (prodBitEncoding PB N3) PB := by
  let I := prodBitEncoding PB N3
  let q : Program ((ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) ℕ I NB := (projectFirst NB NL).comp (projectFirst PB N3)
  let ts : Program ((ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) (List ℕ) I NL := (projectSecond NB NL).comp (projectFirst PB N3)
  let l : Program ((ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) ℕ I NB := (projectFirst NB NN).comp (projectSecond PB N3)
  let m : Program ((ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) ℕ I NB :=
    (projectFirst NB NB).comp ((projectSecond NB NN).comp (projectSecond PB N3))
  let g : Program ((ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond NB NN).comp (projectSecond PB N3))
  let before := lessThan.comp (q.fanout l)
  let moved := (selectByBool NB).comp (before.fanout (q.fanout (add.comp (q.fanout m))))
  let mult := (mapFramedList (mulProgram T)).comp ((attachRetainedToFramedList NB NB).comp (ts.fanout g))
  exact moved.fanout ((selectByBool NL).comp (before.fanout (mult.fanout ts)))

/-- The program of the moved twisted position moves the position past the cap and multiplies its
    twists by `g` when the position lies before `l`. -/
theorem twPos_run (y : ℕ × List ℕ) (l m g : ℕ) :
    (twPos T).run (y, (l, (m, g))) = (capMove l m y.1, if y.1 < l then y.2.map fun t => T.mulNat t g else y.2) := by
  simp (config := { zetaDelta := true }) only [twPos, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lessThan_run, add_run, selectByBool_run, attachRetainedToFramedList_run,
    mapFramedList_run, List.map_map, capMove, decide_eq_true_eq]
  congr 1
  split_ifs
  · exact List.map_congr_left fun t _ => mulProgram_run T t g
  · rfl

/-- **Move a twisted cap** as a program. -/
def moveTwProgram : Program (VCode × (ℕ × (ℕ × ℕ))) VCode (prodBitEncoding VB N3) VB :=
  TreeFold.mapOutputs (TreeFold.someOf (twPos T))

/-- The move program computes the moved twisted vertex. -/
theorem moveTwProgram_run (x : VCode) (l m g : ℕ) :
    (moveTwProgram T).run (x, (l, (m, g))) = moveTw T l m g x := by
  rw [moveTwProgram, TreeFold.mapOutputs_run]
  simp only [TreeFold.someOf_run, twPos_run, moveTw]
  congr 3
  funext o
  cases o <;> rfl

/-- `(j, (p, one)) ↦ some (p + j, [one])`. -/
def freshTwOut : Program (ℕ × (ℕ × ℕ)) (Option (ℕ × List ℕ)) N3 (optionBitEncoding PB) :=
  (optionSome PB).comp ((add.comp (((projectFirst NB NB).comp (projectSecond NB NN)).fanout
    (projectFirst NB NN))).fanout ((singletonFramedList NB).comp ((projectSecond NB NB).comp
      (projectSecond NB NN))))

/-- The fresh output program returns the shifted position and the label. -/
@[simp] theorem freshTwOut_run (j p o : ℕ) : freshTwOut.run (j, (p, o)) = some (p + j, [o]) := by
  simp [freshTwOut, add_run, singletonFramedList_run]

/-- **A fresh twisted cap** as a program. -/
def freshTwProgram : Program (ℕ × (List ℕ × ℕ)) VCode (prodBitEncoding NB (prodBitEncoding NL NB)) VB := by
  let I := prodBitEncoding NB (prodBitEncoding NL NB)
  let k : Program (ℕ × (List ℕ × ℕ)) ℕ I NB := projectFirst NB _
  let labs : Program (ℕ × (List ℕ × ℕ)) (List ℕ) I NL := (projectFirst NL NB).comp (projectSecond NB _)
  let p : Program (ℕ × (List ℕ × ℕ)) ℕ I NB := (projectSecond NL NB).comp (projectSecond NB _)
  let letters := (TreeFold.lettersProgram (asFold T.toCapTables)).comp k
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp letters).fanout letters)
  exact k.fanout (labs.fanout ((mapFramedList freshTwOut).comp ((attachRetainedToFramedList NB NN).comp
    (idx.fanout (p.fanout (constant I NB T.one))))))

/-- The fresh program computes the fresh twisted vertex. -/
theorem freshTwProgram_run (k : ℕ) (labs : List ℕ) (p : ℕ) :
    (freshTwProgram T).run (k, (labs, p)) = freshTw T k labs p (T.inLetters k).length := by
  simp (config := { zetaDelta := true }) only [freshTwProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.lettersProgram_run, lengthFramedList_run,
    framedPrefixRange_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map, min_self,
    freshTw, constant_run, asFold_outLetters]
  congr 3

local notation "CCI" => prodBitEncoding VL (prodBitEncoding NB DB)

/-- **The twisted caps of a composition** as a program. -/
def compCapsTwProgram : Program (List VCode × (ℕ × Desc)) (List VCode) CCI VL := by
  let caps : Program (List VCode × (ℕ × Desc)) (List VCode) CCI VL := projectFirst VL _
  let c : Program (List VCode × (ℕ × Desc)) ℕ CCI NB := (projectFirst NB DB).comp (projectSecond VL _)
  let d : Program (List VCode × (ℕ × Desc)) Desc CCI DB := (projectSecond NB DB).comp (projectSecond VL _)
  let tag := (projectFirst NB NL).comp d
  let dl := (projectSecond NB NL).comp d
  let l := TreeFold.dAt 0 dl
  let k := TreeFold.dAt 1 dl
  let g := TreeFold.dAt 5 dl
  let m := (lengthFramedList NB).comp ((TreeFold.lettersProgram (asFold T.toCapTables)).comp k)
  let labs := listFixedPrograms CCI NB [c, TreeFold.dAt 2 dl, TreeFold.dAt 3 dl, TreeFold.dAt 4 dl,
    TreeFold.dAt 6 dl, TreeFold.dAt 5 dl]
  let fresh := (freshTwProgram T).comp (k.fanout (labs.fanout l))
  let moved := (mapFramedList (moveTwProgram T)).comp ((attachRetainedToFramedList VB N3).comp
    (caps.fanout (l.fanout (m.fanout g))))
  let res := (consFramedList VB).comp (fresh.fanout moved)
  exact (selectByBool VL).comp ((equal.comp (tag.fanout (constant CCI NB 7))).fanout (res.fanout (constant CCI VL [])))

/-- The composition program computes the composed twisted caps. -/
theorem compCapsTwProgram_run (caps : List VCode) (c : ℕ) (d : Desc) :
    (compCapsTwProgram T).run (caps, (c, d)) = compCapsTw T c d caps := by
  simp (config := { zetaDelta := true }) only [compCapsTwProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.dAt_run, lengthFramedList_run, TreeFold.lettersProgram_run,
    listFixedPrograms_run, List.map_cons, List.map_nil, freshTwProgram_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, consFramedList_run, equal_run,
    constant_run, selectByBool_run, compCapsTw, asFold_outLetters]
  by_cases h7 : d.1 = 7
  · simp only [h7, decide_true, ↓reduceIte]
    congr 1
    exact List.map_congr_left fun x _ => moveTwProgram_run T x _ _ _
  · simp [h7]

/-- **One token of the twisted stack reading of caps** as a program. -/
def capStepTwProgram : Program (List Entry × (ExprToken × List ℕ)) (List Entry) (prodBitEncoding StB TLB) StB := by
  let I := prodBitEncoding StB TLB
  let st : Program (List Entry × (ExprToken × List ℕ)) (List Entry) I StB := projectFirst StB TLB
  let tl : Program (List Entry × (ExprToken × List ℕ)) (ExprToken × List ℕ) I TLB := projectSecond StB TLB
  let tok := (projectFirst PB NL).comp tl
  let labs := (projectSecond PB NL).comp tl
  let tag := (projectFirst NB NL).comp tok
  let c := TreeFold.dAt 0 labs
  let e0 := (selectFramedListGetD EnB (0, ([], (0, [])))).comp ((constant I NB 0).fanout st)
  let e1 := (selectFramedListGetD EnB (0, ([], (0, [])))).comp ((constant I NB 1).fanout st)
  let v1 := (projectFirst NB _).comp e1
  let vs0 := (projectFirst VL DB).comp ((projectSecond NB _).comp e0)
  let d1 := (projectSecond VL DB).comp ((projectSecond NB _).comp e1)
  let rest := (dropVariableFramedList EnB).comp ((constant I NB 2).fanout st)
  let compE := v1.fanout (((compCapsTwProgram T).comp (vs0.fanout (c.fanout d1))).fanout (constant I DB (3, [])))
  let join := (consFramedList EnB).comp (compE.fanout rest)
  exact (selectByBool StB).comp ((equal.comp (tag.fanout (constant I NB 3))).fanout
    (join.fanout (capStepProgram T.toCapTables)))

/-- The step program computes one step of the twisted cap fold. -/
theorem capStepTwProgram_run (st : List Entry) (tok : ExprToken) (labs : List ℕ) :
    (capStepTwProgram T).run (st, (tok, labs)) = capStepTw T st (tok, labs) := by
  simp (config := { zetaDelta := true }) only [capStepTwProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.dAt_run, constant_run, selectFramedListGetD_run,
    dropVariableFramedList_run, compCapsTwProgram_run, consFramedList_run, equal_run, selectByBool_run,
    capStepProgram_run]
  unfold capStepTw
  by_cases h3 : tok.1 = 3
  · simp [h3, List.getD_eq_getElem?_getD]
  · simp [h3]

/-! ## The size envelope -/

/-- **Bounds of the twisted tables.** -/
structure TwBound (M B : ℕ) : Prop where
  fold : TableBound (asFold T.toCapTables) M B
  mul_lt : ∀ key, T.mulVal key < 2 ^ B
  one_lt : T.one < 2 ^ B

/-- The twist bound persists for larger bit widths. -/
theorem TwBound.mono {M B B' : ℕ} (h : TwBound T M B) (hB : B ≤ B') : TwBound T M B' := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) hB
  exact ⟨TreeFold.TableBound.mono h.fold hB, fun k => by have := h.mul_lt k; omega,
    by have := h.one_lt; omega⟩

/-- Products in the table are bounded. -/
theorem mulNat_lt {M B : ℕ} (h : TwBound T M B) (a b : ℕ) : T.mulNat a b < 2 ^ B := by
  unfold TwTables.mulNat
  split_ifs
  · exact h.mul_lt _
  · exact Nat.two_pow_pos B

/-- Moving keeps the count of a vertex. -/
theorem cV_moveTw (l m g : ℕ) (x : VCode) : cV (moveTw T l m g x) = cV x := by
  unfold cV moveTw
  simp only [List.length_map, List.map_map]
  congr 2
  refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
  cases o with
  | none => rfl
  | some y => simp only [Function.comp_apply, Option.map_some, cO]; split_ifs <;> simp

/-- Moving keeps the number of twists. -/
theorem length_moveTw (l m g : ℕ) (x : VCode) : (moveTw T l m g x).2.2.length = x.2.2.length := by
  simp [moveTw]

/-- A fresh twisted vertex has count `2 + |labs| + 4m`. -/
theorem cV_freshTw (k : ℕ) (labs : List ℕ) (l m : ℕ) : cV (freshTw T k labs l m) = 2 + labs.length + 4 * m := by
  unfold cV freshTw
  simp only [List.length_map, List.length_range, List.map_map]
  have : (List.map (cO ∘ fun j => some (l + j, [T.one])) (List.range m)).sum = 3 * m := by
    simp [cO, Function.comp_def, List.sum_replicate]
    omega
  omega

/-- A fresh vertex has `m` twists. -/
theorem length_freshTw (k : ℕ) (labs : List ℕ) (l m : ℕ) : (freshTw T k labs l m).2.2.length = m := by
  simp [freshTw]

/-- Moving keeps a vertex bounded. -/
theorem okV_moveTw {M B : ℕ} (h : TwBound T M B) (l m g : ℕ) (hl : l < 2 ^ B) (hm : m < 2 ^ B) {x : VCode}
    (hx : OkV B x) : OkV (B + 1) (moveTw T l m g x) := by
  have hp : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simp [moveTw]; omega, fun n hn => by simp [moveTw] at hn; have := h2 n hn; omega, ?_⟩
  intro o ho y hy
  simp only [moveTw, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  cases o' with
  | none => simp at hy
  | some y' =>
    simp only [Option.map_some, Option.some.injEq] at hy
    subst hy
    obtain ⟨h4, h5⟩ := h3 _ ho' y' rfl
    refine ⟨by unfold capMove; split_ifs <;> omega, fun n hn => ?_⟩
    split_ifs at hn
    · simp only [List.mem_map] at hn
      obtain ⟨t, _, rfl⟩ := hn
      have := mulNat_lt T h t g; omega
    · have := h5 n hn; omega

/-- Fresh vertices of bounded data are bounded. -/
theorem okV_freshTw {M B : ℕ} (h : TwBound T M B) (k : ℕ) (labs : List ℕ) (l m : ℕ) (hk : k < 2 ^ B)
    (hlabs : ∀ n ∈ labs, n < 2 ^ B) (hlm : l + m ≤ 2 ^ B) : OkV B (freshTw T k labs l m) := by
  refine ⟨hk, hlabs, ?_⟩
  intro o ho y hy
  simp only [freshTw, List.mem_map, List.mem_range] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  simp only [Option.some.injEq] at hy
  subst hy
  exact ⟨by simp; omega, fun n hn => by simp at hn; subst hn; exact h.one_lt⟩

/-- One step of the twisted cap fold keeps the stack bounded. -/
theorem capStepTw_ok {M B : ℕ} (h : TwBound T M B) (h9 : 9 < 2 ^ B) (st : List Entry)
    (it : ExprToken × List ℕ) (hs : okS B st) (hi : OkI B it) : okS (B + 1) (capStepTw T st it) := by
  unfold capStepTw
  split_ifs with h3
  · obtain ⟨he0, he1, hrest⟩ := TreeFold.stack_ok hs
    have hp : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
    have hc : it.2.getD 0 0 < 2 ^ B := TreeFold.getD_lt it.2 hi.2.2.2 0
    have hM := h.fold.M_lt
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨by have := he1.1; omega, ?_, by simp; omega, by simp⟩
      have hd := he1.2.2
      have g := fun i => TreeFold.getD_lt _ hd.2 i
      have hm := h.fold.out_len ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)
      rw [asFold_outLetters] at hm
      unfold compCapsTw
      split_ifs
      · intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨x', hx', rfl⟩
        · apply okV_freshTw T (TwBound.mono T h (B' := B + 1) (by omega))
          · have := g 1; omega
          · intro n hn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
            have := g 2; have := g 3; have := g 4; have := g 5; have := g 6
            rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · have := g 0; omega
        · exact okV_moveTw T h _ _ _ (g 0) (by omega) (he0.2.1 x' hx')
      · simp
    · exact TreeFold.okE_mono (by omega) (hrest e he)
  · exact capStep_ok T.toCapTables h.fold h9 st it hs hi

/-- A bound on the count after one step of the twisted cap fold. -/
theorem capStepTw_count {M B : ℕ} (h : TwBound T M B) (st : List Entry) (it : ExprToken × List ℕ) :
    cS (capStepTw T st it) ≤ cS st + oS st + 30 + 4 * M ∧ oS (capStepTw T st it) ≤ oS st + M := by
  unfold capStepTw
  split_ifs with h3
  · obtain ⟨hp1, hp2⟩ := TreeFold.stack_parts st
    have hm := h.fold.out_len ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)
    rw [asFold_outLetters] at hm
    have hcount : ((compCapsTw T (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
          (st[0]?.getD (0, ([], (0, [])))).2.1).map cV).sum +
        (compCapsTw T (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
          (st[0]?.getD (0, ([], (0, [])))).2.1).length ≤
        ((st[0]?.getD (0, ([], (0, [])))).2.1.map cV).sum + (st[0]?.getD (0, ([], (0, [])))).2.1.length + 9 + 4 * M ∧
      oV (compCapsTw T (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
          (st[0]?.getD (0, ([], (0, [])))).2.1) ≤ oV (st[0]?.getD (0, ([], (0, [])))).2.1 + M := by
      unfold compCapsTw
      split_ifs
      · have h1 : (((st[0]?.getD (0, ([], (0, [])))).2.1.map (moveTw T ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 0 0)
            (T.inLetters ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)).length
            ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 5 0))).map cV).sum =
            ((st[0]?.getD (0, ([], (0, [])))).2.1.map cV).sum := by
          rw [List.map_map]
          exact congrArg List.sum (List.map_congr_left fun x _ => cV_moveTw T _ _ _ x)
        have h2 : oV ((st[0]?.getD (0, ([], (0, [])))).2.1.map (moveTw T ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 0 0)
            (T.inLetters ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)).length
            ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 5 0))) = oV (st[0]?.getD (0, ([], (0, [])))).2.1 := by
          unfold oV
          rw [List.map_map]
          exact congrArg List.sum (List.map_congr_left fun x _ => length_moveTw T _ _ _ x)
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map, cV_freshTw,
          List.length_nil] at h1 ⊢
        unfold oV at h2 ⊢
        simp only [List.map_cons, List.sum_cons, length_freshTw] at h2 ⊢
        constructor <;> omega
      · simp [oV]
    obtain ⟨hc1, hc2⟩ := hcount
    simp only [cS, oS, List.map_cons, List.sum_cons, List.length_cons] at hp1 hp2 ⊢
    simp only [cE, cD, List.length_nil] at hp1 ⊢
    unfold oV at hc1 hc2 hp2
    constructor <;> omega
  · obtain ⟨a, b⟩ := capStep_count T.toCapTables h.fold st it
    constructor <;> omega

/-- Bounds on the stack along the twisted cap fold. -/
theorem capTwFold_bounds {M : ℕ} : ∀ (cs : List (ExprToken × List ℕ)) (st : List Entry) (B : ℕ),
    TwBound T M B → 9 < 2 ^ B → okS B st → (∀ it ∈ cs, OkI B it) →
      okS (B + cs.length) (cs.foldl (capStepTw T) st) ∧
      oS (cs.foldl (capStepTw T) st) ≤ oS st + M * cs.length ∧
      cS (cs.foldl (capStepTw T) st) ≤ cS st + cs.length * (oS st + M * cs.length + 30 + 4 * M)
  | [], st, B, _, _, hs, _ => by simpa using hs
  | it :: cs, st, B, hT, h9, hs, hi => by
    have hok := capStepTw_ok T hT h9 st it hs (hi it (by simp))
    obtain ⟨hc, ho⟩ := capStepTw_count T hT st it
    have hp : 2 ^ B ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨r1, r2, r3⟩ := capTwFold_bounds cs (capStepTw T st it) (B + 1) (TwBound.mono T hT (by omega)) (by omega) hok
      (fun it' hit => TreeFold.okI_mono (by omega) (hi it' (by simp [hit])))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [show B + (cs.length + 1) = B + 1 + cs.length by ring]; exact r1, by nlinarith, ?_⟩
    have : cs.length * (oS (capStepTw T st it) + M * cs.length + 30 + 4 * M) ≤
        cs.length * (oS st + M * (cs.length + 1) + 30 + 4 * M) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith


/-- The intermediate states of the twisted cap fold are bounded. -/
theorem capStepTw_prefixBound {M tb : ℕ} (hT : TwBound T M tb) :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound StB TLB
      (fun p => capStepTw T p.1 p.2) (monomialMajorant (128 * (32 + 5 * M) * (tb + 8)) 3) := by
  intro st entries consumed remaining hsplit
  change BitEncoding.size StB (consumed.foldl (capStepTw T) st) ≤ _
  subst hsplit
  set X := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding StB TLB).size (st, consumed ++ remaining)
  have hX : X = 2 * BitEncoding.size StB st + 1 + (listBitEncoding TLB).size (consumed ++ remaining) :=
    prodBitEncoding_size _ _ _
  set E := (listBitEncoding TLB).size (consumed ++ remaining)
  set B := max (BitEncoding.size StB st) (max E (max tb 4))
  have hB4 : 4 ≤ B := by omega
  have h9 : 9 < 2 ^ B := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hB4)
  obtain ⟨-, -, hc⟩ := capTwFold_bounds T consumed st B (TwBound.mono T hT (by omega)) h9
    (TreeFold.okS_mono (by omega) (TreeFold.okS_size st))
    (fun it hit => TreeFold.okI_mono (by omega) (TreeFold.okI_size (List.mem_append_left remaining hit)))
  obtain ⟨hok, -, -⟩ := capTwFold_bounds T consumed st B (TwBound.mono T hT (by omega)) h9
    (TreeFold.okS_mono (by omega) (TreeFold.okS_size st))
    (fun it hit => TreeFold.okI_mono (by omega) (TreeFold.okI_size (List.mem_append_left remaining hit)))
  have hsz := TreeFold.stackSize_le _ hok
  have hcS := TreeFold.cS_le st
  have hoS := TreeFold.oS_le_cS st
  have ht : consumed.length ≤ E := by
    have := length_le_listBitEncodingSize TLB (consumed ++ remaining)
    rw [List.length_append] at this
    omega
  rw [monomialMajorant_eval]
  set x := X + 1
  have hx1 : 1 ≤ x := by omega
  have hcSx : cS st ≤ x := by omega
  have hoSx : oS st ≤ x := by omega
  have htx : consumed.length ≤ x := by omega
  have hBx : B + consumed.length + 2 ≤ (tb + 8) * x := by
    have : B ≤ x + tb + 4 := by omega
    have : tb ≤ tb * x := Nat.le_mul_of_pos_right _ hx1
    rw [Nat.add_mul]
    omega
  have hcf : cS (consumed.foldl (capStepTw T) st) ≤ (32 + 5 * M) * x ^ 2 := by
    have h1 : consumed.length * (oS st + M * consumed.length + 30 + 4 * M) ≤ x * (x + M * x + 30 + 4 * M) :=
      Nat.mul_le_mul htx (by have := Nat.mul_le_mul_left M htx; omega)
    have h3 : x ≤ x ^ 2 := by nlinarith
    have h4 : M * x ≤ M * x ^ 2 := Nat.mul_le_mul_left M h3
    have h2 : x * (x + M * x + 30 + 4 * M) ≤ (31 + 5 * M) * x ^ 2 := by nlinarith
    nlinarith
  calc BitEncoding.size StB (consumed.foldl (capStepTw T) st)
      ≤ 128 * cS (consumed.foldl (capStepTw T) st) * (B + consumed.length + 2) := hsz
    _ ≤ 128 * ((32 + 5 * M) * x ^ 2) * ((tb + 8) * x) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hcf) hBx
    _ = 128 * (32 + 5 * M) * (tb + 8) * x ^ 3 := by ring


/-- The cap step as a fold with its size envelope. -/
def capTwFoldProgram {M tb : ℕ} (hT : TwBound T M tb) :
    Program (List Entry × List (ExprToken × List ℕ)) (List Entry)
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding StB TLB) StB :=
  threadedListFold StB TLB (capStepTwProgram T) (128 * (32 + 5 * M) * (tb + 8)) 3 (by
    have h : (capStepTwProgram T).run = fun p => capStepTw T p.1 p.2 := funext fun p => by
      rcases p with ⟨st, tok, labs⟩
      exact capStepTwProgram_run T st tok labs
    rw [h]
    exact capStepTw_prefixBound T hT)

/-- The twisted cap fold program computes the fold. -/
theorem capTwFoldProgram_run {M tb : ℕ} (hT : TwBound T M tb) (st : List Entry)
    (items : List (ExprToken × List ℕ)) : (capTwFoldProgram T hT).run (st, items) = items.foldl (capStepTw T) st := by
  unfold capTwFoldProgram
  rw [threadedListFold_run]
  induction items generalizing st with
  | nil => rfl
  | cons it items ih =>
    rw [List.foldl_cons, ← ih]
    rcases it with ⟨tok, labs⟩
    change SymPlGH.Complexity.TM2ThreadedListFold.foldWords _ ((capStepTwProgram T).run (st, (tok, labs)), items) = _
    rw [capStepTwProgram_run]

/-- **The twisted caps of a cap system** from its token word and its label word. -/
def capVerticesTwProgram {M tb : ℕ} (hT : TwBound T M tb) :
    Program (List ExprToken × List ℕ) (List VCode) (prodBitEncoding (listBitEncoding TKB) NL) VL := by
  let I := prodBitEncoding (listBitEncoding TKB) NL
  let toks : Program (List ExprToken × List ℕ) (List ExprToken) I (listBitEncoding TKB) :=
    projectFirst (listBitEncoding TKB) NL
  let labs := PostfixProgram.postLabelsProgram
  let items := (zipFramedListsWithDefault TKB NL []).comp (toks.fanout labs)
  let st := (capTwFoldProgram T hT).comp ((constant I StB []).fanout items)
  let top := (selectFramedListGetD EnB (0, ([], (0, [])))).comp ((constant I NB 0).fanout st)
  exact (projectFirst VL DB).comp ((projectSecond NB (prodBitEncoding VL DB)).comp top)

/-- **The twisted cap program computes the caps with their twists** (`capVerticesTw` on the positions
of the word with unit twists), coded as vertices whose outputs carry the twist codes. -/
theorem capVerticesTwProgram_run {M tb : ℕ} (hT : TwBound T M tb) {n : ℕ} {S : CouponSignature n}
    {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (hin : ∀ k : Fin S.coupons, T.inLetters k.val = (S.input k).map Fin.val)
    [Monoid G] (hmul : ∀ x y : G, T.mulNat (code x).val (code y).val = (code (x * y)).val)
    (hone : T.one = (code 1).val)
    {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) :
    (capVerticesTwProgram T hT).run (c.tokens, (Expr.encode code hr c ℓ).map Fin.val) =
      (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).map (codeTw code) := by
  have hlen := (Expr.prefix_align code hr c ℓ 0).2.2.1
  simp (config := { zetaDelta := true }) only [capVerticesTwProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, selectFramedListGetD_run]
  rw [PostfixProgram.postLabelsProgram_run code hr c ℓ,
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hlen.symm, capTwFoldProgram_run,
    foldl_capStepTw T code hr hin c ℓ [], ← capRelTw_eq T code hr hin hmul hone hc ℓ]
  rfl

end CapFold

end SymPlGH.Evaluation.Odd.Record
