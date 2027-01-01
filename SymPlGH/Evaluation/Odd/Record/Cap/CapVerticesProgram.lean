module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapVerticesFold
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesSize

/-!
# The caps of a cap system as a program

See Section 15.

The token step of the cap reading (`CapFold.capStep`) as a structured program (`capStepProgram`), with
the size envelope of the vertex reading: the caps are coded vertices whose outputs carry no slots, so
the counts and bit bounds of `TreeFold` apply (`capStep_ok`, `capStep_count`, `capStep_prefixBound`).
`capVerticesProgram_run`: from the token word and the label word of a cap system, the coded caps on
the positions of its word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CapFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open TreeFold (Desc Entry VCode moveC freshC tensorDesc leafDesc descOf FoldTables okS okE OkV OkD OkI cS oS
  cE cV cD oV TableBound)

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

variable (T : CapTables)

/-- The input table as fold tables (no slot action). -/
def asFold : FoldTables := ⟨T.inTable, [], fun _ => 0⟩

/-- The output letters of the fold tables are the input letters of the cap tables. -/
theorem asFold_outLetters (k : ℕ) : (asFold T).outLetters k = T.inLetters k := rfl

/-- `(y, (l, m)) ↦` the position moved past a cap at `l` closing `m` letters. -/
def capPos : Program ((ℕ × List ℕ) × (ℕ × ℕ)) (ℕ × List ℕ) (prodBitEncoding PB NN) PB := by
  let I := prodBitEncoding PB NN
  let q : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NL).comp (projectFirst PB NN)
  let rs : Program ((ℕ × List ℕ) × (ℕ × ℕ)) (List ℕ) I NL := (projectSecond NB NL).comp (projectFirst PB NN)
  let l : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NB).comp (projectSecond PB NN)
  let m : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ I NB := (projectSecond NB NB).comp (projectSecond PB NN)
  exact ((selectByBool NB).comp ((lessThan.comp (q.fanout l)).fanout (q.fanout (add.comp (q.fanout m))))).fanout rs

/-- The program of the moved position moves the position past the cap and keeps its list. -/
@[simp] theorem capPos_run (y : ℕ × List ℕ) (l m : ℕ) :
    capPos.run (y, (l, m)) = (capMove l m y.1, y.2) := by
  simp (config := { zetaDelta := true }) [capPos, add_run, lessThan_run, capMove]

/-- **Move the positions of a coded cap** past a cap at `l` closing `m` letters. -/
def capMoveProgram : Program (VCode × (ℕ × ℕ)) VCode (prodBitEncoding VB NN) VB :=
  TreeFold.mapOutputs (TreeFold.someOf capPos)

/-- The move program computes the moved cap vertex. -/
theorem capMoveProgram_run (x : VCode) (l m : ℕ) : capMoveProgram.run (x, (l, m)) = moveC (capMove l m) x := by
  rw [capMoveProgram, TreeFold.mapOutputs_run]
  simp only [TreeFold.someOf_run, capPos_run, moveC]
  congr 3
  funext o
  cases o <;> rfl

local notation "CCI" => prodBitEncoding VL (prodBitEncoding NB DB)

/-- **The caps of a composition** as a program. -/
def compCapsProgram : Program (List VCode × (ℕ × Desc)) (List VCode) CCI VL := by
  let caps : Program (List VCode × (ℕ × Desc)) (List VCode) CCI VL := projectFirst VL _
  let c : Program (List VCode × (ℕ × Desc)) ℕ CCI NB := (projectFirst NB DB).comp (projectSecond VL _)
  let d : Program (List VCode × (ℕ × Desc)) Desc CCI DB := (projectSecond NB DB).comp (projectSecond VL _)
  let tag := (projectFirst NB NL).comp d
  let dl := (projectSecond NB NL).comp d
  let l := TreeFold.dAt 0 dl
  let k := TreeFold.dAt 1 dl
  let m := (lengthFramedList NB).comp ((TreeFold.lettersProgram (asFold T)).comp k)
  let labs := listFixedPrograms CCI NB [c, TreeFold.dAt 2 dl, TreeFold.dAt 3 dl, TreeFold.dAt 4 dl,
    TreeFold.dAt 6 dl, TreeFold.dAt 5 dl]
  let fresh := (TreeFold.freshProgram (asFold T)).comp (k.fanout (labs.fanout l))
  let moved := (mapFramedList capMoveProgram).comp ((attachRetainedToFramedList VB NN).comp
    (caps.fanout (l.fanout m)))
  let res := (consFramedList VB).comp (fresh.fanout moved)
  exact (selectByBool VL).comp ((equal.comp (tag.fanout (constant CCI NB 7))).fanout (res.fanout (constant CCI VL [])))

/-- The composition program computes the composed caps. -/
theorem compCapsProgram_run (caps : List VCode) (c : ℕ) (d : Desc) :
    (compCapsProgram T).run (caps, (c, d)) = compCapsV T c d caps := by
  simp (config := { zetaDelta := true }) only [compCapsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.dAt_run, lengthFramedList_run, TreeFold.lettersProgram_run,
    listFixedPrograms_run, List.map_cons, List.map_nil, TreeFold.freshProgram_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, consFramedList_run, equal_run,
    constant_run, selectByBool_run, compCapsV, asFold_outLetters]
  by_cases h7 : d.1 = 7
  · simp only [h7, decide_true, ↓reduceIte]
    congr 1
    exact List.map_congr_left fun x _ => capMoveProgram_run x _ _
  · simp [h7]

local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- **One token of the stack reading of caps** as a program. -/
def capStepProgram : Program (List Entry × (ExprToken × List ℕ)) (List Entry) (prodBitEncoding StB TLB) StB := by
  let I := prodBitEncoding StB TLB
  let st : Program (List Entry × (ExprToken × List ℕ)) (List Entry) I StB := projectFirst StB TLB
  let tl : Program (List Entry × (ExprToken × List ℕ)) (ExprToken × List ℕ) I TLB := projectSecond StB TLB
  let tok := (projectFirst PB NL).comp tl
  let labs := (projectSecond PB NL).comp tl
  let tag := (projectFirst NB NL).comp tok
  let pl := (projectSecond NB NL).comp tok
  let c := TreeFold.dAt 0 labs
  let e0 := (selectFramedListGetD EnB (0, ([], (0, [])))).comp ((constant I NB 0).fanout st)
  let e1 := (selectFramedListGetD EnB (0, ([], (0, [])))).comp ((constant I NB 1).fanout st)
  let v0 := (projectFirst NB _).comp e0
  let v1 := (projectFirst NB _).comp e1
  let vs0 := (projectFirst VL DB).comp ((projectSecond NB _).comp e0)
  let d0 := (projectSecond VL DB).comp ((projectSecond NB _).comp e0)
  let d1 := (projectSecond VL DB).comp ((projectSecond NB _).comp e1)
  let rest := (dropVariableFramedList EnB).comp ((constant I NB 2).fanout st)
  let compE := v1.fanout (((compCapsProgram T).comp (vs0.fanout (c.fanout d1))).fanout (constant I DB (3, [])))
  let tensE := (add.comp (v1.fanout v0)).fanout ((constant I VL []).fanout
    (TreeFold.tensorDescProgram.comp (c.fanout (d1.fanout d0))))
  let k := TreeFold.dAt 0 pl
  let desc := TreeFold.leafDescProgram.comp tl
  let coupE := ((lengthFramedList NB).comp ((TreeFold.lettersProgram (asFold T)).comp k)).fanout
    ((constant I VL []).fanout desc)
  let idE := ((lengthFramedList NB).comp pl).fanout ((constant I VL []).fanout desc)
  let otherE := (constant I NB 1).fanout ((constant I VL []).fanout desc)
  let push := fun (e : Program (List Entry × (ExprToken × List ℕ)) Entry I EnB) =>
    (consFramedList EnB).comp (e.fanout st)
  let join := fun (e : Program (List Entry × (ExprToken × List ℕ)) Entry I EnB) =>
    (consFramedList EnB).comp (e.fanout rest)
  let is := fun v : ℕ => equal.comp (tag.fanout (constant I NB v))
  let sel := selectByBool StB
  exact sel.comp ((is 3).fanout ((join compE).fanout (sel.comp ((is 4).fanout ((join tensE).fanout
    (sel.comp ((is 0).fanout ((push coupE).fanout (sel.comp ((is 1).fanout ((push idE).fanout
      (push otherE))))))))))))

/-- The step program computes one step of the cap fold. -/
theorem capStepProgram_run (st : List Entry) (tok : ExprToken) (labs : List ℕ) :
    (capStepProgram T).run (st, (tok, labs)) = capStep T st (tok, labs) := by
  simp (config := { zetaDelta := true }) only [capStepProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.dAt_run, constant_run, selectFramedListGetD_run,
    dropVariableFramedList_run, compCapsProgram_run, TreeFold.tensorDescProgram_run, add_run,
    TreeFold.lettersProgram_run, lengthFramedList_run, TreeFold.leafDescProgram_run,
    consFramedList_run, equal_run, selectByBool_run, decide_eq_true_eq, asFold_outLetters]
  unfold capStep
  by_cases h3 : tok.1 = 3
  · simp [h3, List.getD_eq_getElem?_getD]
  · by_cases h4 : tok.1 = 4
    · simp [h4, List.getD_eq_getElem?_getD]
    · by_cases h0 : tok.1 = 0
      · simp [h0, List.getD_eq_getElem?_getD]
      · by_cases h1 : tok.1 = 1
        · simp [h1]
        · simp [h0, h1, h3, h4]

/-! ## The size envelope -/

/-- One step of the cap fold keeps the stack bounded. -/
theorem capStep_ok {M B : ℕ} (hT : TableBound (asFold T) M B) (h9 : 9 < 2 ^ B) (st : List Entry)
    (it : ExprToken × List ℕ) (hs : okS B st) (hi : OkI B it) : okS (B + 1) (capStep T st it) := by
  obtain ⟨he0, he1, hrest⟩ := TreeFold.stack_ok hs
  have hp : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  have hc : it.2.getD 0 0 < 2 ^ B := TreeFold.getD_lt it.2 hi.2.2.2 0
  have hM := hT.M_lt
  have hrest' : ∀ e ∈ st.drop 2, okE (B + 1) e := fun e he => TreeFold.okE_mono (by omega) (hrest e he)
  have hst' : ∀ e ∈ st, okE (B + 1) e := fun e he => TreeFold.okE_mono (by omega) (hs e he)
  have hleaf := TreeFold.okD_leafDesc h9 it.1 it.2 hi
  have hk := hT.out_len (it.1.2.getD 0 0)
  rw [asFold_outLetters] at hk
  unfold capStep
  split_ifs with h3 h4 h0 h1
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨by have := he1.1; omega, ?_, by simp; omega, by simp⟩
      have hd := he1.2.2
      have g := fun i => TreeFold.getD_lt _ hd.2 i
      have hm := hT.out_len ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)
      rw [asFold_outLetters] at hm
      unfold compCapsV
      split_ifs
      · intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨x', hx', rfl⟩
        · apply TreeFold.okV_freshC
          · have := g 1; omega
          · intro n hn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
            have := g 2; have := g 3; have := g 4; have := g 5; have := g 6
            rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · have := g 0; omega
        · apply TreeFold.okV_moveC (by omega) _ _ (he0.2.1 x' hx')
          intro q hq
          unfold capMove
          have := g 0
          split_ifs <;> omega
      · simp
    · exact hrest' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨by have := he0.1; have := he1.1; omega, by simp,
        TreeFold.okD_mono' (by omega) (TreeFold.okD_tensorDesc h9 _ hc _ _ he1.2.2 he0.2.2)⟩
    · exact hrest' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨by omega, by simp, TreeFold.okD_mono' (by omega) hleaf⟩
    · exact hst' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨by have := hi.2.2.1; omega, by simp, TreeFold.okD_mono' (by omega) hleaf⟩
    · exact hst' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨by omega, by simp, TreeFold.okD_mono' (by omega) hleaf⟩
    · exact hst' e he

/-- A bound on the count after one step of the cap fold. -/
theorem capStep_count {M B : ℕ} (hT : TableBound (asFold T) M B) (st : List Entry) (it : ExprToken × List ℕ) :
    cS (capStep T st it) ≤ cS st + oS st + 30 + 3 * M ∧ oS (capStep T st it) ≤ oS st + M := by
  obtain ⟨hp1, hp2⟩ := TreeFold.stack_parts st
  unfold capStep
  split_ifs with h3 h4 h0 h1
  · have hm := hT.out_len ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)
    rw [asFold_outLetters] at hm
    have hcount : ((compCapsV T (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
          (st[0]?.getD (0, ([], (0, [])))).2.1).map cV).sum +
        (compCapsV T (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
          (st[0]?.getD (0, ([], (0, [])))).2.1).length ≤
        ((st[0]?.getD (0, ([], (0, [])))).2.1.map cV).sum + (st[0]?.getD (0, ([], (0, [])))).2.1.length + 9 + 3 * M ∧
      oV (compCapsV T (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
          (st[0]?.getD (0, ([], (0, [])))).2.1) ≤ oV (st[0]?.getD (0, ([], (0, [])))).2.1 + M := by
      unfold compCapsV
      split_ifs
      · have h1 := TreeFold.sum_cV_move (capMove ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 0 0)
          (T.inLetters ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)).length) (st[0]?.getD (0, ([], (0, [])))).2.1
        have h2 := TreeFold.oV_move (capMove ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 0 0)
          (T.inLetters ((st[1]?.getD (0, ([], (0, [])))).2.2.2.getD 1 0)).length) (st[0]?.getD (0, ([], (0, [])))).2.1
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map, TreeFold.cV_freshC,
          List.length_nil] at h1 ⊢
        unfold oV at h2 ⊢
        simp only [List.map_cons, List.sum_cons, TreeFold.length_freshC] at h2 ⊢
        constructor <;> omega
      · simp [oV]
    obtain ⟨hc1, hc2⟩ := hcount
    simp only [cS, oS, List.map_cons, List.sum_cons, List.length_cons] at hp1 hp2 ⊢
    simp only [cE, cD, List.length_nil] at hp1 ⊢
    unfold oV at hc1 hc2 hp2
    constructor <;> omega
  · simp only [cS, oS, List.map_cons, List.sum_cons, List.length_cons] at hp1 hp2 ⊢
    have h3 := TreeFold.cD_tensorDesc (it.2.getD 0 0) (st[1]?.getD (0, ([], (0, [])))).2.2
      (st[0]?.getD (0, ([], (0, [])))).2.2
    simp only [cE, List.map_nil, List.sum_nil, List.length_nil] at hp1 ⊢
    unfold cD at h3 hp1 ⊢
    constructor <;> omega
  · rw [TreeFold.cS_cons, TreeFold.oS_cons]
    have := TreeFold.cD_leafDesc it.1 it.2
    simp only [cE, List.map_nil, List.sum_nil, List.length_nil, oV]
    constructor <;> omega
  · rw [TreeFold.cS_cons, TreeFold.oS_cons]
    have := TreeFold.cD_leafDesc it.1 it.2
    simp only [cE, List.map_nil, List.sum_nil, List.length_nil, oV]
    constructor <;> omega
  · rw [TreeFold.cS_cons, TreeFold.oS_cons]
    have := TreeFold.cD_leafDesc it.1 it.2
    simp only [cE, List.map_nil, List.sum_nil, List.length_nil, oV]
    constructor <;> omega

/-- Bounds on the stack along the cap fold. -/
theorem capFold_bounds {M : ℕ} : ∀ (cs : List (ExprToken × List ℕ)) (st : List Entry) (B : ℕ),
    TableBound (asFold T) M B → 9 < 2 ^ B → okS B st → (∀ it ∈ cs, OkI B it) →
      okS (B + cs.length) (cs.foldl (capStep T) st) ∧
      oS (cs.foldl (capStep T) st) ≤ oS st + M * cs.length ∧
      cS (cs.foldl (capStep T) st) ≤ cS st + cs.length * (oS st + M * cs.length + 30 + 3 * M)
  | [], st, B, _, _, hs, _ => by simpa using hs
  | it :: cs, st, B, hT, h9, hs, hi => by
    have hok := capStep_ok T hT h9 st it hs (hi it (by simp))
    obtain ⟨hc, ho⟩ := capStep_count T hT st it
    have hp : 2 ^ B ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨r1, r2, r3⟩ := capFold_bounds cs (capStep T st it) (B + 1) (TreeFold.TableBound.mono hT (by omega)) (by omega) hok
      (fun it' hit => TreeFold.okI_mono (by omega) (hi it' (by simp [hit])))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [show B + (cs.length + 1) = B + 1 + cs.length by ring]; exact r1, by nlinarith, ?_⟩
    have : cs.length * (oS (capStep T st it) + M * cs.length + 30 + 3 * M) ≤
        cs.length * (oS st + M * (cs.length + 1) + 30 + 3 * M) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith


/-- The intermediate states of the cap fold are bounded. -/
theorem capStep_prefixBound {M tb : ℕ} (hT : TableBound (asFold T) M tb) :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound StB TLB
      (fun p => capStep T p.1 p.2) (monomialMajorant (128 * (32 + 4 * M) * (tb + 8)) 3) := by
  intro st entries consumed remaining hsplit
  change BitEncoding.size StB (consumed.foldl (capStep T) st) ≤ _
  subst hsplit
  set X := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding StB TLB).size (st, consumed ++ remaining)
  have hX : X = 2 * BitEncoding.size StB st + 1 + (listBitEncoding TLB).size (consumed ++ remaining) :=
    prodBitEncoding_size _ _ _
  set E := (listBitEncoding TLB).size (consumed ++ remaining)
  set B := max (BitEncoding.size StB st) (max E (max tb 4))
  have hB4 : 4 ≤ B := by omega
  have h9 : 9 < 2 ^ B := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hB4)
  obtain ⟨-, -, hc⟩ := capFold_bounds T consumed st B (TreeFold.TableBound.mono hT (by omega)) h9
    (TreeFold.okS_mono (by omega) (TreeFold.okS_size st))
    (fun it hit => TreeFold.okI_mono (by omega) (TreeFold.okI_size (List.mem_append_left remaining hit)))
  obtain ⟨hok, -, -⟩ := capFold_bounds T consumed st B (TreeFold.TableBound.mono hT (by omega)) h9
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
  have hcf : cS (consumed.foldl (capStep T) st) ≤ (32 + 4 * M) * x ^ 2 := by
    have h1 : consumed.length * (oS st + M * consumed.length + 30 + 3 * M) ≤ x * (x + M * x + 30 + 3 * M) :=
      Nat.mul_le_mul htx (by have := Nat.mul_le_mul_left M htx; omega)
    have h3 : x ≤ x ^ 2 := by nlinarith
    have h4 : M * x ≤ M * x ^ 2 := Nat.mul_le_mul_left M h3
    have h2 : x * (x + M * x + 30 + 3 * M) ≤ (31 + 4 * M) * x ^ 2 := by nlinarith
    nlinarith
  calc BitEncoding.size StB (consumed.foldl (capStep T) st)
      ≤ 128 * cS (consumed.foldl (capStep T) st) * (B + consumed.length + 2) := hsz
    _ ≤ 128 * ((32 + 4 * M) * x ^ 2) * ((tb + 8) * x) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hcf) hBx
    _ = 128 * (32 + 4 * M) * (tb + 8) * x ^ 3 := by ring


/-- The cap step as a fold with its size envelope. -/
def capFoldProgram {M tb : ℕ} (hT : TableBound (asFold T) M tb) :
    Program (List Entry × List (ExprToken × List ℕ)) (List Entry)
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding StB TLB) StB :=
  threadedListFold StB TLB (capStepProgram T) (128 * (32 + 4 * M) * (tb + 8)) 3 (by
    have h : (capStepProgram T).run = fun p => capStep T p.1 p.2 := funext fun p => by
      rcases p with ⟨st, tok, labs⟩
      exact capStepProgram_run T st tok labs
    rw [h]
    exact capStep_prefixBound T hT)

/-- The cap fold program computes the fold. -/
theorem capFoldProgram_run {M tb : ℕ} (hT : TableBound (asFold T) M tb) (st : List Entry)
    (items : List (ExprToken × List ℕ)) : (capFoldProgram T hT).run (st, items) = items.foldl (capStep T) st := by
  unfold capFoldProgram
  rw [threadedListFold_run]
  induction items generalizing st with
  | nil => rfl
  | cons it items ih =>
    rw [List.foldl_cons, ← ih]
    rcases it with ⟨tok, labs⟩
    change SymPlGH.Complexity.TM2ThreadedListFold.foldWords _ ((capStepProgram T).run (st, (tok, labs)), items) = _
    rw [capStepProgram_run]

/-- **The caps of a cap system** from its token word and its label word. -/
def capVerticesProgram {M tb : ℕ} (hT : TableBound (asFold T) M tb) :
    Program (List ExprToken × List ℕ) (List VCode) (prodBitEncoding (listBitEncoding TKB) NL) VL := by
  let I := prodBitEncoding (listBitEncoding TKB) NL
  let toks : Program (List ExprToken × List ℕ) (List ExprToken) I (listBitEncoding TKB) :=
    projectFirst (listBitEncoding TKB) NL
  let labs := PostfixProgram.postLabelsProgram
  let items := (zipFramedListsWithDefault TKB NL []).comp (toks.fanout labs)
  let st := (capFoldProgram T hT).comp ((constant I StB []).fanout items)
  let top := (selectFramedListGetD EnB (0, ([], (0, [])))).comp ((constant I NB 0).fanout st)
  exact (projectFirst VL DB).comp ((projectSecond NB (prodBitEncoding VL DB)).comp top)

/-- **The cap program computes the caps** (`capVertices` on the positions of the word), coded as
vertices whose outputs are the positions. -/
theorem capVerticesProgram_run {M tb : ℕ} (hT : TableBound (asFold T) M tb) {n : ℕ} {S : CouponSignature n}
    {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (hin : ∀ k : Fin S.coupons, T.inLetters k.val = (S.input k).map Fin.val)
    {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) :
    (capVerticesProgram T hT).run (c.tokens, (Expr.encode code hr c ℓ).map Fin.val) =
      (capVertices c ℓ (List.range w.length)).map (toV ∘ codeC code) := by
  have hlen := (Expr.prefix_align code hr c ℓ 0).2.2.1
  simp (config := { zetaDelta := true }) only [capVerticesProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, selectFramedListGetD_run]
  rw [PostfixProgram.postLabelsProgram_run code hr c ℓ,
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hlen.symm, capFoldProgram_run,
    foldl_capStep T code hr hin c ℓ [], ← List.map_map, ← capRel_eq T code hr hin hc ℓ]
  rfl

end CapFold

end SymPlGH.Evaluation.Odd.Record
