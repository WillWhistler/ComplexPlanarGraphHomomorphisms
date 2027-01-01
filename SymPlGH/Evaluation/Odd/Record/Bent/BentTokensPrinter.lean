module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTokensSize

/-!
# The token word of the bent record as a program

Lemma 15.18 (the record is printed in polynomial time),
Lemmas 15.18 and 15.23.

The caps of the pairs of a gapped word are printed in closed form: for every pair the gap step of
its cap, the token word of the cap system, and one composition token per pair (`closeTokensN_eq`,
`pairTokensN_eq`). With the stack reading of the tree tokens (`bentFoldProgram`), this prints the
token word of the bent record from the token word of the record (`bentTokensProgram_run`,
`exists_bentTokensProgram`). The tables of the bending maps exist for every bend signature
(`exists_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace BentFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open Bend

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "GP" => prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding
local notation "GE" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
local notation "GF" => prodBitEncoding (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  natBitEncoding)) (listBitEncoding natBitEncoding)
local notation "EB" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding)
local notation "SB" => listBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding
  natBitEncoding (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding))

variable (X : BTables)

/-! ## The caps of the pairs in closed form -/

/-- The gap steps of the caps of the pairs `ps` after `pre`, before `post`. -/
def closeHeadsN (pre ps post : List ℕ) : List ExprToken :=
  (List.range ps.length).flatMap fun j =>
    gapStepN pre (0, [X.capN (ps.getD j 0)]) (pairsWordN X (ps.drop (j + 1)) ++ post)

/-- The heads of closing a gap with first pair letter `p`. -/
theorem closeHeadsN_cons (pre : List ℕ) (p : ℕ) (ps post : List ℕ) :
    closeHeadsN X pre (p :: ps) post =
      gapStepN pre (0, [X.capN p]) (pairsWordN X ps ++ post) ++ closeHeadsN X pre ps post := by
  simp only [closeHeadsN, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  rfl

/-- **The caps of a gap in closed form.** -/
theorem closeTokensN_eq (pre : List ℕ) : ∀ (ps post : List ℕ) (ks : List ExprToken),
    closeTokensN X pre ps post ks = closeHeadsN X pre ps post ++ ks ++ List.replicate ps.length (3, [])
  | [], _, ks => by simp [closeTokensN, closeHeadsN]
  | p :: ps, post, ks => by
    rw [closeTokensN, closeTokensN_eq pre ps post ks, closeHeadsN_cons, List.length_cons,
      List.replicate_succ']
    simp

/-- The gap steps of the caps of all pairs of a gapped word. -/
def pairHeadsN (pre : List ℕ) (G : Gaps) (fin : List ℕ) : List ExprToken :=
  (List.range G.length).flatMap fun i =>
    closeHeadsN X (pre ++ (G.take i).map Prod.snd) (G.getD i ([], 0)).1
      ([(G.getD i ([], 0)).2] ++ gapWordN X (G.drop (i + 1)) fin)

/-- The pair heads of a gap list headed by `(ps, x)`. -/
theorem pairHeadsN_cons (pre : List ℕ) (ps : List ℕ) (x : ℕ) (G : Gaps) (fin : List ℕ) :
    pairHeadsN X pre ((ps, x) :: G) fin =
      closeHeadsN X pre ps ([x] ++ gapWordN X G fin) ++ pairHeadsN X (pre ++ [x]) G fin := by
  simp only [pairHeadsN, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp [List.getD_eq_getElem?_getD, List.take_succ_cons, List.append_assoc]

/-- The composition tokens of the caps of all pairs. -/
def pairThrees (G : Gaps) (fin : List ℕ) : List ExprToken :=
  (G.flatMap fun e => e.1.map fun _ => ((3, []) : ExprToken)) ++ fin.map fun _ => ((3, []) : ExprToken)

/-- The list of three-tokens has one entry for each pair letter and final letter. -/
theorem pairThrees_eq (G : Gaps) (fin : List ℕ) :
    pairThrees G fin = List.replicate ((G.map fun e => e.1.length).sum + fin.length) (3, []) := by
  induction G with
  | nil => simp [pairThrees, List.map_const']
  | cons e G ih =>
    simp only [pairThrees, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.append_assoc, ih, show e.1.length + (G.map fun e => e.1.length).sum + fin.length =
      e.1.length + ((G.map fun e => e.1.length).sum + fin.length) by ring, List.replicate_add]
    simp [List.map_const']

/-- **The caps of the pairs in closed form.** -/
theorem pairTokensN_eq : ∀ (pre : List ℕ) (G : Gaps) (fin : List ℕ) (ks : List ExprToken),
    pairTokensN X pre G fin ks =
      pairHeadsN X pre G fin ++ closeHeadsN X (pre ++ G.map Prod.snd) fin [] ++ ks ++ pairThrees G fin
  | pre, [], fin, ks => by
    simp [pairTokensN, pairHeadsN, closeTokensN_eq, pairThrees, List.map_const']
  | pre, (ps, x) :: G, fin, ks => by
    rw [pairTokensN, closeTokensN_eq, pairTokensN_eq (pre ++ [x]) G fin ks, pairHeadsN_cons]
    rw [pairThrees_eq, pairThrees_eq]
    simp only [List.map_cons, List.sum_cons, List.append_assoc, List.cons_append]
    rw [show ps.length + (G.map fun e => e.1.length).sum + fin.length =
      ((G.map fun e => e.1.length).sum + fin.length) + ps.length by ring, List.replicate_add]
    simp

/-! ## Programs -/

local notation "CHI" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))

/-- **The gap steps of the caps of a gap** as a program. -/
def closeHeadsProgram : Program (List ℕ × (List ℕ × List ℕ)) (List ExprToken) CHI TL := by
  let I := prodBitEncoding NB CHI
  let j : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) ℕ I NB := projectFirst NB CHI
  let pre : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL := (projectFirst NL _).comp (projectSecond NB CHI)
  let ps : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectFirst NL NL).comp ((projectSecond NL _).comp (projectSecond NB CHI))
  let post : Program (ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectSecond NL NL).comp ((projectSecond NL _).comp (projectSecond NB CHI))
  let p := (selectFramedListGetD NB 0).comp (j.fanout ps)
  let mid := (constant I NB 0).fanout ((singletonFramedList NB).comp ((natTable X.capT).comp p))
  let rest := (dropVariableFramedList NB).comp ((add.comp (j.fanout (constant I NB 1))).fanout ps)
  let r := (appendFramedList NB).comp (((pairsWordProgram X).comp rest).fanout post)
  let entry := gapStepProgram.comp (pre.fanout (mid.fanout r))
  let idx : Program (List ℕ × (List ℕ × List ℕ)) (List ℕ) CHI NL :=
    (framedPrefixRange NB).comp (((lengthFramedList NB).comp ((projectFirst NL NL).comp (projectSecond NL _))).fanout
      ((projectFirst NL NL).comp (projectSecond NL _)))
  exact (flattenFramedList TKB).comp ((mapFramedList entry).comp
    ((attachRetainedToFramedList NB CHI).comp (idx.fanout (Program.identity CHI))))

/-- The close-heads program computes the heads of closing a gap. -/
theorem closeHeadsProgram_run (pre ps post : List ℕ) :
    (closeHeadsProgram X).run (pre, (ps, post)) = closeHeadsN X pre ps post := by
  simp (config := { zetaDelta := true }) only [closeHeadsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run, framedPrefixRange_run, min_self,
    Program.identity_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map, closeHeadsN, List.flatMap_def]
  congr 1

local notation "PHI" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding))
  (listBitEncoding natBitEncoding))

/-- **The gap steps of the caps of all pairs** as a program. -/
def pairHeadsProgram : Program (List ℕ × (Gaps × List ℕ)) (List ExprToken) PHI TL := by
  let I := prodBitEncoding NB PHI
  let i : Program (ℕ × (List ℕ × (Gaps × List ℕ))) ℕ I NB := projectFirst NB PHI
  let pre : Program (ℕ × (List ℕ × (Gaps × List ℕ))) (List ℕ) I NL := (projectFirst NL GF).comp (projectSecond NB PHI)
  let G : Program (ℕ × (List ℕ × (Gaps × List ℕ))) Gaps I GE :=
    (projectFirst GE NL).comp ((projectSecond NL GF).comp (projectSecond NB PHI))
  let fin : Program (ℕ × (List ℕ × (Gaps × List ℕ))) (List ℕ) I NL :=
    (projectSecond GE NL).comp ((projectSecond NL GF).comp (projectSecond NB PHI))
  let e := (selectFramedListGetD GP ([], 0)).comp (i.fanout G)
  let pre' := (appendFramedList NB).comp (pre.fanout ((mapFramedList (projectSecond NL NB)).comp
    ((takeFramedList GP).comp (i.fanout G))))
  let rest := (dropVariableFramedList GP).comp ((add.comp (i.fanout (constant I NB 1))).fanout G)
  let post := (appendFramedList NB).comp (((singletonFramedList NB).comp ((projectSecond NL NB).comp e)).fanout
    ((gapWordProgram X).comp (rest.fanout fin)))
  let entry := (closeHeadsProgram X).comp (pre'.fanout (((projectFirst NL NB).comp e).fanout post))
  let idx : Program (List ℕ × (Gaps × List ℕ)) (List ℕ) PHI NL :=
    (framedPrefixRange GP).comp (((lengthFramedList GP).comp ((projectFirst GE NL).comp (projectSecond NL GF))).fanout
      ((projectFirst GE NL).comp (projectSecond NL GF)))
  exact (flattenFramedList TKB).comp ((mapFramedList entry).comp
    ((attachRetainedToFramedList NB PHI).comp (idx.fanout (Program.identity PHI))))

/-- The projection program computes the second component. -/
theorem projectSecond_run_snd : (projectSecond (listBitEncoding NB) NB).run = (Prod.snd : List ℕ × ℕ → ℕ) :=
  funext fun p => by simp

/-- The pair-heads program computes the pair heads. -/
theorem pairHeadsProgram_run (pre : List ℕ) (G : Gaps) (fin : List ℕ) :
    (pairHeadsProgram X).run (pre, (G, fin)) = pairHeadsN X pre G fin := by
  simp (config := { zetaDelta := true }) only [pairHeadsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run, framedPrefixRange_run, min_self,
    Program.identity_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map, pairHeadsN, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [selectFramedListGetD_run, add_run, closeHeadsProgram_run, takeFramedList_run, appendFramedList_run,
    List.getD_eq_getElem?_getD, projectSecond_run_snd]

/-- The pair-heads program computes the pair heads, on a packed gap list. -/
theorem pairHeadsProgram_run' (pre : List ℕ) (Gf : Gaps × List ℕ) :
    (pairHeadsProgram X).run (pre, Gf) = pairHeadsN X pre Gf.1 Gf.2 := by
  rcases Gf with ⟨G, fin⟩
  exact pairHeadsProgram_run X pre G fin

/-- **The composition tokens of the caps of all pairs** as a program. -/
def pairThreesProgram : Program (Gaps × List ℕ) (List ExprToken) GF TL :=
  (appendFramedList TKB).comp
    (((flattenFramedList TKB).comp ((mapFramedList ((mapFramedList (constant NB TKB (3, []))).comp
      (projectFirst NL NB))).comp (projectFirst GE NL))).fanout
      ((mapFramedList (constant NB TKB (3, []))).comp (projectSecond GE NL)))

/-- The three-tokens program computes the list of three-tokens. -/
theorem pairThreesProgram_run (Gf : Gaps × List ℕ) :
    pairThreesProgram.run Gf = pairThrees Gf.1 Gf.2 := by
  have hc : (constant NB TKB ((3, []) : ExprToken)).run = fun _ => ((3, []) : ExprToken) :=
    funext fun _ => constant_run _ _ _ _
  have hm : ((mapFramedList (constant NB TKB ((3, []) : ExprToken))).comp (projectFirst NL NB)).run =
      fun e : List ℕ × ℕ => e.1.map fun _ => ((3, []) : ExprToken) := funext fun e => by
    simp [hc]
  simp only [pairThreesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, flattenFramedList_run, mapFramedList_run, hm, hc, pairThrees, List.flatMap_def]

/-- The rename of a coupon token by the embedding table as a program. -/
def embTokProgram : Program ExprToken ExprToken TKB TKB := by
  let t : Program ExprToken ℕ TKB NB := projectFirst NB NL
  let l : Program ExprToken (List ℕ) TKB NL := projectSecond NB NL
  let k := (selectFramedListGetD NB 0).comp ((constant TKB NB 0).fanout l)
  let cond := andBoolProgram.comp ((equal.comp (t.fanout (constant TKB NB 0))).fanout
    (andBoolProgram.comp ((equal.comp (((lengthFramedList NB).comp l).fanout (constant TKB NB 1))).fanout
      (lessThan.comp (k.fanout (constant TKB NB X.coupons))))))
  let renamed := (constant TKB NB 0).fanout ((singletonFramedList NB).comp ((natTable X.embT).comp k))
  exact (selectByBool TKB).comp (cond.fanout (renamed.fanout (Program.identity TKB)))

/-- The embedding program computes the numeric embedding of a token. -/
theorem embTokProgram_run (tok : ExprToken) : (embTokProgram X).run tok = embTokN X tok := by
  rcases tok with ⟨t, l⟩
  simp (config := { zetaDelta := true }) only [embTokProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, constant_run, lengthFramedList_run,
    equal_run, lessThan_run, andBoolProgram_run, natTable_run, singletonFramedList_run, selectByBool_run,
    Program.identity_run]
  rcases l with _ | ⟨k, _ | ⟨k', l⟩⟩ <;> rcases t with _ | t <;> simp [embTokN, BTables.embN]

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-! ## The tables exist -/

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n}

/-- **The tables of the bending maps exist** for every bend signature. -/
theorem exists_reads (B : BendSignature S S' dual) : ∃ X : BTables, X.Reads B := by
  classical
  let bentOf : Fin S.coupons → ℕ := fun k =>
    if h : ∃ a, S.input k = [a] then (B.bent k h.choose h.choose_spec).val else 0
  refine ⟨⟨(List.finRange n).map fun a => (dual a).val, (List.finRange S.coupons).map fun k => (B.emb k).val,
    (List.finRange S.coupons).map bentOf, (List.finRange n).map fun a => (B.capOf a).val,
    (List.finRange S.coupons).map fun k => (S.output k).map Fin.val,
    (List.finRange S.coupons).map fun k => (S.input k).map Fin.val, S.coupons⟩, ?_⟩
  refine ⟨fun a => ?_, fun k => ?_, fun k a h => ?_, fun a => ?_, fun k => ?_, fun k => ?_, rfl⟩
  · simp [BTables.dualN, List.getD_eq_getElem?_getD]
  · simp [BTables.embN, List.getD_eq_getElem?_getD]
  · have hex : ∃ a, S.input k = [a] := ⟨a, h⟩
    have key : ∀ (b : Fin n) (hb : S.input k = [b]), (B.bent k b hb).val = (B.bent k a h).val := by
      intro b hb
      have : b = a := by rw [h] at hb; exact (List.cons.inj hb).1.symm
      subst this; rfl
    simp only [BTables.bentN, List.getD_eq_getElem?_getD, List.getElem?_map, bentOf]
    simp [key]
    exact fun hno => absurd h (hno a)
  · simp [BTables.capN, List.getD_eq_getElem?_getD]
  · simp [BTables.outN, List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD]

/-- **The bounds of the tables exist.** -/
theorem exists_bounds (X : BTables) : ∃ M tb, OutBound X M ∧ TBound X tb := by
  let V := (X.dualT ++ X.embT ++ X.bentT ++ X.outT.flatten ++ X.inT.flatten).sum + 9
  refine ⟨(X.outT.map List.length).sum, V, fun k => ?_, ?_⟩
  · unfold BTables.outN
    rw [List.getD_eq_getElem?_getD]
    cases h : X.outT[k]? with
    | none => simp
    | some l => exact List.le_sum_of_mem (List.mem_map.mpr ⟨l, List.mem_of_getElem? h, rfl⟩)
  · have hV : ∀ x ∈ X.dualT ++ X.embT ++ X.bentT ++ X.outT.flatten ++ X.inT.flatten, x < 2 ^ V :=
      fun x hx => lt_of_le_of_lt (List.le_sum_of_mem hx) (by
        calc _ < V := by omega
          _ < 2 ^ V := Nat.lt_two_pow_self)
    refine ⟨fun x hx => hV x (by simp [hx]), fun x hx => hV x (by simp [hx]), fun x hx => hV x (by simp [hx]),
      fun l hl x hx => hV x (by simp only [List.mem_append, List.mem_flatten]; left; right; exact ⟨l, hl, hx⟩),
      fun l hl x hx => hV x (by simp only [List.mem_append, List.mem_flatten]; right; exact ⟨l, hl, hx⟩), ?_⟩
    calc 9 ≤ V := by omega
      _ < 2 ^ V := Nat.lt_two_pow_self

end BentFold

end SymPlGH.Evaluation.Odd.Record
