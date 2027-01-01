module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBandP

/-!
# The change of lift of a crossing as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The permutations of the prefixes of the words of a leaf (`leafPre`) are a program on its tokens and the context of the
word program (`leafPreP`, `leafPreP_run`): the coupons by a fixed table (`cPre_rows`), the ports by `ppreP`, the
letters of a selection by one pass. So is the change of lift of a crossing (`crossValC`; `crossValP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run leP leP_run ltP ltP_run subP subP_run
  addP addP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run wordLens)

section CrossP

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The permutations of the prefixes of the input (or output) of every coupon. -/
def cRows (isOut : Bool) : List (List H) :=
  List.ofFn fun k : Fin R₀.signature.coupons =>
    let w := if isOut then R₀.signature.output k else R₀.signature.input k
    (List.range (w.length + 1)).map fun j => wordPerm T.σ (w.take j)

/-- The permutations of the inputs (or outputs) of the coupons. -/
def cFull (isOut : Bool) : List H :=
  List.ofFn fun k : Fin R₀.signature.coupons =>
    wordPerm T.σ (if isOut then R₀.signature.output k else R₀.signature.input k)

theorem cRows_getD (w : List (Fin R₀.letters)) (j : ℕ) :
    wordPerm T.σ (w.take j) = (((List.range (w.length + 1)).map fun j => wordPerm T.σ (w.take j)).getD j
      (wordPerm T.σ w)) := by
  by_cases hj : j < w.length + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.take_of_length_le (by omega)]

theorem cPre_rows (isOut : Bool) (k j : ℕ) :
    cPre T isOut k j = ((cRows T isOut).getD k []).getD j ((cFull T isOut).getD k 1) := by
  unfold cPre cRows cFull
  rw [getD_ofFn_eq, getD_ofFn_eq]
  split_ifs <;> first | exact cRows_getD T _ j | simp

/-- The permutation of the letters of a list of letter tokens, by one pass. -/
def ltpStep (acc : H) (t : CToken) : H := (List.ofFn T.σ).getD t.2.1 1 * acc

theorem foldl_ltpStep : ∀ (l : List CToken) (acc : H), l.foldl (ltpStep T) acc = letterToksPerm T l * acc
  | [], acc => by simp [letterToksPerm]
  | t :: l, acc => by
      rw [List.foldl_cons, foldl_ltpStep l, letterToksPerm, ltpStep, mul_assoc]

/-- The length of the output of a leaf, from its tokens and the lengths of the words. -/
def outLenOfToksL (lens : List ℕ) (ts : List CToken) : ℕ :=
  let t := ts.headD noTokV
  if t.1 = 0 then (List.ofFn fun k : Fin R₀.signature.coupons => (R₀.signature.output k).length).getD t.2.1 0
  else if t.1 = 1 then 1
  else if t.1 = 2 then lens.getD t.2.2.2.1 0
  else if t.1 = 3 then lens.getD t.2.2.1.1 0
  else if t.1 = 4 then lens.getD t.2.2.1.1 0 + lens.getD t.2.2.1.1 0
  else if t.1 = 6 then ts.length - 1
  else 0

theorem outLenOfToksL_eq (ws : WordProgram) (ts : List CToken) :
    outLenOfToksL (R₀ := R₀) (wordLens ws) ts = outLenOfToks (R₀ := R₀) ws ts := by
  unfold outLenOfToksL outLenOfToks
  match ts with
  | [] => simp
  | (t1, a, s, u) :: rest =>
      simp only [List.headD_cons, List.length_cons, Nat.add_sub_cancel, lenPortV]
      rcases t1 with _ | _ | _ | _ | _ | _ | _ | t1
      · by_cases h : a < R₀.signature.coupons <;> simp [getD_ofFn_eq, h]
      all_goals simp

/-- **The permutation of a prefix of the words of a leaf**, from the lengths of the words. -/
def leafPreL (ws : WordProgram) (lens : List ℕ) (isOut : Bool) (ts : List CToken) (j : ℕ) : H :=
  let t := ts.headD noTokV
  let q := t.2.2.1
  let qf : ℕ × Bool := (q.1, !q.2)
  let cat (p p' : ℕ × Bool) : H :=
    if j ≤ lens.getD p.1 0 then ppre T X ws p.1 p.2 j
    else ppre T X ws p'.1 p'.2 (j - lens.getD p.1 0) * ppre T X ws p.1 p.2 (lens.getD p.1 0)
  if t.1 = 0 then ((cRows T isOut).getD t.2.1 []).getD j ((cFull T isOut).getD t.2.1 1)
  else if t.1 = 1 then (if j = 0 then 1 else (List.ofFn T.σ).getD t.2.1 1)
  else if t.1 = 2 then (if isOut then ppre T X ws t.2.2.2.1 t.2.2.2.2 j else ppre T X ws q.1 q.2 j)
  else if t.1 = 3 then ppre T X ws q.1 q.2 j
  else if t.1 = 4 then (if isOut then cat q qf else 1)
  else if t.1 = 5 then (if isOut then 1 else cat qf q)
  else if t.1 = 6 then ((ts.drop 1).take j).foldl (ltpStep T) 1
  else 1

theorem leafPreL_eq (ws : WordProgram) (isOut : Bool) (ts : List CToken) (j : ℕ) :
    leafPreL T X ws (wordLens ws) isOut ts j = leafPre T X ws isOut ts j := by
  unfold leafPreL leafPre
  match ts with
  | [] => simp
  | (t1, a, s, u) :: rest =>
      simp only [List.headD_cons, List.drop_one, List.tail_cons, foldl_ltpStep, mul_one, catPre, lenPortV,
        cPre_rows]
      rcases t1 with _ | _ | _ | _ | _ | _ | _ | t1 <;> simp

/-! ## The programs -/

local notation "LI" => prodBitEncoding (prodBitEncoding (prodBitEncoding BB TB) NB) (ppCtxB H)
local notation "LIn" => ((Bool × List CToken) × ℕ) × PCtxV H

theorem getD_eq_iteV {α : Type} (l : List α) (j : ℕ) (dflt : α) : l.getD j dflt = if j < l.length then l.getD j dflt else dflt := by
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

/-- One step of the pass over the letters of a selection, as a program. -/
def ltpStepP : Program (H × CToken) H (prodBitEncoding (liftBits H) ctokenBits) (liftBits H) :=
  mulHProgram.comp ((getDP ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    (constant _ (listBitEncoding (liftBits H)) (List.ofFn T.σ)) 1).fanout (projectFirst _ _))

theorem ltpStepP_run (acc : H) (t : CToken) : (ltpStepP T).run (acc, t) = ltpStep T acc t := by
  simp [ltpStepP, ltpStep]

theorem ltpStepP_size (acc : H) (t : CToken) :
    (liftBits H).size ((ltpStepP T).run (acc, t)) ≤
      (liftBits H).size acc + 0 * ctokenBits.size t + finBitEncodingUniformBound (Fintype.card H) := by
  have : (liftBits H).size ((ltpStepP T).run (acc, t)) ≤ finBitEncodingUniformBound (Fintype.card H) :=
    finTypeBits_size_le H _
  omega

/-- **The permutation of a prefix of the words of a leaf**, as a program on the orientation, the tokens, the length
of the prefix and the context of the word program. -/
def leafPreP : Program LIn H LI (liftBits H) :=
  let isOut : Program LIn Bool LI BB := (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let ts : Program LIn (List CToken) LI TB := (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let j : Program LIn ℕ LI NB := (projectSecond _ _).comp (projectFirst _ _)
  let cx : Program LIn (PCtxV H) LI (ppCtxB H) := projectSecond _ _
  let lens : Program LIn (List ℕ) LI (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp cx)
  let t : Program LIn CToken LI ctokenBits := getDP (natProgram 0) ts noTokV
  let tag : Program LIn ℕ LI NB := (projectFirst _ _).comp t
  let a : Program LIn ℕ LI NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  let q : Program LIn (ℕ × Bool) LI PB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let qt : Program LIn (ℕ × Bool) LI PB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let qf : Program LIn (ℕ × Bool) LI PB := ((projectFirst _ _).comp q).fanout
    ((ofFiniteDomain BB BB not).comp ((projectSecond _ _).comp q))
  let pp (qq : Program LIn (ℕ × Bool) LI PB) (jj : Program LIn ℕ LI NB) : Program LIn H LI (liftBits H) :=
    (ppreP T X letterP letter_run).comp ((qq.fanout jj).fanout cx)
  let mul (x y : Program LIn H LI (liftBits H)) : Program LIn H LI (liftBits H) := mulHProgram.comp (x.fanout y)
  let lp (p : Program LIn (ℕ × Bool) LI PB) : Program LIn ℕ LI NB := getDP ((projectFirst _ _).comp p) lens 0
  let cat (p p' : Program LIn (ℕ × Bool) LI PB) : Program LIn H LI (liftBits H) :=
    ifProgram (leP j (lp p)) (pp p j) (mul (pp p' (subP j (lp p))) (pp p (lp p)))
  let one : Program LIn H LI (liftBits H) := constant _ _ 1
  let row : Program LIn (List H) LI (listBitEncoding (liftBits H)) :=
    ifProgram isOut (getDP a (constant _ (listBitEncoding (listBitEncoding (liftBits H))) (cRows T true)) [])
      (getDP a (constant _ (listBitEncoding (listBitEncoding (liftBits H))) (cRows T false)) [])
  let full : Program LIn H LI (liftBits H) :=
    ifProgram isOut (getDP a (constant _ (listBitEncoding (liftBits H)) (cFull T true)) 1)
      (getDP a (constant _ (listBitEncoding (liftBits H)) (cFull T false)) 1)
  let c0 : Program LIn H LI (liftBits H) := ifProgram (ltP j (lengthProgram row)) (getDP j row 1) full
  let c1 : Program LIn H LI (liftBits H) :=
    ifProgram (isNatProgram j 0) one (getDP a (constant _ (listBitEncoding (liftBits H)) (List.ofFn T.σ)) 1)
  let c6 : Program LIn H LI (liftBits H) :=
    (linFold (liftBits H) ctokenBits (ltpStepP T) 0 _ (ltpStepP_size T)).comp
      (one.fanout (takeP j (dropP (natProgram 1) ts)))
  ifProgram (isNatProgram tag 0) c0 (ifProgram (isNatProgram tag 1) c1 (ifProgram (isNatProgram tag 2) (ifProgram isOut (pp qt j) (pp q j))
    (ifProgram (isNatProgram tag 3) (pp q j) (ifProgram (isNatProgram tag 4) (ifProgram isOut (cat q qf) one)
      (ifProgram (isNatProgram tag 5) (ifProgram isOut one (cat qf q)) (ifProgram (isNatProgram tag 6) c6 one))))))

theorem leafPreP_run (ws : WordProgram) (isOut : Bool) (ts : List CToken) (j : ℕ) :
    (leafPreP T X letterP letter_run).run (((isOut, ts), j), (ws, (wordLens ws, wordPermTable T X ws))) =
      leafPre T X ws isOut ts j := by
  rw [← leafPreL_eq]
  simp only [leafPreP, ifProgram_run, isNatProgram_run, ltP_run, leP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, constant_run, natProgram_run, subP_run, lengthProgram_run, takeP_run, dropP_run,
    mulHProgram_run, linFold_run, ltpStepP_run, ppreP_run T X ws letterP letter_run, leafPreL]
  have hrow : ∀ (l : List H) (dflt : H), (if j < l.length then l.getD j 1 else dflt) = l.getD j dflt := by
    intro l dflt
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
    · rw [List.getD_eq_default _ _ (by omega)]
  have hrow' : ∀ (l : List H) (dflt : H), (if j < l.length then l[j]?.getD 1 else dflt) = l[j]?.getD dflt := by
    intro l dflt
    split_ifs with h
    · simp [List.getElem?_eq_getElem h]
    · simp [List.getElem?_eq_none (by omega : l.length ≤ j)]
  rw [List.headD_eq_getD]
  generalize ts.getD 0 noTokV = t
  obtain ⟨tg, a, q, qt⟩ := t
  by_cases h0 : tg = 0
  · subst h0; cases isOut <;> simp [hrow']
  · by_cases h1 : tg = 1
    · subst h1; by_cases hj : j = 0 <;> simp [hj]
    · by_cases h2 : tg = 2
      · subst h2; cases isOut <;> simp
      · by_cases h3 : tg = 3
        · subst h3; simp
        · by_cases h4 : tg = 4
          · subst h4; cases isOut <;> simp
          · by_cases h5 : tg = 5
            · subst h5; cases isOut <;> simp
            · by_cases h6 : tg = 6
              · subst h6; simp
              · simp [h0, h1, h2, h3, h4, h5, h6]

end CrossP

end SymPlGH.Paper.Section14Record
