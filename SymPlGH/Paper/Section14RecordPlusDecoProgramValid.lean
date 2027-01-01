module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeProg

/-!
# The tokens of a compressed expression are recognised in polynomial time

A list of tokens is the list of tokens of a compressed expression exactly when the stack parser reads it to one
expression (`CExpr.parse`); the parser is followed on the shapes of its stack alone, whether each entry is a
selection (`shapeStep`), and the expression read has the tokens read (`parse_tokens_eq`). `exprOfTokensProgram` prints the
expression of a list of tokens, a fixed expression where the list is the tokens of none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run isNatProgram isNatProgram_run ltP ltP_run leP leP_run)

variable {n : ℕ} {S : CouponSignature n}

/-- Whether an expression is a selection. -/
def cIsSel : CExpr S → Bool
  | .select _ => true
  | _ => false

/-- **A token in the form the tokens of expressions have**: the fields that the constructor does not read are
zero. -/
def canonTok (t : CToken) : Bool :=
  if t.1 = 0 ∨ t.1 = 1 then t.2.2.1 == (0, false) && t.2.2.2 == (0, false)
  else if t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then t.2.1 == 0 && t.2.2.2 == (0, false)
  else if t.1 = 6 ∨ t.1 = 8 ∨ t.1 = 9 then t.2.1 == 0 && t.2.2.1 == (0, false) && t.2.2.2 == (0, false)
  else if t.1 = 7 then t.2.2.1 == (0, false) && t.2.2.2 == (0, false)
  else true

/-- One step of the parser on tokens in canonical form. -/
def canonStep (st : List (CExpr S)) (t : CToken) : Option (List (CExpr S)) :=
  if canonTok t then CExpr.parseStep st t else none

/-- **The canonical parser**: exactly one expression must remain. -/
def canonParse (ts : List CToken) : Option (CExpr S) :=
  (ts.foldlM canonStep []).bind fun
    | [e] => some e
    | _ => none

/-- **One step of the parser on the shapes of its stack**: the tags that push an entry, the letters of a selection,
and the two composites, on tokens in canonical form. -/
def shapeStep (S : CouponSignature n) (st : Option (List Bool)) (t : CToken) : Option (List Bool) :=
  st.bind fun l =>
    if canonTok t = false then none
    else if t.1 = 0 then (if t.2.1 < S.coupons then some (false :: l) else none)
    else if t.1 = 1 then (if t.2.1 < n then some (false :: l) else none)
    else if t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then some (false :: l)
    else if t.1 = 6 then some (true :: l)
    else if t.1 = 7 then (if l.headD false ∧ t.2.1 < n then some l else none)
    else if t.1 = 8 ∨ t.1 = 9 then (if 2 ≤ l.length then some (false :: l.drop 2) else none)
    else none

theorem canonStep_shape (st : List (CExpr S)) (t : CToken) :
    (canonStep st t).map (List.map cIsSel) = shapeStep S (some (st.map cIsSel)) t := by
  obtain ⟨tag, a, p, q⟩ := t
  unfold canonStep shapeStep
  by_cases hc : canonTok (tag, a, p, q) = true
  · simp only [hc, ↓reduceIte, Option.bind_some, Bool.true_eq_false]
    rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | tag
    · by_cases h : a < S.coupons <;> simp [CExpr.parseStep, h, cIsSel]
    · by_cases h : a < n <;> simp [CExpr.parseStep, h, cIsSel]
    · simp [CExpr.parseStep, cIsSel]
    · simp [CExpr.parseStep, cIsSel]
    · simp [CExpr.parseStep, cIsSel]
    · simp [CExpr.parseStep, cIsSel]
    · simp [CExpr.parseStep, cIsSel]
    · rcases st with _ | ⟨x, st⟩
      · simp [CExpr.parseStep]
      · rcases x with _ | _ | _ | _ | _ | _ | ls | _ | _ <;> by_cases h : a < n <;>
          simp [CExpr.parseStep, h, cIsSel]
    · rcases st with _ | ⟨x, _ | ⟨y, st⟩⟩ <;> simp [CExpr.parseStep, cIsSel]
    · rcases st with _ | ⟨x, _ | ⟨y, st⟩⟩ <;> simp [CExpr.parseStep, cIsSel]
    · simp [CExpr.parseStep]
  · simp [hc]

theorem foldl_shapeStep_none (S : CouponSignature n) : ∀ ts : List CToken, ts.foldl (shapeStep S) none = none
  | [] => rfl
  | t :: ts => by rw [List.foldl_cons]; exact foldl_shapeStep_none S ts

theorem foldlM_canon_shape : ∀ (ts : List CToken) (st : List (CExpr S)),
    (ts.foldlM canonStep st).map (List.map cIsSel) = ts.foldl (shapeStep S) (some (st.map cIsSel))
  | [], st => rfl
  | t :: ts, st => by
      rw [List.foldlM_cons, List.foldl_cons, ← canonStep_shape]
      cases h : canonStep st t with
      | none => simp [foldl_shapeStep_none]
      | some st' => simpa using foldlM_canon_shape ts st'

theorem foldlM_canon_tokens : ∀ (ts : List CToken) (st st' : List (CExpr S)),
    ts.foldlM canonStep st = some st' → st'.reverse.flatMap CExpr.tokens = st.reverse.flatMap CExpr.tokens ++ ts
  | [], st, st', h => by simp at h; subst h; simp
  | t :: ts, st, st', h => by
      rw [List.foldlM_cons] at h
      cases hs : canonStep st t with
      | none => rw [hs] at h; simp at h
      | some st₁ =>
          rw [hs] at h
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          rw [foldlM_canon_tokens ts st₁ st' h]
          obtain ⟨tag, a, p, q⟩ := t
          unfold canonStep at hs
          by_cases hc : canonTok (tag, a, p, q) = true
          · simp only [hc, ↓reduceIte] at hs
            rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | tag
            · simp [canonTok] at hc
              obtain ⟨rfl, rfl⟩ := hc
              simp [CExpr.parseStep] at hs
              obtain ⟨h1, rfl⟩ := hs
              simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨rfl, rfl⟩ := hc
              simp [CExpr.parseStep] at hs
              obtain ⟨h1, rfl⟩ := hs
              simp [CExpr.tokens]
            · simp [CExpr.parseStep] at hs; subst hs; simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨rfl, rfl⟩ := hc
              simp [CExpr.parseStep] at hs; subst hs; simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨rfl, rfl⟩ := hc
              simp [CExpr.parseStep] at hs; subst hs; simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨rfl, rfl⟩ := hc
              simp [CExpr.parseStep] at hs; subst hs; simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
              simp [CExpr.parseStep] at hs; subst hs; simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨rfl, rfl⟩ := hc
              rcases st with _ | ⟨x, st⟩
              · simp [CExpr.parseStep] at hs
              · rcases x with _ | _ | _ | _ | _ | _ | ls | _ | _ <;> simp [CExpr.parseStep] at hs
                obtain ⟨h1, rfl⟩ := hs
                simp [CExpr.tokens, CExpr.letterTok]
            · simp [canonTok] at hc
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
              rcases st with _ | ⟨x, _ | ⟨y, st⟩⟩ <;> simp [CExpr.parseStep] at hs
              subst hs; simp [CExpr.tokens]
            · simp [canonTok] at hc
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
              rcases st with _ | ⟨x, _ | ⟨y, st⟩⟩ <;> simp [CExpr.parseStep] at hs
              subst hs; simp [CExpr.tokens]
            · simp [CExpr.parseStep] at hs
          · simp [hc] at hs

/-- A list of tokens is the list of tokens of an expression: the parser reads one expression. -/
def tokensValid (S : CouponSignature n) (ts : List CToken) : Bool :=
  (ts.foldl (shapeStep S) (some [])).map List.length == some 1

theorem canonParse_isSome_iff (ts : List CToken) : (canonParse (S := S) ts).isSome = tokensValid S ts := by
  have h := foldlM_canon_shape (S := S) ts []
  simp only [List.map_nil] at h
  unfold canonParse tokensValid
  rw [← h]
  cases ts.foldlM canonStep [] with
  | none => rfl
  | some st => rcases st with _ | ⟨e, _ | ⟨f, st⟩⟩ <;> simp

theorem canonParse_tokens_eq (ts : List CToken) (e : CExpr S) (h : canonParse ts = some e) : e.tokens = ts := by
  unfold canonParse at h
  cases hf : ts.foldlM canonStep [] with
  | none => rw [hf] at h; simp at h
  | some st =>
      rw [hf] at h
      rcases st with _ | ⟨e', _ | ⟨f, st⟩⟩ <;> simp at h
      subst h
      simpa using foldlM_canon_tokens ts [] [e'] hf

theorem tokens_canon : ∀ (e : CExpr S), ∀ t ∈ e.tokens, canonTok t = true
  | .occ k => by simp [CExpr.tokens, canonTok]
  | .read a => by simp [CExpr.tokens, canonTok]
  | .table l s u => by simp [CExpr.tokens, canonTok]
  | .identity w => by simp [CExpr.tokens, canonTok]
  | .cup w => by simp [CExpr.tokens, canonTok]
  | .cap w => by simp [CExpr.tokens, canonTok]
  | .select ls => by simp [CExpr.tokens, canonTok, CExpr.letterTok]
  | .comp f g => by
      intro t ht
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (h | h) | h
      · exact tokens_canon f t h
      · exact tokens_canon g t h
      · subst h; rfl
  | .tensor f g => by
      intro t ht
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (h | h) | h
      · exact tokens_canon f t h
      · exact tokens_canon g t h
      · subst h; rfl

theorem foldlM_canon_eq : ∀ (ts : List CToken) (st : List (CExpr S)), (∀ t ∈ ts, canonTok t = true) →
    ts.foldlM canonStep st = ts.foldlM CExpr.parseStep st
  | [], _, _ => rfl
  | t :: ts, st, h => by
      rw [List.foldlM_cons, List.foldlM_cons]
      have : canonStep st t = CExpr.parseStep st t := by simp [canonStep, h t (by simp)]
      rw [this]
      cases CExpr.parseStep st t with
      | none => rfl
      | some st' => exact foldlM_canon_eq ts st' fun x hx => h x (by simp [hx])

theorem canonParse_tokens (e : CExpr S) : canonParse e.tokens = some e := by
  unfold canonParse
  rw [foldlM_canon_eq _ _ (tokens_canon e)]
  exact CExpr.parse_tokens e

/-! ## The program -/

/-- The shapes of the stack. -/
abbrev ShB : BitEncoding (Option (List Bool)) := optionBitEncoding (listBitEncoding BB)

/-- **One step of the parser on the shapes**, as a program. -/
def shapeStepP (S : CouponSignature n) : Program (Option (List Bool) × CToken) (Option (List Bool))
    (prodBitEncoding ShB ctokenBits) ShB :=
  let I := prodBitEncoding (listBitEncoding BB) (prodBitEncoding ShB ctokenBits)
  let l : Program _ (List Bool) I (listBitEncoding BB) := entProgram _
  let tok := (projectSecond ShB ctokenBits).comp (projectSecond (listBitEncoding BB) _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp tok
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp tok)
  let push (b : Bool) : Program _ (Option (List Bool)) I ShB := (optionSome _).comp (consP (constant I BB b) l)
  let fail : Program _ (Option (List Bool)) I ShB := constant I ShB none
  let pp : Program _ (ℕ × Bool) I cportBits := (projectFirst cportBits cportBits).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let qq : Program _ (ℕ × Bool) I cportBits := (projectSecond cportBits cportBits).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let z (x : Program _ (ℕ × Bool) I cportBits) : Program _ Bool I BB :=
    SymPlGH.Record.Direct.CompileProg.portEq.comp (x.fanout (constant I cportBits (0, false)))
  let andB := SymPlGH.Record.Direct.CompileProg.andP (I := (List Bool × (Option (List Bool) × CToken))) (eI := I)
  let canon : Program _ Bool I BB :=
    ifProgram (isNatProgram tag 0) (andB (z pp) (z qq)) <| ifProgram (isNatProgram tag 1) (andB (z pp) (z qq)) <|
    ifProgram (isNatProgram tag 3) (andB (isNatProgram a 0) (z qq)) <| ifProgram (isNatProgram tag 4) (andB (isNatProgram a 0) (z qq)) <|
    ifProgram (isNatProgram tag 5) (andB (isNatProgram a 0) (z qq)) <|
    ifProgram (isNatProgram tag 6) (andB (isNatProgram a 0) (andB (z pp) (z qq))) <|
    ifProgram (isNatProgram tag 8) (andB (isNatProgram a 0) (andB (z pp) (z qq))) <|
    ifProgram (isNatProgram tag 9) (andB (isNatProgram a 0) (andB (z pp) (z qq))) <|
    ifProgram (isNatProgram tag 7) (andB (z pp) (z qq)) (constant I BB true)
  obindProgram (projectFirst ShB ctokenBits) []
    (ifProgram canon (
     ifProgram (isNatProgram tag 0) (ifProgram (ltP a (natProgram S.coupons)) (push false) fail) <|
     ifProgram (isNatProgram tag 1) (ifProgram (ltP a (natProgram n)) (push false) fail) <|
     ifProgram (isNatProgram tag 2) (push false) <| ifProgram (isNatProgram tag 3) (push false) <| ifProgram (isNatProgram tag 4) (push false) <|
     ifProgram (isNatProgram tag 5) (push false) <| ifProgram (isNatProgram tag 6) (push true) <|
     ifProgram (isNatProgram tag 7)
       (ifProgram (SymPlGH.Record.Direct.CompileProg.andP (getDP (natProgram 0) l false) (ltP a (natProgram n))) ((optionSome _).comp l)
         fail) <|
     ifProgram (isNatProgram tag 8) (ifProgram (leP (natProgram 2) (lengthProgram l))
       ((optionSome _).comp (consP (constant I BB false) (dropP (natProgram 2) l))) fail) <|
     ifProgram (isNatProgram tag 9) (ifProgram (leP (natProgram 2) (lengthProgram l))
       ((optionSome _).comp (consP (constant I BB false) (dropP (natProgram 2) l))) fail) fail) fail)

theorem headD_eq_getD' (l : List Bool) : l.headD false = l.getD 0 false := by cases l <;> rfl

@[simp] theorem shapeStepP_run (st : Option (List Bool)) (t : CToken) :
    (shapeStepP S).run (st, t) = shapeStep S st t := by
  obtain ⟨tag, a, p, q⟩ := t
  cases st with
  | none => simp [shapeStepP, shapeStep]
  | some l =>
      simp only [shapeStepP, obindProgram_run, projectFirst_run, Option.bind_some, shapeStep, headD_eq_getD']
      rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | tag <;>
        simp [ifProgram_run, natProgram_run, constant_run, SymPlGH.Record.Direct.CompileProg.andP_run, canonTok,
          SymPlGH.Record.Direct.CompileProg.portEq_run]
      all_goals (split_ifs <;> simp_all)

theorem shapeStep_size (st : Option (List Bool)) (t : CToken) :
    ShB.size (shapeStep S st t) ≤ ShB.size st + 0 * ctokenBits.size t + 6 := by
  cases st with
  | none => simp [shapeStep]
  | some l =>
      have hd : (listBitEncoding BB).size (l.drop 2) ≤ (listBitEncoding BB).size l := by
        conv_rhs => rw [← List.take_append_drop 2 l]
        have := listBitEncoding_size_append BB (l.take 2) (l.drop 2)
        have h2 := lsize_nil BB
        have h3 : 2 ≤ (listBitEncoding BB).size (l.take 2) := by
          cases (l.take 2) with
          | nil => exact h2.ge
          | cons x r => rw [listBitEncoding_size_cons']; omega
        omega
      unfold shapeStep
      simp only [Option.bind_some]
      split_ifs <;> simp only [optionBitEncoding_size_some, optionBitEncoding_size_none, listBitEncoding_size_cons',
        bool_size] <;> omega

/-- **The expression of a list of tokens**, a fixed expression where the list is the tokens of none. -/
def exprOfTokensProgram {X : Type} {eX : BitEncoding X} (S : CouponSignature n) (T : Program X (List CToken) eX TB) :
    Program X (CExpr S) eX compressBits :=
  let shapes := (linFold ShB ctokenBits (shapeStepP S) 0 6 (fun st t => by
      rw [shapeStepP_run]; exact shapeStep_size st t)).comp ((constant eX ShB (some [])).fanout T)
  let valid := optCase shapes [] (isNatProgram (lengthProgram (entProgram (listBitEncoding BB))) 1) (constant eX BB false)
  castP compressBits (ifProgram valid T (constant eX TB (CExpr.identity (S := S) (0, false)).tokens))
    (fun x => if tokensValid S (T.run x) then (canonParse (T.run x)).getD (.identity (0, false))
      else .identity (0, false)) (fun x => by
      have hv : valid.run x = tokensValid S (T.run x) := by
        have hsh : (fun s t => (shapeStepP S).run (s, t)) = shapeStep S := by funext s t; simp
        simp only [valid, shapes]
        rw [optCase_run]
        simp only [Program.comp_run, Program.fanout_run, constant_run, linFold_run, hsh, tokensValid]
        cases (T.run x).foldl (shapeStep S) (some []) <;> simp <;> rw [Bool.eq_iff_iff] <;> simp
      rw [ifProgram_run, hv]
      by_cases h : tokensValid S (T.run x) = true
      · rw [if_pos h, if_pos h]
        have hs := (canonParse_isSome_iff (S := S) (T.run x)).trans h
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
        rw [he, Option.getD_some, compressBits_encode, canonParse_tokens_eq _ e he]
      · rw [if_neg h, if_neg h, constant_run, compressBits_encode])

/-- **The expression of the tokens of an expression is that expression.** -/
theorem exprOfTokensProgram_run {X : Type} {eX : BitEncoding X} (T : Program X (List CToken) eX TB) (x : X) (e : CExpr S)
    (h : T.run x = e.tokens) : (exprOfTokensProgram S T).run x = e := by
  have hp : canonParse (T.run x) = some e := by rw [h]; exact canonParse_tokens e
  have hv : tokensValid S (T.run x) = true := by
    rw [← canonParse_isSome_iff, hp]; rfl
  show (if tokensValid S (T.run x) then (canonParse (T.run x)).getD (.identity (0, false)) else .identity (0, false)) = e
  rw [if_pos hv, hp]
  rfl

end SymPlGH.Paper.Section14Record
