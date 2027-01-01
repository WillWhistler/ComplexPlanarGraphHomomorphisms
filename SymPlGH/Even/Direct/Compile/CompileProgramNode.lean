module

public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The program of the expression of a node

Lemma 14.34 (the four kinds of nodes), Lemma 14.22 (island owners) and Lemma 14.20 (owner
recipes). The expression of a node of a drawing (`nodeExpr`) is printed as tokens by one structured
program (`nodeTokensProgram`). Occurrences of kind `F` lie on at most `b` letters (Lemma 14.34), so
their datum coupons are read from the windows of the words (`boundedRow`, `boundedRow_eq`), never
from expanded words. An owner recipe, an island owner included, is translated token by token
(`tokens_translateRecipeAt`); the island test reads the labels of its coupons only
(`isIslandRecipe_eq`). The coupons of list `1` with the readers of their fresh outputs (Lemma 14.34), the occurrence
tables, the labels of the decoders and the datum letters are the table data of `NodeTablePrograms`; a coupon of a recipe
is read from the windows and the word program (`couponTokens`, `couponTokens_eq`), the leg of a decoder (Lemma 14.37)
from the node of its target (`decLegW`, `decLegW_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n}

/-- The bit encoding of a word program. -/
abbrev WPB : BitEncoding WordProgram := listBitEncoding wordNodeBits
/-- The bit encoding of an optional word. -/
abbrev oWB : BitEncoding (Option Word) := optionBitEncoding RB

/-- **The table data of the node expressions as programs** (Lemmas 14.22 and 14.34): the labels of list `1`,
the datum coupon of an occurrence (`occOf` inside recipes, `occNode` at coupon nodes), both on words
of at most `b` letters, the expressions of the coupon nodes of list `1`, the readers of the fresh outputs of the
tables of list `1` (`freshReadOf`, Lemma 14.34) and of their read inputs (`inReadOf`, Lemma 14.24), the labels of the
decoders and the datum letter of a letter. -/
structure NodeTablePrograms (NT : NodeTables S) (b : ℕ) where
  occBound : ∀ l u v, NT.occOf l u v ≠ none → u.length ≤ b ∧ v.length ≤ b
  occNodeBound : ∀ l w, NT.occNode l w ≠ none → w.length ≤ b
  listOne : Program ℕ Bool NB BB
  listOne_run : ∀ l, listOne.run l = NT.listOne l
  occOf : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB (prodBitEncoding RB RB)) (optionBitEncoding NB)
  occOf_run : ∀ l u v, occOf.run (l,(u,v)) = (NT.occOf l u v).map Fin.val
  occNode : Program (ℕ × Word) (Option ℕ) (prodBitEncoding NB RB) (optionBitEncoding NB)
  occNode_run : ∀ l w, occNode.run (l,w) = (NT.occNode l w).map Fin.val
  listOneNode : Program ((WordProgram × List (ℕ × ℕ)) × (ℕ × List (ℕ × Bool))) (List CToken)
    (prodBitEncoding (prodBitEncoding WPB tableB) (prodBitEncoding NB RB)) TB
  listOneNode_run : ∀ ws tbl l row,
    listOneNode.run ((ws,tbl),(l,row)) = (NT.listOneNode ws (tableAddr tbl) l row).tokens
  freshTokens : Program (WordProgram × (ℕ × (ℕ × ℕ))) (Option (List CToken))
    (prodBitEncoding WPB (prodBitEncoding NB (prodBitEncoding NB NB))) (optionBitEncoding TB)
  freshTokens_run : ∀ ws l s t, freshTokens.run (ws,(l,(s,t))) = (freshReadOf NT ws l s t).map CExpr.tokens
  decoder : Program ℕ Bool NB BB
  decoder_run : ∀ l, decoder.run l = NT.decoder l
  readLetter : Program (ℕ × Bool) ℕ PB NB
  readLetter_run : ∀ x, readLetter.run x = (NT.readLetter x).val
  inTokens : Program (WordProgram × (ℕ × (ℕ × ℕ))) (Option (List CToken))
    (prodBitEncoding WPB (prodBitEncoding NB (prodBitEncoding NB NB))) (optionBitEncoding TB)
  inTokens_run : ∀ ws l s t, inTokens.run (ws,(l,(s,t))) = (inReadOf NT ws l s t).map CExpr.tokens

/-- **The programs of the node tables with the decoders at the labels of a fixed list.** -/
def NodeTablePrograms.withDecoders {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (labels : List ℕ) :
    NodeTablePrograms (NT.withDecoders labels) b where
  occBound := P.occBound
  occNodeBound := P.occNodeBound
  listOne := P.listOne
  listOne_run := P.listOne_run
  occOf := P.occOf
  occOf_run := P.occOf_run
  occNode := P.occNode
  occNode_run := P.occNode_run
  listOneNode := P.listOneNode
  listOneNode_run := P.listOneNode_run
  freshTokens := P.freshTokens
  freshTokens_run := P.freshTokens_run
  decoder := fixedFiniteValueTableProgram _ _ labels (fun _ => true) false
  decoder_run l := by
    simp only [NodeTables.withDecoders]
    by_cases h : l ∈ labels
    · rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ h]
      simp [h]
    · rw [fixedFiniteValueTableProgram_run, List.idxOf_eq_length h]
      simp [h]
  readLetter := P.readLetter
  readLetter_run := P.readLetter_run
  inTokens := P.inTokens
  inTokens_run := P.inTokens_run

/-! ## Bounded words -/

/-- The word at an oriented address of length at most `b`, from the windows. -/
def portBW (b : ℕ) (wins : List WInfo) (q : ℕ × Bool) : Option Word :=
  (boundedWord (wins.getD q.1 (winfo b []))).map fun w => if q.2 then WordNode.dualWord w else w

/-- The bounded port word is the port word when it fits the bound and nothing otherwise. -/
theorem portBW_eq (b : ℕ) (ws : WordProgram) (q : ℕ × Bool) :
    portBW b (windowsOf b ws) q = if (portWordAt ws q).length ≤ b then some (portWordAt ws q) else none := by
  unfold portBW portWordAt
  rw [windowsOf_getD, boundedWord_winfo]
  by_cases h : (ws.word q.1).length ≤ b
  · cases hq : q.2 <;> simp [h, WordNode.dualWord]
  · cases hq : q.2 <;> simp [h, WordNode.dualWord]

/-- A member of a list of lists is at most as long as the flattening. -/
theorem length_le_flatten {α : Type} : ∀ {l : List (List α)} {x : List α}, x ∈ l → x.length ≤ l.flatten.length
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := length_le_flatten h
      simp only [List.flatten_cons, List.length_append]
      omega

/-- The word of a row of length at most `b`, from the windows. -/
def boundedRow (b : ℕ) (wins : List WInfo) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) : Option Word :=
  if row.all fun p => (portBW b wins (portAt addr p)).isSome then
    (if ((row.map fun p => (portBW b wins (portAt addr p)).getD []).flatten).length ≤ b then
      some ((row.map fun p => (portBW b wins (portAt addr p)).getD []).flatten) else none)
  else none

/-- The bounded row word is the row word when it fits the bound and nothing otherwise. -/
theorem boundedRow_eq (b : ℕ) (ws : WordProgram) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) :
    boundedRow b (windowsOf b ws) addr row =
      if (rowWord ws addr row).length ≤ b then some (rowWord ws addr row) else none := by
  unfold boundedRow
  by_cases hall : ∀ p ∈ row, (portWordAt ws (portAt addr p)).length ≤ b
  · have e1 : (row.all fun p => (portBW b (windowsOf b ws) (portAt addr p)).isSome) = true := by
      simp only [List.all_eq_true, portBW_eq]
      intro p hp
      simp [hall p hp]
    have e2 : (row.map fun p => (portBW b (windowsOf b ws) (portAt addr p)).getD []).flatten = rowWord ws addr row := by
      unfold rowWord
      rw [List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro p hp
      simp [portBW_eq, hall p hp]
    rw [e1, e2]
    rfl
  · simp only [not_forall, Nat.not_le] at hall
    obtain ⟨p,hp,hl⟩ := hall
    have e1 : (row.all fun p => (portBW b (windowsOf b ws) (portAt addr p)).isSome) = false := by
      simp only [List.all_eq_false]
      exact ⟨p,hp,by simp [portBW_eq, Nat.not_le.mpr hl]⟩
    have long : b < (rowWord ws addr row).length := by
      unfold rowWord
      have : (portWordAt ws (portAt addr p)).length ≤ (row.flatMap fun p => portWordAt ws (portAt addr p)).length := by
        rw [List.flatMap_def]
        exact length_le_flatten (List.mem_map.mpr ⟨p,hp,rfl⟩)
      omega
    rw [e1]
    simp [Nat.not_le.mpr long]

/-- Reading an occurrence of a bounded word is reading the occurrence of the word. -/
theorem occNode_bounded {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (l : ℕ) (w : Word) :
    (match (if w.length ≤ b then some w else none) with
      | some u => NT.occNode l u
      | none => none) = NT.occNode l w := by
  by_cases h : w.length ≤ b
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_contra hne
    exact h (P.occNodeBound l w (Ne.symm hne))

/-- Reading the occurrence of two bounded words is reading the occurrence of the words. -/
theorem occOf_bounded {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (l : ℕ) (u v : Word) :
    (match (if u.length ≤ b then some u else none), (if v.length ≤ b then some v else none) with
      | some u, some v => NT.occOf l u v
      | _, _ => none) = NT.occOf l u v := by
  by_cases hu : u.length ≤ b
  · by_cases hv : v.length ≤ b
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceIte]
      by_contra hne
      exact hv (P.occBound l u v (Ne.symm hne)).2
  · simp only [hu, ↓reduceIte]
    by_contra hne
    exact hu (P.occBound l u v (Ne.symm hne)).1

/-! ## Token forms -/

/-- The tokens of the occurrence of a datum coupon given by its value. -/
def occTokens (S : CouponSignature n) (k : ℕ) : List CToken :=
  if h : k < S.coupons then (occExpr (S := S) ⟨k,h⟩).tokens else []

/-- The occurrence tokens are the tokens of the occurrence expression. -/
theorem occTokens_val (k : Fin S.coupons) : occTokens S k.val = (occExpr k).tokens := by
  simp [occTokens, k.isLt]

/-- The datum coupon of an occurrence between two addresses, from the windows. -/
def occPair (NT : NodeTables S) (b : ℕ) (wins : List WInfo) (l s t : ℕ) : Option (Fin S.coupons) :=
  match portBW b wins (s,false), portBW b wins (t,false) with
  | some u, some v => NT.occOf l u v
  | _, _ => none

/-- The value of the last output letter of the datum coupon of a value. -/
def lastOut (S : CouponSignature n) (k : ℕ) : Option ℕ :=
  if h : k < S.coupons then (S.output ⟨k,h⟩).getLast?.map Fin.val else none

/-- **The leg of a decoder from the windows** (as `decoderLeg`): the node at the target address read from the word
program, the word of the leg from the windows, the datum coupon by its value. -/
def decLegW (NT : NodeTables S) (b : ℕ) (wins : List WInfo) (ws : WordProgram) (l t k : ℕ) : Option ℕ :=
  if NT.decoder l then
    match ws.getD t .empty, lastOut S k with
    | .cat c r, some x =>
        match portBW b wins (r,false) with
        | some w => if c < t ∧ r < t ∧ w.map (fun y => (NT.readLetter y).val) = [x] then some r else none
        | none => none
    | _, _ => none
  else none

/-- **The leg of a decoder read from the windows is its leg**, the windows holding a letter at least. -/
theorem decLegW_eq {NT : NodeTables S} {b : ℕ} (hb : 1 ≤ b) (ws : WordProgram) (l t : ℕ) (k : Fin S.coupons) :
    decLegW NT b (windowsOf b ws) ws l t k.val = decoderLeg NT ws l t k := by
  unfold decLegW decoderLeg
  by_cases hd : NT.decoder l = true
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hlast : lastOut S k.val = (S.output k).getLast?.map Fin.val := by simp [lastOut, k.isLt]
    rw [hlast]
    cases hx : (S.output k).getLast? with
    | none => cases ws.getD t .empty <;> rfl
    | some x =>
        cases hn : ws.getD t .empty with
        | cat c r =>
            show (match portBW b (windowsOf b ws) (r,false) with
              | some w => if c < t ∧ r < t ∧ w.map (fun y => (NT.readLetter y).val) = [x.val] then some r else none
              | none => none) = if c < t ∧ r < t ∧ (ws.word r).map NT.readLetter = [x] then some r else none
            rw [portBW_eq]
            simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
            have hiff : (ws.word r).map (fun y => (NT.readLetter y).val) = [x.val] ↔
                (ws.word r).map NT.readLetter = [x] := by
              constructor
              · intro h
                apply List.map_injective_iff.mpr Fin.val_injective
                simpa [List.map_map, Function.comp_def] using h
              · intro h
                have := congrArg (List.map Fin.val) h
                simpa [List.map_map, Function.comp_def] using this
            by_cases hlen : (ws.word r).length ≤ b
            · simp only [hlen, ↓reduceIte, hiff]
            · have hne : ¬ (ws.word r).map NT.readLetter = [x] := fun h => by
                have := congrArg List.length h
                simp only [List.length_map, List.length_singleton] at this
                omega
              simp [hlen, hne]
        | empty => rfl
        | letter _ _ => rfl
        | dual _ => rfl
  · rw [ite_eq_right hd, ite_eq_right hd]

/-- The tokens of the decoder form of the datum coupon of a value before the identity of its leg: the reader of its
input word, the coupon and the reader of its output word but the last letter. -/
def decPre (S : CouponSignature n) (k : ℕ) : List CToken :=
  if h : k < S.coupons then
    (CExpr.select (S := S) (S.input ⟨k,h⟩)).tokens ++ ((CExpr.occ (S := S) ⟨k,h⟩).tokens ++
      (CExpr.select (S := S) (S.output ⟨k,h⟩).dropLast).tokens)
  else []

/-- The tokens of the decoder form of the datum coupon of a value with its leg at `r`. -/
def decTokens (S : CouponSignature n) (k r : ℕ) : List CToken :=
  decPre S k ++ [idTok (r,false), tensTok, compTok, compTok]

/-- The decoder tokens are the tokens of the decoder expression. -/
theorem decTokens_val (k : Fin S.coupons) (r : ℕ) : decTokens S k.val r = (decoderExpr k r).tokens := by
  simp [decTokens, decPre, k.isLt, decoderExpr, CExpr.tokens]

/-- The tokens of a coupon of a recipe, from the windows and the word program: a table of list `1` followed by the
tokens of the readers of its fresh outputs, or an occurrence, in its decoder form at a decoder with its leg. -/
def couponTokens (NT : NodeTables S) (b : ℕ) (wins : List WInfo) (ws : WordProgram) (l s t : ℕ) : List CToken :=
  if NT.listOne l then
    match (inReadOf NT ws l s t).map CExpr.tokens with
    | some it => it ++ ((match (freshReadOf NT ws l s t).map CExpr.tokens with
        | some rt => (2,l,(s,false),(t,false)) :: (rt ++ [compTok])
        | none => [(2,l,(s,false),(t,false))]) ++ [compTok])
    | none => match (freshReadOf NT ws l s t).map CExpr.tokens with
      | some rt => (2,l,(s,false),(t,false)) :: (rt ++ [compTok])
      | none => [(2,l,(s,false),(t,false))]
  else match occPair NT b wins l s t with
    | some k => match decLegW NT b wins ws l t k.val with
      | some r => decTokens S k.val r
      | none => occTokens S k.val
    | none => [idTok (s,false)]

/-- The coupon tokens are the tokens of the coupon expression. -/
theorem couponTokens_eq {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (ws : WordProgram)
    (l s t : ℕ) : couponTokens NT b (windowsOf b ws) ws l s t = (couponExpr NT ws l s t).tokens := by
  unfold couponTokens couponExpr occPair
  rw [portBW_eq, portBW_eq]
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
  rw [occOf_bounded P]
  cases NT.listOne l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases NT.occOf l (ws.word s) (ws.word t) with
    | none => rfl
    | some k =>
        simp only
        rw [decLegW_eq hb ws l t k]
        cases decoderLeg NT ws l t k with
        | none => exact occTokens_val k
        | some r => exact decTokens_val k r
  · simp only [↓reduceIte]
    cases inReadOf NT ws l s t with
    | none =>
        simp only [Option.map_none, tableExpr]
        cases freshReadOf NT ws l s t with
        | none => rfl
        | some r => simp [CExpr.tokens]
    | some ri =>
        simp only [Option.map_some, tableExpr]
        cases freshReadOf NT ws l s t with
        | none => simp [CExpr.tokens]
        | some r => simp [CExpr.tokens]

/-- The translation of one token of a recipe. -/
def transTok (f : ℕ → ℕ → ℕ → List CToken) (ra : ℕ → ℕ) (t : Token) : List CToken :=
  if t.1 = 0 then f t.2.1 (ra t.2.2.1) (ra t.2.2.2)
  else if t.1 = 1 then [idTok (ra t.2.1,false)]
  else if t.1 = 2 then [cupTok (ra t.2.1,false)]
  else if t.1 = 3 then [capTok (ra t.2.1,false)]
  else if t.1 = 4 then [compTok]
  else if t.1 = 5 then [tensTok]
  else []

/-- **An owner recipe is translated token by token.** -/
theorem tokens_translateRecipeAt (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) :
    ∀ e : SymPlGH.Record.Direct.Expr, (translateRecipeAt ra couponOf e).tokens =
      e.serialize.flatMap (transTok (fun l s t => (couponOf l s t).tokens) ra)
  | .coupon l s t => by simp [translateRecipeAt, Expr.serialize, transTok]
  | .identity w => by simp [translateRecipeAt, Expr.serialize, transTok, CExpr.tokens]
  | .cup w => by simp [translateRecipeAt, Expr.serialize, transTok, CExpr.tokens]
  | .cap w => by simp [translateRecipeAt, Expr.serialize, transTok, CExpr.tokens]
  | .comp f g => by
    simp only [translateRecipeAt, CExpr.tokens, Expr.serialize, List.flatMap_append,
      tokens_translateRecipeAt ra couponOf f, tokens_translateRecipeAt ra couponOf g]
    simp [transTok]
  | .tensor f g => by
    simp only [translateRecipeAt, CExpr.tokens, Expr.serialize, List.flatMap_append,
      tokens_translateRecipeAt ra couponOf f, tokens_translateRecipeAt ra couponOf g]
    simp [transTok]

/-- The labels of the physical coupons of the replay table. -/
def physList {K : Type} [Field K] [StarRing K] (T : ReplayTable K) : List ℕ :=
  [T.L.copy,T.L.cornerP,T.L.cornerQ,T.strip false,T.strip true] ++ T.decoders false ++ T.decoders true

/-- A label is physical exactly when it is in the physical list. -/
theorem physicalLabel_eq {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (l : ℕ) :
    T.physicalLabel l = decide (l ∈ physList T) := by
  unfold ReplayTable.physicalLabel physList
  have e : ∀ x : ℕ, (l == x) = decide (l = x) := fun x => by by_cases h : l = x <;> simp [h]
  simp only [e]
  by_cases h1 : l = T.L.copy <;> by_cases h2 : l = T.L.cornerP <;> by_cases h3 : l = T.L.cornerQ <;>
    by_cases h4 : l = T.strip false <;> by_cases h5 : l = T.strip true <;> simp [h1, h2, h3, h4, h5]

end SymPlGH.Record.Direct.CompileProg
