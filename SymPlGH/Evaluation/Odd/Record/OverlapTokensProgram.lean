module

public import SymPlGH.Evaluation.Odd.Record.OverlapInputProgram
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTokensSize
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwistProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableSideProgram

/-!
# The product pair of a shaped input from its token word and its labels

Lemma 15.24 (the pair is computed from the record).

The token word of a shaped input `t ≫ c` is split into the tokens of the tree state and of the cap
system: the stack reading of the bent printer records, at the closing composition, the number of
tokens of its left factor (`BentFold.descB`). The label word is split by the number of labels of the
tree state, a count over its tokens (`labelCount`, `arity_eq_labelCount`). The vertex reading of the
tree part, the cap reading of the cap part and the product pair program then give the word of pieces
and the two block lists (`overlapTokNat_eq`, `overlapTokProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The number of labels of a token word: two for a reader, one otherwise. -/
def labelCount (ts : List ExprToken) : ℕ := ts.length + (ts.filter fun t => t.1 = 2).length

/-- The label count of a concatenation of token lists is the sum of the label counts. -/
theorem labelCount_append (a b : List ExprToken) : labelCount (a ++ b) = labelCount a + labelCount b := by
  simp [labelCount]; omega

/-- **The number of labels of an expression is a count over its tokens.** -/
theorem arity_eq_labelCount {n : ℕ} {S : CouponSignature n} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.arity e = labelCount e.tokens
  | _, _, .coupon _ => by simp [Expr.arity, Expr.tokens, labelCount]
  | _, _, .id _ => by simp [Expr.arity, Expr.tokens, labelCount]
  | _, _, .read _ => by simp [Expr.arity, Expr.tokens, labelCount]
  | _, _, .comp f g => by
    simp only [Expr.arity, Expr.tokens, labelCount_append, arity_eq_labelCount f, arity_eq_labelCount g]
    simp [labelCount]; omega
  | _, _, .tensor f g => by
    simp only [Expr.arity, Expr.tokens, labelCount_append, arity_eq_labelCount f, arity_eq_labelCount g]
    simp [labelCount]; omega

/-- The trivial tables of the bent printer, for the count of the tokens of the left factor. -/
def countTables : BentFold.BTables := ⟨[], [], [], [], [], [], 0⟩

/-- The counting tables have output bound `0`. -/
theorem countTables_out : BentFold.OutBound countTables 0 := fun k => by
  simp [BentFold.BTables.outN, countTables]

/-- The counting tables have table bound `4`. -/
theorem countTables_bound : BentFold.TBound countTables 4 :=
  ⟨by simp [countTables], by simp [countTables], by simp [countTables], by simp [countTables],
    by simp [countTables], by norm_num⟩

/-- The number of tokens of the left factor of the last composition of a token word. -/
def leftCount (toks : List ExprToken) : ℕ :=
  ((toks.foldl (BentFold.bstep countTables) []).headD BentFold.emptyE).2.1.2.getD 0 0

/-- The left count of the tokens of a composite is the token length of its first factor. -/
theorem leftCount_comp {n : ℕ} {S : CouponSignature n} {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) : leftCount (Expr.comp f g).tokens = f.tokens.length := by
  unfold leftCount
  rw [BentFold.foldl_bstep]
  rfl

/-- The tree part, the cap part and the two label words of a closed record word with its labels. -/
def splitTokens (toks : List ExprToken) (labs : List ℕ) :
    (List ExprToken × List ℕ) × (List ExprToken × List ℕ) :=
  ((toks.take (leftCount toks), (labs.drop 1).take (labelCount (toks.take (leftCount toks)))),
    ((toks.drop (leftCount toks)).dropLast, labs.drop (1 + labelCount (toks.take (leftCount toks)))))

/-- Splitting the tokens and labels of a composite gives the tokens and labels of its two factors.
-/
theorem splitTokens_comp {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
    (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {w : List (Fin n)} (t : Expr S [] w) (c : Expr S w [])
    (ℓ : Expr.Labels G readers (Expr.comp t c)) :
    splitTokens (Expr.comp t c).tokens ((Expr.encode code hr (Expr.comp t c) ℓ).map Fin.val) =
      ((t.tokens, (Expr.encode code hr t ℓ.2.1).map Fin.val),
        (c.tokens, (Expr.encode code hr c ℓ.2.2).map Fin.val)) := by
  have ht : labelCount t.tokens = (Expr.encode code hr t ℓ.2.1).length := by
    rw [Expr.length_encode, arity_eq_labelCount]
  unfold splitTokens
  rw [leftCount_comp]
  simp only [Expr.tokens, Expr.encode, List.map_cons, List.drop_one, List.tail_cons, List.map_append,
    List.append_assoc, List.take_left', List.drop_left', ht]
  simp [Nat.add_comm 1]

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "SB" => listBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding
  natBitEncoding (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding))
local notation "EB" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding)
local notation "TLP" => prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
  (listBitEncoding natBitEncoding)

/-- The number of labels of a token word as a program. -/
def labelCountProgram : Program (List ExprToken) ℕ TKL NB := by
  let isRead : Program ExprToken Bool TKB boolBitEncoding :=
    equal.comp ((projectFirst NB NL).fanout (constant TKB NB 2))
  exact add.comp ((lengthFramedList TKB).fanout ((lengthFramedList TKB).comp (filterFramedList' isRead)))
where
  filterFramedList' (p : Program ExprToken Bool TKB boolBitEncoding) : Program (List ExprToken) (List ExprToken) TKL TKL :=
    (mapFramedList (projectFirst TKB NB)).comp ((filterFramedList
      ((p.comp (projectFirst TKB NB)))).comp
      ((attachRetainedToFramedList TKB NB).comp ((Program.identity TKL).fanout (constant TKL NB 0))))

/-- Running `labelCountProgram` computes the label count. -/
theorem labelCountProgram_run (ts : List ExprToken) : labelCountProgram.run ts = labelCount ts := by
  simp only [labelCountProgram, labelCountProgram.filterFramedList', Program.comp_run, Program.fanout_run,
    lengthFramedList_run, add_run, mapFramedList_run, filterFramedList_run, attachRetainedToFramedList_run,
    Program.identity_run, constant_run, labelCount]
  congr 1
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1 = 2
    · simp [h, equal_run] at ih ⊢; exact ih
    · simp [h, equal_run] at ih ⊢; exact ih

/-- The number of tokens of the left factor as a program. -/
def leftCountProgram : Program (List ExprToken) ℕ TKL NB := by
  let st := (BentFold.bentFoldProgram countTables_out countTables_bound).comp
    ((constant TKL SB []).fanout (Program.identity TKL))
  let top := (selectFramedListGetD EB BentFold.emptyE).comp ((constant TKL NB 0).fanout st)
  exact (selectFramedListGetD NB 0).comp ((constant TKL NB 0).fanout ((projectSecond NB NL).comp
    ((projectFirst (prodBitEncoding NB NL) NB).comp ((projectSecond _ (prodBitEncoding (prodBitEncoding NB NL) NB)).comp top))))

/-- Running `leftCountProgram` computes the left count. -/
theorem leftCountProgram_run (toks : List ExprToken) : leftCountProgram.run toks = leftCount toks := by
  simp only [leftCountProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    BentFold.bentFoldProgram_run, selectFramedListGetD_run, projectFirst_run, projectSecond_run, leftCount,
    List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- **The split of a record word with its labels** as a program. -/
def splitProgram : Program (List ExprToken × List ℕ) ((List ExprToken × List ℕ) × (List ExprToken × List ℕ))
    TLP (prodBitEncoding TLP TLP) := by
  let toks : Program (List ExprToken × List ℕ) (List ExprToken) TLP TKL := projectFirst TKL NL
  let labs : Program (List ExprToken × List ℕ) (List ℕ) TLP NL := projectSecond TKL NL
  let n := leftCountProgram.comp toks
  let tt := (takeFramedList TKB).comp (n.fanout toks)
  let m := labelCountProgram.comp tt
  let tl := (takeFramedList NB).comp (m.fanout ((dropFirstFramedList NB).comp labs))
  let ct := (dropLastFramedList TKB).comp ((dropVariableFramedList TKB).comp (n.fanout toks))
  let cl := (dropVariableFramedList NB).comp ((add.comp ((constant TLP NB 1).fanout m)).fanout labs)
  exact (tt.fanout tl).fanout (ct.fanout cl)

/-- Running `splitProgram` splits the tokens and labels. -/
theorem splitProgram_run (toks : List ExprToken) (labs : List ℕ) :
    splitProgram.run (toks, labs) = splitTokens toks labs := by
  simp (config := { zetaDelta := true }) only [splitProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, leftCountProgram_run, takeFramedList_run, labelCountProgram_run,
    dropFirstFramedList_run, dropLastFramedList_run, dropVariableFramedList_run, add_run, constant_run,
    splitTokens]

/-! ## The tables exist -/

/-- Every entry of a list of naturals is below `2 ^ (sum + c + 1)`. -/
theorem lt_two_pow_of_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) (c : ℕ) : x < 2 ^ (l.sum + c + 1) :=
  lt_of_le_of_lt (List.le_sum_of_mem hx) (lt_of_lt_of_le (by omega : l.sum < l.sum + c + 1) Nat.lt_two_pow_self.le)

/-- **The fold tables of the vertex reading exist** with their bounds, for a finite label set and a
slot action that is the identity from some slot on. -/
theorem exists_xtables {n : ℕ} {S : CouponSignature n} {G : Type} [Fintype G] {d : ℕ} (code : G ↪ Fin d)
    (act : G → Fin n → ℕ → ℕ) (B : ℕ) (hB : ∀ g a i, B ≤ i → act g a i = i) :
    ∃ (X : XTables) (M tb : ℕ), (∀ k : Fin S.coupons, X.outLetters k.val = (S.output k).map Fin.val) ∧
      (∀ (g : G) (a : Fin n) (i : ℕ), X.actNat (code g).val a.val i = act g a i) ∧
      (∀ k : Fin S.coupons, k.val ∈ X.emptyIn ↔ S.input k = []) ∧ TableBound X.toFoldTables M tb := by
  classical
  let keys : List (ℕ × (ℕ × ℕ)) := (Finset.univ : Finset G).toList.flatMap fun g =>
    (List.finRange n).flatMap fun a => (List.range B).map fun i => ((code g).val, (a.val, i))
  let val : ℕ × (ℕ × ℕ) → ℕ := fun key =>
    if key ∈ keys then
      (if h : (∃ g : G, (code g).val = key.1) ∧ key.2.1 < n then act h.1.choose ⟨key.2.1, h.2⟩ key.2.2 else 0)
    else 0
  let out : List (List ℕ) := (List.finRange S.coupons).map fun k => (S.output k).map Fin.val
  let M := (out.map List.length).sum
  let tb := (keys.map val).sum + M + 1
  refine ⟨⟨⟨out, keys, val⟩, ((List.finRange S.coupons).filter fun k => S.input k = []).map Fin.val⟩,
    M, tb, ?_, ?_, ?_, ⟨fun k => ?_, ?_, fun key => ?_⟩⟩
  · intro k
    simp [FoldTables.outLetters, out, List.getD_eq_getElem?_getD]
  · intro g a i
    unfold FoldTables.actNat
    by_cases hi : i < B
    · have hmem : ((code g).val, (a.val, i)) ∈ keys := by
        simp only [keys, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact ⟨g, a, i, hi, rfl⟩
      have hex : (∃ g' : G, (code g').val = (code g).val) ∧ a.val < n := ⟨⟨g, rfl⟩, a.2⟩
      have hc : hex.1.choose = g := code.injective (Fin.val_injective hex.1.choose_spec)
      simp only [hmem, ↓reduceIte, val]
      rw [dite_eq_left_of_eq_true (eq_true hex), hc]
    · have hnot : ((code g).val, (a.val, i)) ∉ keys := by
        simp only [keys, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, Finset.mem_toList,
          Finset.mem_univ, true_and, not_exists, not_and, Prod.mk.injEq]
        intro g' a' i' hi' _ _ hi''
        omega
      simp only [hnot, ↓reduceIte]
      exact (hB g a i (by omega)).symm
  · intro k
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨k', hk', hkk⟩
      have : k' = k := Fin.ext hkk
      subst this; exact hk'
    · intro h; exact ⟨k, h, rfl⟩
  · show (out.getD k []).length ≤ M
    rw [List.getD_eq_getElem?_getD]
    cases h : out[k]? with
    | none => simp
    | some l => exact List.le_sum_of_mem (List.mem_map.mpr ⟨l, List.mem_of_getElem? h, rfl⟩)
  · exact lt_of_lt_of_le (by omega : M < tb) Nat.lt_two_pow_self.le
  · show val key < 2 ^ tb
    by_cases hk : key ∈ keys
    · exact lt_two_pow_of_le_sum (l := keys.map val) (List.mem_map.mpr ⟨key, hk, rfl⟩) M
    · simp only [val, hk, ↓reduceIte]; exact Nat.two_pow_pos _

/-- **The tables of the twisted cap reading exist** with their bounds, for a finite monoid of labels. -/
theorem exists_twtables {n : ℕ} {S : CouponSignature n} {G : Type} [Fintype G] [Monoid G] {d : ℕ}
    (code : G ↪ Fin d) :
    ∃ (Tw : CapFold.TwTables) (M tb : ℕ), (∀ k : Fin S.coupons, Tw.inLetters k.val = (S.input k).map Fin.val) ∧
      (∀ x y : G, Tw.mulNat (code x).val (code y).val = (code (x * y)).val) ∧ Tw.one = (code 1).val ∧
      CapFold.TwBound Tw M tb := by
  classical
  let inT : List (List ℕ) := (List.finRange S.coupons).map fun k => (S.input k).map Fin.val
  let keys : List (ℕ × ℕ) := (Finset.univ : Finset G).toList.flatMap fun x =>
    (Finset.univ : Finset G).toList.map fun y => ((code x).val, (code y).val)
  let val : ℕ × ℕ → ℕ := fun key =>
    if h : (∃ x : G, (code x).val = key.1) ∧ (∃ y : G, (code y).val = key.2) then
      (code (h.1.choose * h.2.choose)).val else 0
  let M := (inT.map List.length).sum
  refine ⟨⟨⟨inT⟩, keys, val, (code 1).val⟩, M, M + d + 1, ?_, ?_, rfl, ⟨⟨fun k => ?_, ?_, fun _ => ?_⟩, fun key => ?_, ?_⟩⟩
  · intro k
    simp [CapFold.CapTables.inLetters, inT, List.getD_eq_getElem?_getD]
  · intro x y
    have hmem : ((code x).val, (code y).val) ∈ keys := by
      simp only [keys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨x, y, rfl⟩
    have hex : (∃ x' : G, (code x').val = (code x).val) ∧ (∃ y' : G, (code y').val = (code y).val) :=
      ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    have h1 : hex.1.choose = x := code.injective (Fin.val_injective hex.1.choose_spec)
    have h2 : hex.2.choose = y := code.injective (Fin.val_injective hex.2.choose_spec)
    simp only [CapFold.TwTables.mulNat, hmem, ↓reduceIte, val]
    rw [dite_eq_left_of_eq_true (eq_true hex), h1, h2]
  · show (inT.getD k []).length ≤ M
    rw [List.getD_eq_getElem?_getD]
    cases h : inT[k]? with
    | none => simp
    | some l => exact List.le_sum_of_mem (List.mem_map.mpr ⟨l, List.mem_of_getElem? h, rfl⟩)
  · exact lt_of_lt_of_le (by omega : M < M + d + 1) Nat.lt_two_pow_self.le
  · exact Nat.two_pow_pos _
  · show val key < 2 ^ (M + d + 1)
    have : val key < d + 1 := by
      unfold val; split
      · exact lt_of_lt_of_le (Fin.isLt _) (by omega)
      · omega
    exact lt_of_lt_of_le this (le_trans (by omega) Nat.lt_two_pow_self.le)
  · exact lt_of_lt_of_le (lt_of_lt_of_le (Fin.isLt _) (by omega : d ≤ M + d + 1)) Nat.lt_two_pow_self.le

local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))
local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
local notation "OVO" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
  (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))

/-- **The product pair of a record word with its labels** as a program: split, read the vertices of the
tree part and the caps of the cap part, and assemble the pair. -/
def overlapTokProgram (X : XTables) {M tb : ℕ} (hT : TableBound X.toFoldTables M tb) (Tw : CapFold.TwTables)
    {M' tb' : ℕ} (hTw : CapFold.TwBound Tw M' tb') (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ)
    (tk : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (tv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (ck : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (cv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) : Program (List ExprToken × List ℕ) (List ℕ × (List (ℕ × List ℕ) × List (ℕ × List ℕ))) TLP OVO :=
  (overlapNatProgram X.toFoldTables Tw pk pv tk tv ck cv c₁).comp
    (((treeVerticesProgram hT).comp (projectFirst TLP TLP)).fanout
      ((CapFold.capVerticesTwProgram Tw hTw).comp (projectSecond TLP TLP)) |>.comp splitProgram)

/-- **The program computes the product pair** of a flat tree state and a cap system from the token
word of their record and its labels. -/
theorem overlapTokProgram_run (X : XTables) {M tb : ℕ} (hT : TableBound X.toFoldTables M tb)
    (Tw : CapFold.TwTables) {M' tb' : ℕ} (hTw : CapFold.TwBound Tw M' tb') (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ)
    (tk : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (tv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (ck : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (cv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) {n p m m' : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] {readers : Fin n → ℕ} {d : ℕ}
    (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {act : G → Fin n → ℕ → ℕ}
    (hout : ∀ k : Fin S.coupons, X.outLetters k.val = (S.output k).map Fin.val)
    (hact : ∀ (g : G) (a : Fin n) (i : ℕ), X.actNat (code g).val a.val i = act g a i)
    (hin : ∀ k : Fin S.coupons, k.val ∈ X.emptyIn ↔ S.input k = [])
    (hinT : ∀ k : Fin S.coupons, Tw.inLetters k.val = (S.input k).map Fin.val)
    (hmul : ∀ x y : G, Tw.mulNat (code x).val (code y).val = (code (x * y)).val)
    (hone : Tw.one = (code 1).val)
    (pieceOf : Fin n → List ℕ → Fin p) (hp : PieceTable pieceOf pk pv)
    (bt : TreeVertex S G → Fin m) (bc : CapVertex S G × List G → Fin m')
    {w : List (Fin n)} {t : Expr S [] w} (ht : Bend.IsFlatTreeState t) {c : Expr S w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels G readers (Expr.comp t c))
    (hbt : BlockTableX X.toFoldTables Tw code bt tk tv c₁ (treeSel act pieceOf t ℓ.2.1))
    (hbc : CapFold.CapBlockTable Tw code bc ck cv c₁ (treeSel act pieceOf t ℓ.2.1)) :
    (overlapTokProgram X hT Tw hTw pk pv tk tv ck cv c₁).run
        ((Expr.comp t c).tokens, (Expr.encode code hr (Expr.comp t c) ℓ).map Fin.val) =
      ((treeSel act pieceOf t ℓ.2.1).map Fin.val,
        ((treeBlockList act bt t ℓ.2.1).map fun b => (b.1.val, b.2),
          (capBlockListTw bc c ℓ.2.2).map fun b => (b.1.val, b.2))) := by
  simp only [overlapTokProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    splitProgram_run, splitTokens_comp code hr t c ℓ]
  rw [treeVerticesProgram_run hT code hr hout hact hin t ℓ.2.1,
    CapFold.capVerticesTwProgram_run Tw hTw code hr hinT hmul hone hc ℓ.2.2, overlapNatProgram_run]
  exact overlapNat_eq X.toFoldTables code hout Tw pieceOf pk pv hp bt tk tv bc ck cv c₁ ht ℓ.2.1 hbt hc ℓ.2.2 hbc

/-- The label word as naturals, as a program. -/
def labelValsProgram (d : ℕ) : Program (List (Fin d)) (List ℕ) (listBitEncoding (finBitEncoding d)) NL :=
  mapFramedList (SymPlGH.Problem.GraphMatrix.cableSlotValProgram d)

/-- Running `labelValsProgram d` gives the values of the labels. -/
theorem labelValsProgram_run (d : ℕ) (z : List (Fin d)) : (labelValsProgram d).run z = z.map Fin.val := by
  simp [labelValsProgram]

end TreeFold

end SymPlGH.Evaluation.Odd.Record
