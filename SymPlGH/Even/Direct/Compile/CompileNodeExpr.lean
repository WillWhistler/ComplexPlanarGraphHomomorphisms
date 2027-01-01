module

public import SymPlGH.Even.Direct.Compile.CompileAddresses
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# The expression of a node of a terminal drawing

Lemma 14.34 (the four kinds of nodes of the hierarchy) and
Lemma 14.22. A coupon node is an occurrence of kind `F` (`occExpr` of its datum
coupon) or a coupon of list `1`; an owner, an island owner included (Lemma 14.22: the owner `J_M` fed by
the vacuum `ω_N`), is read through its recipe, every coupon of the recipe an occurrence or a table
coupon of list `1` (`couponExpr`, `nodeExpr`); the physical coupons of an island (strips, COPY of the
strand) are coupons of list `1` on the rail letters and its decoders are occurrences. Every node represents its tensor
times its scale (`nodeScale`), given the table data for each kind (`nodeRep_nodeExpr`).

A table of list `1` may start strands at its outputs (Lemma 14.34: a strand ends at a leg of a
bounded coupon that is not
a continuation, or at a current argument of a transport, Lemma 14.24). Every strand has a start with a variable of the
text (Lemma 14.34), so the outputs of a table that start a strand on a letter of a reader line are read after the table:
the target word is written as a right spine of concatenations (`catSpine`, `spinePieces`), one piece per child, and the
pieces flagged by the node tables (`NodeTables.freshFlags`) are followed by the reader of their letter (`freshPiece`,
`freshReadOf`). The readers are identities on the word of the target (`freshReadOf_denotes`), so the coupon keeps its
table entry. A transport has a separate position at its current argument as well (Lemma 14.24): at a table whose outputs
are read, the pieces of the source flagged by the node tables (`NodeTables.inFlags`) are read before the table
(`inReadOf`, `couponExpr_of_in`), and these readers are identities on the word of the source (`inReadOf_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **The node data of the table** (for Theorem 29.2): the labels of list `1`, the datum coupon of an
occurrence between two words (inside a recipe) and of an occurrence coupon node on its port word, the
expressions of the coupon nodes of list `1`, the datum letter of a letter, and the outputs of the tables of list `1`
that start a strand read by a variable of the text. -/
structure NodeTables (S : CouponSignature n) where
  listOne : ℕ → Bool
  occOf : ℕ → Word → Word → Option (Fin S.coupons)
  occNode : ℕ → Word → Option (Fin S.coupons)
  listOneNode : WordProgram → (ℕ → ℕ) → ℕ → List (ℕ × Bool) → CExpr S
  /-- The datum letter of a letter, read by the reader of a fresh output. -/
  readLetter : Letter → Fin n
  /-- The pieces of the target of a table of list `1` read at the start of their strands, from its label and the
  numbers of the pieces of its source and its target. -/
  freshFlags : ℕ → ℕ → ℕ → List Bool
  /-- The labels of the decoders (for Theorem 29.2): an occurrence of such a label whose target ends with the leg of its
  strand is read at its output letters but the last (`decoderExpr`). -/
  decoder : ℕ → Bool := fun _ => false
  /-- The pieces of the source of a table of list `1` read at its input, from its label and the numbers of the pieces
 of its source and its target: the current argument of a transport (Lemma 14.24). -/
  inFlags : ℕ → ℕ → ℕ → List Bool := fun _ _ _ => []

/-- The node tables with the decoders at the labels of a list. -/
def NodeTables.withDecoders (NT : NodeTables S) (labels : List ℕ) : NodeTables S :=
  { NT with decoder := fun l => decide (l ∈ labels) }

/-! ## The pieces of a target -/

/-- **The pieces of a word written as a right spine** `.cat c₀ (.cat c₁ (… (.cat cₖ r)))`: the children `c₀ … cₖ`,
then the last node `r` unless it is the empty word, following at most `fuel` concatenations of earlier nodes. The
words of the pieces make up the word (`flatMap_catSpine`). -/
def catSpine (ws : WordProgram) : ℕ → ℕ → List ℕ
  | 0, a => [a]
  | f + 1, a =>
    match ws.getD a .empty with
    | .cat c r => if c < a ∧ r < a then c :: catSpine ws f r else [a]
    | .empty => []
    | _ => [a]

/-- An address with a nonempty node lies inside the program. -/
theorem lt_length_of_getD_ne_empty {ws : WordProgram} {a : ℕ} (h : ws.getD a .empty ≠ .empty) : a < ws.length := by
  by_contra h'
  exact h (List.getD_eq_default _ _ (by omega))

/-- **The words of the pieces of a spine make up its word.** -/
theorem flatMap_catSpine (ws : WordProgram) : ∀ (f a : ℕ), (catSpine ws f a).flatMap ws.word = ws.word a
  | 0, a => by simp [catSpine]
  | f + 1, a => by
      simp only [catSpine]
      cases hn : ws.getD a .empty with
      | cat c r =>
          have ha : a < ws.length := lt_length_of_getD_ne_empty (by rw [hn]; simp)
          simp only
          split_ifs with hcr
          · rw [List.flatMap_cons, flatMap_catSpine ws f r, WordProgram.word_node ws ha, hn]
            simp [WordNode.read, hcr.1, hcr.2]
          · simp
      | empty =>
          simp only [List.flatMap_nil]
          by_cases ha : a < ws.length
          · rw [WordProgram.word_node ws ha, hn]
            rfl
          · rw [WordProgram.word_of_le ws (by omega)]
      | letter x o => simp
      | dual x => simp

/-- **The pieces of the word at an address**: its spine, followed through the whole program. -/
def spinePieces (ws : WordProgram) (a : ℕ) : List ℕ := catSpine ws ws.length a

/-- The words of the spine pieces of an address concatenate to its word. -/
theorem flatMap_spinePieces (ws : WordProgram) (a : ℕ) : (spinePieces ws a).flatMap ws.word = ws.word a :=
  flatMap_catSpine ws ws.length a

/-- One piece of the target of a table: the reader of its letter when it is fresh, else the identity. -/
def freshPiece (rl : Letter → Fin n) (ws : WordProgram) (fresh : Bool) (c : ℕ) : CExpr S :=
  if fresh then .comp (.identity (c,false)) (.read (rl ((ws.word c).headD (0,false)))) else .identity (c,false)

/-- Expressions side by side, the first one first, right-nested; none for no expression. -/
def tensorList : List (CExpr S) → Option (CExpr S)
  | [] => none
  | [c] => some c
  | c :: cs => (tensorList cs).map (.tensor c)

/-- **The flags of the pieces of the target of a table** of list `1`: the node tables at the numbers of the pieces of
its source and its target. -/
def pieceFlags (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : List Bool :=
  NT.freshFlags l (spinePieces ws s).length (spinePieces ws t).length

/-- **The readers of the fresh outputs of a table of list `1`** (Lemma 14.34: every strand has a start with a
variable of the text): one piece per piece of the spine of its target, a reader at every fresh piece; none when
no piece is fresh. -/
def freshReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : Option (CExpr S) :=
  if (pieceFlags NT ws l s t).any id then
    tensorList (List.zipWith (freshPiece NT.readLetter ws) (pieceFlags NT ws l s t) (spinePieces ws t))
  else none

/-- **The flags of the pieces of the source of a table** of list `1`: one per piece of the spine of its source, from
the node tables at the numbers of the pieces of its source and its target. -/
def pieceInFlags (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : List Bool :=
  (List.range (spinePieces ws s).length).map fun j =>
    (NT.inFlags l (spinePieces ws s).length (spinePieces ws t).length).getD j false

/-- **The readers of the read inputs of a table of list `1`** (Lemma 14.24: a transport has a separate position at its
current argument): at a table whose outputs are read, one piece per piece of the spine of its source, a reader at every
read piece; none when no piece is read. -/
def inReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : Option (CExpr S) :=
  match freshReadOf NT ws l s t with
  | none => none
  | some _ =>
      if (pieceInFlags NT ws l s t).any id then
        tensorList (List.zipWith (freshPiece NT.readLetter ws) (pieceInFlags NT ws l s t) (spinePieces ws s))
      else none

/-- **A table of list `1` followed by the readers of its fresh outputs.** -/
def tableExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : CExpr S :=
  match freshReadOf NT ws l s t with
  | some r => .comp (.table l (s,false) (t,false)) r
  | none => .table l (s,false) (t,false)

/-- **The leg of a decoder** (for Theorem 29.2): at a label of the decoders, the last piece `r` of the concatenation at
the target address `t` of the occurrence `k`, when its word is one letter read at the last output letter of `k`. -/
def decoderLeg (NT : NodeTables S) (ws : WordProgram) (l t : ℕ) (k : Fin S.coupons) : Option ℕ :=
  if NT.decoder l then
    match ws.getD t .empty, (S.output k).getLast? with
    | .cat c r, some x => if c < t ∧ r < t ∧ (ws.word r).map NT.readLetter = [x] then some r else none
    | _, _ => none
  else none

/-- **The word at the target of a decoder** is that of the concatenation followed by the one letter of its leg, read
at the last output letter. -/
theorem decoderLeg_spec {NT : NodeTables S} {ws : WordProgram} {l t : ℕ} {k : Fin S.coupons} {r : ℕ}
    (h : decoderLeg NT ws l t k = some r) :
    NT.decoder l = true ∧ ∃ (c : ℕ) (y : Letter), ws.word t = ws.word c ++ [y] ∧ ws.word r = [y] ∧
      (S.output k).getLast? = some (NT.readLetter y) := by
  unfold decoderLeg at h
  by_cases hd : NT.decoder l = true
  · rw [ite_eq_left hd] at h
    refine ⟨hd, ?_⟩
    split at h
    · rename_i c r' x hn hx
      by_cases hc : c < t ∧ r' < t ∧ (ws.word r').map NT.readLetter = [x]
      · rw [ite_eq_left hc, Option.some.injEq] at h
        subst h
        obtain ⟨hct, hrt, hw⟩ := hc
        obtain ⟨y, hy⟩ : ∃ y, ws.word r' = [y] := by
          cases hwr : ws.word r' with
          | nil => rw [hwr] at hw; simp at hw
          | cons y ys =>
              rw [hwr] at hw
              cases ys with
              | nil => exact ⟨y, rfl⟩
              | cons _ _ => simp at hw
        have ht : t < ws.length := lt_length_of_getD_ne_empty (by rw [hn]; simp)
        refine ⟨c, y, ?_, hy, ?_⟩
        · rw [WordProgram.word_node ws ht, hn, ← hy]
          simp [WordNode.read, hct, hrt]
        · rw [hy] at hw
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
          rw [hx, hw]
      · rw [ite_eq_right hc] at h
        simp at h
    · simp at h
  · rw [ite_eq_right hd] at h
    simp at h

/-- **The concatenation of the output letters but the last with the leg of a decoder** is the output word, at the
datum letters of the words. -/
theorem dropLast_append_decoderLeg {NT : NodeTables S} {ws : WordProgram} {l t : ℕ} {k : Fin S.coupons} {r : ℕ}
    (h : decoderLeg NT ws l t k = some r) (lo : Letter → Fin n) (hout : S.output k = (ws.word t).map lo) :
    (S.output k).dropLast ++ (portWordAt ws (r,false)).map lo = S.output k := by
  obtain ⟨-, c, y, hw, hr, -⟩ := decoderLeg_spec h
  rw [hout, hw]
  simp [portWordAt, hr, List.map_append]

/-- The expression of a coupon of a recipe from the address `s` to the address `t`: a table of list `1` after the
readers of its read inputs and followed by the readers of its fresh outputs, or an occurrence, read at its output
letters but the last at a decoder whose target ends with the leg of its strand. -/
def couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : CExpr S :=
  if NT.listOne l then
    match inReadOf NT ws l s t with
    | some ri => .comp ri (tableExpr NT ws l s t)
    | none => tableExpr NT ws l s t
  else match NT.occOf l (ws.word s) (ws.word t) with
    | some k => match decoderLeg NT ws l t k with
      | some r => decoderExpr k r
      | none => occExpr k
    | none => .identity (s,false)

/-- **A coupon of a recipe of no decoder label is its occurrence.** -/
theorem decoderLeg_of_not {NT : NodeTables S} {ws : WordProgram} {l t : ℕ} (k : Fin S.coupons)
    (hd : NT.decoder l = false) : decoderLeg NT ws l t k = none := by
  simp [decoderLeg, hd]

/-- **The leg of a decoder** at a target written as the concatenation of a word with a word of one letter, read at
the last output letter of the occurrence. -/
theorem decoderLeg_of_cat {NT : NodeTables S} {ws : WordProgram} {l t c r : ℕ} {k : Fin S.coupons} {x : Fin n}
    (hd : NT.decoder l = true) (ht : ws.getD t .empty = .cat c r) (hc : c < t) (hr : r < t)
    (hx : (ws.word r).map NT.readLetter = [x]) (hlast : (S.output k).getLast? = some x) :
    decoderLeg NT ws l t k = some r := by
  unfold decoderLeg
  rw [ite_eq_left hd, ht, hlast]
  exact ite_eq_left ⟨hc, hr, hx⟩

/-- A table whose outputs are not read reads no input. -/
theorem inReadOf_of_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (h : freshReadOf NT ws l s t = none) :
    inReadOf NT ws l s t = none := by
  simp [inReadOf, h]

/-- Without a fresh read, the table expression is the bare table. -/
theorem tableExpr_of_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (h : freshReadOf NT ws l s t = none) :
    tableExpr NT ws l s t = .table l (s,false) (t,false) := by
  simp [tableExpr, h]

/-- With a fresh read, the table expression is the table followed by the read. -/
theorem tableExpr_of_some {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : tableExpr NT ws l s t = .comp (.table l (s,false) (t,false)) r := by
  simp [tableExpr, h]

/-- For a list-one label without a fresh read, the coupon expression is the bare table. -/
theorem couponExpr_of_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (hl : NT.listOne l = true)
    (h : freshReadOf NT ws l s t = none) : couponExpr NT ws l s t = .table l (s,false) (t,false) := by
  simp [couponExpr, hl, inReadOf_of_none h, tableExpr_of_none h]

/-- **A table reading inputs is its readers of the inputs, then the table with the readers of its outputs.** -/
theorem couponExpr_of_in {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {ri : CExpr S}
    (hl : NT.listOne l = true) (hin : inReadOf NT ws l s t = some ri) :
    couponExpr NT ws l s t = .comp ri (tableExpr NT ws l s t) := by
  simp [couponExpr, hl, hin]

/-- A table of list `1` reading no input is its table with the readers of its outputs. -/
theorem couponExpr_of_noIn {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (hl : NT.listOne l = true)
    (hin : inReadOf NT ws l s t = none) : couponExpr NT ws l s t = tableExpr NT ws l s t := by
  simp [couponExpr, hl, hin]

/-- **A decoder is read beside the identity of its leg** (Lemma 14.22) at a target written as the concatenation of a
word with a word of one letter, the last output letter of its occurrence. -/
theorem couponExpr_decoder_of_cat {NT : NodeTables S} {ws : WordProgram} {l s t c r : ℕ} {k : Fin S.coupons}
    {x : Fin n} (hl : NT.listOne l = false) (hk : NT.occOf l (ws.word s) (ws.word t) = some k)
    (hd : NT.decoder l = true) (ht : ws.getD t .empty = .cat c r) (hc : c < t) (hr : r < t)
    (hx : (ws.word r).map NT.readLetter = [x]) (hlast : (S.output k).getLast? = some x) :
    couponExpr NT ws l s t = decoderExpr k r := by
  simp [couponExpr, hl, hk, decoderLeg_of_cat hd ht hc hr hx hlast]

/-- A fresh read exists exactly when some piece flag is set and the tensor of the fresh pieces is
the read. -/
theorem freshReadOf_some {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : (pieceFlags NT ws l s t).any id = true ∧
      tensorList (List.zipWith (freshPiece NT.readLetter ws) (pieceFlags NT ws l s t) (spinePieces ws t)) = some r := by
  unfold freshReadOf at h
  by_cases hany : (pieceFlags NT ws l s t).any id = true
  · simp only [hany, ↓reduceIte] at h
    exact ⟨hany, h⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- **A table without fresh pieces keeps its exact shape.** -/
theorem freshReadOf_eq_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ}
    (h : ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false) : freshReadOf NT ws l s t = none := by
  unfold freshReadOf
  have hany : (pieceFlags NT ws l s t).any id = false := by
    rw [Bool.eq_false_iff]
    simp only [ne_eq, List.any_eq_true, id_eq, not_exists, not_and]
    intro b hb hb'
    rw [h _ _ b hb] at hb'
    exact Bool.false_ne_true hb'
  simp [hany]

/-- An input read implies a fresh read, a set input flag, and the tensor of the input pieces. -/
theorem inReadOf_some {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {ri : CExpr S}
    (h : inReadOf NT ws l s t = some ri) : (∃ r, freshReadOf NT ws l s t = some r) ∧
      (pieceInFlags NT ws l s t).any id = true ∧
      tensorList (List.zipWith (freshPiece NT.readLetter ws) (pieceInFlags NT ws l s t) (spinePieces ws s)) =
        some ri := by
  unfold inReadOf at h
  cases hr : freshReadOf NT ws l s t with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some r =>
      rw [hr] at h
      simp only at h
      by_cases hany : (pieceInFlags NT ws l s t).any id = true
      · simp only [hany, ↓reduceIte] at h
        exact ⟨⟨r, rfl⟩, hany, h⟩
      · simp only [hany, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- **A table without read input pieces reads no input.** -/
theorem inReadOf_eq_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ}
    (h : ∀ ns nt, ∀ b ∈ NT.inFlags l ns nt, b = false) : inReadOf NT ws l s t = none := by
  have hg : ∀ j, (NT.inFlags l (spinePieces ws s).length (spinePieces ws t).length).getD j false = false := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases hj : (NT.inFlags l (spinePieces ws s).length (spinePieces ws t).length)[j]? with
    | none => rfl
    | some b' => exact h _ _ b' (List.mem_of_getElem? hj)
  have hany : (pieceInFlags NT ws l s t).any id = false := by
    rw [List.any_eq_false]
    intro b hb
    simp only [pieceInFlags, List.mem_map, List.mem_range] at hb
    obtain ⟨j, -, rfl⟩ := hb
    rw [hg j]
    exact Bool.false_ne_true
  unfold inReadOf
  cases freshReadOf NT ws l s t <;> simp [hany]

section TensorIdentity

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ}

/-- Identities side by side are the identity. -/
theorem wdenotes_tensor_id {c c' : CExpr S} {U V : Word}
    (h : WDenotes dim mat X ws c U U fun o i => if o = i then 1 else 0)
    (h' : WDenotes dim mat X ws c' V V fun o i => if o = i then 1 else 0)
    (fU : Fits dim X.letterOf D U) (fV : Fits dim X.letterOf D V) :
    WDenotes dim mat X ws (.tensor c c') (U ++ V) (U ++ V) fun o i => if o = i then 1 else 0 := by
  refine (wdenotes_tensor h h').congr_valid (fU.append fV) (fU.append fV) fun o i ho hi => ?_
  obtain ⟨x,y,rfl,hx,hy⟩ := valid_append_iff.mp ho
  obtain ⟨x',y',rfl,hx',hy'⟩ := valid_append_iff.mp hi
  simp only [List.take_left' hx.length, List.drop_left' hx.length, List.take_left' hx'.length,
    List.drop_left' hx'.length]
  by_cases h1 : x = x'
  · subst h1
    by_cases h2 : y = y'
    · subst h2; simp
    · simp [h2]
  · have : ¬ x ++ y = x' ++ y' := fun e => h1 (List.append_inj e (by rw [hx.length, hx'.length])).1
    simp [h1, this]

end TensorIdentity

variable {K : Type} [Field K] [StarRing K]

/-- **The expression of a node** of a drawing over the word program `ws` (ribbons at `addr`, recipe
addresses at `ra`; `ws₀` the word program of the drawing). -/
def nodeExpr (NT : NodeTables S) (_T : ReplayTable K) (_ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (v : MacroVertex) : CExpr S :=
  match v.1 with
  | .inl l =>
    if NT.listOne l then NT.listOneNode ws addr l v.2
    else match NT.occNode l (rowWord ws addr v.2) with
      | some k => occExpr k
      | none => .identity (0,false)
  | .inr recipe => translateRecipeAt ra (couponExpr NT ws) recipe

variable {dim : Fin n → ℕ} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S}

omit [StarRing K] in
/-- **A coupon of a recipe denotes its table entries**, from the table data: a coupon of list `1`
through the expansion of the table followed by the readers of its fresh outputs, an occurrence through its datum
coupon. -/
theorem couponExpr_denotes (A : Alphabet K) (NT : NodeTables S) {ws ws₀ : WordProgram} (ra : ℕ → ℕ)
    {l s t : ℕ} (hs : ws.word (ra s) = ws₀.word s) (ht : ws.word (ra t) = ws₀.word t)
    (hfresh : NT.listOne l = true → ∀ r, freshReadOf NT ws l (ra s) (ra t) = some r →
      WDenotes dim mat X ws r (ws₀.word t) (ws₀.word t) fun o i => if o = i then 1 else 0)
    (hinRead : NT.listOne l = true → ∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri →
      WDenotes dim mat X ws ri (ws₀.word s) (ws₀.word s) fun o i => if o = i then 1 else 0)
    (fU : Fits dim X.letterOf A.dim (ws₀.word s))
    (fV : Fits dim X.letterOf A.dim (ws₀.word t))
    (tableRep : NT.listOne l = true → ∃ e, X.table l (ws₀.word s) (ws₀.word t) = some e ∧
      MapRep dim mat e (A.coupon l (ws₀.word s) (ws₀.word t)))
    (occRep : NT.listOne l = false → ∃ k, NT.occOf l (ws₀.word s) (ws₀.word t) = some k ∧
      S.input k = (ws₀.word s).map X.letterOf ∧ S.output k = (ws₀.word t).map X.letterOf ∧
      MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k) (A.coupon l (ws₀.word s) (ws₀.word t))) :
    WDenotes dim mat X ws (couponExpr NT ws l (ra s) (ra t)) (ws₀.word s) (ws₀.word t)
      (A.coupon l (ws₀.word s) (ws₀.word t)) := by
  unfold couponExpr
  cases hl : NT.listOne l
  · obtain ⟨k,hk,hin,hout,rep⟩ := occRep hl
    simp only [Bool.false_eq_true, ↓reduceIte, hs, ht, hk]
    cases hd : decoderLeg NT ws l (ra t) k with
    | none => exact (denotes_occExpr (X := X) (ws := ws) k rep).cast hin hout
    | some r =>
        have hr := dropLast_append_decoderLeg hd X.letterOf (by rw [hout, ht])
        exact (denotes_decoderExpr (X := X) (ws := ws) k r rep hr).cast hin hout
  · simp only [↓reduceIte]
    rw [← hs, ← ht] at tableRep ⊢
    rw [← ht] at hfresh fV
    rw [← hs] at hinRead fU
    obtain ⟨e,he,rep⟩ := tableRep hl
    have htab := denotes_table (X := X) (ws := ws) l (ra s,false) (ra t,false) he rep
    have htab' : WDenotes dim mat X ws (.table l (ra s,false) (ra t,false)) (ws.word (ra s)) (ws.word (ra t))
        (A.coupon l (ws.word (ra s)) (ws.word (ra t))) :=
      htab.cast (by simp [portWordAt]) (by simp [portWordAt])
    have htp : WDenotes dim mat X ws (tableExpr NT ws l (ra s) (ra t)) (ws.word (ra s)) (ws.word (ra t))
        (A.coupon l (ws.word (ra s)) (ws.word (ra t))) := by
      unfold tableExpr
      cases hr : freshReadOf NT ws l (ra s) (ra t) with
      | none => exact htab'
      | some r =>
          have hc := wdenotes_comp (D := A.dim) htab' (hfresh hl r hr) fV
          refine Denotes.congr hc fun o i => ?_
          exact MagicBlocks.sumOver_delta A.dim _ _ (valid_idxList _ fV o) _
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none => exact htp
    | some ri =>
        have hc := wdenotes_comp (D := A.dim) (hinRead hl ri hi) htp fU
        refine Denotes.congr hc fun o i => ?_
        rw [← MagicBlocks.sumOver_delta A.dim _ _ (valid_idxList _ fU i)
          (fun m => A.coupon l (ws.word (ra s)) (ws.word (ra t)) (idxList dim _ o) m)]
        refine sumOver_congr A.dim _ fun m _ => ?_
        by_cases e : m = idxList dim _ i
        · subst e; simp
        · simp [e, Ne.symm e]

omit [StarRing K] in
variable {D : ℕ → ℕ} in
/-- **The readers of the fresh pieces of a target are the identity** on the word of the pieces, when every fresh
piece is one letter read at its datum letter. -/
theorem wdenotes_freshPieces {ws : WordProgram} (rl : Letter → Fin n) (hrl : ∀ a, rl a = X.letterOf a) :
    ∀ (fl : List Bool) (ps : List ℕ), fl.length = ps.length →
      (∀ p ∈ fl.zip ps, p.1 = true → ∃ x, ws.word p.2 = [x]) →
      Fits dim X.letterOf D (ps.flatMap ws.word) →
      ∀ r, tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r →
        WDenotes dim mat X ws r (ps.flatMap ws.word) (ps.flatMap ws.word) fun o i => if o = i then 1 else 0
  | [], [], _, _, _, r, h => by simp [tensorList] at h
  | b :: fl, c :: ps, hl, hx, fit, r, h => by
      have fc : Fits dim X.letterOf D (ws.word c) := fun a ha => fit a (by simp [ha])
      have fps : Fits dim X.letterOf D (ps.flatMap ws.word) := fun a ha => fit a (by simp at ha ⊢; tauto)
      have piece : WDenotes dim mat X ws (freshPiece rl ws b c) (ws.word c) (ws.word c)
          fun o i => if o = i then 1 else 0 := by
        unfold freshPiece
        cases b
        · exact (wdenotes_identity (c, false)).cast (by simp [portWordAt]) (by simp [portWordAt])
        · obtain ⟨x, hxw⟩ := hx (true, c) (by simp) rfl
          have hxw' : portWordAt ws (c, false) = [x] := by simp [portWordAt, hxw]
          have i1 := (wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) (c, false)).cast hxw' hxw'
          have fx : Fits dim X.letterOf D [x] := by rw [← hxw]; exact fc
          simp only [↓reduceIte, hxw, List.headD_cons, hrl]
          have r1 : WDenotes dim mat X ws (.read (X.letterOf x)) [x] [x] fun o i => if o = i then 1 else 0 :=
            denotes_read (X.letterOf x)
          exact (wdenotes_comp i1 r1 fx).congr_valid fx fx fun o i ho _ =>
            MagicBlocks.sumOver_delta D [x] o ho (fun m => if m = i then 1 else 0)
      cases ps with
      | nil =>
          cases fl with
          | nil =>
              simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
              subst h
              simpa using piece
          | cons _ _ => simp at hl
      | cons c' ps' =>
          cases fl with
          | nil => simp at hl
          | cons b' fl' =>
              simp only [List.zipWith_cons_cons] at h
              unfold tensorList at h
              cases hr : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl' ps') with
              | none => rw [hr] at h; simp at h
              | some r' =>
                  rw [hr] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  have ih := wdenotes_freshPieces rl hrl (b' :: fl') (c' :: ps') (by simpa using hl)
                    (fun p hp hb => hx p (List.mem_cons_of_mem _ hp) hb) fps r' (by
                      simp only [List.zipWith_cons_cons]; exact hr)
                  exact (wdenotes_tensor_id piece ih fc fps).cast (by simp) (by simp)
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- A member of a zip comes from a common index of the two lists. -/
theorem mem_zip_getD {fl : List Bool} {ps : List ℕ} {p : Bool × ℕ} (hp : p ∈ fl.zip ps) :
    ∃ j, ps[j]? = some p.2 ∧ fl.getD j false = p.1 := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  rw [List.getElem?_zip_eq_some] at hj
  obtain ⟨h1, h2⟩ := hj
  exact ⟨j, h2, by simp [List.getD_eq_getElem?_getD, h1]⟩

omit [StarRing K] in
variable {D : ℕ → ℕ} in
/-- **The readers of the fresh outputs of a table are the identity** on the word of its target, when the flags
are one per piece of the spine, every fresh piece is one letter, and the readers read the datum letters. -/
theorem freshReadOf_denotes {NT : NodeTables S} {ws : WordProgram} (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    {l s t : ℕ} (hlen : (pieceFlags NT ws l s t).length = (spinePieces ws t).length)
    (hone : ∀ j c, (spinePieces ws t)[j]? = some c → (pieceFlags NT ws l s t).getD j false = true →
      (ws.word c).length = 1)
    (fit : Fits dim X.letterOf D (ws.word t)) (r : CExpr S) (hr : freshReadOf NT ws l s t = some r) :
    WDenotes dim mat X ws r (ws.word t) (ws.word t) fun o i => if o = i then 1 else 0 := by
  have h := wdenotes_freshPieces (dim := dim) (mat := mat) (D := D) NT.readLetter hrl (pieceFlags NT ws l s t)
    (spinePieces ws t) hlen (fun p hp hb => ?_) (by rw [flatMap_spinePieces]; exact fit) r (freshReadOf_some hr).2
  · rwa [flatMap_spinePieces] at h
  · obtain ⟨j, hj, hf⟩ := mem_zip_getD hp
    have h1 := hone j p.2 hj (by rw [hf, hb])
    exact List.length_eq_one_iff.mp h1

omit [StarRing K] in
variable {D : ℕ → ℕ} in
/-- **The readers of the read inputs of a table are the identity** on the word of its source, when every read piece is
one letter and the readers read the datum letters. -/
theorem inReadOf_denotes {NT : NodeTables S} {ws : WordProgram} (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    {l s t : ℕ} (hone : ∀ j c, (spinePieces ws s)[j]? = some c → (pieceInFlags NT ws l s t).getD j false = true →
      (ws.word c).length = 1)
    (fit : Fits dim X.letterOf D (ws.word s)) (ri : CExpr S) (hri : inReadOf NT ws l s t = some ri) :
    WDenotes dim mat X ws ri (ws.word s) (ws.word s) fun o i => if o = i then 1 else 0 := by
  have hlen : (pieceInFlags NT ws l s t).length = (spinePieces ws s).length := by simp [pieceInFlags]
  have h := wdenotes_freshPieces (dim := dim) (mat := mat) (D := D) NT.readLetter hrl (pieceInFlags NT ws l s t)
    (spinePieces ws s) hlen (fun p hp hb => ?_) (by rw [flatMap_spinePieces]; exact fit) ri (inReadOf_some hri).2.2
  · rwa [flatMap_spinePieces] at h
  · obtain ⟨j, hj, hf⟩ := mem_zip_getD hp
    have h1 := hone j p.2 hj (by rw [hf, hb])
    exact List.length_eq_one_iff.mp h1

/-- The addresses of a recipe triple are addresses of the recipe. -/
theorem recipeTriples_addresses : ∀ (e : SymPlGH.Record.Direct.Expr) (c : ℕ × ℕ × ℕ), c ∈ recipeTriples e →
    c.2.1 ∈ e.addresses ∧ c.2.2 ∈ e.addresses
  | .coupon l s t, c, hc => by
    simp only [recipeTriples, List.mem_singleton] at hc
    subst hc
    simp [Expr.addresses]
  | .identity _, _, hc => by simp [recipeTriples] at hc
  | .cup _, _, hc => by simp [recipeTriples] at hc
  | .cap _, _, hc => by simp [recipeTriples] at hc
  | .comp f g, c, hc => by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a,b⟩ := recipeTriples_addresses f c hc
      exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
    · obtain ⟨a,b⟩ := recipeTriples_addresses g c hc
      exact ⟨List.mem_append_right _ a,List.mem_append_right _ b⟩
  | .tensor f g, c, hc => by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a,b⟩ := recipeTriples_addresses f c hc
      exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
    · obtain ⟨a,b⟩ := recipeTriples_addresses g c hc
      exact ⟨List.mem_append_right _ a,List.mem_append_right _ b⟩

/-- **Every node of a terminal drawing represents its scaled tensor** (for Lemma 14.13), given the
table data for its kind: a coupon node of list `1` by its expression, an occurrence coupon node by its
datum coupon, an owner read through its recipe by the typedness of the recipe and the data of its
coupons, the readers of the fresh outputs of its tables being identities; an island owner has the scale `1`. -/
theorem nodeRep_nodeExpr (T : ReplayTable K) (turns : GenuineTurns dim mat X T.alphabet.dim) (NT : NodeTables S)
    (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → K) (good : ℕ → Prop)
    (fitGood : ∀ a : Letter, good a.1 → dim (X.letterOf a) = T.alphabet.dim a.1)
    {m : Macro} (well : m.WellFormed) {ws : WordProgram} {addr ra : ℕ → ℕ}
    (hword : ∀ e ∈ m.ribbonNames, ws.word (addr e) = macroWord m e) {v : MacroVertex} (hv : v ∈ m.2.2)
    (listOneRep : ∀ l, v.1 = .inl l → NT.listOne l = true →
      NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := T.alphabet.dim) (addr := addr) v.2
        (NT.listOneNode ws addr l v.2) fun col => vertexTensor T.alphabet m.1 (macroWord m) col v)
    (occNodeRep : ∀ l, v.1 = .inl l → NT.listOne l = false → ∃ k,
      NT.occNode l (v.2.flatMap (portWord (macroWord m))) = some k ∧ S.input k = [] ∧
      S.output k = (v.2.flatMap (portWord (macroWord m))).map X.letterOf ∧
      Fits dim X.letterOf T.alphabet.dim (v.2.flatMap (portWord (macroWord m))) ∧
      MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k)
        fun o _ => T.alphabet.coupon l [] (v.2.flatMap (portWord (macroWord m))) o [])
    (islandOne : ∀ recipe, v.1 = .inr recipe → T.IsIslandRecipe m.1 recipe = true → islandScale m.1 recipe = 1)
    (ownerRep : ∀ recipe, v.1 = .inr recipe →
      RecipeTyped m.1 recipe (v.2.flatMap (portWord (macroWord m))) ∧
      (∀ w ∈ recipe.addresses, ws.word (ra w) = m.1.word w) ∧
      (∀ w ∈ recipe.addresses, ∀ a ∈ m.1.word w, good a.1) ∧
      Fits dim X.letterOf T.alphabet.dim (v.2.flatMap (portWord (macroWord m))) ∧
      ∀ c ∈ recipeTriples recipe,
        (NT.listOne c.1 = true → ∃ e, X.table c.1 (m.1.word c.2.1) (m.1.word c.2.2) = some e ∧
          MapRep dim mat e (T.alphabet.coupon c.1 (m.1.word c.2.1) (m.1.word c.2.2))) ∧
        (NT.listOne c.1 = false → ∃ k, NT.occOf c.1 (m.1.word c.2.1) (m.1.word c.2.2) = some k ∧
          S.input k = (m.1.word c.2.1).map X.letterOf ∧ S.output k = (m.1.word c.2.2).map X.letterOf ∧
          MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k)
            (T.alphabet.coupon c.1 (m.1.word c.2.1) (m.1.word c.2.2))) ∧
        (NT.listOne c.1 = true → ∀ r, freshReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) = some r →
          WDenotes dim mat X ws r (m.1.word c.2.2) (m.1.word c.2.2) fun o i => if o = i then 1 else 0) ∧
        (NT.listOne c.1 = true → ∀ ri, inReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) = some ri →
          WDenotes dim mat X ws ri (m.1.word c.2.1) (m.1.word c.2.1) fun o i => if o = i then 1 else 0)) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := T.alphabet.dim) (addr := addr) v.2
      (nodeExpr NT T m.1 ws addr ra v)
      fun col => nodeScale T islandScale m.1 v * vertexTensor T.alphabet m.1 (macroWord m) col v := by
  obtain ⟨kind,ports⟩ := v
  cases kind with
  | inl l =>
    have one : ∀ col, nodeScale T islandScale m.1 (Sum.inl l,ports) * vertexTensor T.alphabet m.1 (macroWord m) col
        (Sum.inl l,ports) = vertexTensor T.alphabet m.1 (macroWord m) col (Sum.inl l,ports) := by
      intro col; simp [nodeScale]
    unfold nodeExpr
    cases hl : NT.listOne l
    · obtain ⟨k,hk,hin,hout,fitRow,rep⟩ := occNodeRep l rfl hl
      have hrow := rowWord_drawing_at well hword hv
      simp only [hl, Bool.false_eq_true, ↓reduceIte, hrow, hk]
      exact (nodeRep_occurrenceAt T.alphabet well hword hv k hin hout fitRow rep).congr fun col _ => (one col).symm
    · simp only [hl, ↓reduceIte]
      exact (listOneRep l rfl hl).congr fun col _ => (one col).symm
  | inr recipe =>
    unfold nodeExpr
    obtain ⟨typed,hra,goodW,fitRow,cpn⟩ := ownerRep recipe rfl
    have one : ∀ col, nodeScale T islandScale m.1 (Sum.inr recipe,ports) * vertexTensor T.alphabet m.1 (macroWord m) col
        (Sum.inr recipe,ports) = vertexTensor T.alphabet m.1 (macroWord m) col (Sum.inr recipe,ports) := by
      intro col
      cases hi : T.IsIslandRecipe m.1 recipe
      · simp [nodeScale, hi]
      · simp [nodeScale, hi, islandOne recipe rfl hi]
    refine (nodeRep_ownerAt T.alphabet turns (couponExpr NT ws) good fitGood well hword ra hv typed hra goodW fitRow
      fun c hc => ?_).congr fun col _ => (one col).symm
    obtain ⟨hs,ht⟩ := recipeTriples_addresses recipe c hc
    exact couponExpr_denotes T.alphabet NT ra (hra _ hs) (hra _ ht) (cpn c hc).2.2.1 (cpn c hc).2.2.2
      (fun a ha => fitGood a (goodW _ hs a ha)) (fun a ha => fitGood a (goodW _ ht a ha)) (cpn c hc).1 (cpn c hc).2.1

end SymPlGH.Record.Direct
