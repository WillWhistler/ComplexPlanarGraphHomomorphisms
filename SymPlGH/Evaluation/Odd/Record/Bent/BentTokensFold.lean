module

public import SymPlGH.Evaluation.Odd.Record.BendingTokens

/-!
# The token word of the bent record by a stack reading

Lemma 15.18 (the record is printed in polynomial time),
Lemmas 15.18 and 15.23 (the bent shape).

The token word of the bent record (`Bend.bentTokens`) is computed from the token word of the
unbent record. The postfix tokens are read with a stack whose entries carry, for the expression read
so far, the coded bent data of `Bend.bentData` (tokens, gaps, final pairs, letters as naturals), a
descriptor of its shape recognising the grow step `(id l ⊗ coupon k) ⊗ id r` and the read step
`(id l ⊗ read a) ⊗ id r`, and its number of tokens (`bstep`, `foldl_bstep`). On a tree state the
data is the coded `bentData` (`dataE_toExpr`); on the record `t ≫ c` it is that of `t`, and the
tokens of `c` are the tokens after those of `t`. The caps of the pairs are printed in closed form
(`closeTokensN`, `pairTokensN`). All letters, coupons and their images under the bending maps are
read from finite tables (`BTables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace BentFold

open Bend

/-- Gaps of a word: for every letter, the letters of the pairs before it. -/
abbrev Gaps := List (List ℕ × ℕ)

/-- Coded bent data: tokens, gaps and the final pairs. -/
abbrev BData := List ExprToken × (Gaps × List ℕ)

/-- A descriptor: a tag and a list of naturals. -/
abbrev BDesc := ℕ × List ℕ

/-- An entry of the stack: the bent data, the descriptor and the number of tokens. -/
abbrev BEntry := BData × (BDesc × ℕ)

/-- **The tables of the bent printer**: the duals of the letters, the images of the coupons under the
embedding and under the rotation, the caps of the letters, the output and the input letters of the
coupons, and the number of coupons. -/
structure BTables where
  dualT : List ℕ
  embT : List ℕ
  bentT : List ℕ
  capT : List ℕ
  outT : List (List ℕ)
  inT : List (List ℕ)
  coupons : ℕ

variable (X : BTables)

/-- The dual of a letter, read from the tables. -/
def BTables.dualN (a : ℕ) : ℕ := X.dualT.getD a 0
/-- The embedding of a coupon number, read from the tables. -/
def BTables.embN (k : ℕ) : ℕ := X.embT.getD k 0
/-- The bent coupon of a coupon number, read from the tables. -/
def BTables.bentN (k : ℕ) : ℕ := X.bentT.getD k 0
/-- The cap of a letter, read from the tables. -/
def BTables.capN (a : ℕ) : ℕ := X.capT.getD a 0
/-- The output word of a coupon, read from the tables. -/
def BTables.outN (k : ℕ) : List ℕ := X.outT.getD k []
/-- The input letter of a coupon, read from the tables. -/
def BTables.inA (k : ℕ) : ℕ := (X.inT.getD k []).getD 0 0

/-- The letters of pairs `a a^v`. -/
def pairsWordN (ps : List ℕ) : List ℕ := ps.flatMap fun a => [a, X.dualN a]

/-- A word of letters, each preceded by the pairs of its gap, and a final gap. -/
def gapWordN (G : Gaps) (fin : List ℕ) : List ℕ :=
  G.flatMap (fun e => pairsWordN X e.1 ++ [e.2]) ++ pairsWordN X fin

/-- Put the pairs `ps` in front of the first gap. -/
def prefixGapN (ps : List ℕ) : Gaps → List ℕ → Gaps × List ℕ
  | [], fin => ([], ps ++ fin)
  | (q, x) :: G, fin => ((ps ++ q, x) :: G, fin)

/-- The letters `V` with the gap `ps` before the first, followed by `(G, fin)`. -/
def attachN (ps V : List ℕ) (G : Gaps) (fin : List ℕ) : Gaps × List ℕ :=
  match V with
  | [] => prefixGapN ps G fin
  | v :: V => ((ps, v) :: V.map (fun x => ([], x)) ++ G, fin)

/-- The tokens of a gap step. -/
def gapStepN (l : List ℕ) (mid : ExprToken) (r : List ℕ) : List ExprToken :=
  [(1, l), mid, (4, []), (1, r), (4, [])]

/-- The bent data of a state. -/
def stateD (k : ℕ) : BData := ([(0, [X.embN k])], ((X.outN k).map fun x => ([], x), []))

/-- The bent data of a grow step at `l` with the coupon `k`. -/
def growD (D : BData) (l k : ℕ) : BData :=
  ((D.1 ++ gapStepN (gapWordN X (D.2.1.take l) [] ++ pairsWordN X ((D.2.1.drop l).headD ([], X.inA k)).1 ++
        [X.inA k]) (0, [X.bentN k]) (gapWordN X (D.2.1.drop (l + 1)) D.2.2) ++ [(3, [])] ++
      gapStepN (gapWordN X (D.2.1.take l) [] ++ pairsWordN X ((D.2.1.drop l).headD ([], X.inA k)).1)
        (2, [X.inA k]) ([X.dualN (X.inA k)] ++ X.outN k ++ gapWordN X (D.2.1.drop (l + 1)) D.2.2) ++
        [(3, [])] ++
      gapStepN (gapWordN X (D.2.1.take l) [] ++ pairsWordN X ((D.2.1.drop l).headD ([], X.inA k)).1 ++
        [X.inA k]) (2, [X.dualN (X.inA k)]) (X.outN k ++ gapWordN X (D.2.1.drop (l + 1)) D.2.2) ++
        [(3, [])]),
    (D.2.1.take l ++ (attachN (((D.2.1.drop l).headD ([], X.inA k)).1 ++ [X.inA k]) (X.outN k)
        (D.2.1.drop (l + 1)) D.2.2).1,
      (attachN (((D.2.1.drop l).headD ([], X.inA k)).1 ++ [X.inA k]) (X.outN k)
        (D.2.1.drop (l + 1)) D.2.2).2))

/-- The bent data of a read step at `l` on the letter `a`. -/
def readD (D : BData) (l a : ℕ) : BData :=
  (D.1 ++ gapStepN (gapWordN X (D.2.1.take l) [] ++ pairsWordN X ((D.2.1.drop l).headD ([], a)).1) (2, [a])
      (gapWordN X (D.2.1.drop (l + 1)) D.2.2) ++ [(3, [])], D.2.1, D.2.2)

/-- The bent data of a juxtaposition. -/
def juxD (D D' : BData) : BData :=
  (D.1 ++ D'.1 ++ [(4, [])], D.2.1 ++ (prefixGapN D.2.2 D'.2.1 D'.2.2).1, (prefixGapN D.2.2 D'.2.1 D'.2.2).2)

/-- The bent data of a composition with a right factor of descriptor `d`. -/
def compD (D : BData) (d : BDesc) : BData :=
  if d.1 = 7 then growD X D (d.2.getD 0 0) (d.2.getD 1 0)
  else if d.1 = 8 then readD X D (d.2.getD 0 0) (d.2.getD 1 0)
  else D

/-- The descriptor of a leaf token. -/
def leafB (tok : ExprToken) : BDesc :=
  if tok.1 = 0 then (0, [tok.2.getD 0 0])
  else if tok.1 = 1 then (1, [tok.2.length])
  else if tok.1 = 2 then (2, [tok.2.getD 0 0])
  else (9, [])

/-- The descriptor of a tensor product: `5` for `id l ⊗ coupon k`, `6` for `id l ⊗ read a`, `7` for
`(id l ⊗ coupon k) ⊗ id r`, `8` for `(id l ⊗ read a) ⊗ id r`. -/
def tensB (df dg : BDesc) : BDesc :=
  if df.1 = 1 ∧ dg.1 = 0 then (5, [df.2.getD 0 0, dg.2.getD 0 0])
  else if df.1 = 1 ∧ dg.1 = 2 then (6, [df.2.getD 0 0, dg.2.getD 0 0])
  else if df.1 = 5 ∧ dg.1 = 1 then (7, [df.2.getD 0 0, df.2.getD 1 0])
  else if df.1 = 6 ∧ dg.1 = 1 then (8, [df.2.getD 0 0, df.2.getD 1 0])
  else (4, [])

/-- The empty entry. -/
def emptyE : BEntry := (([], ([], [])), ((0, []), 0))

/-- **One token of the stack reading.** -/
def bstep (st : List BEntry) (tok : ExprToken) : List BEntry :=
  if tok.1 = 3 then
    ((compD X (st[1]?.getD emptyE).1 (st[0]?.getD emptyE).2.1,
      ((3, [(st[1]?.getD emptyE).2.2]), (st[1]?.getD emptyE).2.2 + (st[0]?.getD emptyE).2.2 + 1))) :: st.drop 2
  else if tok.1 = 4 then
    ((juxD (st[1]?.getD emptyE).1 (st[0]?.getD emptyE).1,
      (tensB (st[1]?.getD emptyE).2.1 (st[0]?.getD emptyE).2.1,
        (st[1]?.getD emptyE).2.2 + (st[0]?.getD emptyE).2.2 + 1))) :: st.drop 2
  else if tok.1 = 0 then (stateD X (tok.2.getD 0 0), (leafB tok, 1)) :: st
  else (([], ([], [])), (leafB tok, 1)) :: st

/-- The rename of a coupon token by the embedding table. -/
def embTokN (tok : ExprToken) : ExprToken :=
  match tok with
  | (0, [k]) => if k < X.coupons then (0, [X.embN k]) else tok
  | _ => tok

/-- The tokens of the caps of a gap before a costate with tokens `ks`. -/
def closeTokensN (pre : List ℕ) : List ℕ → List ℕ → List ExprToken → List ExprToken
  | [], _, ks => ks
  | p :: ps, post, ks =>
      gapStepN pre (0, [X.capN p]) (pairsWordN X ps ++ post) ++ closeTokensN pre ps post ks ++ [(3, [])]

/-- The tokens of the caps of the pairs followed by a cap system with tokens `ks`. -/
def pairTokensN : List ℕ → Gaps → List ℕ → List ExprToken → List ExprToken
  | pre, [], fin, ks => closeTokensN X pre fin [] ks
  | pre, (ps, x) :: G, fin, ks =>
      closeTokensN X pre ps ([x] ++ gapWordN X G fin) (pairTokensN (pre ++ [x]) G fin ks)

/-! ## The stack reading of an expression -/

section Spec

variable {n : ℕ} {S : CouponSignature n}

/-- The descriptor of an expression. -/
def descB : ∀ {u v : List (Fin n)}, Expr S u v → BDesc
  | _, _, .coupon k => (0, [k.val])
  | _, _, .id w => (1, [w.length])
  | _, _, .read a => (2, [a.val])
  | _, _, .comp f _ => (3, [f.tokens.length])
  | _, _, .tensor f g => tensB (descB f) (descB g)

/-- The bent data of an expression. -/
def dataE : ∀ {u v : List (Fin n)}, Expr S u v → BData
  | _, _, .coupon k => stateD X k.val
  | _, _, .id _ => ([], ([], []))
  | _, _, .read _ => ([], ([], []))
  | _, _, .comp f g => compD X (dataE f) (descB g)
  | _, _, .tensor f g => juxD (dataE f) (dataE g)

/-- **The stack reading pushes the data, the descriptor and the token count of an expression.** -/
theorem foldl_bstep : ∀ {u v : List (Fin n)} (e : Expr S u v) (st : List BEntry),
    e.tokens.foldl (bstep X) st = (dataE X e, (descB e, e.tokens.length)) :: st
  | _, _, .coupon k, st => by simp [Expr.tokens, bstep, dataE, descB, leafB]
  | _, _, .id w, st => by simp [Expr.tokens, bstep, dataE, descB, leafB]
  | _, _, .read a, st => by simp [Expr.tokens, bstep, dataE, descB, leafB]
  | _, _, .comp f g, st => by
    simp only [Expr.tokens, List.foldl_append, foldl_bstep f, foldl_bstep g, List.foldl_cons,
      List.foldl_nil]
    simp [bstep, dataE, descB, emptyE]
    omega
  | _, _, .tensor f g, st => by
    simp only [Expr.tokens, List.foldl_append, foldl_bstep f, foldl_bstep g, List.foldl_cons,
      List.foldl_nil]
    simp [bstep, dataE, descB, emptyE]
    omega

/-- The stack description is invariant under transport along the input word. -/
theorem descB_eqRec_dom {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    descB (h ▸ e : Expr S u' v) = descB e := by
  subst h; rfl

/-- The stack data are invariant under transport along the input word. -/
theorem dataE_eqRec_dom {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    dataE X (h ▸ e : Expr S u' v) = dataE X e := by
  subst h; rfl

end Spec

/-! ## The coded bent data of a tree state -/

section Bridge

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)

/-- The tables of the bent printer read the bending maps. -/
structure BTables.Reads : Prop where
  dual_eq : ∀ a : Fin n, X.dualN a.val = (dual a).val
  emb_eq : ∀ k : Fin S.coupons, X.embN k.val = (B.emb k).val
  bent_eq : ∀ (k : Fin S.coupons) (a : Fin n) (h : S.input k = [a]), X.bentN k.val = (B.bent k a h).val
  cap_eq : ∀ a : Fin n, X.capN a.val = (B.capOf a).val
  out_eq : ∀ k : Fin S.coupons, X.outN k.val = (S.output k).map Fin.val
  in_eq : ∀ k : Fin S.coupons, X.inT.getD k.val [] = (S.input k).map Fin.val
  coupons_eq : X.coupons = S.coupons

/-- The gaps with their letters as naturals. -/
def codeG (G : List (List (Fin n) × Fin n)) : Gaps := G.map fun e => (e.1.map Fin.val, e.2.val)

/-- The bent data with its letters as naturals. -/
def codeD (D : List ExprToken × List (List (Fin n) × Fin n) × List (Fin n)) : BData :=
  (D.1, codeG D.2.1, D.2.2.map Fin.val)

variable {X B}

include X in
/-- The numeric pair word of the values of `ps` is the values of its pair word. -/
theorem pairsWordN_map (hX : X.Reads B) (ps : List (Fin n)) :
    pairsWordN X (ps.map Fin.val) = (pairsWord dual ps).map Fin.val := by
  simp [pairsWordN, pairsWord, List.flatMap_map, List.map_flatMap, hX.dual_eq]

/-- The numeric gap word agrees with the gap word, on values. -/
theorem gapWordN_map (hX : X.Reads B) (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) :
    gapWordN X (codeG G) (fin.map Fin.val) = (gapWord dual G fin).map Fin.val := by
  simp [gapWordN, gapWord, codeG, List.flatMap_map, List.map_flatMap, pairsWordN_map hX]

/-- The numeric prefix of the first gap agrees with the prefix, on values. -/
theorem prefixGapN_map (ps : List (Fin n)) (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) :
    prefixGapN (ps.map Fin.val) (codeG G) (fin.map Fin.val) =
      (codeG (prefixGap ps G fin).1, (prefixGap ps G fin).2.map Fin.val) := by
  cases G with
  | nil => simp [prefixGapN, prefixGap, codeG]
  | cons e G => obtain ⟨q, x⟩ := e; simp [prefixGapN, prefixGap, codeG]

/-- The numeric attachment of letters agrees with the attachment, on values. -/
theorem attachN_map (ps V : List (Fin n)) (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) :
    attachN (ps.map Fin.val) (V.map Fin.val) (codeG G) (fin.map Fin.val) =
      (codeG (attachLetters ps V G fin).1, (attachLetters ps V G fin).2.map Fin.val) := by
  cases V with
  | nil => simpa [attachN, attachLetters] using prefixGapN_map ps G fin
  | cons v V => simp [attachN, attachLetters, codeG, Function.comp_def]

/-- The numeric gap word with empty final word agrees with the gap word, on values. -/
theorem gapWordN_nil (hX : X.Reads B) (G : List (List (Fin n) × Fin n)) :
    gapWordN X (codeG G) [] = (gapWord dual G []).map Fin.val := by
  simpa using gapWordN_map hX G []

/-- The numeric attachment with one more pair letter agrees with the attachment, on values. -/
theorem attachN_snoc_map (ps : List (Fin n)) (x : Fin n) (V : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) :
    attachN (ps.map Fin.val ++ [x.val]) (V.map Fin.val) (codeG G) (fin.map Fin.val) =
      (codeG (attachLetters (ps ++ [x]) V G fin).1, (attachLetters (ps ++ [x]) V G fin).2.map Fin.val) := by
  rw [← attachN_map]
  simp

/-- The head of the coded gaps is the code of the head gap. -/
theorem headD_codeG' (G : List (List (Fin n) × Fin n)) (a : Fin n) :
    (codeG G).headD ([], a.val) = (((G.headD ([], a)).1.map Fin.val), (G.headD ([], a)).2.val) := by
  cases G <;> simp [codeG]

/-- Coding gaps commutes with `take`. -/
theorem codeG_take (G : List (List (Fin n) × Fin n)) (l : ℕ) : codeG (G.take l) = (codeG G).take l := by
  simp [codeG, List.map_take]

/-- Coding gaps commutes with `drop`. -/
theorem codeG_drop (G : List (List (Fin n) × Fin n)) (l : ℕ) : codeG (G.drop l) = (codeG G).drop l := by
  simp [codeG, List.map_drop]

/-- Coding gaps commutes with concatenation. -/
theorem codeG_append (G G' : List (List (Fin n) × Fin n)) : codeG (G ++ G') = codeG G ++ codeG G' := by
  simp [codeG]

/-- **On a tree state the stack reading carries the coded bent data** (`Bend.bentData`). -/
theorem dataE_toExpr (hX : X.Reads B) : ∀ {w : List (Fin n)} (y : TreeSyn S w),
    dataE X y.toExpr = codeD (bentData B y)
  | _, .state k h => by
    simp [TreeSyn.toExpr, dataE_eqRec_dom, dataE, stateD, bentData, codeD, codeG, hX.emb_eq, hX.out_eq,
      Function.comp_def]
  | _, .grow (l := l) (r := r) (a := a) s k h => by
    have ih := dataE_toExpr hX s
    have hin : X.inA k.val = a.val := by unfold BTables.inA; rw [hX.in_eq, h]; rfl
    have hd : descB (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k : Expr S [a] (S.output k)))
        (Expr.id r)) = (7, [l.length, k.val]) := by
      simp [descB, descB_eqRec_dom, tensB]
    simp only [TreeSyn.toExpr, dataE]
    rw [hd, ih]
    simp only [compD, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, growD, codeD, hin,
      ← codeG_take, ← codeG_drop, gapWordN_nil hX, gapWordN_map hX, hX.out_eq, hX.dual_eq,
      hX.bent_eq k a h]
    simp only [headD_codeG', pairsWordN_map hX, attachN_snoc_map]
    simp [bentData, gapStepN, gapStep, idTok, codeG_append]
  | _, .read (l := l) (r := r) (a := a) s => by
    have ih := dataE_toExpr hX s
    have hd : descB (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a : Expr S [a] [a])) (Expr.id r)) =
        (8, [l.length, a.val]) := by
      simp [descB, tensB]
    simp only [TreeSyn.toExpr, dataE]
    rw [hd, ih]
    simp only [compD, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, readD, codeD,
      ← codeG_take, ← codeG_drop, gapWordN_nil hX, gapWordN_map hX]
    simp only [headD_codeG', pairsWordN_map hX]
    simp [bentData, gapStepN, gapStep, idTok]
  | _, .juxtapose s s' => by
    have ih := dataE_toExpr hX s
    have ih' := dataE_toExpr hX s'
    simp only [TreeSyn.toExpr, dataE, ih, ih', juxD, codeD, bentData, prefixGapN_map, codeG_append]

/-- The numeric embedding of a token is its embedding, for tables that read the signature. -/
theorem embTokN_eq (hX : X.Reads B) (tok : ExprToken) : embTokN X tok = embedTok B tok := by
  rcases tok with ⟨t, l⟩
  rcases l with _ | ⟨k, _ | ⟨k', l⟩⟩ <;> rcases t with _ | t <;> simp only [embTokN, embedTok]
  by_cases hk : k < S.coupons
  · simp [hX.coupons_eq, hk, hX.emb_eq ⟨k, hk⟩]
  · simp [hX.coupons_eq, hk]

/-- The numeric tokens of closing a gap agree with the tokens, on values. -/
theorem closeTokensN_map (hX : X.Reads B) (pre : List (Fin n)) : ∀ (ps post : List (Fin n)) (ks : List ExprToken),
    closeTokensN X (pre.map Fin.val) (ps.map Fin.val) (post.map Fin.val) ks = closeTokens B pre ps post ks
  | [], _, ks => rfl
  | p :: ps, post, ks => by
    simp only [List.map_cons, closeTokensN, closeTokens, closeTokensN_map hX pre ps post ks, gapStepN,
      gapStep, idTok, hX.cap_eq, pairsWordN_map hX, List.map_append]

/-- The numeric pair tokens agree with the pair tokens, on values. -/
theorem pairTokensN_map (hX : X.Reads B) : ∀ (pre : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (ks : List ExprToken),
    pairTokensN X (pre.map Fin.val) (codeG G) (fin.map Fin.val) ks = pairTokens B pre G fin ks
  | pre, [], fin, ks => by
    simp only [codeG, List.map_nil, pairTokensN, pairTokens]
    exact closeTokensN_map hX pre fin [] ks
  | pre, (ps, x) :: G, fin, ks => by
    rw [show codeG ((ps, x) :: G) = (ps.map Fin.val, x.val) :: codeG G from rfl]
    simp only [pairTokensN, pairTokens]
    rw [← closeTokensN_map hX pre ps ([x] ++ gapWord dual G fin), ← pairTokensN_map hX (pre ++ [x]) G fin ks,
      gapWordN_map hX]
    simp

/-- The data of a cap system composed after a tree state is that of the tree state. -/
theorem compD_capSystem {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) (D : BData) :
    compD X D (descB c) = D := by
  cases hc with
  | done => simp [compD, descB]
  | cap => simp [compD, descB]

end Bridge

end BentFold

end SymPlGH.Evaluation.Odd.Record
