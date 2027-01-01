module

public import SymPlGH.Evaluation.Odd.Record.BendingShape
public import SymPlGH.Evaluation.Odd.Record.Tokens
public import SymPlGH.Evaluation.Odd.Record.Flatten

/-!
# The token word of the bent record

Lemma 15.18 (the record is constructed, and printed, in polynomial
time), Lemma 15.23 (the bent shape).

The bent record of a tree state `y` and a cap system `c` (`bentRecord`) is printed from `y` by a
recursion that follows `TreeSyn.bend` and keeps only lists (`bentData`): the postfix tokens of the
bent tree state with the gaps of its word, then the caps of the pairs (`pairTokens`) followed by the
tokens of `c` with every coupon renamed by the signature map (`embedTokens`).

* `bentRecord_tokens`: `(bentRecord B y c).tokens = bentTokens B y c`.
* `arity_bentRecord`: the bent record has `20` more labels for every grown coupon: the two readers
  of its pair (`7` each) and the cap of its pair (`6`); the rotated coupon has the labels of the
  grown one.
* `bentRecord_flat`: the bent record is a tree state without grows followed by a cap system.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Bend

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)

/-- Casting an expression keeps its tokens. -/
theorem tokens_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S' u v) :
    (castExpr hu hv e).tokens = e.tokens := by
  subst hu hv; rfl

/-- Transporting an expression along its input word keeps its tokens. -/
theorem tokens_eqRec_dom {u u' v : List (Fin n)} (h : u = u') (e : Expr S' u v) :
    (h ▸ e : Expr S' u' v).tokens = e.tokens := by
  subst h; rfl

/-- Transporting an expression along its output word keeps its tokens. -/
theorem tokens_eqRec_cod {u v v' : List (Fin n)} (h : v = v') (e : Expr S' u v) :
    (h ▸ e : Expr S' u v').tokens = e.tokens := by
  subst h; rfl

/-- The token of an identity on a word. -/
def idTok (w : List (Fin n)) : ExprToken := (1, w.map Fin.val)

/-- **The renaming of the coupon tokens** by the signature map. -/
def embedTok (t : ExprToken) : ExprToken :=
  match t with
  | (0, [k]) => if h : k < S.coupons then (0, [(B.emb ⟨k, h⟩).val]) else t
  | _ => t

/-- The tokens of an embedded expression are the embedded tokens. -/
theorem tokens_embedExpr : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (embedExpr B e).tokens = e.tokens.map (embedTok B)
  | _, _, .coupon k => by
    simp only [embedExpr, tokens_castExpr, Expr.tokens, List.map_cons, List.map_nil, embedTok,
      k.2, ↓reduceDIte]
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp [embedExpr, Expr.tokens, tokens_embedExpr f, tokens_embedExpr g, embedTok]
  | _, _, .tensor f g => by
    simp [embedExpr, Expr.tokens, tokens_embedExpr f, tokens_embedExpr g, embedTok]

/-- The tokens of a gap step: an identity, a map, a tensor, an identity, a tensor. -/
def gapStep (l : List (Fin n)) (mid : ExprToken) (r : List (Fin n)) : List ExprToken :=
  [idTok l, mid, (4, []), idTok r, (4, [])]

/-- **The tokens of the bent tree state and the gaps of its word.** -/
def bentData : ∀ {w : List (Fin n)}, TreeSyn S w →
    List ExprToken × List (List (Fin n) × Fin n) × List (Fin n)
  | _, .state k _ => ([(0, [(B.emb k).val])], (S.output k).map fun x => ([], x), [])
  | _, .grow (l := l) (a := a) s k h =>
      let D := bentData s
      let ps := ((D.2.1.drop l.length).headD ([], a)).1
      let rest := D.2.1.drop (l.length + 1)
      let L' := gapWord dual (D.2.1.take l.length) [] ++ pairsWord dual ps
      let R' := gapWord dual rest D.2.2
      let A := attachLetters (ps ++ [a]) (S.output k) rest D.2.2
      (D.1 ++ gapStep (L' ++ [a]) (0, [(B.bent k a h).val]) R' ++ [(3, [])] ++
          gapStep L' (2, [a.val]) ([dual a] ++ S.output k ++ R') ++ [(3, [])] ++
          gapStep (L' ++ [a]) (2, [(dual a).val]) (S.output k ++ R') ++ [(3, [])],
        D.2.1.take l.length ++ A.1, A.2)
  | _, .read (l := l) (a := a) s =>
      let D := bentData s
      let ps := ((D.2.1.drop l.length).headD ([], a)).1
      let L' := gapWord dual (D.2.1.take l.length) [] ++ pairsWord dual ps
      let R' := gapWord dual (D.2.1.drop (l.length + 1)) D.2.2
      (D.1 ++ gapStep L' (2, [a.val]) R' ++ [(3, [])], D.2.1, D.2.2)
  | _, .juxtapose s s' =>
      let D := bentData s
      let D' := bentData s'
      (D.1 ++ D'.1 ++ [(4, [])], D.2.1 ++ (prefixGap D.2.2 D'.2.1 D'.2.2).1,
        (prefixGap D.2.2 D'.2.1 D'.2.2).2)

/-- The tokens of the caps of a gap before a costate with tokens `ks`. -/
def closeTokens (pre : List (Fin n)) : List (Fin n) → List (Fin n) → List ExprToken →
    List ExprToken
  | [], _, ks => ks
  | p :: ps, post, ks =>
      gapStep pre (0, [(B.capOf p).val]) (pairsWord dual ps ++ post) ++
        closeTokens pre ps post ks ++ [(3, [])]

/-- **The tokens of the caps of the pairs** followed by a cap system with tokens `ks`. -/
def pairTokens : List (Fin n) → List (List (Fin n) × Fin n) → List (Fin n) → List ExprToken →
    List ExprToken
  | pre, [], fin, ks => closeTokens B pre fin [] ks
  | pre, (ps, x) :: G, fin, ks =>
      closeTokens B pre ps ([x] ++ gapWord dual G fin) (pairTokens (pre ++ [x]) G fin ks)

/-- **The token word of the bent record.** -/
def bentTokens {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) : List ExprToken :=
  (bentData B y).1 ++ pairTokens B [] (bentData B y).2.1 (bentData B y).2.2
    (c.tokens.map (embedTok B)) ++ [(3, [])]

/-- The pair letters at the split of the gaps at `i` are those of the `i`-th gap. -/
theorem gapSplit_ps {G : List (List (Fin n) × Fin n)} {i : ℕ} (hi : i < G.length) (d : List (Fin n) × Fin n) :
    (gapSplit G i hi).ps = ((G.drop i).headD d).1 := by
  rw [(gapSplit G i hi).eq]; rfl

/-- The gaps after the split at `i` are those from position `i + 1` on. -/
theorem gapSplit_rest {G : List (List (Fin n) × Fin n)} {i : ℕ} (hi : i < G.length) :
    (gapSplit G i hi).rest = G.drop (i + 1) := by
  have := congrArg List.tail (gapSplit G i hi).eq
  rw [List.tail_drop] at this
  exact this.symm

/-- **The bent tree state is printed by `bentData`**, with the gaps of its word. -/
theorem bend_data : ∀ {w : List (Fin n)} (y : TreeSyn S w),
    ((y.bend B).tree.tokens, (y.bend B).gaps, (y.bend B).fin) = bentData B y
  | _, .state k h => by
    simp only [TreeSyn.bend, bentState, bentData, tokens_castExpr, Expr.tokens]
  | _, .grow (l := l) (a := a) s k h => by
    have ih := bend_data s
    have i1 := congrArg Prod.fst ih
    have i2 := congrArg (fun x => x.2.1) ih
    have i3 := congrArg (fun x => x.2.2) ih
    simp only at i1 i2 i3
    simp only [TreeSyn.bend, bentGrow, bentData, tokens_castExpr, Expr.tokens, tokens_eqRec_dom,
      gapSplit_ps _ ([], a), gapSplit_rest, i1, i2, i3, gapStep, idTok, List.append_assoc,
      List.cons_append, List.nil_append]
  | _, .read (l := l) (a := a) s => by
    have ih := bend_data s
    have i1 := congrArg Prod.fst ih
    have i2 := congrArg (fun x => x.2.1) ih
    have i3 := congrArg (fun x => x.2.2) ih
    simp only at i1 i2 i3
    simp only [TreeSyn.bend, bentRead, bentData, tokens_castExpr, Expr.tokens,
      gapSplit_ps _ ([], a), gapSplit_rest, i1, i2, i3, gapStep, idTok, List.append_assoc,
      List.cons_append, List.nil_append]
  | _, .juxtapose s s' => by
    have ih := bend_data s
    have ih' := bend_data s'
    have i1 := congrArg Prod.fst ih
    have i2 := congrArg (fun x => x.2.1) ih
    have i3 := congrArg (fun x => x.2.2) ih
    have j1 := congrArg Prod.fst ih'
    have j2 := congrArg (fun x => x.2.1) ih'
    have j3 := congrArg (fun x => x.2.2) ih'
    simp only at i1 i2 i3 j1 j2 j3
    simp only [TreeSyn.bend, bentJuxtapose, bentData, tokens_castExpr, Expr.tokens, i1, i2, i3,
      j1, j2, j3]

/-- The tokens of closing a gap are the closing tokens of the tokens of the expression. -/
theorem tokens_closeGap (pre : List (Fin n)) : ∀ (ps post : List (Fin n))
    (k : Expr S' (pre ++ post) []),
    (closeGap B pre ps post k).tokens = closeTokens B pre ps post k.tokens
  | [], _, k => by simp only [closeGap, closeTokens, tokens_castExpr]
  | p :: ps, post, k => by
    simp only [closeGap, closeTokens, tokens_castExpr, Expr.tokens, tokens_eqRec_cod,
      tokens_closeGap pre ps post k, gapStep, idTok, List.cons_append, List.nil_append]

/-- The tokens of the pair caps of a gap list are the pair tokens of the tokens of the rest. -/
theorem tokens_pairCaps : ∀ (pre : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (rest : Expr S' (pre ++ G.map Prod.snd) []),
    (pairCaps B pre G fin rest).tokens = pairTokens B pre G fin rest.tokens
  | pre, [], fin, rest => by
    simp only [pairCaps, pairTokens, tokens_castExpr, tokens_closeGap]
  | pre, (ps, x) :: G, fin, rest => by
    simp only [pairCaps, pairTokens, tokens_castExpr, tokens_closeGap,
      tokens_pairCaps (pre ++ [x]) G fin]

/-- **The token word of the bent record** is `bentTokens`. -/
theorem bentRecord_tokens {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :
    (bentRecord B y c).tokens = bentTokens B y c := by
  have h := bend_data B y
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => x.2.1) h
  have h3 := congrArg (fun x => x.2.2) h
  simp only at h1 h2 h3
  simp only [bentRecord, bentTokens, Expr.tokens, tokens_castExpr, tokens_pairCaps,
    tokens_embedExpr, h1, h2, h3]

/-! ## The labels of the bent record -/

/-- The number of grown coupons of a tree state. -/
def TreeSyn.grows : ∀ {w : List (Fin n)}, TreeSyn S w → ℕ
  | _, .state _ _ => 0
  | _, .grow s _ _ => s.grows + 1
  | _, .read s => s.grows
  | _, .juxtapose s s' => s.grows + s'.grows

/-- The number of pairs of a gapped word. -/
def pairCount (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) : ℕ :=
  (G.map fun e => e.1.length).sum + fin.length

/-- Casting an expression keeps its number of coupons. -/
theorem arity_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S' u v) :
    (castExpr hu hv e).arity = e.arity := by
  subst hu hv; rfl

end SymPlGH.Evaluation.Odd.Record.Bend
