module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns
public import SymPlGH.Evaluation.Odd.Record.LiftedTerm

/-!
# The ledger evaluator at the lifts of the letters

Lemma 14.37, read in the labelled frame of Lemmas 13.25, 13.27 and 14.24.

The letters of the text act on a group `H` of lifts by `lift : Fin n → H` (`wordPerm`, `leftLift`, `nodeTwist`). Every
node of the text is read at a right lift `ρ`: a composite keeps it, and in a tensor product `f ⊗ g` the right arm keeps
`ρ` while the left arm takes the left lift of the output of `g` (`Expr.liftTerm`). The evaluator `evalOL` runs on the
compressed text over the untyped letters with the right lift `ρ`, the label `h` of the move of the input and the twist
`s` of the input line. A composite reads its first arm at `(ρ, h, s)` and its second arm at the label `1` and the twist
`1` on the output of the first, the input moved by `h` at its left lift. A tensor product reads its right arm at
`(ρ, h, s)` and its left arm at the left lift of the output of the right arm, at the label `top g · act t h` and the
twist `t s`, `t` the twist of the right arm (Lemma 14.24)Lemma The top labels compose as the consistent labels at the
lifts (`topCL`, as `LiftConsistentNode`) and the output selected words as the output selections (`outOL`); the lifts
are read off the permutations of the input and output words of the nodes (`inProgram`, `outP`; `permLift`, `permTwist`).

The other nodes (occurrences, readers, reader layers and word nodes), the occurrences read at their output and the
composites recognised by a test `island` (the cores of the island owners, Lemma 14.37) are read by
handles at their lift,
label and twist (`HL`, `HoutL`). The rows are abstract: the consistency at the lifts and the output selections with
their identities at composites and tensor products (`LiftedSelLaws`), and a row function at the lifts with its
identities there, on arms whose input and output words are lines (`LiftedRowLaws`). The lines of the visited nodes, the
selection-keeping of their expansions and the bank of their rows come from a condition `Flow` that passes along the
evaluator from a node to the arms it visits. Selected words of untyped letters are kept in a representation with the
operations of the output selection (`LiftSelAlg`).

* `topCL_spec`, `outOL_spec`, `evalOL_spec`: at a consistent labelling at the lift whose selected labels are the tuple
  and whose labels at the word coordinates are the turn tuple read from the oracle, they are the top label, the output
  selected word and a representation of the row of the expansion;
* `evalOL_root`: the root step at a column reads the row of the closed expansion at that column;
* `liftedSelLaws_datum`, `liftedRowLaws_datum`: the output selections and the full rows of the datum satisfy the laws
  at one lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open scoped BigOperators

/-- **A representation of selected words of untyped letters** with the operations of the output selection at the
lifts (Lemmas 13.27 and 14.37, the move of a stored list): explicit words, the cut at a length, concatenation and
the move by a label at a lift, denoted by the move `mv` of the selected words. -/
structure LiftSelAlg (n : ℕ) (readers : Fin n → ℕ) (G H : Type)
    (mv : G → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))) where
  Sel : Type
  den : Sel → List (Σ a : Fin n, Fin (readers a))
  lit : List (Σ a : Fin n, Fin (readers a)) → Sel
  den_lit : ∀ s, den (lit s) = s
  take : ℕ → Sel → Sel
  den_take : ∀ k σ, den (take k σ) = (den σ).take k
  drop : ℕ → Sel → Sel
  den_drop : ∀ k σ, den (drop k σ) = (den σ).drop k
  cat : Sel → Sel → Sel
  den_cat : ∀ σ τ, den (cat σ τ) = den σ ++ den τ
  move : G → H → Sel → Sel
  den_move : ∀ g l σ, den (move g l σ) = mv g l (den σ)

section Lifts

variable {H : Type} [Group H]

/-- The left lift of a word of permutation `p` ending at the right lift `ρ` (as `leftLift`). -/
def permLift (p ρ : H) : H := p⁻¹ * ρ

/-- The twist of a node whose input and output words have the permutations `p` and `q`, at the right lift `ρ` (as
`nodeTwist`). -/
def permTwist (p q ρ : H) : H := (permLift q ρ)⁻¹ * permLift p ρ

variable {n : ℕ} (lift : Fin n → H)

/-- The lift of the permutation of a word is its left lift. -/
theorem permLift_wordPerm (w : List (Fin n)) (ρ : H) : permLift (wordPerm lift w) ρ = leftLift lift w ρ := rfl

/-- The twist of the permutations of two words is the node twist. -/
theorem permTwist_wordPerm (u v : List (Fin n)) (ρ : H) :
    permTwist (wordPerm lift u) (wordPerm lift v) ρ = nodeTwist lift u v ρ := rfl

end Lifts

section Shape

variable {n : ℕ} {S : CouponSignature n}

/-- **The nodes read by a handle at their output**: neither composites nor tensor products. -/
def IsLeafC : CExpr S → Prop
  | .comp _ _ => False
  | .tensor _ _ => False
  | _ => True

/-- **The nodes read by a handle in the evaluator**: neither composites nor tensor products, or a composite recognised
by the test `island` or read at its output (`occReadNode`). -/
def IsEvalLeaf (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) : CExpr S → Prop
  | .comp f g => (island (.comp f g) || occReadNode carries f g) = true
  | .tensor _ _ => False
  | _ => True

end Shape

section Laws

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (hsize : ∀ b, 0 < M.size b) {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}

/-- **The consistency and the output selections at the lifts and their laws** (Lemmas 13.25, 13.27, 14.24 and 14.34):
a consistency `Cons` at the lifts composing at composites and tensor products as `LiftConsistentNode`, and output
selections `outSelL` of the labelled expressions at a right lift, keeping the letters, composing at a composite and
concatenated at a tensor product, the input of the left arm moved by the top label of the right arm at the left lift
of that input, the left arm read at the left lift of the output of the right arm; the move `mv` keeps the letters and
the move by `1` is the identity. -/
structure LiftedSelLaws (lift : Fin n → H) (act : H → R.Perms → R.Perms)
    (mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
    (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
    (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
      List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))) : Prop where
  cons_comp : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)), Cons ρ (Expr.comp f g) ℓ →
      Cons ρ f ℓ.2.1 ∧ Cons ρ g ℓ.2.2 ∧ ℓ.1 = Expr.top g ℓ.2.2 * act (nodeTwist lift v w ρ) (Expr.top f ℓ.2.1)
  cons_tensor : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)), Cons ρ (Expr.tensor f g) ℓ →
      Cons (leftLift lift v' ρ) f ℓ.2.1 ∧ Cons ρ g ℓ.2.2 ∧
        ℓ.1 = Expr.top f ℓ.2.1 * act (nodeTwist lift u v (leftLift lift v' ρ)) (Expr.top g ℓ.2.2)
  letters_mv : ∀ (h : R.Perms) (l : H) (tw : List (Σ a : Fin n, Fin (readers a))),
    (mv h l tw).map Sigma.fst = tw.map Sigma.fst
  mv_one : ∀ (l : H) (tw : List (Σ a : Fin n, Fin (readers a))), mv 1 l tw = tw
  letters_outSel : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (tw : List (Σ a : Fin n, Fin (readers a))), tw.map Sigma.fst = u → (outSelL ρ e ℓ tw).map Sigma.fst = v
  outSel_comp : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)) (tw : List (Σ a : Fin n, Fin (readers a))),
      outSelL ρ (Expr.comp f g) ℓ tw = outSelL ρ g ℓ.2.2 (outSelL ρ f ℓ.2.1 tw)
  outSel_tensor : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)) (tw : List (Σ a : Fin n, Fin (readers a))),
      outSelL ρ (Expr.tensor f g) ℓ tw =
        outSelL (leftLift lift v' ρ) f ℓ.2.1
            (mv (Expr.top g ℓ.2.2) (leftLift lift u (leftLift lift v' ρ)) (tw.take u.length)) ++
          outSelL ρ g ℓ.2.2 (tw.drop u.length)

/-- **The rows at the lifts and their laws** (Lemmas 13.25, 13.27, 14.24 and 14.37): with the laws of the consistency
and the output selections (`LiftedSelLaws`), a row function of the labelled expressions at a right lift, a label `h`
and a twist `s` of the input line, between selected words of untyped letters, with its identities at composites and
tensor products as `WordLines.fullRowOf_comp` and `WordLines.fullRowOf_tensor`, on consistent labellings and arms
keeping the selected parts (`Keeps`) whose input and output words are lines (`Line`); the left arm of a tensor product
is read at the left lift of the output of the right arm, at the label `top g · act t h` and the twist `t s`, `t` the
twist of the right arm. -/
structure LiftedRowLaws (lift : Fin n → H) (act : H → R.Perms → R.Perms)
    (mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
    (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
    (Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)
    (Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)
    (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
      List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
    (rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow) : Prop
    extends LiftedSelLaws lift act mv Cons outSelL where
  row_comp : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)), Cons ρ (Expr.comp f g) ℓ → Keeps ρ f → Keeps ρ g →
      Line ρ f → Line ρ g → ∀ (h : R.Perms) (s : H) (tu : List (Σ a : Fin n, Fin (readers a)))
      (eu : tu.map Sigma.fst = u)
      (em : (outSelL ρ f ℓ.2.1 (mv h (leftLift lift u ρ) tu)).map Sigma.fst = v)
      (ew : (outSelL ρ (Expr.comp f g) ℓ (mv h (leftLift lift u ρ) tu)).map Sigma.fst = w) (c : Fin M.blocks),
      rowL ρ (Expr.comp f g) ℓ h s tu _ eu ew c =
        M.compMap hsize (rowL ρ f ℓ.2.1 h s tu _ eu em c)
          (fun c' => rowL ρ g ℓ.2.2 1 1 (outSelL ρ f ℓ.2.1 (mv h (leftLift lift u ρ) tu))
            (outSelL ρ (Expr.comp f g) ℓ (mv h (leftLift lift u ρ) tu)) em ew c')
  row_tensor : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)), Cons ρ (Expr.tensor f g) ℓ →
      Keeps (leftLift lift v' ρ) f → Keeps ρ g → Line (leftLift lift v' ρ) f → Line ρ g →
      ∀ (h : R.Perms) (s : H) (tu : List (Σ a : Fin n, Fin (readers a))) (eu : tu.map Sigma.fst = u ++ u')
      (e₁ : (tu.take u.length).map Sigma.fst = u) (e₂ : (tu.drop u.length).map Sigma.fst = u')
      (f₁ : (outSelL (leftLift lift v' ρ) f ℓ.2.1 (mv (Expr.top g ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
        (leftLift lift u (leftLift lift v' ρ)) (tu.take u.length))).map Sigma.fst = v)
      (f₂ : (outSelL ρ g ℓ.2.2 (mv h (leftLift lift u' ρ) (tu.drop u.length))).map Sigma.fst = v')
      (ev : (outSelL ρ (Expr.tensor f g) ℓ (mv h (leftLift lift (u ++ u') ρ) tu)).map Sigma.fst = v ++ v')
      (c : Fin M.blocks),
      rowL ρ (Expr.tensor f g) ℓ h s tu _ eu ev c =
        ∑ c₁, M.tensMap hsize c₁
          (rowL (leftLift lift v' ρ) f ℓ.2.1 (Expr.top g ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
            (nodeTwist lift u' v' ρ * s) (tu.take u.length) _ e₁ f₁ c₁)
          (rowL ρ g ℓ.2.2 h s (tu.drop u.length) _ e₂ f₂ c)

end Laws

section Evaluator

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)

/-- **The top label of a node at a right lift** read from the tuple of its variables (Lemma 14.24, as
`LiftConsistentNode`): an occurrence carries its variable; a composite `f ; g` carries `top g · act t_g (top f)` and a
tensor product `f ⊗ g` carries `top f · act t_f (top g)`, `t_g` and `t_f` the twists of the arms, the left arm read at
the left lift of the output of the right arm; the other nodes carry `1`. -/
def topCL : CExpr S → List (Fin d) → H → R.Perms
  | .occ _, y, _ => ((y.head?).bind (Expr.decodePerm code)).getD 1
  | .comp f g, y, ρ =>
      topCL g (y.drop (nVars f)) ρ * act (permTwist (outP f) (outP g) ρ) (topCL f (y.take (nVars f)) ρ)
  | .tensor f g, y, ρ => topCL f (y.take (nVars f)) (permLift (outP g) ρ) *
      act (permTwist (inProgram f) (outP f) (permLift (outP g) ρ)) (topCL g (y.drop (nVars f)) ρ)
  | _, _, _ => 1

variable (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)

/-- **The output selected word of a node at a right lift** at an offset of the oracle (Lemma 14.37): a composite reads
its second arm on the output of the first; a tensor product reads its left arm, at the left lift of the output of the
right arm, on its part of the input moved by the top label of the right arm at the left lift of that part, and its
right arm on the rest; the other nodes are read by the handle `HoutL`. -/
def outOL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel
  | .comp f g, y, off, ρ, σ =>
      outOL g (y.drop (nVars f)) (off + nWord f) ρ (outOL f (y.take (nVars f)) off ρ σ)
  | .tensor f g, y, off, ρ, σ =>
      AL.cat (outOL f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) σ)))
        (outOL g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) σ))
  | c, y, off, ρ, σ => HoutL c y off ρ σ

variable (T : EvenTables M hsize Λ val)
  (HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The evaluator at the lifts of the letters** (Lemmas 13.25, 13.27, 14.24 and 14.37) at a tuple
of labels of the variables, an offset of the oracle, a right lift `ρ`, a label `h`, a twist `s`, an input selected
word and a column: a composite reads its first arm at `(ρ, h, s)` and its second at the label `1` and the twist `1` on
the output of the first, the input moved by `h` at its left lift; a tensor product reads its right arm at `(ρ, h, s)`
and its left arm at the left lift of the output of the right arm, at the label `top g · act t h` and the twist `t s`,
`t` the twist of the right arm; the other nodes, the composites recognised by `island` and the occurrences read at
their output are read by the handle `HL`. -/
def evalOL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry
  | .comp f g, y, off, ρ, h, s, σ, c =>
      if island (.comp f g) || occReadNode carries f g then HL (.comp f g) y off ρ h s σ c
      else T.compE (evalOL f (y.take (nVars f)) off ρ h s σ c)
        (fun c' => evalOL g (y.drop (nVars f)) (off + nWord f) ρ 1 1
          (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)) c')
  | .tensor f g, y, off, ρ, h, s, σ, c =>
      T.tensE (fun c₁ => evalOL f (y.take (nVars f)) off (permLift (outP g) ρ)
          (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
          (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) c₁)
        (evalOL g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ) c)
  | c', y, off, ρ, h, s, σ, c => HL c' y off ρ h s σ c

/-! ## Correctness -/

variable (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) {X : CompressedExpansion S}
  {wp : CExpr S → List ℕ} {A : SelAlg R} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} {lift : Fin n → H}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop} {Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}
  {Flow : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}

/-- **The top label of a node at a right lift** at a consistent labelling at the lift whose selected labels are the
tuple, when the readers, the reader layers and the word nodes carry `1` at their consistent labellings (`htop`). -/
theorem topCL_spec (SL : LiftedSelLaws lift act mv Cons outSelL)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → topCL code act inProgram outP c y ρ = Expr.top E.2.2 ℓ
  | .occ k, E, ps, hE, ρ, ℓ, y, _, hy => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [topCL, List.head?_cons, Option.bind_some, Expr.decodePerm_code, Option.getD_some]
      rfl
  | .read a, _, _, hE, ρ, ℓ, _, hc, _ => (htop (.read a) trivial (by intro _ h; cases h) hE ρ ℓ hc).symm
  | .table l s t, _, _, hE, ρ, ℓ, _, hc, _ => (htop (.table l s t) trivial (by intro _ h; cases h) hE ρ ℓ hc).symm
  | .identity w, _, _, hE, ρ, ℓ, _, hc, _ => (htop (.identity w) trivial (by intro _ h; cases h) hE ρ ℓ hc).symm
  | .cup w, _, _, hE, ρ, ℓ, _, hc, _ => (htop (.cup w) trivial (by intro _ h; cases h) hE ρ ℓ hc).symm
  | .cap w, _, _, hE, ρ, ℓ, _, hc, _ => (htop (.cap w) trivial (by intro _ h; cases h) hE ρ ℓ hc).symm
  | .select ls, _, _, hE, ρ, ℓ, _, hc, _ => (htop (.select ls) trivial (by intro _ h; cases h) hE ρ ℓ hc).symm
  | .comp f g, E, ps, hE, ρ, ℓ, y, hc, hy => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hcf, hcg, h1⟩ := SL.cons_comp ρ e e' ℓ hc
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        change topCL code act inProgram outP g (y.drop (nVars f)) ρ *
          act (permTwist (outP f) (outP g) ρ) (topCL code act inProgram outP f (y.take (nVars f)) ρ) = ℓ.1
        rw [h1, nf, topCL_spec SL hinP houtP htop g hg ρ ℓ.2.2 _ hcg hyg,
          topCL_spec SL hinP houtP htop f hf ρ ℓ.2.1 _ hcf hyf, houtP f hf, houtP g hg]
        rfl
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, y, hc, hy => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hcf, hcg, h1⟩ := SL.cons_tensor ρ e e' ℓ hc
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        change topCL code act inProgram outP f (y.take (nVars f)) (permLift (outP g) ρ) *
          act (permTwist (inProgram f) (outP f) (permLift (outP g) ρ)) (topCL code act inProgram outP g (y.drop (nVars f)) ρ) =
            ℓ.1
        rw [houtP g hg, permLift_wordPerm, h1, nf, topCL_spec SL hinP houtP htop g hg ρ ℓ.2.2 _ hcg hyg,
          topCL_spec SL hinP houtP htop f hf (leftLift lift v' ρ) ℓ.2.1 _ hcf hyf, hinP f hf, houtP f hf]
        rfl
      · exact absurd hE (by simp)

/-- **The output selected word of a node at a right lift read with the oracle** at a consistent labelling at the lift
whose selected labels are the tuple and whose labels at the word coordinates are the turn tuple read from the oracle,
on an input where a condition `OI` holds that passes from a composite to its first arm and to its second arm on the
output of the first (`hOIc`), and from a tensor product to its arms on the parts of the input they read (`hOIt`),
when the handle reads the output selections of the other nodes on the inputs where `OI` holds (`hout`). -/
theorem outOL_spec_on (SL : LiftedSelLaws lift act mv Cons outSelL)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (OI : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hOIc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.comp f g) y off ρ σ →
      OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ σ))
    (hOIt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) σ))
    (hout : ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu → tu.map Sigma.fst = E.1 →
          OI c y off ρ σ → AL.den (HoutL c y off ρ σ) = outSelL ρ E.2.2 ℓ tu) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu → tu.map Sigma.fst = E.1 →
          OI c y off ρ σ → AL.den (outOL code act inProgram outP ws AL HoutL c y off ρ σ) = outSelL ρ E.2.2 ℓ tu
  | .occ k, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.occ k) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .read a, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.read a) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .table l s t, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.table l s t) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .identity w, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.identity w) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .cup w, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.cup w) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .cap w, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.cap w) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .select ls, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, σ, tu, hσ, heu, hOI =>
      hout (.select ls) trivial hE ρ ℓ y off hc hy hq hw σ tu hσ heu hOI
  | .comp f g, E, ps, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, σ, tu, hσ, heu, hOI => by
      obtain ⟨hOIf, hOIg⟩ := hOIc f g y off ρ σ hOI
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hcf, hcg, -⟩ := SL.cons_comp ρ e e' ℓ hc
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        rw [nf] at hOIf hOIg
        have IHf := outOL_spec_on SL hinP houtP htop hwb OI hOIc hOIt hout f hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf σ tu
          hσ heu hOIf
        have IHg := outOL_spec_on SL hinP houtP htop hwb OI hOIc hOIt hout g hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg _ _ IHf
          (SL.letters_outSel ρ e ℓ.2.1 tu heu) hOIg
        change AL.den (outOL code act inProgram outP ws AL HoutL g (y.drop (nVars f)) (off + nWord f) ρ
          (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ σ)) = _
        rw [nf, SL.outSel_comp]
        exact IHg
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, σ, tu, hσ, heu, hOI => by
      obtain ⟨hOIf, hOIg⟩ := hOIt f g y off ρ σ hOI
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hcf, hcg, -⟩ := SL.cons_tensor ρ e e' ℓ hc
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
        have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
          rw [nf]; exact topCL_spec code act inProgram outP ws hrL SL hinP houtP htop g hg ρ ℓ.2.2 _ hcg hyg
        have e₁ : (tu.take u.length).map Sigma.fst = u := by rw [List.map_take, heu, List.take_left' rfl]
        have e₂ : (tu.drop u.length).map Sigma.fst = u' := by rw [List.map_drop, heu, List.drop_left' rfl]
        have hm₁ : (mv (Expr.top e' ℓ.2.2) (leftLift lift u (leftLift lift v' ρ)) (tu.take u.length)).map
            Sigma.fst = u := by
          rw [SL.letters_mv, e₁]
        have hOIf' : OI f (y.take pf.length) off (leftLift lift v' ρ)
            (AL.move (Expr.top e' ℓ.2.2) (leftLift lift u (leftLift lift v' ρ)) (AL.take u.length σ)) := by
          rw [htopg, hlen, nf, houtP g hg, hinP f hf] at hOIf
          exact hOIf
        have hOIg' : OI g (y.drop pf.length) (off + nWord f) ρ (AL.drop u.length σ) := by
          rw [hlen, nf] at hOIg
          exact hOIg
        have IHf := outOL_spec_on SL hinP houtP htop hwb OI hOIc hOIt hout f hf (leftLift lift v' ρ) ℓ.2.1 _ off hcf
          hyf hfit.1 hwf (AL.move (Expr.top e' ℓ.2.2) (leftLift lift u (leftLift lift v' ρ)) (AL.take u.length σ)) _
          (by rw [AL.den_move, AL.den_take, hσ]) hm₁ hOIf'
        have IHg := outOL_spec_on SL hinP houtP htop hwb OI hOIc hOIt hout g hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg
          (AL.drop u.length σ) _ (by rw [AL.den_drop, hσ]) e₂ hOIg'
        change AL.den (AL.cat (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off (permLift (outP g) ρ)
            (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
              (AL.take (inLen ws f) σ)))
          (outOL code act inProgram outP ws AL HoutL g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) σ))) = _
        rw [htopg, hlen, houtP g hg, hinP f hf, nf, AL.den_cat, SL.outSel_tensor]
        exact congrArg₂ (· ++ ·) IHf IHg
      · exact absurd hE (by simp)

/-- **The evaluator at the lifts represents the row of the expansion** (Lemmas 13.25, 13.27, 14.24 and 14.37) at a
consistent labelling at the lift whose selected labels are the tuple and whose labels at the word coordinates are the
turn tuple read from the oracle, under a condition `Flow` passed along the evaluator from a node to the arms it visits
(`hflow_comp`, `hflow_tensor`): when at the visited nodes the input and output words are lines (`hflow_line`), the
expansions keep the selected parts (`hkeeps`) and the rows are in the lines of the tables (`hbank`), and the handle
represents the rows of the nodes it reads (`hleaf`); a condition `OR` on the occurrences passes to the arms of the
nodes that are not read by the handle (`hOR_comp`, `hOR_tensor`); the handle reads the output selections of the leaves
on the inputs where a condition `OI` holds that passes along the output selected words (`outOL_spec_on`), and `Flow` at
a composite not read by the handle gives `OI` at its first arm on the moved input (`hflow_oi`). -/
theorem evalOL_specP_on (RL : LiftedRowLaws hsize lift act mv Cons Line Keeps outSelL rowL)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (OI : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hOIc : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.comp f g) y off ρ σ →
      OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ σ))
    (hOIt : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) σ))
    (hout : ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu → tu.map Sigma.fst = E.1 →
          OI c y off ρ σ → AL.den (HoutL c y off ρ σ) = outSelL ρ E.2.2 ℓ tu)
    (hflow_comp : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off ρ h s σ ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)))
    (hflow_oi : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.comp f g) = some (E, ps) →
      (island (.comp f g) || occReadNode carries f g) = false → Flow (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
    (hflow_tensor : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws (.tensor f g) = some (E, ps) →
      Flow (.tensor f g) y off ρ h s σ →
        Flow f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
          Flow g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ))
    (hflow_line : ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → Flow c y off ρ h s σ →
        Line ρ E.2.2)
    (OR : CExpr S → Prop)
    (hOR_comp : ∀ f g : CExpr S, OR (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      OR f ∧ OR g)
    (hOR_tensor : ∀ f g : CExpr S, OR (.tensor f g) → OR f ∧ OR g)
    (hkeeps : ∀ c : CExpr S, OR c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
        (σ : AL.Sel), Flow c y off ρ h s σ → Keeps ρ E.2.2)
    (hbank : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel), Flow c y off ρ h s σ →
      ∀ (ℓ : Expr.Labels R.Perms readers E.2.2) (tu tv : List (Σ a : Fin n, Fin (readers a)))
        (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks), Cons ρ E.2.2 ℓ →
        Keeps ρ E.2.2 → tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          InLines T.rep (rowL ρ E.2.2 ℓ h s tu tv eu ev col))
    (hleaf : ∀ c : CExpr S, IsEvalLeaf carries island c → OR c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (HL c y off ρ h s σ col) (rowL ρ E.2.2 ℓ h s tu tv eu ev col)) :
    ∀ (c : CExpr S), OR c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
        (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
        OracleFits wp A O Q c off → Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
        ∀ (h : R.Perms) (s : H) (σ : AL.Sel) (tu : List (Σ a : Fin n, Fin (readers a))), AL.den σ = tu →
        Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1)
          (col : Fin M.blocks), tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu) →
          T.Represents (evalOL code act inProgram outP ws AL HoutL T HL carries island c y off ρ h s σ col)
            (rowL ρ E.2.2 ℓ h s tu tv eu ev col)
  | .occ k, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.occ k) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .read a, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.read a) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .table l s' t, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.table l s' t) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .identity w, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.identity w) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .cup w, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.cup w) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .cap w, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.cap w) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .select ls, ho, _, _, hE, ρ, ℓ, y, off, hc, hy, hq, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv =>
      hleaf (.select ls) trivial ho hE ρ ℓ y off hc hy hq hw h s σ tu hσ hfl eu tv ev col htv
  | .comp f g, ho, E, ps, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv => by
      by_cases hrd : (island (.comp f g) || occReadNode carries f g) = true
      · have hx := hleaf (.comp f g) hrd ho hE ρ ℓ y off hc hy hfit hw h s σ tu hσ hfl eu tv ev col htv
        change T.Represents (if island (.comp f g) || occReadNode carries f g then HL (.comp f g) y off ρ h s σ col
          else _) _
        simp only [hrd, ↓reduceIte]
        exact hx
      have hrd' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hrd
      have hofg : OR f ∧ OR g := hOR_comp f g ho hrd'
      obtain ⟨hflf, hflg⟩ := hflow_comp f g y off ρ h s σ hE hrd' hfl
      have hoi := hflow_oi f g y off ρ h s σ hE hrd' hfl
      have hks := hkeeps (.comp f g) ho hE y off ρ h s σ hfl
      have hbk := hbank (.comp f g) hE y off ρ h s σ hfl
      change T.Represents (if island (.comp f g) || occReadNode carries f g then HL (.comp f g) y off ρ h s σ col
        else _) _
      simp only [hrd', Bool.false_eq_true, ↓reduceIte]
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        subst htv
        obtain ⟨hcf, hcg, -⟩ := RL.cons_comp ρ e e' ℓ hc
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        rw [nf] at hflf hflg hoi
        rw [hinP f hf, permLift_wordPerm] at hflg hoi
        have ksf := hkeeps f hofg.1 hf _ off ρ h s σ hflf
        have ksg := hkeeps g hofg.2 hg _ _ ρ 1 1 _ hflg
        have lf := hflow_line f _ off ρ h s σ hf hflf
        have lg := hflow_line g _ _ ρ 1 1 _ hg hflg
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
        have hm : (mv h (leftLift lift u ρ) tu).map Sigma.fst = u := by rw [RL.letters_mv, eu]
        have em : (outSelL ρ e ℓ.2.1 (mv h (leftLift lift u ρ) tu)).map Sigma.fst = v :=
          RL.letters_outSel ρ e ℓ.2.1 _ hm
        have IHf := evalOL_specP_on RL hinP houtP htop hwb OI hOIc hOIt hout hflow_comp hflow_oi hflow_tensor
          hflow_line OR hOR_comp hOR_tensor hkeeps hbank hleaf f hofg.1 hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf h s σ tu
          hσ hflf eu _ em col rfl
        have hof := outOL_spec_on code act inProgram outP ws AL HoutL hr hrL RL.toLiftedSelLaws hinP houtP htop hwb OI hOIc
          hOIt hout f hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf (AL.move h (leftLift lift u ρ) σ)
          (mv h (leftLift lift u ρ) tu) (by rw [AL.den_move, hσ]) hm hoi
        have IHg : ∀ c', T.Represents (evalOL code act inProgram outP ws AL HoutL T HL carries island g (y.drop pf.length)
            (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take pf.length) off ρ (AL.move h (leftLift lift u ρ) σ)) c')
            (rowL ρ e' ℓ.2.2 1 1 (outSelL ρ e ℓ.2.1 (mv h (leftLift lift u ρ) tu))
              (outSelL ρ (Expr.comp e e') ℓ (mv h (leftLift lift u ρ) tu)) em ev c') := fun c' =>
          evalOL_specP_on RL hinP houtP htop hwb OI hOIc hOIt hout hflow_comp hflow_oi hflow_tensor hflow_line OR
            hOR_comp hOR_tensor hkeeps hbank hleaf g hofg.2 hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg 1 1 _ _ hof hflg em _ ev
            c' (by rw [RL.mv_one, RL.outSel_comp])
        have key := RL.row_comp ρ e e' ℓ hc ksf ksg lf lg h s tu eu em ev col
        have bank := hbk ℓ tu _ eu ev col hc hks rfl
        rw [key] at bank ⊢
        rw [nf, hinP f hf]
        exact T.compE_spec IHf IHg bank
      · exact absurd hE (by simp)
  | .tensor f g, ho, E, ps, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, h, s, σ, tu, hσ, hfl, eu, tv, ev, col, htv => by
      obtain ⟨hflf, hflg⟩ := hflow_tensor f g y off ρ h s σ hE hfl
      have hks := hkeeps (.tensor f g) ho hE y off ρ h s σ hfl
      have hbk := hbank (.tensor f g) hE y off ρ h s σ hfl
      have hoT := hOR_tensor f g ho
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        subst htv
        obtain ⟨hcf, hcg, -⟩ := RL.cons_tensor ρ e e' ℓ hc
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
        have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
          rw [nf]; exact topCL_spec code act inProgram outP ws hrL RL.toLiftedSelLaws hinP houtP htop g hg ρ ℓ.2.2 _ hcg hyg
        rw [htopg, hlen, nf, hinP g hg, houtP g hg, permLift_wordPerm, permTwist_wordPerm] at hflf
        rw [hlen, nf] at hflg
        have ksf := hkeeps f hoT.1 hf _ off _ _ _ _ hflf
        have ksg := hkeeps g hoT.2 hg _ _ ρ h s _ hflg
        have lf := hflow_line f _ off _ _ _ _ hf hflf
        have lg := hflow_line g _ _ ρ h s _ hg hflg
        have e₁ : (tu.take u.length).map Sigma.fst = u := by rw [List.map_take, eu, List.take_left' rfl]
        have e₂ : (tu.drop u.length).map Sigma.fst = u' := by rw [List.map_drop, eu, List.drop_left' rfl]
        have hm₁ : (mv (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h) (leftLift lift u (leftLift lift v' ρ))
            (tu.take u.length)).map Sigma.fst = u := by
          rw [RL.letters_mv, e₁]
        have hm₂ : (mv h (leftLift lift u' ρ) (tu.drop u.length)).map Sigma.fst = u' := by rw [RL.letters_mv, e₂]
        have f₁ := RL.letters_outSel (leftLift lift v' ρ) e ℓ.2.1 _ hm₁
        have f₂ := RL.letters_outSel ρ e' ℓ.2.2 _ hm₂
        have IHf : ∀ c₁, T.Represents (evalOL code act inProgram outP ws AL HoutL T HL carries island f (y.take pf.length)
            off (leftLift lift v' ρ) (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
            (nodeTwist lift u' v' ρ * s) (AL.take u.length σ) c₁)
            (rowL (leftLift lift v' ρ) e ℓ.2.1 (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
              (nodeTwist lift u' v' ρ * s) (tu.take u.length) _ e₁ f₁ c₁) := fun c₁ =>
          evalOL_specP_on RL hinP houtP htop hwb OI hOIc hOIt hout hflow_comp hflow_oi hflow_tensor hflow_line OR
            hOR_comp hOR_tensor hkeeps hbank hleaf f hoT.1 hf (leftLift lift v' ρ) ℓ.2.1 _ off hcf hyf hfit.1 hwf _ _ _
            _ (by rw [AL.den_take, hσ]) hflf e₁ _ f₁ c₁ rfl
        have IHg := evalOL_specP_on RL hinP houtP htop hwb OI hOIc hOIt hout hflow_comp hflow_oi hflow_tensor
          hflow_line OR hOR_comp hOR_tensor hkeeps hbank hleaf g hoT.2 hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg h s
          (AL.drop u.length σ) _ (by rw [AL.den_drop, hσ]) hflg e₂ _ f₂ col rfl
        have key := RL.row_tensor ρ e e' ℓ hc ksf ksg lf lg h s tu eu e₁ e₂ f₁ f₂ ev col
        have bank := hbk ℓ tu _ eu ev col hc hks rfl
        rw [key] at bank ⊢
        change T.Represents (T.tensE (fun c₁ => evalOL code act inProgram outP ws AL HoutL T HL carries island f
            (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) c₁)
          (evalOL code act inProgram outP ws AL HoutL T HL carries island g (y.drop (nVars f)) (off + nWord f) ρ h s
            (AL.drop (inLen ws f) σ) col)) _
        rw [htopg, hlen, nf, hinP g hg, houtP g hg]
        exact T.tensE_spec IHf IHg bank
      · exact absurd hE (by simp)

end Evaluator

/-! ## The output selections and the full rows of the datum -/

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (hsize : ∀ b, 0 < M.size b) (W : WordLines M)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

end Datum

end SymPlGH.Evaluation.Odd.Record
