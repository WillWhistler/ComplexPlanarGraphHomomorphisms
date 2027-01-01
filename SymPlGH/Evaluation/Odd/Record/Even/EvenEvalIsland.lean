module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle

/-!
# The evaluator with a turn oracle and island cores

Lemma 14.37. The
evaluator `evalO` reads every word node through its handle. The cores of the island owners (recognised by
`isIslandC`) are read as one block: the entry of a core is given by a hook `islandH` at the part of the tuple of
variables passed to it, its offset, its input selected word and its output selected word; its output
selected word is the one of `outO`. Every other node is read as by `evalO`.

* `evalOI`: `evalO` with the island test first at a composite;
* `evalOI_of_none`: without islands it is `evalO`;
* `FlowOut`: a condition at every node read as one block by the output selected words `outO` (word nodes,
  occurrences, readers and reader layers), with the offset and input selected word passed there;
* `FlowI`: a condition `C` at every node read as one block by the evaluator outside the cores (the word nodes, the
  occurrences, readers and reader layers, and the occurrences read at their output), with the twist and input
  selected word passed there, and `FlowOut` with a condition `C'` along the output of every core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel)
  (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (HO : CExpr R.signature → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → A.Sel → A.Sel → Fin M.blocks → T.Entry)

/-- **The evaluator with island cores** (Lemma 14.37): as `evalO`, a core read through its
hook at its input selected word and its output selected word. -/
def evalOI : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry
  | .occ k, y, _, h, σ, c =>
      match (y.head?).bind (Expr.decodePerm code) with
      | some g => leaf (Expr.coupon (S := R.signature) k) g h (A.den σ) c
      | none => none
  | .read a, y, _, h, σ, c =>
      match y.head? with
      | some t =>
          if ht : t.val < R.readerCount a then
            leaf (Expr.read (S := R.signature) a) ((1 : R.Perms), ⟨t.val, ht⟩) h (A.den σ) c
          else none
      | none => none
  | .select ls, y, _, h, σ, c =>
      match readsLabels ls y with
      | some ℓ => T.evalE couponOut carries leaf (readsOn ls) ℓ h (A.den σ) c
      | none => none
  | .comp f g, y, off, h, σ, c =>
      if isIslandC (.comp f g) then
        islandH (.comp f g) y off σ (outO code ws A couponOut HoutO (.comp f g) y off (A.move h σ)) c
      else if occReadNode carries f g then leafC code hr ws A T leaf X (.comp f g) y h σ c
      else T.compE (evalOI f (y.take (nVars f)) off h σ c)
        (fun c' => evalOI g (y.drop (nVars f)) (off + nWord f) 1
          (outO code ws A couponOut HoutO f (y.take (nVars f)) off (A.move h σ)) c')
  | .tensor f g, y, off, h, σ, c =>
      T.tensE (fun c₁ => evalOI f (y.take (nVars f)) off (topC code g (y.drop (nVars f)) * h)
          (A.take (inLen ws f) σ) c₁)
        (evalOI g (y.drop (nVars f)) (off + nWord f) h (A.drop (inLen ws f) σ) c)
  | c', _, off, h, σ, c => HO c' off h σ c

variable (C' : CExpr R.signature → List (Fin d) → ℕ → A.Sel → Prop)

/-- **The condition `C'` at every node read as one block by the output selected words** `outO`, at the part of the
tuple of variables, the offset and the input selected word passed there. -/
def FlowOut : CExpr R.signature → List (Fin d) → ℕ → A.Sel → Prop
  | .comp f g, y, off, σ =>
      FlowOut f (y.take (nVars f)) off σ ∧
        FlowOut g (y.drop (nVars f)) (off + nWord f)
          (outO code ws A couponOut HoutO f (y.take (nVars f)) off σ)
  | .tensor f g, y, off, σ =>
      FlowOut f (y.take (nVars f)) off (A.move (topC code g (y.drop (nVars f))) (A.take (inLen ws f) σ)) ∧
        FlowOut g (y.drop (nVars f)) (off + nWord f) (A.drop (inLen ws f) σ)
  | c, y, off, σ => C' c y off σ

variable (C : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Prop)

/-- **The condition `C` at every node read as one block** by the evaluator with island cores, at the part of the
tuple of variables, the offset, the twist and the input selected word passed there, and `FlowOut C'` along the
output of every core. -/
def FlowI : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Prop
  | .comp f g, y, off, h, σ =>
      if isIslandC (.comp f g) then
        FlowOut code ws A couponOut HoutO C' (.comp f g) y off (A.move h σ)
      else if occReadNode carries f g then C (.comp f g) y off h σ
      else FlowI f (y.take (nVars f)) off h σ ∧
        FlowI g (y.drop (nVars f)) (off + nWord f) 1
          (outO code ws A couponOut HoutO f (y.take (nVars f)) off (A.move h σ))
  | .tensor f g, y, off, h, σ =>
      FlowI f (y.take (nVars f)) off (topC code g (y.drop (nVars f)) * h) (A.take (inLen ws f) σ) ∧
        FlowI g (y.drop (nVars f)) (off + nWord f) h (A.drop (inLen ws f) σ)
  | c, y, off, h, σ => C c y off h σ

end SymPlGH.Evaluation.Odd.Record
