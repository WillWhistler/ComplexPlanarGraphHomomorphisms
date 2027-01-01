module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransport
public import SymPlGH.Even.Direct.TransportSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat
public import SymPlGH.Evaluation.Odd.Record.TransportRead

/-!
# The word nodes of a compressed expression: identities, transport tables and the rest

Lemma 14.37.

The handle of the word nodes of a compressed expression (`wordNodeH`) and of their output selected words
(`wordNodeOut`):

* an identity node is read by `idH` and keeps its selected word;
* a table node of the transport label is read by a given handle `Htr` at its source address and turn slots: its
  source port word is a word `Y` followed by the current `N` and its expansion is the transport fold through `Y` of
  `N` read at the new current (`TransportTableRead`); its output selected word is the new current at the slot of the
  bounded read, its one turn slot, followed by the selected word of `Y` (`trOutB`);
* a genuine cup or cap is read by a given handle `Hturn` at its turn slots (with its output selected word
  `HturnOut`);
* a table node of another label is read through its entry at the labelling read from its turn slots (the values of
  its reader slots, `slotFallback`, `slotOut`).

`wordNodeH_represents` and `wordNodeOut_spec` are the word-node hypotheses `hH` and `hout` of `evalC_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct
    (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr castTarget castSource Letter Word
  trW transportFold transportRead boundedRead portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Nodes

variable (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (trLabel : ℕ) {d : ℕ}

/-- **The transport entries of the table** (Section 14): an entry at the transport label is the transport fold
through a word `Y` of the current `N` entering on the right, from `Y N` to `N' Y`. -/
def TransportTable : Prop :=
  ∀ (u v : Word) (e : OExpr R.signature (u.map X.letterOf) (v.map X.letterOf)), X.table trLabel u v = some e →
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW tr Y N, false) :: Y ∧
      HEq e (transportFold X.letterOf cl tr tp tin tout Y N)

variable (laws) in
open Classical in
/-- The output selected word of a word node from its expansion at its consistent labelling. -/
def outFallback (c : CExpr R.signature) (σ : A.Sel) : A.Sel :=
  match CExpr.expandVars X ws c with
  | some (⟨_, _, E⟩, _) =>
      if hF : Forced R laws E then
        A.lit (outSel couponOut E (exists_consistent_forced (laws := laws) E hF).choose (A.den σ))
      else σ
  | none => σ

variable (laws) in
/-- **The entry of a word node read through its expansion at its turn slots**: the evaluator on the expansion at the
labelling whose reader slots are the turn slots. -/
def slotFallback (c : CExpr R.signature) (τ : List (Fin d)) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match CExpr.expandVars X ws c with
  | some (⟨_, _, E⟩, _) =>
      match slotLabels (laws := laws) E τ with
      | some ℓ => T.evalE couponOut carries leaf E ℓ h (A.den σ) col
      | none => none
  | none => none

variable (laws) in
/-- The output selected word of a word node read through its expansion at its turn slots. -/
def slotOut (c : CExpr R.signature) (τ : List (Fin d)) (σ : A.Sel) : A.Sel :=
  match CExpr.expandVars X ws c with
  | some (⟨_, _, E⟩, _) =>
      match slotLabels (laws := laws) E τ with
      | some ℓ => A.lit (outSel couponOut E ℓ (A.den σ))
      | none => σ
  | none => σ

/-- **The selected letter of a bounded read at its turn slot**: the letter `c` at the slot, when there is one slot
and it is a slot of `c`. -/
def slotSel (c : Fin R.letters) : List (Fin d) → SelWord R
  | [j] => if hj : j.val < R.readerCount c then [⟨c, ⟨j.val, hj⟩⟩] else []
  | _ => []

/-- **The output selected word of a transport read at its new current** (Lemma 14.37): the new current `c` at the slot
of the bounded read, then the first `n` selected letters of the input, the travelling word. -/
def trOutB (c : Fin R.letters) (n : ℕ) (τ : List (Fin d)) (σ : A.Sel) : A.Sel :=
  A.cat (A.lit (slotSel c τ)) (A.take n σ)

/-- A slot selection has at most one entry. -/
theorem length_slotSel_le (c : Fin R.letters) (τ : List (Fin d)) : (slotSel c τ).length ≤ 1 := by
  unfold slotSel
  split
  · split_ifs <;> simp
  · simp

/-- The selected word of the second output transport. -/
theorem den_trOutB (c : Fin R.letters) (n : ℕ) (τ : List (Fin d)) (σ : A.Sel) :
    A.den (trOutB A c n τ σ) = slotSel c τ ++ (A.den σ).take n := by
  simp only [trOutB, A.den_cat, A.den_lit, A.den_take]

variable (laws) in
/-- **The handle of the word nodes** (Section 14): the transports read by `Htr` at their source address and turn
slots, the genuine cups and caps by `Hturn`. -/
def wordNodeH (Hturn : CExpr R.signature → List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry)
    (Htr : ℕ × Bool → List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry) :
    CExpr R.signature → List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry
  | .identity q, _, h, σ, col => idH X.letterOf ws A T leaf q.1 q.2 h σ col
  | .table l s t, τ, h, σ, col =>
      if l = trLabel then Htr s τ h σ col
      else slotFallback laws X ws A T couponOut carries leaf (.table l s t) τ h σ col
  | .cup q, τ, h, σ, col => Hturn (.cup q) τ h σ col
  | .cap q, τ, h, σ, col => Hturn (.cap q) τ h σ col
  | c, _, h, σ, col => wordFallback laws X ws A T couponOut carries leaf c h σ col

variable (laws) in
/-- **The output selected words of the word nodes.** -/
def wordNodeOut (HturnOut : CExpr R.signature → List (Fin d) → A.Sel → A.Sel) :
    CExpr R.signature → List (Fin d) → A.Sel → A.Sel
  | .identity _, _, σ => σ
  | .table l s t, τ, σ =>
      if l = trLabel then
        trOutB A (cl (trW tr (portWordAt ws s).dropLast (lastCur (portWordAt ws s))))
          (portWordAt ws s).dropLast.length τ σ
      else slotOut laws X ws A couponOut (.table l s t) τ σ
  | .cup q, τ, σ => HturnOut (.cup q) τ σ
  | .cap q, τ, σ => HturnOut (.cap q) τ σ
  | c, _, σ => outFallback laws X ws A couponOut c σ

end Nodes

section Specs

variable {X : CompressedExpansion R.signature} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  {ws : WordProgram} {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {trLabel : ℕ}

/-- Full rows are invariant under transport along equalities of words. -/
theorem fullRowOf_heq (W : WordLines M) {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (he : HEq e e')
    {ℓ : Expr.Labels R.Perms R.readerCount e} {ℓ' : Expr.Labels R.Perms R.readerCount e'} (hℓ : HEq ℓ ℓ')
    (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e' ℓ' h su sv (eu.trans hu) (ev.trans hv) c := by
  subst hu hv
  cases he
  cases hℓ
  rfl

/-- The labels of an expression give labels of an expression equal to it across an equality of words,
with the same consistency, lines and output selected words. -/
theorem labels_heq {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (he : HEq e e')
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount e', HEq ℓ ℓ' ∧
      (R.ConsistentNode laws e ℓ ↔ R.ConsistentNode laws e' ℓ') ∧
      ∀ su, outSel couponOut e ℓ su = outSel couponOut e' ℓ' su := by
  subst hu hv
  cases he
  exact ⟨ℓ, HEq.rfl, Iff.rfl, fun _ => rfl⟩

/-- Line expressions are invariant under transport along equalities of words. -/
theorem lineExpr_heq {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (he : HEq e e') : LineExpr M e ↔ LineExpr M e' := by
  subst hu hv
  cases he
  rfl

/-- Read values are invariant under transport along equalities of words. -/
theorem readVals_heq {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (he : HEq e e')
    {ℓ : Expr.Labels R.Perms R.readerCount e} {ℓ' : Expr.Labels R.Perms R.readerCount e'} (hℓ : HEq ℓ ℓ') :
    readVals e ℓ = readVals e' ℓ' := by
  subst hu hv
  cases he
  cases hℓ
  rfl

end Specs

end SymPlGH.Evaluation.Odd.Record
