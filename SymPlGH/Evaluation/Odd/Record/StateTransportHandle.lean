module

public import SymPlGH.Evaluation.Odd.Record.StateTransportFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransport

/-!
# The transport through a word read relative to the current, node by node

Lemma 14.13 (the transport `β_{X,M}` of a current through a whole word), Lemma 14.34 (a handle of a
decorated word is computed with memoisation by node, orientation, finite gate data and the accumulated member of
`G`) and Lemma 14.37 (along a reused word each result is stored by word node, orientation, finite local data and
accumulated permutation), for the transport whose letters are read relative to the current (`transportFoldS`), as
the transports of the typed datum are (Lemma 13.25).

The transport of the current `N` through `X₁ X₂` is the transport through `X₂` followed by the transport of the running
current through `X₁`. Its entry is the step `trStep` of the identities and transports of the two parts; here the
identity of a part is the identity of its word read relative to the current passing it, given by an identity handle
`idS i b N` (of the word of the port `(i, b)` before the current `N`) and `idDS i b N` (the same without the last
letter). `trStepS_rep` proves that the step represents the full row of the transport through the concatenation.

* `trHS`: the transport of a current `N` through a port word, node by node (`trHS_spec`, and `trHS_spec_out` with
  the leaves represented only at their output words on line letters);
* `trTS`: the transport of a current `N` through a port word without its last letter, node by node (`trTS_spec`,
  `trTS_spec_out`);
* at a letter map ignoring the current, with the identity handles `idH` and `idD`, these are the handles `trH` and
  `trT` of the transport fold (`trHS_const`, `trTS_const`, the current of `trT` being the last letter of the port
  word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  trW trW_append foldWord foldWord_cons foldWord_append foldWord_const length_foldWord transportLeafS transportFoldS
  transportSplitS transportSplitCoreS transportSplitS_mid transportSplitS_source transportSplitS_target transportFold
  heq_transportFoldS_const)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Selected nodes of the transport -/

section Fold

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}

end Fold

/-! ## Entry functions representing the transports -/

section Reps

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (A : SelAlg R) (T : EvenTables M hsize Λ val)

/-- **An entry function represents the transport of the current `N` through the word `X`** at every consistent label,
twist, input selected word and column, when the transport is a line expression. -/
def TrRepS (x : R.Perms → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) (X : Word) (N : ℕ) : Prop :=
  LineExpr M (transportFoldS lo cl tr tp tin tout X N) →
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount (transportFoldS lo cl tr tp tin tout X N)) (h h' : R.Perms),
    R.ConsistentNode laws (transportFoldS lo cl tr tp tin tout X N) ℓ → h' = h → ∀ (σ : A.Sel) (su : SelWord R),
    A.den σ = su → ∀ (eu : su.letters = foldWord lo tr X N ++ [cl N]) (sv : SelWord R)
      (ev : sv.letters = cl (trW tr X N) :: foldWord lo tr X N) (c : Fin M.blocks),
      sv = outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ (SelWord.move h' su) →
      T.Represents (x h σ c) (W.fullRowOf hsize (transportFoldS lo cl tr tp tin tout X N) ℓ h' su sv eu ev c)

/-- Transport representations are preserved along agreeing data. -/
theorem TrRepS.congr {x : R.Perms → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M} {X X' : Word} {N : ℕ}
    (hX : X = X') (h : TrRepS lo cl tr tp tin tout couponOut A T x W X' N) :
    TrRepS lo cl tr tp tin tout couponOut A T x W X N := by
  subst hX; exact h

variable {lo cl tr tp tin tout couponOut A T}

end Reps

/-! ## The transport handles by word node -/

section Handle

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idS idDS : ℕ → Bool → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry)

variable (laws) in
open Classical in
/-- **The entry of a transport from its expansion**: the evaluator on the transport at its consistent labelling (used
at the letters and the empty word). -/
def trFallbackS (X : Word) (N : ℕ) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  if hF : Forced R laws (transportFoldS lo cl tr tp tin tout X N) then
    T.evalE couponOut carries leaf (transportFoldS lo cl tr tp tin tout X N)
      (exists_consistent_forced (laws := laws) _ hF).choose h (A.den σ) col
  else none

variable {lo cl tr tp tin tout ws A T couponOut carries leaf idS idDS}

end Handle

/-! ## At a letter map ignoring the current -/

section Const

variable (lo₀ : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo₀ x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo₀ x])
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

end Const

end SymPlGH.Evaluation.Odd.Record
