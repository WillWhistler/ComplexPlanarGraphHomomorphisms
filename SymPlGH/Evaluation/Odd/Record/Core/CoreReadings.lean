module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkList
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed

/-!
# The readings of the nested fold of an island core

Lemma 14.36 (the support of the enlarged root row `u_c`, and
that of the column of `J`), Lemma 14.37, with the quotient lemma of Lemma 12.4.

The blocks of the nested fold of an island core `cl; U` read the tuple through finitely many readings, each with
boundedly many values (`CodedReading`, coded in the labels): the input letter of the core and the codes of its closure
`cl` (the closure data of Lemma 14.37), and, at the visits of the walk from the enlarged root `U` in the order of the
blocks (`coreVisitList`), the codes and the label of every local composite (`localReading`) and the codes, the
label and the output selected word of every leaf (`leafReading`, the finite tables of the leaf coupons). They are listed
in that order by `coreReadings`. The word subdivisions read their directions, at every column, through the labels of
their directions (`coreDirLabels`, the labels of `dirLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

/-- **A reading coded in the labels**: its label at the points and the codes of its values. -/
structure CodedReading (Z : Type) (r : ℕ) where
  lab : Z → Fin r
  vals : List (Fin r)

section Readings

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (carries : Fin S.coupons → Bool) (localL stripL leafL : ℕ → Bool)

variable (codeLoc : List (Fin d) × R.Perms → Fin r) (valsLoc : CExpr S → List (List (Fin d) × R.Perms))
  (codeLeaf : List (Fin d) × R.Perms × List (Σ a : Fin n, Fin (readers a)) → Fin r)
  (valsLeaf : CExpr S → List (List (Fin d) × R.Perms × List (Σ a : Fin n, Fin (readers a))))

variable (codeIn : (Σ a : Fin n, Fin (readers a)) → Fin r) (valsIn : List (Σ a : Fin n, Fin (readers a)))
  (inL : CoreVisit.Of Wk → (Fin N → Fin q) → Σ a : Fin n, Fin (readers a))
  (codeCl : List (Fin d) → Fin r) (valsCl : CExpr S → List (List (Fin d)))

variable (codeDir : Fin (coreDirN Ev.P + 1) → Fin r)

end Readings

end SymPlGH.Evaluation.Odd.Record
