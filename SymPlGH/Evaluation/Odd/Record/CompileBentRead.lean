module

public import SymPlGH.Evaluation.Odd.Record.CompileBent
public import SymPlGH.Evaluation.Odd.Record.ReadPassFixed

/-!
# The bent record with a reader on every letter

See Section 15. The bent record (`bentRecord`) with the readers on every letter of its tree state after the
bending (`bentReadRecord`): it keeps the flat shape (`bentReadRecord_flat`), its record sums to the same
value (`bentReadRecord_sum`), its token word is that of the bent tree state, the tokens of the readers of
its word, the cap tokens (`bentReadRecord_tokens`); every position of its tree state is read, so the
selecting reader at every position fixes it (`RecordDatum.readFixed_readAll`), and its piece word is read
off the final readers (`RecordDatum.treeSel_readAll`). The compiled expression of an input with the readers
(`ExpansionTable.bentReadCompiledExpr`) carries these facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

namespace Bend

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)

/-- The tree state after the bending of a tree state as data. -/
abbrev bentTree {w : List (Fin n)} (y : TreeSyn S w) := (y.bend B).tree

/-- The caps closing the bent tree state. -/
abbrev bentCaps {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :=
  (castExpr (by simp) rfl
    (pairCaps B [] (y.bend B).gaps (y.bend B).fin
      (castExpr (by simp [(y.bend B).letters]) rfl (embedExpr B c))) :
    Expr S' (gapWord dual (y.bend B).gaps (y.bend B).fin) [])

/-- The bent record is the bent tree followed by the bent caps. -/
theorem bentRecord_eq {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :
    bentRecord B y c = Expr.comp (bentTree B y) (bentCaps B y c) := rfl

/-- **The bent record with a reader on every letter of its tree state** (for Lemma 15.23). -/
def bentReadRecord {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) : Expr S' [] [] :=
  Expr.comp (readAll (bentTree B y)) (bentCaps B y c)

/-- The bent record with readers has flat record shape. -/
theorem bentReadRecord_flat {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) (hc : IsCapSystem c) :
    FlatRecordShape (bentReadRecord B y c) :=
  ⟨_, _, _, rfl, readAll_flat (bendShape B y c hc).1, (bendShape B y c hc).2⟩

/-- The value of the bent record with readers. -/
theorem value_bentReadRecord {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :
    Expr.value dim mat (bentReadRecord B y c) = Expr.value dim mat (bentRecord B y c) := by
  rw [bentRecord_eq]
  change Expr.value dim mat (bentCaps B y c) * Expr.value dim mat (readAll (bentTree B y)) =
    Expr.value dim mat (bentCaps B y c) * Expr.value dim mat (bentTree B y)
  rw [value_readAll]

/-- **The token word of the bent record with the readers**: the bent tree state, the readers of its
word, the caps. -/
theorem bentReadRecord_tokens {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :
    (bentReadRecord B y c).tokens =
      (bentTree B y).tokens ++ readAllTokens (gapWord dual (y.bend B).gaps (y.bend B).fin) ++ (bentCaps B y c).tokens ++ [(3, [])] := by
  simp only [bentReadRecord, Expr.tokens, tokens_readAll]

end Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hdual : ∀ a, R.dual (R.dual a) = a)

end RecordDatum

open Bend

variable {L : ExactFieldPresentation}

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) (x : FieldedInput Pr) (hdual : ∀ a, R.dual (R.dual a) = a)

/-- **The bent compiled expression with a reader on every letter** (for Lemma 15.23). -/
def bentReadCompiledExpr (code : PlaneTreeCode) : Expr (R.bendDatum hdual).signature [] [] :=
  match T.capSysOf x code with
  | some c => Bend.bentReadRecord (R.bendSignature hdual) (T.closedSyn x code) c
  | none => Bend.bentReadRecord (R.bendSignature hdual) T.closerSyn.2 T.closerCap

/-- The bent compiled expression with readers has flat record shape. -/
theorem flatRecordShape_bentReadCompiledExpr (code : PlaneTreeCode) :
    FlatRecordShape (T.bentReadCompiledExpr x hdual code) := by
  unfold bentReadCompiledExpr
  split
  · next c hc => exact Bend.bentReadRecord_flat _ _ c (T.isCapSystem_capSys _ _ c hc)
  · exact Bend.bentReadRecord_flat _ _ _ T.isCapSystem_closerCap

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
