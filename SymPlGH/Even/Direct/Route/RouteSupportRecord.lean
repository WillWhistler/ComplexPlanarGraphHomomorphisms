module

public import SymPlGH.Even.Direct.LabelledWitness
public import SymPlGH.Evaluation.Odd.Record.TextLayout
public import SymPlGH.Evaluation.Odd.Record.TwistSupportData

/-!
# The record of the text at a closed expansion on the tuples of its variables

Lemmas 14.34 and 14.36, read in the labelled frame (Lemmas 14.24 and 14.37).

At a state whose compressed expression has a closed expansion, the compiled expression is that expansion and the
variables of the text are its listed coordinates. So the record of the text on the code legs of the slots is the block
record, on the widths of the kinds at the lifts of the listed coordinates, of the marginal at these coordinates of the
record with lifts of the expansion, read through the cast of the coordinates of the tuples
(`textBlockRecord_eq_blockRecord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Record

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V) (C : EvenDatumCore K' e names dimOf)
  (laws : (TD.datum f conj).Laws) {q : ℕ} (hq : (TD.datum f conj).slotWidth ≤ q)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (X : CompressedExpansion (C.datum f conj).signature) (wsOf : MacroState → WordProgram)
  (cOf : MacroState → CExpr (C.datum f conj).signature)

/-- **The record of the text at a closed expansion is the block record of the marginal of the record with lifts of the
expansion at its listed coordinates** (Lemmas 14.24, 14.34, 14.36 and 14.37): on the widths of the kinds at the lifts of
the listed coordinates, through the cast of the coordinates of the tuples. -/
theorem textBlockRecord_eq_blockRecord (p : MacroState) {ws : WordProgram} {c : CExpr (C.datum f conj).signature}
    {e₀ : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hexp : CExpr.expandVars X (wsOf p) (cOf p) = CExpr.expandVars X ws c)
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e₀⟩, ps))
    (h : textBlockArity TD s C laws (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) X wsOf cOf p =
      ∑ j, (routeLifted TD f conj s).textWidth laws hq e₀ (CExpr.selectOf X ws hE) j)
    (t : Fin (textBlockArity TD s C laws (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) X wsOf cOf p) → Fin q) :
    textBlockRecord TD s C laws (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) A readers hreaders X wsOf cOf p t =
      blockRecord ((routeLifted TD f conj s).textWidth laws hq e₀ (CExpr.selectOf X ws hE))
        (fun j => (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws).kindBlocks (textLabelCode (TD.datum f conj))
          ((routeLifted TD f conj s).liftKindAt 1 e₀ (CExpr.selectOf X ws hE j)).kindIndex)
        (marginal (CExpr.selectOf X ws hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord
          (textLabelCode (TD.datum f conj)) (twRecord (TD.datum f conj) laws (routeLifted TD f conj s)
            (routeMat C f conj) A readers ((routeLifted TD f conj s).liftedReader readers hreaders) e₀)))
        (fun i => t (Fin.cast h.symm i)) := by
  have key : ∀ (o : Option ((Σ u v, OExpr (C.datum f conj).signature u v) × List ℕ))
      (_ : o = some (⟨[], [], e₀⟩, ps))
      (hv : (closedVars o).Pairwise (· < ·) ∧
        ∀ i ∈ closedVars o, i < SymPlGH.Evaluation.Odd.Record.Expr.arity (closedOf o))
      (t' : Fin (∑ j, (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws).kindWidth
        ((routeLifted TD f conj s).liftKindAt (S := routeSignature C f conj) 1 (closedOf o)
          (increasingEmbedding (closedVars o) hv j)).kindIndex) → Fin q)
      (h' : (∑ j, (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws).kindWidth
        ((routeLifted TD f conj s).liftKindAt (S := routeSignature C f conj) 1 (closedOf o)
          (increasingEmbedding (closedVars o) hv j)).kindIndex) =
        ∑ j, (routeLifted TD f conj s).textWidth laws hq e₀ (CExpr.selectOf X ws hE) j),
      blockRecord (fun j => (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws).kindWidth
          ((routeLifted TD f conj s).liftKindAt (S := routeSignature C f conj) 1 (closedOf o)
            (increasingEmbedding (closedVars o) hv j)).kindIndex)
        (fun j => (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws).kindBlocks (textLabelCode (TD.datum f conj))
          ((routeLifted TD f conj s).liftKindAt (S := routeSignature C f conj) 1 (closedOf o)
            (increasingEmbedding (closedVars o) hv j)).kindIndex)
        (liftedTextRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders
          (textLabelCode (TD.datum f conj)) (closedOf o) (increasingEmbedding (closedVars o) hv)) t' =
      blockRecord ((routeLifted TD f conj s).textWidth laws hq e₀ (CExpr.selectOf X ws hE))
        (fun j => (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws).kindBlocks (textLabelCode (TD.datum f conj))
          ((routeLifted TD f conj s).liftKindAt 1 e₀ (CExpr.selectOf X ws hE j)).kindIndex)
        (marginal (CExpr.selectOf X ws hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord
          (textLabelCode (TD.datum f conj)) (twRecord (TD.datum f conj) laws (routeLifted TD f conj s)
            (routeMat C f conj) A readers ((routeLifted TD f conj s).liftedReader readers hreaders) e₀)))
        (fun i => t' (Fin.cast h'.symm i)) := by
    intro o ho hv t' h'
    subst ho
    rfl
  exact key _ (hexp.trans hE) (closedVars_spec _ fun _ _ hx => CExpr.expandVars_spec X (wsOf p) (cOf p) hx) t h

end Record

end SymPlGH.Record.Direct
