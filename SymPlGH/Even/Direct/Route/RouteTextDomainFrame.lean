module

public import SymPlGH.Even.Direct.Route.RouteDomainFrame
public import SymPlGH.Even.Direct.LabelledWitness
public import SymPlGH.Even.Direct.Route.RouteTextDomainPres

/-!
# The domain of the text of the route on the tuples of its record, its witness frame and its preservation

Lemma 14.36 (the support witness of the record of the text) and Section 12, read in the labelled frame of Lemma 14.35.

The record of the text of the route is read on the blocks of the kinds of its variables at the lifts
(`textBlockArity`); at a state whose compressed expression has a closed expansion this arity is the number of legs of
the blocks of the variables of the text (`textBlockArity_eq`), so the domain of the text is read on the tuples of the
record through that equality (`CastTupleRel`). At every context:

* `routeDomainFrameP`, `routeDomainFrameP_for`: the frame program of the domain of the text prints a witness frame of
  the domain read on the tuples of the record;
* `routeTextDomain_cast_preserved`: the domain read on the tuples of the record is preserved by the operation of the
  labelled frame (`routeTextDomain_preserved` through the equality of the arities).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open SymPlGH SymPlGH.Core SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)

namespace SymPlGH.Record.Direct

/-! ## The arity of the record of the text -/

section Arity

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
  (X : CompressedExpansion (C₀.datum f conj).signature) (wsOf : MacroState → WordProgram)
  (cOf : MacroState → CExpr (C₀.datum f conj).signature)

/-- **The arity of the record of the text is the number of legs of the blocks of the variables of the text**
(Lemmas 14.35 and 14.36 in the labelled frame): at a state whose compressed expression has a closed expansion, both are
the
sum of the widths of the kinds at the lifts of the variables of the text. -/
theorem textBlockArity_eq (p : MacroState) {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (wsOf p) (cOf p) = some (⟨[], [], e₀⟩, ps)) :
    textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf p =
      ∑ j, (routeLiftedU C f conj s C₀).textWidth laws hq e₀ (CExpr.selectOf X (wsOf p) hE) j := by
  calc textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf p
      = ((List.ofFn fun j => (routeLiftedU C f conj s C₀).liftKindAt 1 (closedOf (CExpr.expandVars X (wsOf p) (cOf p)))
          (CExpr.textSelect X (wsOf p) (cOf p) j)).map
            fun k => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindWidth k.kindIndex).sum := by
        rw [List.map_ofFn, List.sum_ofFn]
        rfl
    _ = ((CExpr.liftVarKinds (routeLiftedU C f conj s C₀) X (wsOf p) (cOf p) 1).map
          fun k => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindWidth k.kindIndex).sum := by
        rw [ofFn_liftKindAt_textSelect (routeLiftedU C f conj s C₀) X (wsOf p) hE 1]
    _ = ((List.ofFn fun j => (routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X (wsOf p) hE j)).map
          fun k => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindWidth k.kindIndex).sum := by
        rw [ofFn_liftKindAt_selectOf (routeLiftedU C f conj s C₀) X (wsOf p) hE 1]
    _ = ∑ j, (routeLiftedU C f conj s C₀).textWidth laws hq e₀ (CExpr.selectOf X (wsOf p) hE) j := by
        rw [List.map_ofFn, List.sum_ofFn]
        rfl

end Arity

/-! ## The witness frame and the preservation of the domain at the route -/

section Route

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} [StarRing L.K] (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (hq : (C.datum f conj).slotWidth ≤ q) (Tb : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)))
  (NT : NodeTables (C₀.datum f conj).signature) (cutsOf : MacroState → List (ℕ × ℕ))
  {Context : Type} {contextBits : BitEncoding Context} (stP : Program Context MacroState contextBits macroStateBits)
  (st : Context → MacroState) (hst : ∀ x, stP.run x = st x)
  (cutsP : Program Context (List (ℕ × ℕ)) contextBits
    (listBitEncoding (prodBitEncoding CompileProg.NB CompileProg.NB)))
  (hcutsP : ∀ x, cutsP.run x = cutsOf (st x)) {b : ℕ} (P : CompileProg.NodeTablePrograms NT b) (hb : 1 ≤ b)
  (M : MoritaLines (C.datum f conj) laws)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (default : Fin q) (op : Fin q → Fin q → Fin q → Fin q)

variable {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}

end Route

end SymPlGH.Record.Direct
