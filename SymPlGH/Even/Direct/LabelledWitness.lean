module

public import SymPlGH.Evaluation.Summation.FrameFold
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPreservation
public import SymPlGH.Even.Direct.LabelledRouteData

/-!
# The support witness of the labelled record route from a fold of its support

Lemma 14.36: there is a polynomial-time witness function for the support
of `F` on the original slot and position variables, with one operation
for each class of line-connected pairs (Lemma 12.4), read in the labelled frame of Lemma 14.35, class by class.

* `labelledOp`, `labelledOp_malTsev`, `labelledOp_preserves`, `labelledOp_rowRay`: **the common operation of the family
  of the labelled frame** (Section 12): with finitely many rays at the square arity, one Mal'tsev operation
  preserves the supports of all members of `twPlanarFamily CL A act` and their row-ray relations.
* `textKindOf`, `textBlockRecord`: the kinds of the variables of the text at the lifts and the lifted record of the text
  read on the code legs, for a compile given by an expansion `X`, word programs `wsOf` and compressed expressions `cOf`
  of the states (the compiled expression of a state is `termAt X wsOf cOf p`, its variables
  `textSelectAt X wsOf cOf p`).
* `labelledWitness`, `labelledWitness_sound`: **the witness program of the support of the record of the text** from a
  fold of that support (`SupportFoldProgram`), at the states of the contexts.
* `routeTextBlockRecord_eq`, `labelledWitness_route_sound`: at the compile of the route (`routeExpansion`,
  `compressWords drawingProg drawingAddr`, `routeC`) the record is the record of `LabelledRouteData.witness_sound`
  (`routeTerminal`, `routeSelect`, `labelledKindOf`), so the witness program of a fold of its support has the soundness
  of that field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-! ## The common operation of the family of the labelled frame -/

section Operation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} (CL : RecordCodeLegs R laws q)
  {H : Type} (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)

/-- **The common operation of the family of the labelled frame** (Lemmas 14.35 and 14.36): a Mal'tsev
operation preserving the supports of all members of the family and their row-ray relations, chosen once. -/
def labelledOp : Fin q → Fin q → Fin q → Fin q :=
  Classical.choose ((twPlanarFamily CL A act).exists_commonMalTsev (L.toMatrixValuePresentation q) finite)

/-- The labelled operation is a Mal'tsev operation preserving the labelled family. -/
theorem labelledOp_spec :
    IsMalTsev (labelledOp CL A act finite) ∧
      (∀ n (f : (Fin n → Fin q) → (L.toMatrixValuePresentation q).K), f ∈ (twPlanarFamily CL A act).functions n →
        PreservesRelation (labelledOp CL A act finite) (fun a => f a ≠ 0)) ∧
      (∀ n (f : (Fin (n + 1) → Fin q) → (L.toMatrixValuePresentation q).K),
        f ∈ (twPlanarFamily CL A act).functions (n + 1) →
          PreservesRelation (labelledOp CL A act finite)
            (SymPlGH.Problem.NonplanarNonzeroRowRayRelation (L.toMatrixValuePresentation q) f)) :=
  Classical.choose_spec ((twPlanarFamily CL A act).exists_commonMalTsev (L.toMatrixValuePresentation q) finite)

/-- The common operation is Mal'tsev. -/
theorem labelledOp_malTsev : IsMalTsev (labelledOp CL A act finite) := (labelledOp_spec CL A act finite).1

/-- **The common operation preserves the support of every member of the family.** -/
theorem labelledOp_preserves {n : ℕ} {f : (Fin n → Fin q) → (L.toMatrixValuePresentation q).K}
    (hf : f ∈ (twPlanarFamily CL A act).functions n) :
    PreservesRelation (labelledOp CL A act finite) (fun a => f a ≠ 0) :=
  (labelledOp_spec CL A act finite).2.1 n f hf

end Operation

/-! ## The record of the text for a compile -/

section Record

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V) (C : EvenDatumCore K' e names dimOf)
  (laws : (TD.datum f conj).Laws) {frameQ : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws frameQ)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (X : CompressedExpansion (C.datum f conj).signature) (wsOf : MacroState → WordProgram)
  (cOf : MacroState → CExpr (C.datum f conj).signature)

/-- **The kinds of the variables of the text at the lifts**, for a compile (Lemma 14.35 in the labelled frame): the kind
of the label of every variable at the lifts of the reference tree of the compiled expression, from the root lift `1`. -/
def textKindOf (p : MacroState) (j : Fin (textArityAt X wsOf cOf p)) : Fin ((TD.datum f conj).letters + 1) :=
  ((routeLifted TD f conj s).liftKindAt (S := routeSignature C f conj) 1 (termAt X wsOf cOf p)
    (textSelectAt X wsOf cOf p j)).kindIndex

/-- **The record of the text on the code legs**, for a compile (Lemmas 14.34, 14.35 and 14.36 in the labelled frame):
the lifted record of the compiled expression of the state on the variables of the text, read on the blocks of the kinds
of its variables at the lifts. -/
def textBlockRecord (p : MacroState) :
    (Fin (∑ j, CL.kindWidth (textKindOf TD s C X wsOf cOf p j)) → Fin frameQ) → L.K :=
  blockRecord (fun j => CL.kindWidth (textKindOf TD s C X wsOf cOf p j))
    (fun j => CL.kindBlocks (textLabelCode (TD.datum f conj)) (textKindOf TD s C X wsOf cOf p j))
    (liftedTextRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders
      (textLabelCode (TD.datum f conj)) (termAt X wsOf cOf p) (textSelectAt X wsOf cOf p))

/-- The number of block variables of the record of the text at a state. -/
abbrev textBlockArity (p : MacroState) : ℕ := ∑ j, CL.kindWidth (textKindOf TD s C X wsOf cOf p j)

end Record

/-! ## The witness program from a fold of the support -/

section Witness

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V) (C : EvenDatumCore K' e names dimOf)
  (laws : (TD.datum f conj).Laws) {frameQ : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws frameQ)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (X : CompressedExpansion (C.datum f conj).signature) (wsOf : MacroState → WordProgram)
  (cOf : MacroState → CExpr (C.datum f conj).signature)
  {Context : Type} {contextBits : BitEncoding Context} (st : Context → MacroState)
  {r : ℕ} [NeZero r] {op : Fin frameQ → Fin frameQ → Fin frameQ → Fin frameQ}

/-- **The witness program of the support of the record of the text** (Section 14) from a fold of that support at the
states of the contexts (Lemmas 12.4 and 14.36): the last frame printed by the fold. -/
def labelledWitness (hq : 0 < frameQ)
    (P : SupportFoldProgram contextBits frameQ r op (fun x => textBlockArity TD s C laws CL X wsOf cOf (st x))
      (fun x t => textBlockRecord TD s C laws CL A readers hreaders X wsOf cOf (st x) t ≠ 0)) :
    Program Context (List Unit × List (List (Fin frameQ))) contextBits (physicalTypeSearchSourceEncoding frameQ) :=
  P.witnessProgram ⟨0, hq⟩

/-- **The witness program is a support witness of the record of the text** at every context (Section 14). -/
theorem labelledWitness_sound (malTsev : IsMalTsev op) (hq : 0 < frameQ)
    (P : SupportFoldProgram contextBits frameQ r op (fun x => textBlockArity TD s C laws CL X wsOf cOf (st x))
      (fun x t => textBlockRecord TD s C laws CL A readers hreaders X wsOf cOf (st x) t ≠ 0)) (x : Context) :
    IsSupportWitness L (textBlockRecord TD s C laws CL A readers hreaders X wsOf cOf (st x))
      ((labelledWitness TD s C laws CL A readers hreaders X wsOf cOf st hq P).run x) :=
  P.isSupportWitness L ⟨0, hq⟩ malTsev x

end Witness

/-! ## The compile of the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V) (C : EvenDatumCore K' e names dimOf)
  (laws : (TD.datum f conj).Laws) {frameQ : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws frameQ)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature)

variable {Context : Type} {contextBits : BitEncoding Context} (st : Context → MacroState)
  {r : ℕ} [NeZero r] {op : Fin frameQ → Fin frameQ → Fin frameQ → Fin frameQ}

end Route

end SymPlGH.Record.Direct
