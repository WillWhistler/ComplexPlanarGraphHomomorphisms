module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpine
public import SymPlGH.Evaluation.Odd.Record.Support.SupportCaps
public import SymPlGH.Evaluation.Odd.Record.RowsRoot

/-!
# The reduced operators of the support witness along the cap order

See Section 15. The record
expression `readAll t ≫ c` is read as one spine: the read tree state is its first layer, and the caps
of `c` are the next ones. On a tuple coding labels `ℓ`, the state before the `j`-th cap is the state
of the spine before layer `j + 1`, started at the unit of the reference (`unitVec`); on other tuples
everything is zero.

* `capTreeSupport`: `Σ_0`, the tuples at which the read tree state (with the top label condition) is
  nonzero;
* `capPass`: the `j`-th cap test, the state after the `j`-th cap is nonzero;
* `capM`: the reduced operator of the state before the `j`-th cap (`spineM`).

These satisfy the fields (a) of `supportWitness_of_capOrder` (`gram`, `supported`, `passConst`,
`dimBound`) at every arc of the cap order (`capSupport_iff`, `capM_ne_zero_iff`,
`capPass_iff_trace`), so `supportWitness_of_capStates` gives the support witness from (b)–(f).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

section Tuples

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- A function of the labels read on tuples: its value at the labels coded by the tuple, the
default on a tuple that codes no labels. -/
def onTuple {α : Type} (e : Expr R.signature [] []) (F : Expr.Labels R.Perms R.readerCount e → α)
    (dflt : α) (z : Fin (Expr.arity e) → Fin d) : α :=
  match Expr.decode (readers := R.readerCount) code e (List.ofFn z) with
  | some (ℓ, []) => F ℓ
  | _ => dflt

/-- The number of caps of the record expression: the layers of its spine after the tree state. -/
def capSteps (e : Expr R.signature [] []) : ℕ := R.capCount e - 1

/-- **The `j`-th cap test**: the state after the `j`-th cap is nonzero. -/
def capPass (e : Expr R.signature [] []) (j : ℕ) (z : Fin (Expr.arity e) → Fin d) : Prop :=
  R.onTuple code e (fun ℓ => R.spinePass laws e ℓ R.unitVec (j + 1)) False z

/-- **The reduced operator `M_z` of the state before the `j`-th cap**, in `Fin (R.capBound d)`. -/
def capM (e : Expr R.signature [] []) (j : ℕ) (z : Fin (Expr.arity e) → Fin d) :
    Matrix (Fin (R.capBound d)) (Fin (R.capBound d)) ℂ :=
  R.onTuple code e (fun ℓ => R.spineM laws code hr (R.capBound d) e ℓ R.unitVec (j + 1)) 0 z

/-- The positive matrix of the `j`-th cap test. -/
def capG (d' : ℕ) (e : Expr R.signature [] []) (j : ℕ) :
    Matrix (Fin (R.capBound d')) (Fin (R.capBound d')) ℂ :=
  R.spineG laws (R.capBound d') d' e (j + 1)

/-- The record expression is the read tree state followed by its cap system. -/
theorem capCount_of_shape {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) :
    ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      e = Expr.comp (Bend.readAll t) c ∧ IsCapSystem c ∧ R.capSteps e = R.capCount c := by
  obtain ⟨w, t, c, rfl, _, hc⟩ := he
  exact ⟨w, t, c, rfl, hc, by simp [capSteps, capCount]⟩

end Tuples

end RecordDatum

open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

end SymPlGH.Evaluation.Odd.Record
