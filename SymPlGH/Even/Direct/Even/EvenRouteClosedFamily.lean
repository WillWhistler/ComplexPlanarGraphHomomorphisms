module

public import SymPlGH.Even.Direct.Even.EvenFrameParts
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays
public import SymPlGH.Evaluation.Summation.Marginal

/-!
# The closed family of the even record route

See Lemmas 12.1, 14.35 and 14.37 and Theorem 13.30.

For a record datum with code legs, the record on any selection of labels of a closed expression (`compressedRecord`, a
marginal of the record of the expression), read on the blocks of the code legs of its kinds, is zero or a member of the
scaled family of planar maps with free code legs (`blockRecord_compressedRecord_mem`): the record of the whole
expression on blocks is (`record_mem_planarFamily`), its marginal on the selected blocks is the block record of the
marginal (`blockRecord_marginal`), and marginals of members are members (`marginal_mem`).

At a placement of the member frame of the even datum, that family has finitely many rays at every arity
(`EvenDatumCore.family_fields`, from the physical frame of `EvenDatumCore.frameParts` and
`planarFamily_rays_finite_of_physical`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {q : ℕ} (CL : RecordCodeLegs R laws q)
  (hq : 0 < q)

/-- **The record on a selection of labels lies in the family on blocks** (Lemmas 12.1 and 14.37): read on the
blocks of the code legs of the kinds of the selected labels, it is zero or a member of the scaled family of planar
maps with free code legs. -/
theorem blockRecord_compressedRecord_mem (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature [] []) {m : ℕ}
    (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity e)) :
    blockRecord (fun j => (frameKinds R laws CL hq).width (Expr.kindAt e (sel j)))
        (fun j => (frameKinds R laws CL hq).decode (Expr.kindAt e (sel j)))
        (compressedRecord R laws (textLabelCode R) e sel) = 0 ∨
      blockRecord (fun j => (frameKinds R laws CL hq).width (Expr.kindAt e (sel j)))
          (fun j => (frameKinds R laws CL hq).decode (Expr.kindAt e (sel j)))
          (compressedRecord R laws (textLabelCode R) e sel) ∈
        (planarFamily R laws CL).scaled.functions (∑ j, (frameKinds R laws CL hq).width (Expr.kindAt e (sel j))) := by
  have eq : blockRecord (fun j => (frameKinds R laws CL hq).width (Expr.kindAt e (sel j)))
      (fun j => (frameKinds R laws CL hq).decode (Expr.kindAt e (sel j)))
      (compressedRecord R laws (textLabelCode R) e sel) =
        marginal (blockSelect (CL.termWidth e) sel)
          (blockRecord (CL.termWidth e) (CL.termBlocks (textLabelCode R) e)
            (Expr.tupleRecord (textLabelCode R) (R.recordOf laws e))) := by
    funext t
    exact blockRecord_marginal (s := CL.termWidth e) (β := CL.termBlocks (textLabelCode R) e)
      (CL.termBlocks_injective (textLabelCode R) e) sel _
      ((frameKinds R laws CL hq).support e) t
  rw [eq]
  rcases record_mem_planarFamily R laws CL (textLabelCode R) (readerCount_le_textLabelCount R) e with h | h
  · left
    rw [h]
    funext t
    unfold marginal
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    rfl
  · right
    exact marginal_mem (planarFamily R laws CL).scaled (blockSelect (CL.termWidth e) sel) h

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The closed family of the even record route** (Lemmas 14.35 and 14.37 and Theorem 13.30): from a physical frame
of the even datum with its closure, its top wiring and finitely many rays of diagrams, code legs on which the family
of planar maps with free code legs has finitely many rays at every arity and contains every record on a selection of
labels read on blocks. -/
theorem family_fields (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (parts : ∃ (q : ℕ) (CL : RecordCodeLegs (C.datum f conj) (C.datum_laws hf hc) q) (_ : 0 < q)
      (PF : PhysicalFrame (C.datum f conj) q),
      PhysicalClosure PF (C.datum_laws hf hc) CL ∧ TopWiring PF ∧
        ∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (C.datum f conj).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) :
    ∃ (q : ℕ) (CL : RecordCodeLegs (C.datum f conj) (C.datum_laws hf hc) q) (hq : 0 < q),
      (∀ n, (projectiveRay (L.toMatrixValuePresentation q).K ''
        (planarFamily (C.datum f conj) (C.datum_laws hf hc) CL).functions n).Finite) ∧
      ∀ (e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature [] []) {m : ℕ}
        (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity e)),
        blockRecord (fun j => (frameKinds _ _ CL hq).width (Expr.kindAt e (sel j)))
            (fun j => (frameKinds _ _ CL hq).decode (Expr.kindAt e (sel j)))
            (compressedRecord _ (C.datum_laws hf hc) (textLabelCode _) e sel) = 0 ∨
          blockRecord (fun j => (frameKinds _ _ CL hq).width (Expr.kindAt e (sel j)))
              (fun j => (frameKinds _ _ CL hq).decode (Expr.kindAt e (sel j)))
              (compressedRecord _ (C.datum_laws hf hc) (textLabelCode _) e sel) ∈
            (planarFamily _ _ CL).scaled.functions (∑ j, (frameKinds _ _ CL hq).width (Expr.kindAt e (sel j))) := by
  obtain ⟨q, CL, hq, PF, closure, top, finite⟩ := parts
  exact ⟨q, CL, hq, fun n => planarFamily_rays_finite_of_physical closure top finite n,
    fun e _ sel => blockRecord_compressedRecord_mem _ _ CL hq e sel⟩

end EvenDatumCore

end SymPlGH.Record.Direct
