module

public import SymPlGH.Paper.Section13LabelTablesInstancesPlanar
public import SymPlGH.Even.Direct.Even.EvenRouteClosedFamily

/-!
# The closed family of the even record route as a label-table scheme

The closed family of the even record route (`EvenDatumCore.family_fields`: from a physical frame of
the even datum, code legs on which the family of planar maps with free code legs has finitely many
rays and contains every record on a selection of labels read on blocks) is an instance of the
label-table scheme of 13.20: under the same hypotheses there is a label-table scheme whose family
of tables is that family (`EvenDatumCore.familyFields_labelTables`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted SymPlGH.Paper.LabelTables
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

variable {L : ExactFieldPresentation}

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The closed family of the even record route is covered by the label-table scheme** (13.20,
the instance of the even evaluator): from a physical frame of the even datum with its closure, its
top wiring and finitely many rays of diagrams, there are code legs and a label-table scheme whose
tables are exactly the family of planar maps with free code legs; that family has finitely many rays
at every arity and contains every record on a selection of labels read on blocks. -/
theorem familyFields_labelTables (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (parts : ∃ (q : ℕ) (CL : RecordCodeLegs (C.datum f conj) (C.datum_laws hf hc) q) (_ : 0 < q)
      (PF : PhysicalFrame (C.datum f conj) q),
      PhysicalClosure PF (C.datum_laws hf hc) CL ∧ TopWiring PF ∧
        ∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (C.datum f conj).letters) (a : PF.Attach s)
          (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) :
    ∃ (q : ℕ) (CL : RecordCodeLegs (C.datum f conj) (C.datum_laws hf hc) q) (hq : 0 < q)
      (S : LabelTableScheme q),
      (∀ n, (S.family (L.toMatrixValuePresentation q) L.complexEmbedding).functions n =
        (planarFamily (C.datum f conj) (C.datum_laws hf hc) CL).functions n) ∧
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
            (planarFamily _ _ CL).scaled.functions
              (∑ j, (frameKinds _ _ CL hq).width (Expr.kindAt e (sel j))) := by
  obtain ⟨q, CL, hq, PF, closure, top, finite⟩ := parts
  exact ⟨q, CL, hq, planarScheme closure top finite (X := fun _ => False) (fun h => h.elim),
    planarScheme_functions closure top finite (X := fun _ => False) (fun h => h.elim),
    fun n => planarFamily_rays_finite_of_physical closure top finite n,
    fun e _ sel => blockRecord_compressedRecord_mem _ _ CL hq e sel⟩

end EvenDatumCore

end SymPlGH.Record.Direct
