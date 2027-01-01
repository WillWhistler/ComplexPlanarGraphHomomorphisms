module

public import SymPlGH.Evaluation.Odd.Record.StepFourRecord
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Phase.ChartReadBack

/-!
# Corner tables from an injective chart over the record field

Lemma 15.24 (for each interval of a tree of intervals a basis of
`D_I T_I` made of projected ambient basis vectors is kept; this gives a polynomial list of pairs `(A_j, B_j)`, `A_j`
realised on `D T` and `B_j` on `ω(D)` (the graded tensor product of the `S_j`), spanning the graph of the
change of coordinates on the neutral states of `D H_T D`).

`cornerTablesAtL_of_chart`: **a chart over the record field determines the corner tables** as soon as it is
injective on the actions of the span of the corner states and on the span of the actions of the cut
members and of the block components. The change of coordinates `Ψ` then exists (`Phase.exists_readBack`).
What a compression must deliver is therefore an injective chart and its table, not `Ψ`.

`exists_cornerTablesAtL`: with the action of states faithful (`VerificationData.ActFaithful`), the
chart of all entries of an operator of the physical word is such a chart, so the corner tables exist at
every word, class map and corner projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws}

/-- **The corner tables of an injective chart** (Section 15): the table of the chart rows of a chart
over the record field injective on the actions of the span of the corner states and on the span of the
actions of the cut members and of the block components is a table of compressed corner tables. -/
theorem cornerTablesAtL_of_chart (Rz : PhaseRealization V P) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (D : V.NMor [] U)
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base)) {n : ℕ}
    (φ : R.OMap (U.map V.base) (U.map V.base) →ₗ[L.K] (Fin n → L.K))
    (hinj : ∀ X ∈ Submodule.span L.K
        (Set.range (fun j : Fin (cutMembers V gens bs U cls D).length =>
          act laws V.pass U (cutMembers V gens bs U cls D)[j]) ∪ Set.range Ms), φ X = 0 → X = 0)
    (hinjC : ∀ f ∈ Submodule.span L.K {f | Rz.CornerState U D f}, φ (act laws V.pass U f) = 0 → f = 0) :
    CornerTablesAtL Rz gens bs U cls D Pst Qst Ms
      ((List.ofFn fun e : Fin n => List.ofFn fun j : Fin (cutMembers V gens bs U cls D).length =>
          P.ι (φ (act laws V.pass U (cutMembers V gens bs U cls D)[j]) e),
        List.ofFn fun e : Fin n => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (act laws V.pass U Pst) e),
        List.ofFn fun e => P.ι (φ (act laws V.pass U Qst) e))) := by
  let M := Submodule.span L.K {f | Rz.CornerState U D f}
  let g : M →ₗ[L.K] (Fin n → L.K) := φ ∘ₗ V.actLin U ∘ₗ M.subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact Subtype.ext (hinjC m.1 m.2 hm)
  obtain ⟨Ψ, hΨ⟩ := Phase.exists_readBack P.ι g hg ((Rz.omega' [] U).comp M.subtype)
  exact ⟨n, φ, Ψ, fun f hf => hΨ ⟨f, Submodule.subset_span hf⟩, hinj, rfl⟩

end SymPlGH.Evaluation.Odd.Record
