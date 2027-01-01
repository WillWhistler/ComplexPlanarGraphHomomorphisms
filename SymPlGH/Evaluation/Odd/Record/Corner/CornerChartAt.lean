module

public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerChart

/-!
# Corner tables from an injective chart over the record field, at a member

Lemma 15.24 (for each interval of a tree of intervals a basis of
`D_I T_I` made of projected ambient basis vectors is kept; this gives a polynomial list of pairs `(A_j, B_j)`, `A_j`
realised on `D T` and `B_j` on `ω(D)` (the graded tensor product of the `S_j`), spanning the graph of the
change of coordinates on the neutral states of `D H_T D`).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.cornerTablesAtL_of_chart`: **a chart over the record field determines the corner tables** as soon as it
  is injective on the actions of the span of the corner states and on the span of the actions of the listed members
  and of the block components; the change of coordinates `Ψ` then exists (`Phase.exists_readBack`).
* `PhaseComp.exists_cornerTablesAtL`: on a word whose readers the member does not cut to zero, the action of states is
  faithful (`ActionLaws.act_faithful`), so the chart of all entries is such a chart and the corner tables exist.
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

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}

/-- **The corner tables of an injective chart** at the member (Section 15): the table of the chart rows of a
chart over the record field injective on the actions of the span of the corner states and on the span of the actions
of the members `ms` and of the block components is a table of compressed corner tables. -/
theorem cornerTablesAtL_of_chart (Rz : C.Realization P) (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (ms : List (R.OMap (A.nw []) (A.nw U))) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base)) {n : ℕ}
    (φ : R.OMap (U.map V.base) (U.map V.base) →ₗ[L.K] (Fin n → L.K))
    (hinj : ∀ X ∈ Submodule.span L.K (Set.range (fun j : Fin ms.length => A.act U ms[j]) ∪ Set.range Ms),
      φ X = 0 → X = 0)
    (hinjC : ∀ f ∈ Submodule.span L.K {f | CornerState Rz U D f}, φ (A.act U f) = 0 → f = 0) :
    CornerTablesAtL Rz U D ms Pst Qst Ms
      ((List.ofFn fun e : Fin n => List.ofFn fun j : Fin ms.length => P.ι (φ (A.act U ms[j]) e),
        List.ofFn fun e : Fin n => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e))) := by
  let M := Submodule.span L.K {f | CornerState Rz U D f}
  let g : M →ₗ[L.K] (Fin n → L.K) := φ ∘ₗ A.act U ∘ₗ M.subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact Subtype.ext (hinjC m.1 m.2 hm)
  obtain ⟨Ψ, hΨ⟩ := Phase.exists_readBack P.ι g hg ((Rz.omega' [] U).comp M.subtype)
  exact ⟨n, φ, Ψ, fun f hf => hΨ ⟨f, Submodule.subset_span hf⟩, hinj, rfl⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
