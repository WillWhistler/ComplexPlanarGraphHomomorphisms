module

public import SymPlGH.Paper.Section20MinimumQuery

/-!
# Lemma 20.4 with a common target for the value identity and oracle reduction

The target in each part is the exact presentation obtained by minimum
normalisation. The `Admissible` hypotheses and the tables
`symmetricWithoutMagnitudes` and `withoutMagnitudes` use the same
multiplicities indexed by the printed magnitudes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 20.4**, including the one-question reduction for the very same
block as in the formula, for every printed admissible choice. The formulas
at `a = 1` use `raisedTable_one` and `localFactorRaised_one`. -/
theorem lemma_20_4_minimum :
    type_of% lemma_20_4_core ∧
    (∀ {q : ℕ} (P : Presentation q) (positive : 0 < q)
      (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
      (purified : (EdgeProblem.ordinary P).Specialized)
      (laws : (EdgeProblem.ordinary P).ProfileLaws)
      (n : ℝ → ℕ) (adm : Admissible (EdgeProblem.ordinary P).entry n),
      let I := OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws
      type_of% (I.minimumLift_entry adm) ∧
      (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (a : ℕ) (G : MultiGraph V E),
        graphValue (raisedTable a I.A) G =
          (∏ v, localFactorRaised I.A n a (graphDegree G v)) *
            graphValue (raisedTable a (EdgeProblem.ordinary (I.minimumLift adm)).entry) G) ∧
      type_of% (I.minimumLift_reduces adm)) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (posL : 0 < l) (posR : 0 < r)
      (zeroFree : (EdgeProblem.sorted F B).ZeroFree)
      (purified : (EdgeProblem.sorted F B).Specialized)
      (laws : (EdgeProblem.sorted F B).ProfileLaws) (n n' : ℝ → ℕ)
      (adm : Admissible (EdgeProblem.sorted F B).entry n)
      (adm' : Admissible (transposeTable (EdgeProblem.sorted F B).entry) n'),
      let I : SortedLift.Input l r := ⟨F, B, posL, posR, zeroFree, purified, laws⟩
      type_of% (I.minimumLift_entry n n') ∧
      (∀ {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E]
        (a : ℕ) (left : E → V) (right : E → W),
        bipartiteValue (raisedTable a I.rows.A) left right =
          (∏ v, localFactorRaised I.rows.A n a (degree left v)) *
            (∏ w, localFactorRaised I.cols.A n' a (degree right w)) *
              bipartiteValue (raisedTable a (I.minimumLift n n').entry) left right) ∧
      type_of% (I.minimumLift_reduces adm adm')) := by
  refine ⟨lemma_20_4_core, ?_, ?_⟩
  · intro q P positive zeroFree purified laws n adm
    let I := OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws
    exact ⟨I.minimumLift_entry adm, fun a G => I.minimumLift_value_formula adm a G,
      I.minimumLift_reduces adm⟩
  · intro l r F B posL posR zeroFree purified laws n n' adm adm'
    let I : SortedLift.Input l r := ⟨F, B, posL, posR, zeroFree, purified, laws⟩
    exact ⟨I.minimumLift_entry n n',
      fun a left right => I.minimumLift_value_formula n n' adm adm' a left right,
      I.minimumLift_reduces adm adm'⟩

/-- **Lemma 20.4 (the value of the block without magnitudes).** The printed statement: `lemma_20_4_minimum`. -/
alias lemma_20_4 := lemma_20_4_minimum

end SymPlGH.Paper.Magnitudes
