module

public import SymPlGH.Paper.Formula.OrdinaryExplicit

/-!
# The evaluation formula on the unchanged graph, ordinary mode

Theorem 4.1. For a zero-free symmetric
block `A`, purified as in Lemma 18.4 to `B`, lifted at an admissible power
to `D` (Section 20), and for every ordinary presentation of `D`, the value
of `A` on every plane multigraph is

* a scalar to the power of the number of edges,
* times a local factor `r(deg v)` at every vertex,
* times the value of the zero sheet `D₀` of the presentation on the same
  graph,
* times one Ising sum with sign insertions per bit `ν` of the presentation,
  with coupling `J(κ_ν)` and inserted signs at the vertices `v` with
  `b(deg v)_ν = 1`, where `b(d)` is the character of the moment law of the
  presentation at degree `d`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem
open scoped BigOperators

/-- The evaluation formula in ordinary mode at a passing run, for any table
`A` that is the image of the purified table under a multiplicative map `J`
on its group. -/
theorem ordinary_formula_of_transport {q : ℕ} (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry) (ordinary : G.IsOrdinary)
    {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ} (inj : Function.Injective π)
    (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin q → Fin q → ℂ)
    (hcoord : ∀ x y, IsPurified π (I.A x y) ∧ transport π γ (I.A x y) = A x y) :
    ∃ R : ℕ → ℂ, ∀ input : PlaneGraphInput,
      Grid.homSum (input.val.toGraph (Classical.choose input.property)) A =
        (transport π γ G.scale / G.scale) ^ input.val.edges.length *
          (∏ v, R ((input.val.toGraph (Classical.choose input.property)).degree v)) *
          (ordinaryZeroSheet I.lift G).field.complexEmbedding
            (value (ordinaryZeroSheet I.lift G) input) *
          ∏ ν, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
            (fun _ => transport π γ (G.axis ν))
            (fun v => leftCharacter G
              ((input.val.toGraph (Classical.choose input.property)).degree v) ν) :=
  ⟨ordinaryFactor π γ I, ordinary_formula_explicit_of_transport I G ordinary inj pos A hcoord⟩

/-- **The evaluation formula on the unchanged graph, ordinary mode** (Theorem 4.1 with no pins). For
a zero-free symmetric block `P` there are a
specialized block `P'`, with transfers both ways, and a multiplicative map
`J` from the purification, such that at every passing data — the class
tests, a power `k` meeting the test `LiftPower`, and an ordinary
presentation `G` of the lift `D` with scale `λ`, parameters `κ_ν` and
characters `b(d)` — there is a local factor `R` for which, on every plane
multigraph, the value of `P` is the scalar `J(λ)/λ` per edge, times
`r(deg v)` per vertex, times the value of the zero sheet `D₀` of `G` on the
same graph, times one Ising sum with coupling `J(κ_ν)` and sign insertions at
`S_ν = {v : b(deg v)_ν = 1}` per bit `ν`. -/
theorem ordinary_evaluation_formula {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∃ (P' : Presentation q) (zf : (EdgeProblem.ordinary P').ZeroFree)
      (sp : (EdgeProblem.ordinary P').Specialized),
      Transfers (.ordinary P) (.ordinary P') ∧
      ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ),
        ∀ (pass : (EdgeProblem.ordinary P').M1Pass) (k : ℕ)
          (power : LiftPower (EdgeProblem.ordinary P').entry k)
          (G : GridPresentation (EdgeProblem.ordinary
            (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift).entry),
          G.IsOrdinary →
        ∃ R : ℕ → ℂ, ∀ input : PlaneGraphInput,
          P.field.complexEmbedding (value P input) =
            (transport (finiteRationalPrimeCharacter J) γ G.scale / G.scale) ^
                input.val.edges.length *
              (∏ v, R ((input.val.toGraph (Classical.choose input.property)).degree v)) *
              (ordinaryZeroSheet (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift
                  G).field.complexEmbedding
                (value (ordinaryZeroSheet
                  (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift G) input) *
              ∏ ν, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
                (fun _ => transport (finiteRationalPrimeCharacter J) γ (G.axis ν))
                (fun v => leftCharacter G
                  ((input.val.toGraph (Classical.choose input.property)).degree v) ν) := by
  obtain ⟨P', zf, sp, toSpecial, J, hJ, γ, h⟩ := ordinary_evaluation_formula_explicit P hq zeroFree
  exact ⟨P', zf, sp, toSpecial, J, hJ, γ, fun pass k power G ordinary =>
    ⟨_, h pass k power G ordinary⟩⟩

end SymPlGH.Paper.Formula
