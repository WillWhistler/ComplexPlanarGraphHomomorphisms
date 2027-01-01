module

public import SymPlGH.Paper.Formula.SortedExplicit

/-!
# The evaluation formula for an original sorted block

Theorem 4.1, in sorted mode, in the form
with some local factors `R_L, R_R` of the two shores: the corollary of
`sorted_evaluation_formula_explicit`, where they are
`R_s(d) = ∑_l c_n(l) J(b_l)^d / F_n(k)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Structure.SortedLift SymPlGH.Assembly SymPlGH.Core
open scoped BigOperators

/-- **The evaluation formula on the unchanged graph, sorted mode** (Theorem 4.1 with no pins). For a
zero-free rectangular block `A` there are a
specialized block `B`, with transfers both ways, and a multiplicative map
`J` from the purification, such that at every passing data — the class
tests, a power `k` meeting the test `LiftPower`, and a presentation `G` of
the lift `D` with scale `λ`, parameters `κ_ν` and characters `b_s(d)` — there
are local factors `R_L, R_R` of the two shores for which, on every bipartite
plane input, the value of `A` is the scalar `J(λ)/λ` per edge, times
`R_{s_v}(deg v)` per vertex, times the value of the lift on the colours of
word zero of both shores, times one Ising sum with coupling `J(κ_ν)` and sign
insertions at `S_ν = {v : b_{s_v}(deg v)_ν = 1}` per bit `ν`. -/
theorem sorted_evaluation_formula {l r : ℕ} (F : ExactFieldPresentation)
    (A : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ x y, A x y ≠ 0) :
    ∃ (B : Fin l → Fin r → F.K) (zf : (EdgeProblem.sorted F B).ZeroFree)
      (sp : (EdgeProblem.sorted F B).Specialized),
      Transfers (.sorted F A) (.sorted F B) ∧
      ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ),
        ∀ (pass : (EdgeProblem.sorted F B).M1Pass) (k : ℕ)
          (_ : LiftPower (EdgeProblem.sorted F B).entry k)
          (G : GridPresentation
            ((⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k).entry),
        ∃ RL RR : ℕ → ℂ, ∀ input : SymPlGH.TwoSorted.PlaneInput,
          F.complexEmbedding (SymPlGH.TwoSorted.bareValue
              (SymPlGH.TwoSorted.unmarkedPresentation F A) input) =
            (transport (finiteRationalPrimeCharacter J) γ G.scale / G.scale) ^
                input.val.edges.length *
              (∏ v, Sum.elim (fun _ => RL) (fun _ => RR) v ((sortedGraph input).degree v)) *
              sortedSum input (fun (i : {i // G.leftWord i = fun _ => false})
                (j : {j // G.rightWord j = fun _ => false}) =>
                  ((⟨F, B, hl, hr, zf, sp, pass.2⟩ : SortedLift.Input l r).lift k).entry i j) *
              ∏ ν, siteInsertedIsingSum (sortedGraph input)
                (fun _ => transport (finiteRationalPrimeCharacter J) γ (G.axis ν))
                (fun v => Sum.elim (fun _ => leftCharacter G) (fun _ => rightCharacter G) v
                  ((sortedGraph input).degree v) ν) := by
  obtain ⟨B, zf, sp, tr, J, hJ, γ, h⟩ := sorted_evaluation_formula_explicit F A hl hr zeroFree
  exact ⟨B, zf, sp, tr, J, hJ, γ, fun pass k hk G => ⟨_, _, h pass k hk G⟩⟩

end SymPlGH.Paper.Formula
