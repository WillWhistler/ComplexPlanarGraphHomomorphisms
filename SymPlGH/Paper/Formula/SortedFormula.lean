module

public import SymPlGH.Paper.Formula.Factor

/-!
# The evaluation formula in sorted mode, on given presentations

Theorem 4.1 in sorted mode: the step from
the twin sums to the formula on a bipartite plane input with specified
shores. The two shores carry independent colour types, labels and phases,
with one core `H` and one set of Ising parameters `κ`. The original edge is

  `A(x, y) = Λ φ_x φ'_y H(a_x, b_y) ∏_ν κ_ν^{s_ν(x) ⊕ u_ν(y)}`

and the zero sheet of the lift is `D₀(x, y) = μ θ_x θ'_y H(a_x, b_y)` on the
colours of word zero of both shores. If on each shore the moments of the
original phases on a class are `R_s(d)` times the moments of the lifted phases
on the same class, and the lifted moments obey the sign character law of that
shore with characters `b_s(d)`, then on every sorted plane input

  `Z_A(G) = (Λ/μ)^{|E|} ∏_v R_{s_v}(deg v) · Z_{D₀}(G) · ∏_ν I(G, S_ν; κ_ν)`

with `S_ν = {v : b_{s_v}(deg v)_ν = 1}`, `s_v` the shore of `v`. This is
`dependent_formula` with the colours of a vertex those of its shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators

section Sheet

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The value of a sheet on vertex-dependent colour types with labels in a
finite type is the core sum with the moments of its phases. -/
theorem sheetSum_eq_coreSum (G : MultiGraph V E) {Cr : Type} [Fintype Cr] [DecidableEq Cr]
    {C : V → Type} [∀ v, Fintype (C v)] (lab : ∀ v, C v → Cr) (θ : ∀ v, C v → ℂ) (μ : ℂ)
    (H : Cr → Cr → ℂ) (M : V → Cr → ℕ → ℂ)
    (law : ∀ v a d, ∑ c ∈ Finset.univ.filter (fun c => lab v c = a), θ v c ^ d = M v a d) :
    (∑ σ : (∀ v, C v), ∏ ε, μ * θ _ (σ (G.src ε)) * θ _ (σ (G.dst ε)) *
        H (lab _ (σ (G.src ε))) (lab _ (σ (G.dst ε)))) =
      ∑ a : V → Cr, (∏ ε, μ * H (a (G.src ε)) (a (G.dst ε))) * ∏ v, M v (a v) (G.degree v) := by
  classical
  let e := Fintype.equivFin Cr
  have h := coreSum_eq (K := ℂ) G (fun v c => e (lab v c)) θ μ
    (fun a a' => H (e.symm a) (e.symm a'))
    (fun v a d => M v (e.symm a) d) (by
      intro v a d
      rw [← law v (e.symm a) d]
      exact Finset.sum_congr (Finset.filter_congr fun c _ => (Equiv.eq_symm_apply e).symm)
        fun _ _ => rfl)
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  exact Fintype.sum_equiv ((Equiv.refl V).arrowCongr e.symm) _ _ fun a => rfl

end Sheet

variable {Cr Ax : Type} [Fintype Cr] [DecidableEq Cr] [Fintype Ax] [DecidableEq Ax]
variable {Xl Xr Yl Yr : Type} [Fintype Xl] [Fintype Xr] [Fintype Yl] [Fintype Yr]

/-- **The evaluation formula in sorted mode, on given presentations**
(Theorem 4.1 with no pins). The value of the original edge `A` on a sorted
plane input is the scalar `Λ/μ` per edge, times the local factor
`R_{s_v}(deg v)` of the shore of each vertex, times the value of the zero
sheet `D₀` on the same input, times one Ising sum with coupling `κ_ν` and sign
insertions at `S_ν = {v : b_{s_v}(deg v)_ν = 1}` per bit `ν`. -/
theorem sorted_dependent_formula (input : SymPlGH.TwoSorted.PlaneInput)
    (labXl : Xl → Cr) (wordXl : Xl → Ax → Bool) (φL : Xl → ℂ)
    (labXr : Xr → Cr) (wordXr : Xr → Ax → Bool) (φR : Xr → ℂ)
    (labYl : Yl → Cr) (wordYl : Yl → Ax → Bool) (θL : Yl → ℂ)
    (labYr : Yr → Cr) (wordYr : Yr → Ax → Bool) (θR : Yr → ℂ)
    (Λ μ : ℂ) (hμ : μ ≠ 0) (H : Cr → Cr → ℂ) (κ : Ax → ℂ)
    (RL RR : ℕ → ℂ) (bL bR : ℕ → Ax → Bool)
    (compareL : ∀ a s d, classMoment labXl wordXl φL a s d =
      RL d * classMoment labYl wordYl θL a s d)
    (compareR : ∀ a s d, classMoment labXr wordXr φR a s d =
      RR d * classMoment labYr wordYr θR a s d)
    (lawL : ∀ a s d, classMoment labYl wordYl θL a s d =
      classMoment labYl wordYl θL a (fun _ => false) d * wordSign (bL d) s)
    (lawR : ∀ a s d, classMoment labYr wordYr θR a s d =
      classMoment labYr wordYr θR a (fun _ => false) d * wordSign (bR d) s) :
    sortedSum input (fun x y => Λ * φL x * φR y * H (labXl x) (labXr y) *
        wordFactor κ (wordXl x) (wordXr y)) =
      (Λ / μ) ^ input.val.edges.length *
        (∏ v, Sum.elim (fun _ => RL) (fun _ => RR) v ((sortedGraph input).degree v)) *
        sortedSum input (fun (x : {x // wordYl x = fun _ => false})
          (y : {y // wordYr y = fun _ => false}) => μ * θL x * θR y * H (labYl x) (labYr y)) *
        ∏ j, siteInsertedIsingSum (sortedGraph input) (fun _ => κ j)
          (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v ((sortedGraph input).degree v) j) := by
  classical
  let G := sortedGraph input
  have main := dependent_formula G (X := ShoreColours Xl Xr) (Y := ShoreColours Yl Yr)
    (shoreRec labXl labXr) (shoreRec wordXl wordXr) (shoreRec φL φR)
    (shoreRec labYl labYr) (shoreRec wordYl wordYr) (shoreRec θL θR) Λ μ hμ H κ
    (fun v => Sum.elim (fun _ => RL) (fun _ => RR) v)
      (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v)
    (by
      rintro (i | i) a s d
      · exact compareL a s d
      · exact compareR a s d)
    (by
      rintro (i | i) a s d
      · exact lawL a s d
      · exact lawR a s d)
  let M0 : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices → Cr → ℕ → ℂ := fun v a d =>
    classMoment (shoreRec labYl labYr v) (shoreRec wordYl wordYr v) (shoreRec θL θR v) a
      (fun _ => false) d
  have lhs : sortedSum input (fun x y => Λ * φL x * φR y * H (labXl x) (labXr y) *
        wordFactor κ (wordXl x) (wordXr y)) =
      ∑ σ : (∀ v, ShoreColours Xl Xr v), ∏ ε, Λ * shoreRec φL φR _ (σ (G.src ε)) *
        shoreRec φL φR _ (σ (G.dst ε)) *
        H (shoreRec labXl labXr _ (σ (G.src ε))) (shoreRec labXl labXr _ (σ (G.dst ε))) *
        wordFactor κ (shoreRec wordXl wordXr _ (σ (G.src ε)))
          (shoreRec wordXl wordXr _ (σ (G.dst ε))) := by
    rw [← sortedSum_eq_pi]
    rfl
  have sheetDep := sheetSum_eq_coreSum G
    (C := fun v => {y : ShoreColours Yl Yr v // shoreRec wordYl wordYr v y = fun _ => false})
    (fun v y => shoreRec labYl labYr v y.1) (fun v y => shoreRec θL θR v y.1) μ H M0 (by
      intro v a d
      rw [sum_filter_subtype (fun y => shoreRec wordYl wordYr v y = fun _ => false)
        (fun y => shoreRec labYl labYr v y = a) (fun y => shoreRec θL θR v y ^ d)]
      exact classMoment_eq_of_iff _ _ _ _ _ d _ fun y => Iff.rfl)
  have sheetSorted : sortedSum input (fun (x : {x // wordYl x = fun _ => false})
          (y : {y // wordYr y = fun _ => false}) => μ * θL x * θR y * H (labYl x) (labYr y)) =
      ∑ a : _ → Cr, (∏ ε, μ * H (a (G.src ε)) (a (G.dst ε))) * ∏ v, M0 v (a v) (G.degree v) := by
    refine Eq.trans ?_ (sheetSum_eq_coreSum G
      (C := ShoreColours {x // wordYl x = fun _ => false} {y // wordYr y = fun _ => false})
      (shoreRec (fun x => labYl x.1) (fun y => labYr y.1))
      (shoreRec (fun x => θL x.1) (fun y => θR y.1)) μ H M0 ?_)
    · rw [← sortedSum_eq_pi]
      rfl
    rintro (i | i) a d
    · exact (sum_filter_subtype (fun x => wordYl x = fun _ => false) (fun x => labYl x = a)
        (fun x => θL x ^ d)).trans (classMoment_eq_of_iff _ _ _ _ _ d _ fun y => Iff.rfl)
    · exact (sum_filter_subtype (fun y => wordYr y = fun _ => false) (fun y => labYr y = a)
        (fun y => θR y ^ d)).trans (classMoment_eq_of_iff _ _ _ _ _ d _ fun y => Iff.rfl)
  rw [lhs, main, sheetDep, sheetSorted, Fintype.card_fin]

end SymPlGH.Paper.Formula
