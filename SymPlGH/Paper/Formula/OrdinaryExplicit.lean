module

public import SymPlGH.Paper.Formula.Ordinary

/-!
# The evaluation formula in ordinary mode, with the local factor in closed form

Theorem 4.1 on the unchanged graph, in ordinary mode, with the
local factor `r(d) = ∑_l c_n(l) J(b_l)^d / F_n(k)` (`ordinaryFactor`, the
`localFactor` of the purified edge with weight `J(b_l)` and multiplicities
`(D l)^k`). `ordinary_evaluation_formula` (`OrdinaryFormula`) is the form with some
local factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem
open scoped BigOperators

/-- **The local factor in ordinary mode** (Theorem 4.1):
`r(d) = ∑_l c_n(l) u_l^d / F_n(k)` with `u_l = J(b_l)` the image of the base,
`c_n` the profile of an active class at degree `d` and `F_n(k) = ∑_l c_n(l) (D l)^k`
the multiplicity sum (`localFactor`). -/
def ordinaryFactor {U : Type} [CommGroup U] (π : U →* ℚˣ) (γ : U →* ℂˣ) {q : ℕ}
    (I : OrdinaryLift.Input q) : ℕ → ℂ :=
  localFactor I.A (fun x => (transport π γ (I.w x))⁻¹) (I.den : ℝ) I.k

/-- The evaluation formula in ordinary mode at a passing run, with the local
factor `ordinaryFactor` in closed form, for any table `A` that is the image of
the purified table under a multiplicative map `J` on its group. -/
theorem ordinary_formula_explicit_of_transport {q : ℕ} (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry) (ordinary : G.IsOrdinary)
    {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ} (inj : Function.Injective π)
    (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin q → Fin q → ℂ)
    (hcoord : ∀ x y, IsPurified π (I.A x y) ∧ transport π γ (I.A x y) = A x y) :
    ∀ input : PlaneGraphInput,
      Grid.homSum (input.val.toGraph (Classical.choose input.property)) A =
        (transport π γ G.scale / G.scale) ^ input.val.edges.length *
          (∏ v, ordinaryFactor π γ I
            ((input.val.toGraph (Classical.choose input.property)).degree v)) *
          (ordinaryZeroSheet I.lift G).field.complexEmbedding
            (value (ordinaryZeroSheet I.lift G) input) *
          ∏ ν, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
            (fun _ => transport π γ (G.axis ν))
            (fun v => leftCharacter G
              ((input.val.toGraph (Classical.choose input.property)).degree v) ν) := by
  classical
  have hB : ∀ x y, IsPurified π (I.A x y) := fun x y => (hcoord x y).1
  have hJA : ∀ x y, transport π γ (I.A x y) = A x y := fun x y => (hcoord x y).2
  have hρ : ∀ x y, IsPurified π ((I.ρ x y : ℚ) : ℂ) := by
    intro x y
    have h := isPurified_norm pos (hB x y)
    rwa [I.norm_A, Complex.ofReal_ratCast] at h
  have hβ : ∀ z, IsPurified π ((I.β z : ℚ) : ℂ) := by
    intro z
    simp only [OrdinaryLift.Input.β, Rat.cast_div]
    exact isPurified_div π (hρ _ _) (hρ _ _)
  have hbase : ∀ z, IsPurified π ((I.base z : ℚ) : ℂ) := by
    intro z
    simp only [OrdinaryLift.Input.base, Rat.cast_div]
    exact isPurified_div π (hβ _) (hβ _)
  have hw : ∀ x, IsPurified π (I.w x) := fun x => isPurified_inv π (hbase x)
  let t : Fin q → ℝ := fun x => (((I.base x : ℚ) : ℝ))⁻¹
  have ht : ∀ x, 0 < t x := fun x => inv_pos.mpr (by exact_mod_cast I.base_pos x)
  have hwt : ∀ x, I.w x = (t x : ℂ) := by
    intro x
    show ((I.base x : ℚ) : ℂ)⁻¹ = (((((I.base x : ℚ) : ℝ))⁻¹ : ℝ) : ℂ)
    rw [Complex.ofReal_inv, Complex.ofReal_ratCast]
  have hr : 0 < q := I.positive
  obtain ⟨i0, -⟩ := I.E_surjective ⟨0, hr⟩
  have hn : 0 < I.N := Fin.pos i0
  have live : ∀ x y, I.A x y ≠ 0 := I.zeroFree
  have hden : (0 : ℝ) < (I.den : ℝ) := by exact_mod_cast I.den_pos
  have mult : ∀ x, ((Finset.univ.filter fun i => I.E i = x).card : ℂ) =
      (((I.den : ℝ) * rowLevel I.A x : ℝ) : ℂ) ^ I.k := by
    intro x
    have h := I.card_copies (fun x' => x' = x)
    have hcard : (Finset.univ.filter fun i => I.E i = x).card = I.ν (I.levIdx x) := by
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)] at h
      simp only [↓reduceIte] at h
      convert h using 2
      ext
      simp
    rw [hcard]
    change ((I.natLevel (I.levIdx x) ^ I.k : ℕ) : ℂ) = _
    have hnat : ((I.natLevel (I.levIdx x) : ℕ) : ℂ) = (((I.den : ℝ) * rowLevel I.A x : ℝ) : ℂ) := by
      have hq := I.natLevel_cast (I.levIdx x)
      rw [I.value_levIdx] at hq
      rw [I.rowLevel_eq]
      have : ((I.natLevel (I.levIdx x) : ℕ) : ℂ) = (((I.natLevel (I.levIdx x) : ℕ) : ℚ) : ℂ) := by
        push_cast; rfl
      rw [this, hq]
      push_cast
      rfl
    push_cast
    rw [hnat]
    push_cast
    rfl
  let u : Fin q → ℂ := fun x => (transport π γ (I.w x))⁻¹
  have hu : ∀ x x', rowLevel I.A x = rowLevel I.A x' → u x = u x' := by
    intro x x' h
    rw [I.rowLevel_eq, I.rowLevel_eq] at h
    have hL : I.L x = I.L x' := by exact_mod_cast h
    simp only [u, OrdinaryLift.Input.w, I.base_eq_of hL]
  have hR := explicit_momentRatio_of_eq I.A I.E I.E I.w I.w I.lift_entry G hr hn live
    I.E_surjective I.E_surjective t ht hwt I.pass.1 I.k I.power.2.1 (I.den : ℝ) hden mult u hu
  intro input
  obtain ⟨hc, hwd, hp, hs⟩ := ordinary
  let g := input.val.toGraph (Classical.choose input.property)
  let ι := Function.surjInv I.E_surjective
  let φ : Fin q → ℂ := fun x => G.leftPhase (ι x) * u x
  have hentry : ∀ x y, A x y =
      transport π γ G.scale * φ x * φ y * G.core (G.leftCore (ι x)) (G.leftCore (ι y)) *
        wordFactor (fun ν => transport π γ (G.axis ν)) (G.leftWord (ι x)) (G.leftWord (ι y)) := by
    intro x y
    rw [← hJA, transport_entry_of_eq I.A I.E I.E I.w I.w I.lift_entry G inj pos I.E_surjective
      I.E_surjective hB hw hw x y, hc, hp, hwd]
    simp only [φ, u, div_eq_mul_inv, ι]
  have h0 : Grid.homSum g A =
      ∑ σ : (∀ _ : Fin input.val.vertices, Fin q), ∏ ε,
        transport π γ G.scale * φ (σ (g.src ε)) * φ (σ (g.dst ε)) *
          G.core (G.leftCore (ι (σ (g.src ε)))) (G.leftCore (ι (σ (g.dst ε)))) *
          wordFactor (fun ν => transport π γ (G.axis ν)) (G.leftWord (ι (σ (g.src ε))))
            (G.leftWord (ι (σ (g.dst ε)))) := by
    unfold Grid.homSum
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    exact hentry _ _
  have formula := dependent_formula g (X := fun _ => Fin q)
    (Y := fun _ => Fin (EdgeProblem.ordinary I.lift).rows)
    (fun _ x => G.leftCore (ι x)) (fun _ x => G.leftWord (ι x)) (fun _ => φ)
    (fun _ => G.leftCore) (fun _ => G.leftWord) (fun _ => G.leftPhase)
    (transport π γ G.scale) G.scale G.scale_ne_zero G.core (fun ν => transport π γ (G.axis ν))
    (fun _ d => ordinaryFactor π γ I d) (fun _ d => leftCharacter G d)
    (fun _ a s d => by
      rw [← labelMoment_eq_classMoment G.leftCore G.leftWord G.leftPhase]
      exact hR a s d)
    (fun _ a s d => leftCharacter_law G a s d)
  rw [h0, formula, zeroSheet_value I.lift G ⟨hc, hwd, hp, hs⟩ input, Fintype.card_fin]


/-- **The evaluation formula on the unchanged graph, ordinary mode** (Theorem 4.1),
with the local factor in closed form. For a zero-free symmetric block `P` there are a specialized
block `P'`, with transfers both ways, and a multiplicative map `J` from the purification, such that
at every passing data — the class tests, a power `k` meeting the test `LiftPower`, and an ordinary
presentation `G` of the lift `D` with scale `λ`, parameters `κ_ν` and characters `b(d)` — on every
plane multigraph the value of `P` is the scalar `J(λ)/λ` per edge, times the local factor
`r(deg v) = ∑_l c_n(l) J(b_l)^d / F_n(k)` per vertex (`ordinaryFactor`), times the value of the zero
sheet `D₀` of `G` on the same graph, times one Ising sum with coupling `J(κ_ν)` and sign insertions
at `S_ν = {v : b(deg v)_ν = 1}` per bit `ν`. -/
theorem ordinary_evaluation_formula_explicit {q : ℕ} (P : Presentation q) (hq : 0 < q)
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
        ∀ input : PlaneGraphInput,
          P.field.complexEmbedding (value P input) =
            (transport (finiteRationalPrimeCharacter J) γ G.scale / G.scale) ^
                input.val.edges.length *
              (∏ v, ordinaryFactor (finiteRationalPrimeCharacter J) γ
                (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q)
                ((input.val.toGraph (Classical.choose input.property)).degree v)) *
              (ordinaryZeroSheet (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift
                  G).field.complexEmbedding
                (value (ordinaryZeroSheet
                  (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q).lift G) input) *
              ∏ ν, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
                (fun _ => transport (finiteRationalPrimeCharacter J) γ (G.axis ν))
                (fun v => leftCharacter G
                  ((input.val.toGraph (Classical.choose input.property)).degree v) ν) := by
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation P
  let P' := primePurifiedExactPresentation P pure
  let queries := primePurificationPublicQueries P pure hpure
  obtain ⟨J, hJ, γ, hco⟩ := exists_purifiedCoordinates P pure hpure zeroFree
  have zf : (EdgeProblem.ordinary P').ZeroFree := fun i j =>
    (map_ne_zero _).mpr ((primePurifiedExact_zero_iff P pure hpure i j).not.mp (zeroFree i j))
  have sp : (EdgeProblem.ordinary P').Specialized := by
    intro i j
    obtain ⟨ζ, hζ, u, hu⟩ := (hco i j).1
    exact ⟨ζ, ((finiteRationalPrimeCharacter J u : ℚˣ) : ℚ), hζ,
      finiteRationalPrimeCharacter_pos J u, hu⟩
  refine ⟨P', zf, sp,
    Transfers.of_queries (S := .ordinary P) (T := .ordinary P') queries.1 queries.2,
    J, hJ, γ, fun pass k power G ordinary => ?_⟩
  intro input
  rw [complex_value]
  exact ordinary_formula_explicit_of_transport
    (⟨P', hq, zf, sp, pass.2, k, power⟩ : OrdinaryLift.Input q) G ordinary
    (finiteRationalPrimeCharacter_injective J) (finiteRationalPrimeCharacter_pos J)
    (fun x y => P.field.complexEmbedding (P.interaction.table x y)) hco input

end SymPlGH.Paper.Formula
