module

public import SymPlGH.Paper.Witnesses.PinnedFormula
public import SymPlGH.Paper.Formula.OrdinaryExplicit

/-!
# The evaluation formula with pins, ordinary mode

The formula of Theorem 4.1, in ordinary mode. Fix the passing data of
`ordinary_formula_explicit_of_transport`: the lift `D` of the purified edge,
an ordinary presentation `G` of `D` with scale `λ`, phases `θ`, core `H`,
parameters `κ_ν` and characters `b(d)`, and a multiplicative map `J` with
`J(B) = A`. Every original colour `x` has a chosen copy `ι x` in the lift;
`φ_x = θ_{ι x} / J(w_x)`. For every original colour choose one colour `p x`
of word zero of the lift with the core label of `ι x`.

For a multigraph `G` with a consistent list of pins, the value of `A` over
the colourings agreeing with the pins is

* the scalar `J(λ)/λ` per edge,
* the local factor `R(deg v)` at every free vertex and the phase ratio
  `(φ_{x_v} / θ_{p x_v})^{deg v}` at every vertex pinned to `x_v`
  (`ordinaryPinFactor`),
* the value of the zero sheet over the colourings that agree with the pins
  `p x_v`,
* one pinned Ising sum per bit `ν`: coupling `J(κ_ν)`, sign insertions at the
  free vertices with `b(deg v)_ν = 1`, and the spin of a vertex pinned to
  `x_v` fixed to the bit `ν` of the word of `ι x_v`.

(`pinned_ordinary_formula_of_transport`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem SymPlGH.Paper.Formula
open scoped BigOperators

/-- A sum over the colourings by a subtype that agree with pins given
through a map into the subtype, as a sum over the pinned colour types. -/
theorem sum_pinTy_subtype {V Y Z : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (P : Y → Prop) [DecidablePred P] (pinZ : V → Option Z) (p : Z → {y // P y})
    (F : (V → {y // P y}) → ℂ)
    [∀ σ : V → {y // P y}, Decidable (∀ v z, pinZ v = some z → σ v = p z)] :
    (∑ σ : (∀ v, {y : PinTy (fun _ => Y) (fun v => (pinZ v).map fun z => (p z).1) v // P y.1}),
        F fun v => ⟨(σ v).1.1, (σ v).2⟩) =
      ∑ σ : V → {y // P y}, if ∀ v z, pinZ v = some z → σ v = p z then F σ else 0 := by
  classical
  let S := {σ : V → {y // P y} // ∀ v z, pinZ v = some z → σ v = p z}
  let e : S ≃ ∀ v, {y : PinTy (fun _ => Y) (fun v => (pinZ v).map fun z => (p z).1) v // P y.1} :=
    { toFun := fun σ v => ⟨⟨(σ.1 v).1, fun x₀ hx₀ => by
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx₀
          exact congrArg Subtype.val (σ.2 v z hz)⟩, (σ.1 v).2⟩
      invFun := fun τ => ⟨fun v => ⟨(τ v).1.1, (τ v).2⟩, fun v z hz =>
          Subtype.ext ((τ v).1.2 (p z).1 (by show Option.map _ (pinZ v) = _; rw [hz]; rfl))⟩
      left_inv := fun σ => rfl
      right_inv := fun τ => rfl }
  calc (∑ σ : (∀ v, {y : PinTy (fun _ => Y) (fun v => (pinZ v).map fun z => (p z).1) v // P y.1}),
        F fun v => ⟨(σ v).1.1, (σ v).2⟩) = ∑ σ : S, F σ.1 :=
        (Fintype.sum_equiv e (fun σ => F σ.1) _ fun σ => rfl).symm
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : V → {y // P y} => ∀ v z, pinZ v = some z → σ v = p z),
          F σ := (Finset.sum_subtype _ (by simp) F).symm
    _ = _ := Finset.sum_filter _ _

/-- The local factor at a vertex in ordinary mode with pins: `R(d)` at a
free vertex, the phase ratio `(φ_x / θ_{p x})^d` at a vertex pinned to `x`. -/
def ordinaryPinFactor {U : Type} [CommGroup U] (π : U →* ℚˣ) (γ : U →* ℂˣ) {q : ℕ}
    (I : OrdinaryLift.Input q) (G : GridPresentation (EdgeProblem.ordinary I.lift).entry)
    (p : Fin q → Fin (EdgeProblem.ordinary I.lift).rows) (pin : Option (Fin q)) (d : ℕ) : ℂ :=
  match pin with
  | none => ordinaryFactor π γ I d
  | some x => (G.leftPhase (Function.surjInv I.E_surjective x) * (transport π γ (I.w x))⁻¹ /
      G.leftPhase (p x)) ^ d

/-- **The formula of Theorem 4.1 with pins, ordinary mode.** At the passing data of
`ordinary_formula_explicit_of_transport`, with a colour `p x` of word zero of
the lift carrying the core label of the copy `ι x` of every original colour
`x`, the value of `A` over the colourings of a multigraph agreeing with a
consistent list of pins is the scalar `J(λ)/λ` per edge, the local factor
`ordinaryPinFactor` per vertex, the value of the zero sheet over the
colourings agreeing with the pins `p x_v`, and one pinned Ising sum per bit.
The sign insertions use any character family `b` satisfying the moment law of
the presentation (`pinned_ordinary_formula_of_transport` takes the chosen
characters `leftCharacter G`). -/
theorem pinned_ordinary_formula_of_character {q : ℕ} (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry) (ordinary : G.IsOrdinary)
    {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ} (inj : Function.Injective π)
    (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin q → Fin q → ℂ)
    (hcoord : ∀ x y, IsPurified π (I.A x y) ∧ transport π γ (I.A x y) = A x y)
    (p : Fin q → {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y = fun _ => false})
    (hp : ∀ x, G.leftCore (p x).1 = G.leftCore (Function.surjInv I.E_surjective x))
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (g : MultiGraph V E)
    (pins : List (V × Fin q)) (consistent : PinsConsistent pins) (b : ℕ → G.Axis → Bool)
    (hb : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (b d) s) :
    (∑ σ : V → Fin q, if ∀ p' ∈ pins, σ p'.1 = p'.2 then
        ∏ ε, A (σ (g.src ε)) (σ (g.dst ε)) else 0) =
      (transport π γ G.scale / G.scale) ^ Fintype.card E *
        (∏ v, ordinaryPinFactor π γ I G (fun x => (p x).1) (pinOfList pins v) (g.degree v)) *
        (∑ σ : V → {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y = fun _ => false},
          if ∀ v x, pinOfList pins v = some x → σ v = p x then
            ∏ ε, G.scale * G.leftPhase (σ (g.src ε)).1 * G.leftPhase (σ (g.dst ε)).1 *
              G.core (G.leftCore (σ (g.src ε)).1) (G.leftCore (σ (g.dst ε)).1)
          else 0) *
        ∏ ν, pinnedSiteIsingSum g (transport π γ (G.axis ν))
          (fun v => b (g.degree v) ν)
          (fun v => (pinOfList pins v).map fun x => G.leftWord
              (Function.surjInv I.E_surjective x) ν) := by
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
  obtain ⟨hc, hwd, hpd, hs⟩ := ordinary
  let ι := Function.surjInv I.E_surjective
  let φ : Fin q → ℂ := fun x => G.leftPhase (ι x) * u x
  have hentry : ∀ x y, A x y =
      transport π γ G.scale * φ x * φ y * G.core (G.leftCore (ι x)) (G.leftCore (ι y)) *
        wordFactor (fun ν => transport π γ (G.axis ν)) (G.leftWord (ι x)) (G.leftWord (ι y)) := by
    intro x y
    rw [← hJA, transport_entry_of_eq I.A I.E I.E I.w I.w I.lift_entry G inj pos I.E_surjective
      I.E_surjective hB hw hw x y, hc, hpd, hwd]
    simp only [φ, u, div_eq_mul_inv, ι]
  let pinX : ∀ _ : V, Option (Fin q) := pinOfList pins
  let pinY : ∀ _ : V, Option (Fin (EdgeProblem.ordinary I.lift).rows) :=
    fun v => (pinOfList pins v).map fun x => (p x).1
  have h0 : (∑ σ : V → Fin q, if ∀ p' ∈ pins, σ p'.1 = p'.2 then
        ∏ ε, A (σ (g.src ε)) (σ (g.dst ε)) else 0) =
      ∑ σ : (∀ v, PinTy (fun _ => Fin q) pinX v), ∏ ε,
        transport π γ G.scale * φ (σ (g.src ε)).1 * φ (σ (g.dst ε)).1 *
          G.core (G.leftCore (ι (σ (g.src ε)).1)) (G.leftCore (ι (σ (g.dst ε)).1)) *
          wordFactor (fun ν => transport π γ (G.axis ν)) (G.leftWord (ι (σ (g.src ε)).1))
            (G.leftWord (ι (σ (g.dst ε)).1)) := by
    rw [sum_agree_eq_sum_pinTy consistent]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    exact hentry _ _
  have formula := pinned_dependent_formula g (X := fun _ => Fin q)
    (Y := fun _ => Fin (EdgeProblem.ordinary I.lift).rows)
    (fun _ x => G.leftCore (ι x)) (fun _ x => G.leftWord (ι x)) (fun _ => φ)
    (fun _ => G.leftCore) (fun _ => G.leftWord) (fun _ => G.leftPhase)
    (transport π γ G.scale) G.scale G.scale_ne_zero G.core (fun ν => transport π γ (G.axis ν))
    (fun v d => ordinaryPinFactor π γ I G (fun x => (p x).1) (pinX v) d)
    (fun _ d => b d) pinX pinY
    (fun v hx => ⟨by simp only [pinY]; rw [show pinOfList pins v = none from hx]; rfl,
      fun a s d => by
        rw [show ordinaryPinFactor π γ I G (fun x => (p x).1) (pinX v) d = ordinaryFactor π γ I d by
          rw [show pinX v = none from hx]; rfl,
          ← labelMoment_eq_classMoment G.leftCore G.leftWord G.leftPhase]
        exact hR a s d,
      fun a s d => hb a s d⟩)
    (fun v x₀ hx =>
        ⟨(p x₀).1, by simp only [pinY]; rw [show pinOfList pins v = some x₀ from hx]; rfl,
      (p x₀).2, hp x₀, ne_zero_of_finOrder (G.leftPhase_torsion _), fun d => by
        rw [show pinX v = some x₀ from hx]; rfl⟩)
  rw [h0, formula]
  have hsheet := sum_pinTy_subtype (fun y : Fin (EdgeProblem.ordinary I.lift).rows =>
      G.leftWord y = fun _ => false) (pinOfList pins) p
    (fun σ => ∏ ε, G.scale * G.leftPhase (σ (g.src ε)).1 * G.leftPhase (σ (g.dst ε)).1 *
      G.core (G.leftCore (σ (g.src ε)).1) (G.leftCore (σ (g.dst ε)).1))
  exact congrArg (fun z => _ * _ * z * _) hsheet


/-- **The formula of Theorem 4.1 with pins, ordinary mode**, with the chosen characters
`leftCharacter G` of the moment law (`pinned_ordinary_formula_of_character`). -/
theorem pinned_ordinary_formula_of_transport {q : ℕ} (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry) (ordinary : G.IsOrdinary)
    {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ} (inj : Function.Injective π)
    (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin q → Fin q → ℂ)
    (hcoord : ∀ x y, IsPurified π (I.A x y) ∧ transport π γ (I.A x y) = A x y)
    (p : Fin q → {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y = fun _ => false})
    (hp : ∀ x, G.leftCore (p x).1 = G.leftCore (Function.surjInv I.E_surjective x))
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (g : MultiGraph V E)
    (pins : List (V × Fin q)) (consistent : PinsConsistent pins) :
    (∑ σ : V → Fin q, if ∀ p' ∈ pins, σ p'.1 = p'.2 then
        ∏ ε, A (σ (g.src ε)) (σ (g.dst ε)) else 0) =
      (transport π γ G.scale / G.scale) ^ Fintype.card E *
        (∏ v, ordinaryPinFactor π γ I G (fun x => (p x).1) (pinOfList pins v) (g.degree v)) *
        (∑ σ : V → {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y = fun _ => false},
          if ∀ v x, pinOfList pins v = some x → σ v = p x then
            ∏ ε, G.scale * G.leftPhase (σ (g.src ε)).1 * G.leftPhase (σ (g.dst ε)).1 *
              G.core (G.leftCore (σ (g.src ε)).1) (G.leftCore (σ (g.dst ε)).1)
          else 0) *
        ∏ ν, pinnedSiteIsingSum g (transport π γ (G.axis ν))
          (fun v => leftCharacter G (g.degree v) ν)
          (fun v => (pinOfList pins v).map fun x => G.leftWord
              (Function.surjInv I.E_surjective x) ν) :=
  pinned_ordinary_formula_of_character I G ordinary inj pos A hcoord p hp g pins consistent
    (leftCharacter G) (leftCharacter_law G)

end SymPlGH.Paper.Witnesses
