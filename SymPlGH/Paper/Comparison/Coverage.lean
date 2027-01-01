module

public import SymPlGH.Paper.Comparison.Results
public import SymPlGH.Paper.Comparison.Classification

/-!
# The systems describe all matrices of the comparison

Let `D` be a matrix on eight colours of the bicharacter form onto a finite abelian group `Ξ`,
`D(x, x') = c θ_x θ_x' b(a_x, a_x')`, whose entries are fourth roots of unity (as the step
*The entries* of Lemma 50.11 shows for a matrix with the values of the matrix of order eight on
bundles of parallel edges). Then:

* the values of `b` are fourth roots of unity, since
  `b(a_x - a_y, a_x' - a_y') = D(x, x') D(y, y') / (D(x, y') D(y, x'))`, so `4a = 0` for all
  `a ∈ Ξ`, and `|Ξ| ≤ 8` as `a` is onto; so `Ξ` is isomorphic to one of the six models;
* up to a permutation of the colours, `D` is the matrix of a system on that model: the onto map
  is given by the sizes of its fibres, and `c θ_x θ_x' = i^(k x + k x' + c')` for exponents
  `k x` and a coset bit `c'`, the phases `ζ^(c') i^(k x)` being eighth roots of unity that are
  all fourth roots of unity or all not.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

open SymPlGH.Paper.OrderEight

section Bicharacter

variable {A : Type} [AddCommGroup A] {b : A → A → ℂ} (hb : IsNondegenerateSymmetricBicharacter b)
include hb

theorem bichar_sub_left (g g' h : A) : b (g - g') h * b g' h = b g h := by
  rw [← hb.map_add_left, sub_add_cancel]

theorem bichar_add_right (g h h' : A) : b g (h + h') = b g h * b g h' := by
  rw [hb.symm, hb.map_add_left, hb.symm h, hb.symm h']

theorem bichar_zero_left' (h : A) : b 0 h = 1 := by
  have h2 := hb.map_add_left 0 0 h
  rw [add_zero] at h2
  have hne := hb.ne_zero 0 h
  have : b 0 h * (b 0 h - 1) = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hne
  · linear_combination h'

theorem bichar_nsmul_left' (n : ℕ) (g h : A) : b (n • g) h = b g h ^ n := by
  induction n with
  | zero => simp [bichar_zero_left' hb]
  | succ n ih => rw [succ_nsmul, hb.map_add_left, ih, pow_succ]

/-- A nondegenerate symmetric bicharacter carried along an isomorphism. -/
theorem isNondegenerateSymmetricBicharacter_comp_addEquiv {B : Type} [AddCommGroup B] (e : A ≃+ B) :
    IsNondegenerateSymmetricBicharacter fun g h : B => b (e.symm g) (e.symm h) where
  map_add_left g g' h := by rw [map_add, hb.map_add_left]
  symm g h := hb.symm _ _
  ne_zero g h := hb.ne_zero _ _
  nondegenerate g hg := by
    have : e.symm g = 0 := hb.nondegenerate _ fun y => by
      have := hg (e y); rwa [AddEquiv.symm_apply_apply] at this
    simpa using congrArg e this

end Bicharacter

variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ]

omit [Fintype Ξ] in
/-- The bicharacter of a matrix of the bicharacter form with fourth roots of unity as entries
takes fourth roots of unity as values, and so `4a = 0` for every `a`. -/
theorem four_nsmul_eq_zero_of_form {D : Matrix (Fin 8) (Fin 8) ℂ} {a : Fin 8 → Ξ}
    {b : Ξ → Ξ → ℂ} {c : ℂ} {θ : Fin 8 → ℂ} (ha : Function.Surjective a)
    (hb : IsNondegenerateSymmetricBicharacter b) (hD : ∀ x x', D x x' = c * θ x * θ x' * b (a x) (a x'))
    (hent : ∀ x x', D x x' ^ 4 = 1) (g : Ξ) : 4 • g = 0 := by
  have hpow : ∀ g h : Ξ, b g h ^ 4 = 1 := by
    intro g h
    obtain ⟨x, hx⟩ := ha (g + a 0)
    obtain ⟨x', hx'⟩ := ha (h + a 0)
    have hg : g = a x - a 0 := by rw [hx]; abel
    have hh : h = a x' - a 0 := by rw [hx']; abel
    have key : b g h * D x 0 * D 0 x' = D x x' * D 0 0 := by
      rw [hD, hD, hD, hD, hg, hh]
      have e1 := bichar_sub_left hb (a x) (a 0) (a x')
      have e2 := bichar_sub_left hb (a x) (a 0) (a 0)
      have e3 : b (a x - a 0) (a x') = b (a x - a 0) (a x' - a 0) * b (a x - a 0) (a 0) := by
        rw [← bichar_add_right hb, sub_add_cancel]
      rw [← e1, ← e2, e3]
      ring
    have h4 := congrArg (· ^ 4) key
    simp only [mul_pow, hent, mul_one] at h4
    exact h4
  have : ∀ h, b (4 • g) h = 1 := fun h => by rw [bichar_nsmul_left' hb, hpow]
  exact hb.nondegenerate _ this

omit [Fintype Ξ] in
/-- **Every matrix of the comparison is the matrix of a system**, up to a permutation of the
colours: for a valid model `X` isomorphic to `Ξ`. -/
theorem exists_sys_of_form {X : Model} (hX : X.Valid) (hfib : BlockFibres X) (eΞ : Ξ ≃+ X.G)
    {D : Matrix (Fin 8) (Fin 8) ℂ} (hD : HasBicharacterFormOnto D Ξ) (hent : ∀ x x', D x x' ^ 4 = 1) :
    ∃ (σ : Sys X) (π : Equiv.Perm (Fin 8)), ∀ y y', D (π y) (π y') = sysMatrix X σ y y' := by
  classical
  obtain ⟨a, b, c, θ, ha, hb, hc, hθ, hDf⟩ := hD
  -- the bicharacter on the model and its parameter
  set b' : X.G → X.G → ℂ := fun g h => b (eΞ.symm g) (eΞ.symm h) with hb'
  have hb'nd : IsNondegenerateSymmetricBicharacter b' :=
    isNondegenerateSymmetricBicharacter_comp_addEquiv hb eΞ
  set p : {p // Good X p} := bicharacterEquiv hX ⟨b', hb'nd⟩ with hp
  have hbp : ∀ g h, b' g h = cpow (form X p.1 g h) := by
    intro g h
    have := (bicharacterEquiv hX).symm_apply_apply ⟨b', hb'nd⟩
    rw [← hp] at this
    have h2 := congrArg (fun β : {b : X.G → X.G → ℂ // IsNondegenerateSymmetricBicharacter b} =>
      β.1 g h) this
    simpa [bicharacterEquiv, bichar] using h2.symm
  set a' : Fin 8 → X.G := fun x => eΞ (a x) with ha'
  have hba : ∀ x x', b (a x) (a x') = cpow (form X p.1 (a' x) (a' x')) := by
    intro x x'
    rw [← hbp, hb']
    simp [ha']
  -- the fibre sizes
  set s : Fin X.N → ℕ := fun j => (Finset.univ.filter fun x => a' x = X.enum j).card with hs
  have hs_pos : ∀ j, 0 < s j := by
    intro j
    obtain ⟨x, hx⟩ := ha (eΞ.symm (X.enum j))
    exact Finset.card_pos.mpr ⟨x, by simp [ha', hx]⟩
  have hs_sum : ∑ j, s j = 8 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := a')
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h, ← X.enum.sum_comp]
  let sc : Comp X := ⟨s, hs_pos, hs_sum⟩
  -- the permutation of the colours
  have hcardf : ∀ g : X.G, Fintype.card {y // blockMap X s y = g} = Fintype.card {x // a' x = g} := by
    intro g
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := hfib sc (X.enum.symm g)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
    simp only [sc, hs, Equiv.apply_symm_apply]
  let π : Equiv.Perm (Fin 8) :=
    Equiv.ofFiberEquiv fun g => Fintype.equivOfCardEq (hcardf g)
  have hπ : ∀ y, a' (π y) = blockMap X s y := fun y => Equiv.ofFiberEquiv_map _ y
  -- the phases
  have hent' : ∀ x x', (D x x' / b (a x) (a x')) ^ 4 = 1 := by
    intro x x'
    rw [div_pow, hent, hba, cpow_pow_four, div_one]
  set w : Fin 8 → Fin 8 → ZMod 4 := fun x x' => logI (D x x' / b (a x) (a x')) with hw
  have hcw : ∀ x x', cpow (w x x') = c * θ x * θ x' := by
    intro x x'
    rw [hw, cpow_logI (hent' x x'), hDf, mul_div_assoc, div_self (hb.ne_zero _ _), mul_one]
  have hθ0 : c * θ 0 * θ 0 ≠ 0 := mul_ne_zero (mul_ne_zero hc (hθ 0)) (hθ 0)
  set cb : Bool := decide ((w 0 0).val % 2 = 1) with hcb
  set t : ZMod 4 := (((w 0 0).val / 2 : ℕ) : ZMod 4) with ht
  have h2t : 2 * t + cosetExp cb = w 0 0 := by
    rw [ht, hcb]
    generalize w 0 0 = v
    revert v; decide
  set k : Fin 8 → ZMod 4 := fun x => w 0 x - t - cosetExp cb with hk
  have hkk : ∀ x x', cpow (k x + k x' + cosetExp cb) = c * θ x * θ x' := by
    intro x x'
    have e : k x + k x' + cosetExp cb + w 0 0 = w 0 x + w 0 x' := by
      rw [hk, ← h2t]; ring
    have h1 : cpow (k x + k x' + cosetExp cb) * cpow (w 0 0) = cpow (w 0 x) * cpow (w 0 x') := by
      rw [← cpow_add, ← cpow_add, e]
    rw [hcw, hcw, hcw] at h1
    apply mul_right_cancel₀ hθ0
    rw [h1]
    ring
  refine ⟨(p, sc, cb, fun y => k (π y)), π, fun y y' => ?_⟩
  rw [hDf, sysMatrix, sysExp, cpow_add, hkk, hba, hπ, hπ]

/-- **The comparison describes every matrix**: a matrix on eight colours of the bicharacter
form onto a finite abelian group, with fourth roots of unity as entries, is, up to a permutation
of the colours, the matrix of a system on one of the six models. -/
theorem exists_model_sys_of_form {D : Matrix (Fin 8) (Fin 8) ℂ} (hD : HasBicharacterFormOnto D Ξ)
    (hent : ∀ x x', D x x' ^ 4 = 1) :
    ∃ X : Model, (X = model₁ ∨ X = model₂ ∨ X = model₄ ∨ X = model₂₂ ∨ X = model₂₄ ∨
        X = model₂₂₂) ∧
      ∃ (σ : Sys X) (π : Equiv.Perm (Fin 8)), ∀ y y', D (π y) (π y') = sysMatrix X σ y y' := by
  obtain ⟨a, b, c, θ, ha, hb, hc, hθ, hDf⟩ := hD
  have h4 := four_nsmul_eq_zero_of_form ha hb hDf hent
  have hcard : Nat.card Ξ ≤ 8 := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_surjective a ha
  have hD : HasBicharacterFormOnto D Ξ := ⟨a, b, c, θ, ha, hb, hc, hθ, hDf⟩
  rcases nonempty_addEquiv_model Ξ hcard h4 with h | h | h | h | h | h <;> obtain ⟨e⟩ := h
  · exact ⟨_, Or.inl rfl, exists_sys_of_form model₁_valid blockFibres_model₁ e hD hent⟩
  · exact ⟨_, Or.inr (Or.inl rfl), exists_sys_of_form model₂_valid blockFibres_model₂ e hD hent⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)),
      exists_sys_of_form model₄_valid blockFibres_model₄ e hD hent⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      exists_sys_of_form model₂₂_valid blockFibres_model₂₂ e hD hent⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      exists_sys_of_form model₂₄_valid blockFibres_model₂₄ e hD hent⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      exists_sys_of_form model₂₂₂_valid blockFibres_model₂₂₂ e hD hent⟩

end SymPlGH.Paper.Comparison
