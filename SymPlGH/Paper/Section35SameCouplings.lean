module

public import SymPlGH.Paper.IsotropicDiamond
public import SymPlGH.Paper.OneIsingProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# Coordinates with the same couplings for every outer label (Theorem 35.1(d))

Theorem 35.1 of the paper with clause (d) in full: the extremal pump is
`⊕_g I ⊗ Ising(κ_1, …, κ_e) ⊗ 1` with couplings strictly between `0` and `1`, the same for every
outer label `g`. A separated chart has couplings `ρ_{g,t}` that may depend on `g`. Counted with
multiplicity they do not (the row sums of the entrywise powers of the pump are one number, as in
Lemma 34.6), so a permutation `σ_g` of the bits of each outer part makes them equal bit by bit.
Renumbering the bits of the indices of the outer part `g` by `σ_g` gives a new chart
(`SeparatedChart.renumber`): the endpoint phases become `α_{gg'}(x ∘ σ_g⁻¹)`, the coordinate
permutations `σ_{g'}⁻¹ ϖ_{gg'} σ_g`, and the display, the moments `α_{gg}(s) = i^{|s|}`, the
quadratic phases of the fusion and the diamond clause are kept.

* `isQuadPhase_comp_perm`: a quadratic phase stays one under a permutation of the coordinates.
* `SeparatedChart.renumber`: the chart with the bits of each outer part renumbered.
* `separatedChart_sameCouplings`: **Theorem 35.1** with the couplings of (d) independent of the
  outer label.
-/

noncomputable section

namespace SymPlGH.Paper.SameCouplings

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Paper.OneIsingProduct
open scoped BigOperators

variable {e : ℕ}

/-- A quadratic phase stays a quadratic phase under a permutation of the coordinates. -/
theorem isQuadPhase_comp_perm {f : Cube e → ℂ} (hf : IsQuadPhase f) (τ : Equiv.Perm (Fin e)) :
    IsQuadPhase fun x => f fun c => x (τ c) := by
  obtain ⟨l, Q, hQ⟩ := hf
  refine ⟨fun t => l (τ.symm t), fun t u => Q (τ.symm t) (τ.symm u), fun x => ?_⟩
  show f (fun c => x (τ c)) = _
  rw [hQ]
  have h1 : ∑ c, l c * ((x (τ c)).val : ZMod 4) = ∑ t, l (τ.symm t) * ((x t).val : ZMod 4) := by
    rw [← Equiv.sum_comp τ (fun t => l (τ.symm t) * ((x t).val : ZMod 4))]
    simp
  have h2 : ∑ c, ∑ d, Q c d * x (τ c) * x (τ d) =
      ∑ t, ∑ u, Q (τ.symm t) (τ.symm u) * x t * x u := by
    rw [← Equiv.sum_comp τ (fun t => ∑ u, Q (τ.symm t) (τ.symm u) * x t * x u)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp τ (fun u => Q (τ.symm (τ c)) (τ.symm u) * x (τ c) * x u)]
    simp
  beta_reduce
  rw [h1, h2]

/-- The pairing of the renumbered bit vectors under the renumbered permutation. -/
theorem permPairing_renumber (π σ σ' : Equiv.Perm (Fin e)) (x y : Cube e) :
    permPairing (σ.trans (π.trans σ'.symm)) (fun t => x (σ t)) (fun t => y (σ' t)) =
      permPairing π x y := by
  unfold permPairing
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Equiv.sum_comp σ (fun c => x c * y (π c))

/-- The renumbering of the bits of the indices of each outer part `g` by `σ_g`. -/
def bitEquiv {h s : ℕ} (σ : Fin h → Equiv.Perm (Fin e)) :
    Fin h × Fin s × Cube e × Fin h ≃ Fin h × Fin s × Cube e × Fin h where
  toFun w := (w.1, w.2.1, fun t => w.2.2.1 (σ w.1 t), w.2.2.2)
  invFun w := (w.1, w.2.1, fun c => w.2.2.1 ((σ w.1).symm c), w.2.2.2)
  left_inv w := by simp
  right_inv w := by simp

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **The chart with the bits of each outer part renumbered** so that the couplings `κ_t` do not
depend on the outer label: `σ_g` carries the bits of the outer part `g`, and
`ρ_{g, σ_g t} = κ_t`. -/
def SeparatedChart.renumber (C : SeparatedChart P L X) (σ : Fin C.h → Equiv.Perm (Fin C.e))
    (κ : Fin C.e → ℝ) (hκ0 : ∀ t, 0 < κ t) (hκ1 : ∀ t, κ t < 1)
    (hσ : ∀ g t, C.ρ g (σ g t) = κ t) : SeparatedChart P L X where
  h := C.h
  s := C.s
  e := C.e
  two_le_h := C.two_le_h
  one_le_e := C.one_le_e
  s_pos := C.s_pos
  order_eq := C.order_eq
  label := C.label.trans (bitEquiv σ)
  gauge := C.gauge
  gauge_sign := C.gauge_sign
  A := C.A
  A_hadamard := C.A_hadamard
  A_unimodular := C.A_unimodular
  A_transpose := C.A_transpose
  A_diag := C.A_diag
  A_algebraic := C.A_algebraic
  α g g' x := C.α g g' fun c => x ((σ g).symm c)
  α_unimodular g g' x := C.α_unimodular g g' _
  α_zero g g' := C.α_zero g g'
  α_diag g x := by
    rw [C.α_diag]
    congr 1
    exact SymPlGH.Paper.IsotropicDiamond.hamming_comp_perm x (σ g).symm
  perm g g' := (σ g).trans ((C.perm g g').trans (σ g').symm)
  perm_diag g := by
    rw [C.perm_diag]
    ext t
    simp
  mul := C.mul
  mul_assoc := C.mul_assoc
  mul_comm := C.mul_comm
  mul_one := C.mul_one
  mul_inv := C.mul_inv
  U := C.U
  U_one := C.U_one
  U_mul := C.U_mul
  U_orth := C.U_orth
  fusion i j k := isQuadPhase_comp_perm (C.fusion i j k) (σ i).symm
  separated u v := by
    rw [C.separated u v]
    simp only [Equiv.trans_apply, bitEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    rw [permPairing_renumber]
  ρ _ t := κ t
  ρ_pos _ t := hκ0 t
  ρ_lt_one _ t := hκ1 t
  scale := C.scale
  scale_pos := C.scale_pos
  pump_form u v := by
    rw [C.pump_form u v]
    change _ = C.scale * (if (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1 then
      ∏ t, (if (C.label u).2.2.1 (σ (C.label u).1 t) = (C.label v).2.2.1 (σ (C.label v).1 t)
        then 1 else κ t) else 0)
    by_cases hg : (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1
    · rw [ite_cond_eq_true _ _ (eq_true hg), ite_cond_eq_true _ _ (eq_true hg)]
      have e : σ (C.label v).1 = σ (C.label u).1 := by rw [hg.1]
      rw [e]
      congr 1
      rw [← Equiv.prod_comp (σ (C.label u).1)]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [hσ]
    · rw [ite_cond_eq_false _ _ (eq_false hg), ite_cond_eq_false _ _ (eq_false hg)]
  diam_entry u v := by
    rw [C.diam_entry u v]
    simp only [Equiv.trans_apply, bitEquiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hg, hx⟩
      refine ⟨hg, ?_⟩
      rw [hx, hg]
    · rintro ⟨hg, hx⟩
      refine ⟨hg, funext fun c => ?_⟩
      have e : σ (C.label v).1 = σ (C.label u).1 := by rw [hg]
      rw [e] at hx
      have := congrFun hx ((σ (C.label u).1).symm c)
      simpa using this

/-- **Theorem 35.1 with the couplings of (d) the same for every outer label.** Suppose that the
problem is not #P-hard, where the Hadamard factor has unit diagonal and order `m ≥ 2`, and let
`X` be an extremal pump. Then there is a separated chart of `X` (the coordinates `(g, p, s, k)`,
the signs and the data (a)–(c) of the display) whose couplings in (d) do not depend on the outer
label: `X = c ⊕_g I ⊗ Ising(κ_1, …, κ_e) ⊗ 1` with `0 < κ_t < 1`. -/
theorem separatedChart_sameCouplings (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    ∃ C : SeparatedChart P L X, ∀ g g' t, C.ρ g t = C.ρ g' t := by
  obtain ⟨C⟩ := separatedChartTheorem P L hdiag hord nh X hX
  have hh : 0 < C.h := by have := C.two_le_h; omega
  let g₀ : Fin C.h := ⟨0, hh⟩
  let p₀ : Fin C.s := ⟨0, C.s_pos⟩
  let a₀ : Fin C.h := ⟨0, hh⟩
  let row : Fin C.h → Fin L.order := fun g => C.label.symm (g, p₀, 0, a₀)
  have hXc : ClassActual P L X := ClassActualPump.classActual hX.1
  have nn : ∀ a b, 0 ≤ X a b := hX.1.1.1
  have hdpos : ∀ a, 0 < X a a := by
    intro a
    rw [C.pump_form]
    simp [C.scale_pos]
  have hprod : ∀ g (m : ℕ), ∏ c, (1 + C.ρ g c ^ (m + 1)) = ∏ c, (1 + C.ρ g₀ c ^ (m + 1)) := by
    intro g m
    have e := classActual_rowMoments_eq nh hXc nn hdpos (m + 1) (Nat.succ_pos m) (row g) (row g₀)
    rw [rowSum_pow_of_blockForm X C.label C.ρ C.scale C.pump_form,
      rowSum_pow_of_blockForm X C.label C.ρ C.scale C.pump_form] at e
    simp only [row, Equiv.apply_symm_apply] at e
    have hne : C.scale ^ (m + 1) * (C.h : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ C.scale_pos.ne') (by exact_mod_cast hh.ne')
    exact mul_left_cancel₀ hne e
  have hms : ∀ g, (Finset.univ : Finset (Fin C.e)).val.map (C.ρ g) =
      (Finset.univ : Finset (Fin C.e)).val.map (C.ρ g₀) := by
    intro g
    refine multiset_eq_of_prod_one_add_pow ?_ ?_ fun m => ?_
    · intro a ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ha
      exact ⟨C.ρ_pos g c, C.ρ_lt_one g c⟩
    · intro a ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ha
      exact ⟨C.ρ_pos g₀ c, C.ρ_lt_one g₀ c⟩
    · rw [Multiset.map_map, Multiset.map_map]
      exact hprod g m
  have hcard : ∀ g z, Fintype.card {c // C.ρ g₀ c = z} = Fintype.card {c // C.ρ g c = z} := by
    intro g z
    rw [← multiset_count_univ, ← multiset_count_univ, hms g]
  let σ : Fin C.h → Equiv.Perm (Fin C.e) := fun g =>
    Equiv.ofFiberEquiv (fun z => Fintype.equivOfCardEq (hcard g z))
  have hσ : ∀ g t, C.ρ g (σ g t) = C.ρ g₀ t := fun g t => Equiv.ofFiberEquiv_map _ t
  exact ⟨SeparatedChart.renumber C σ (C.ρ g₀) (C.ρ_pos g₀) (C.ρ_lt_one g₀) hσ, fun g g' t => rfl⟩

end SymPlGH.Paper.SameCouplings
