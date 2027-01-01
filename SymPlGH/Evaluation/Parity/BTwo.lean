module

public import SymPlGH.Evaluation.Parity.NetSteps
public import SymPlGH.Evaluation.Parity.TriangleCommute
public import SymPlGH.FiniteType.Powers
public import SymPlGH.Hardness.Ordinary.Normalize

/-!
# The binary `B₂` is an actual physical table, so FRT forces the basis test

See Section 16. For an
ordinary sheet whose lift has core diagonal one, the ring of four
bowties `Q, Q*, Q, Q*` closed at two marks `a`, `b` is a plane graph
with both marks on the outer face; its class value is `n⁷ B₂(a,b)`
(`n` the order of the core). Every inner vertex has degree a multiple
of the full period.

Under physical FRT every two-mark table has torsion ratios (parallel
powers have finitely many rays). `B₂` is entrywise positive with
`B₂(a,a) = 1`, so all its entries are `1`, and the mixed triangle
matrices commute (`TriangleData.commute_of_B2`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Evaluation.Parity.Channel
open scoped BigOperators Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Readout**: under physical FRT the class value of a realized
two-mark network has torsion ratios. -/
theorem ClassNet.torsion_of_frt {L : OrdinaryLift fun x y => ι (M x y)} {n0 n1 : ℕ}
    {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L [n0, n1] d g)
    (frt : OrdinaryFRT M) (v v' : ℕ → Fin L.order) (hv : g v ≠ 0) (hv' : g v' ≠ 0) :
    IsOfFinOrder (g v / g v') := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hmem : f ∈ ordinaryMarkedTensors M 2 := degTensors_mem_values hf
  have hfin := (ordinaryFRT_iff_distinct M).mp frt 2
  have htor : HasTorsionRatios f := by
    apply hasTorsionRatios_of_finite_powerRays
    apply hfin.subset
    rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, pow_mem_orderedBoundaryGraphValues_two _ hmem j, rfl⟩
  have hsurj : Function.Surjective L.rowClass := by
    intro a
    have : 0 < Fintype.card {x // L.rowClass x = a} := L.row_card a ▸ L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have hne : n0 ≠ n1 := by intro e; subst e; simp at hw
  let x : Fin 2 → Fin q := ![(hsurj (v n0)).choose, (hsurj (v n1)).choose]
  let x' : Fin 2 → Fin q := ![(hsurj (v' n0)).choose, (hsurj (v' n1)).choose]
  have ha : ∀ (y : Fin 2 → Fin q) (u : ℕ → Fin L.order), L.rowClass (y 0) = u n0 →
      L.rowClass (y 1) = u n1 → g (assign L [n0, n1] y) = g u := by
    intro y u h0 h1
    apply hl
    intro nm hnm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnm
    rcases hnm with h | h
    · rw [h]; exact (assign_get L hw y 0).trans h0
    · rw [h]; exact (assign_get L hw y 1).trans h1
  have e := hval x
  have e' := hval x'
  rw [ha x v (hsurj _).choose_spec (hsurj _).choose_spec] at e
  rw [ha x' v' (hsurj _).choose_spec (hsurj _).choose_spec] at e'
  have hph : ∀ y : Fin 2 → Fin q, IsOfFinOrder (∏ i, L.rowPhase (y i) ^ d (([n0, n1] : List ℕ).get i)) := by
    intro y
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨L.period, L.toPeriodicLift.period_pos, ?_⟩
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, L.toPeriodicLift.rowPhase_pow_period, one_pow]
  have hphne : ∀ y : Fin 2 → Fin q, (∏ i, L.rowPhase (y i) ^ d (([n0, n1] : List ℕ).get i)) ≠ 0 :=
    fun y => Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (L.rowPhase_ne_zero _)
  have hfx : f x ≠ 0 := by
    intro hz; rw [hz, map_zero] at e
    exact (mul_ne_zero (mul_ne_zero hκ (hphne x)) hv) e.symm
  have hfx' : f x' ≠ 0 := by
    intro hz; rw [hz, map_zero] at e'
    exact (mul_ne_zero (mul_ne_zero hκ (hphne x')) hv') e'.symm
  have h0 : IsOfFinOrder (f x / f x') := htor x x' hfx hfx'
  have hr : IsOfFinOrder (ι (f x) / ι (f x')) := by
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h0
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
    rw [← map_div₀, ← map_pow, hpow, map_one]
  have hinv : ∀ z : ℂ, IsOfFinOrder z → IsOfFinOrder z⁻¹ := by
    intro z hz
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [inv_pow, hpow, inv_one]⟩
  have key : g v / g v' = (ι (f x) / ι (f x')) *
      ((∏ i, L.rowPhase (x' i) ^ d (([n0, n1] : List ℕ).get i)) *
        (∏ i, L.rowPhase (x i) ^ d (([n0, n1] : List ℕ).get i))⁻¹) := by
    rw [e, e']
    field_simp [hphne x, hphne x', hκ, hv']
    rw [mul_comm]
    exact (div_self (mul_ne_zero (hphne x') (hphne x))).symm
  rw [key]
  exact IsOfFinOrder.mul hr (IsOfFinOrder.mul (hph x') (hinv _ (hph x)))

end SymPlGH.Evaluation.Parity
