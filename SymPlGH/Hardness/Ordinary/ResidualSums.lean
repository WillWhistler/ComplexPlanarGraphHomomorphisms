module

public import SymPlGH.Hardness.Ordinary.ResidualCrossing

/-!
# Sums over slots, sub-calculi and torsion from finite rays

Sections 38 and 36 (torsion ratios of tables and of
their partial sums).

* `sumLast_mem`, `sumFirst_mem`, `sumAll_mem`: with the constant unary `1` a
  member, summing a slot of a member, or all its slots, gives a member;
* `planeGen_le_of_mem`: the plane closure of members of a plane calculus lies
  in it;
* `hasTorsionRatios_of_schurRays`: finitely many rays of the pointwise powers
  give torsion ratios.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open SymPlGH.FiniteType SymPlGH
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [Fintype A] (P : PlaneCalculus A)

/-- **Summing the last slot** against the constant unary. -/
theorem sumLast_mem {u : List A → ℂ} (hu : u ∈ P.mem 1) (one : ∀ x, u [x] = 1) {m : ℕ}
    {f : List A → ℂ} (hf : f ∈ P.mem (m + 1)) : (fun l => ∑ z, f (l ++ [z])) ∈ P.mem m := by
  have j := P.juxt hf hu
  have c := P.contract (m := m) (k := 0) (P.mem_cast j (by omega : m + 1 + 1 = m + 2 + 0))
  refine P.congr c fun l hl => Finset.sum_congr rfl fun z _ => ?_
  have e : (l.take m ++ z :: z :: l.drop m) = (l ++ [z]) ++ [z] := by
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp
  rw [e, List.take_left' (by simp [hl]), List.drop_left' (by simp [hl]), one, mul_one]

/-- **The plane closure of members** of a plane calculus lies in it. -/
theorem planeGen_le_of_mem (Gen : ℕ → Set (List A → ℂ)) (h : ∀ n, ∀ g ∈ Gen n, g ∈ P.mem n) :
    ∀ {n : ℕ} {f : List A → ℂ}, PlaneGen Gen n f → f ∈ P.mem n := by
  intro n f hf
  induction hf with
  | gen hg => exact h _ _ hg
  | congr _ e ih => exact P.congr ih e
  | juxt _ _ ihf ihg => exact P.juxt ihf ihg
  | contract _ ih => exact P.contract ih
  | rotate _ ih => exact P.rotate ih
  | mirror _ ih => exact P.mirror ih
  | equality => exact P.equality

/-- **Torsion ratios from finitely many rays** of the pointwise powers. -/
theorem hasTorsionRatios_of_schurRays {ι : Type} (v : ι → ℂ)
    (h : (projectiveRay ℂ '' Set.range (fun N : ℕ => fun b => v b ^ (N + 1))).Finite) :
    HasTorsionRatios v := by
  intro i j hi hj
  obtain ⟨N1, N2, hlt, heq⟩ : ∃ N1 N2 : ℕ, N1 < N2 ∧
      projectiveRay ℂ (fun b => v b ^ (N1 + 1)) = projectiveRay ℂ (fun b => v b ^ (N2 + 1)) := by
    obtain ⟨a, b, hab, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (t := projectiveRay ℂ '' Set.range (fun N : ℕ => fun b => v b ^ (N + 1)))
      (f := fun N : ℕ => projectiveRay ℂ (fun b => v b ^ (N + 1))) (fun N => ⟨_, ⟨N, rfl⟩, rfl⟩) h
    exact ⟨a, b, hab, e⟩
  have hmem : (fun b => v b ^ (N2 + 1)) ∈ projectiveRay ℂ (fun b => v b ^ (N1 + 1)) := by
    rw [heq]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have key : ∀ x, v x ≠ 0 → c = v x ^ (N2 - N1) := by
    intro x hx
    have := congrFun hc x
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have e : v x ^ (N2 + 1) = v x ^ (N2 - N1) * v x ^ (N1 + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e] at this
    exact mul_right_cancel₀ (pow_ne_zero _ hx) this
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N2 - N1, by omega, ?_⟩
  rw [div_pow, ← key i hi, ← key j hj, div_self]
  intro hc0
  have := key i hi
  rw [hc0] at this
  exact pow_ne_zero _ hi this.symm

end SymPlGH.Hardness.Ordinary.Residual
