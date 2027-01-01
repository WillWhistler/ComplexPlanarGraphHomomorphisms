module

public import SymPlGH.Evaluation.Odd.Phase.CornerCoords

/-!
# The tables of Step 4 from coordinates of the corner

See Section 15.

`stepFourTables_of_corner`: the tables of Step 4 are correct for a target value when they are read from
coordinates `(Φ, Ψ)` of the corner (`CornerCoords`) and the following hold.
* The members `a_j` are corner states; the rows are `Φ a_j`, the checking entries `chk(ω′ a_j)` for three
  checking functionals `chkx`, `chky`, `chkxy`.
* The two cut densities `D P D`, `D Q D` and the cut product `Z = D P Q D` lie in the span of the members
  over the record field, and `Z` is a corner state.
* The checking entries of the cut densities are `μ_P |(ψ_P)_x|²` and `μ_Q |(ψ_Q)_y|²`, and that of `Z` is
  `μ_P μ_Q (ψ_P)_x conj(ψ_Q^* ψ_P) conj((ψ_Q)_y)` (the rank-one formula with `ω(D)` fixing `e_x`, `e_y`).
* The chart of `Z` is `∑_α c_α M_α` (identities and the definition of `M_0`).
* When `c` and the overlap are nonzero, every combination of the members whose chart is a block combination
  `∑_α t_α M_α` has `t` a multiple of `c` (the trace comparison on `e` of Step 4).
* `c = 0` when the overlap vanishes, the two scales are nonzero when `c` is, and `∑_α conj(c_α) w_α` is
  the target.

The scale `κ` is then fixed to `1` by the checking entry of `Z`, read through `Ψ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH.Statement
open Solve
open scoped BigOperators

variable {K : Type} [Field K] {d : ℕ} {P : Presentation d} {ι : K →+* P.K}
  {Mod : Type} [AddCommGroup Mod] [Module K Mod] {Tgt : Type} [AddCommGroup Tgt] [Module P.K Tgt]

/-- **The tables of Step 4 read from coordinates of the corner are correct** (Section 15). -/
theorem stepFourTables_of_corner (conj : P.K →+* P.K) {corner : Mod → Prop} {omega' : Mod →ₛₗ[ι] Tgt}
    (C : CornerCoords ι corner omega') {J : ℕ} (a : Fin J → Mod) (ha : ∀ j, corner (a j))
    (chkx chky chkxy : Tgt →ₗ[P.K] P.K) (Pst Qst Zst : Mod) (hZc : corner Zst)
    (hPs : Pst ∈ Submodule.span K (Set.range a)) (hQs : Qst ∈ Submodule.span K (Set.range a))
    (hZs : Zst ∈ Submodule.span K (Set.range a))
    {a' : ℕ} (M : Fin (a' + 1) → Fin C.E → P.K) (c w : Fin (a' + 1) → P.K)
    (ψP ψQ ov μP μQ target : P.K) (hψP : ψP ≠ 0) (hψQ : ψQ ≠ 0)
    (hμ : c ≠ 0 → μP ≠ 0 ∧ μQ ≠ 0)
    (hP : chkx (omega' Pst) = μP * (ψP * conj ψP))
    (hQ : chky (omega' Qst) = μQ * (ψQ * conj ψQ))
    (hZ : C.Φ Zst = ∑ β, c β • M β)
    (hZxy : chkxy (omega' Zst) = μP * μQ * ψP * conj ov * conj ψQ)
    (hblock : c ≠ 0 → ov ≠ 0 → ∀ (z : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      ∑ j, z j • C.Φ (a j) = ∑ β, t β • M β → ∃ κ : P.K, t = κ • c)
    (h0 : ov = 0 → c = 0) (he : ∑ α, conj (c α) * w α = target) :
    StepFourTables P conj a' w
      (tablesOf P (fun j => C.Φ (a j)) M (C.Φ Pst) (C.Φ Qst) (fun j => chkx (omega' (a j)))
        (fun j => chky (omega' (a j))) (fun j => chkxy (omega' (a j))) ψP ψQ ov) target := by
  classical
  -- the checking entry of a combination of members is read through `Ψ`
  have hread : ∀ z : Fin J → P.K,
      ∑ j, chkxy (omega' (a j)) * z j = chkxy (C.Ψ (∑ j, z j • C.Φ (a j))) := by
    intro z
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [C.read _ (ha j), mul_comm]
  refine ⟨J, C.E, fun j => C.Φ (a j), M, C.Φ Pst, C.Φ Qst, _, _, _, ψP, ψQ, ov, c, μP, μQ, rfl, hψP, hψQ,
    fun q hq => ⟨C.transfer a ha chkx q hq, C.transfer a ha chky q hq⟩, ?_, ?_, ?_, ?_, h0, ?_, he⟩
  · obtain ⟨p, hp, hpB⟩ := C.solution_of_mem_span a chkx Pst hPs
    exact ⟨p, hp, hpB.trans hP⟩
  · obtain ⟨p, hp, hpB⟩ := C.solution_of_mem_span a chky Qst hQs
    exact ⟨p, hp, hpB.trans hQ⟩
  · intro _ _ _
    obtain ⟨p, hp, hpB⟩ := C.solution_of_mem_span a chkxy Zst hZs
    refine ⟨p, fun e => (hp e).trans ?_, hpB.trans hZxy⟩
    rw [hZ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · intro hμP hμQ hov z t hz hzB
    have hvec : ∑ j, z j • C.Φ (a j) = ∑ β, t β • M β := by
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hz e]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hE : μP * μQ * ψP * conj ov * conj ψQ ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hμP hμQ) hψP) ?_) ?_
      · exact (map_ne_zero conj).mpr hov
      · exact (map_ne_zero conj).mpr hψQ
    have hc : c ≠ 0 := by
      intro hc0
      apply hE
      rw [← hZxy, ← C.read _ hZc, hZ, hc0]
      simp
    obtain ⟨κ, rfl⟩ := hblock hc hov z t hvec
    have hsum : chkxy (C.Ψ (∑ β, (κ • c) β • M β)) = κ * (μP * μQ * ψP * conj ov * conj ψQ) := by
      have hκZ : ∑ β, (κ • c) β • M β = κ • C.Φ Zst := by
        rw [hZ, Finset.smul_sum]
        exact Finset.sum_congr rfl fun β _ => by rw [Pi.smul_apply, smul_smul, smul_eq_mul]
      rw [hκZ, map_smul, map_smul, C.read _ hZc, hZxy, smul_eq_mul]
    have hκ : κ * (μP * μQ * ψP * conj ov * conj ψQ) = μP * μQ * ψP * conj ov * conj ψQ := by
      rw [← hsum, ← hvec, ← hread, hzB]
    have h1 : κ = 1 := by
      have := mul_right_cancel₀ hE (hκ.trans (one_mul _).symm)
      exact this
    rw [h1, one_smul]
  · intro h
    by_contra hc
    obtain ⟨hμP, hμQ⟩ := hμ hc
    rcases h with h | h
    · exact hμP h
    · exact hμQ h

end SymPlGH.Evaluation.Odd.Phase
