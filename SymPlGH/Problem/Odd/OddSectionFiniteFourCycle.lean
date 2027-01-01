module

public import SymPlGH.Problem.CharacterFourCycleAutocorrelation
public import SymPlGH.Problem.Odd.OddSectionTwoPrimaryPhase

/-!
# The support and two-primary phase of an odd section

Series powers of the indicator four-cycle force each translation
of the support to meet it in either the whole support or the
empty set. The actual field four-cycle then reads the phase on
those same coset coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

private def cosetEquiv (S : Finset G) (base : G) (H : Subgroup G)
    (coset : ∀ a, a ∈ S ↔ base⁻¹ * a ∈ H) : H ≃ S where
  toFun h := ⟨base * h.val,(coset _).mpr (by simpa only [inv_mul_cancel_left] using h.property)⟩
  invFun a := ⟨base⁻¹ * a.val,(coset _).mp a.property⟩
  left_inv h := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv a := Subtype.ext (mul_inv_cancel_left _ _)

omit [DecidableEq G] in
/-- A function supported on a coset of an odd-order subgroup, with `2^power`-th roots of unity as
    values and all nonzero autocorrelations of equal modulus, is constant on the coset. -/
theorem twoPrimaryPhase_eq_of_saturatedAutocorrelation
    (S : Finset G) (base : G) (H : Subgroup G)
    [Fintype H] (odd : Odd (Fintype.card H)) (coset : ∀ a, a ∈ S ↔ base⁻¹ * a ∈ H)
    (power : ℕ) (w : G → ℂ) (roots : ∀ a ∈ S, w a ^ (2^power : ℕ) = 1)
    (outside : ∀ a, a ∉ S → w a = 0)
    (equalNorm : ∀ {h j}, fieldAutocorrelation w h ≠ 0 → fieldAutocorrelation w j ≠ 0 →
      ‖fieldAutocorrelation w h‖ = ‖fieldAutocorrelation w j‖) :
    ∀ a b, a ∈ S → b ∈ S → w a = w b := by
  let label := cosetEquiv S base H coset
  have labelMem (h : H) : base*h.val ∈ S := (label h).property
  have read (h : H) : fieldAutocorrelation w h.val =
      ∑ a : H, w (base*a.val) * star (w (base*(a*h).val)) := by
    let term (x : G) := w x * star (w (x*h.val))
    calc
      _ = ∑ x ∈ S, term x := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun a _ miss => by simp [term,outside a miss])
      _ = ∑ x : S, term x.val :=
        Finset.sum_subtype S (fun _ => Iff.rfl) _
      _ = _ := by
        rw [← Equiv.sum_comp label (fun x : S => term x.val)]
        simp only [label,cosetEquiv,Equiv.coe_fn_mk,term,Subgroup.coe_mul,mul_assoc]
  have first : fieldAutocorrelation w 1 = (Fintype.card H : ℂ) := by
    change fieldAutocorrelation w (1 : H).val = _
    rw [read]
    simp only [mul_one]
    have unit (a : H) : w (base*a.val) * star (w (base*a.val)) = 1 := by
      have normOne := Complex.norm_eq_one_of_pow_eq_one (roots _ (labelMem a)) (pow_ne_zero _ (by decide : 2 ≠ 0))
      rw [Complex.star_def,Complex.mul_conj',normOne]
      norm_num
    simp only [unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have firstLive : fieldAutocorrelation w 1 ≠ 0 := first.symm ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have saturated (h : H) (live : (∑ a : H, w (base*a.val) * star (w (base*(a*h).val))) ≠ 0) :
      ‖∑ a : H, w (base*a.val) * star (w (base*(a*h).val))‖ = Fintype.card H := by
    have current : fieldAutocorrelation w h.val ≠ 0 := (read h).symm ▸ live
    have same := equalNorm current firstLive
    rwa [read h,first,Complex.norm_natCast] at same
  intro a b ha hb
  exact twoPrimaryPhase_eq_on_oddCoset H odd base power w (fun h => roots _ (labelMem h))
    saturated a b ((coset a).mp ha) ((coset b).mp hb)

/-- On an odd support coset, finite series rays of the field's
four-cycle force its two-primary phase to be constant. -/
theorem twoPrimaryPhase_eq_of_finite_fourCycle_on_coset (χ : G → G →* ℂˣ)
    (hadamard : (characterColumns χ).IsHadamard) (S : Finset G) (base : G) (H : Subgroup G)
    [Fintype H] (odd : Odd (Fintype.card H)) (coset : ∀ a, a ∈ S ↔ base⁻¹ * a ∈ H)
    (power : ℕ) (w : G → ℂ) (roots : ∀ a ∈ S, w a ^ (2^power : ℕ) = 1)
    (outside : ∀ a, a ∉ S → w a = 0)
    (finite : (projectiveRay ℂ '' Set.range (fun n : ℕ => characterFourCycle χ w ^ (n+1))).Finite) :
    ∀ a b, a ∈ S → b ∈ S → w a = w b :=
  twoPrimaryPhase_eq_of_saturatedAutocorrelation S base H odd coset power w roots outside
    (fun first second => fieldAutocorrelation_norm_of_finite_fourCycle χ hadamard w finite first second)

end SymPlGH.TwoSorted
