module

public import SymPlGH.Hardness.Ordinary.MomentThetaValue
public import SymPlGH.Hardness.Ordinary.MomentTheta

/-!
# The theta lines of the moment form (Lemma 37.4)

Lemma 37.4: the Schur powers of `E` on
these two cables use the two equality trees and the `F/O` crossing, so by
Lemma 37.4 its positive values are one number.

* `thetaNorm`: the theta network divided by its constant, the approximable
  four-mark tensor whose value at `(m₁, t₁, m₃, t₃)` is the theta value of the
  cables of `(m₁, t₁)` and `(m₃, t₃)` (`thetaNorm_eq`, `thetaNorm_approxEven`);
* `compressF_thetaNorm`: its `F`-reading at four slots `F, O, F, O` is
  `(h 2^e)^4` times the theta value;
* `thetaLines_of`: the theta lines, from the residual finite type through
  `schurRays_of_cableMember`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open Residual
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- The theta network divided by its constant. -/
def thetaNorm (n : ℕ) (x : Fin 4 → Fin L.order) : ℂ := (thetaConst C)⁻¹ * thetaNet C n x

/-- The theta norm at four colours is the theta value of their two cables. -/
theorem thetaNorm_eq (n : ℕ) (x : Fin 4 → Fin L.order) :
    thetaNorm C n x = thetaValue C n (cableOf C (x 0) (x 1)) (cableOf C (x 2) (x 3)) := by
  rw [thetaNorm, thetaNet_eq, ← mul_assoc, inv_mul_cancel₀ (thetaConst_ne_zero C), one_mul]

/-- For a non-hard presentation, an extremal pump and unit diagonal, the theta norm is even
    approximable. -/
theorem thetaNorm_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) : thetaNorm C n ∈ ApproxEven P L 4 :=
  ApproxEven.smul (thetaNet_approxEven C nh hX hdiag n) _

/-- **The `F`-reading of the normalized theta network.** -/
theorem compressF_thetaNorm (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (r : Fin C.s)
    (i' : Fin C.h) (p' : Fin C.s) (k' : Fin C.h) (r' : Fin C.s) :
    compressF C (thetaNorm C n) [(i, p), (k, r), (i', p'), (k', r')] =
      (((C.h * 2 ^ C.e : ℕ) : ℂ)) ^ 4 * thetaValue C n (i, p, k) (i', p', k') := by
  unfold compressF
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, ↓reduceDIte]
  set l : List (Fin C.h × Fin C.s) := [(i, p), (k, r), (i', p'), (k', r')]
  set f : Fin 4 → Fin L.order → ℂ := fun j w =>
    if fClass C w = l.get (Fin.cast (by simp [l]) j) then 1 else 0 with hf
  have term : ∀ u : Fin 4 → Fin L.order, (∏ j, f j (u j)) * thetaNorm C n u =
      (∏ j, f j (u j)) * thetaValue C n (i, p, k) (i', p', k') := by
    intro u
    by_cases hall : ∀ j, fClass C (u j) = l.get (Fin.cast (by simp [l]) j)
    · have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      simp only [l, fClass, Prod.ext_iff] at h0 h1 h2 h3
      rw [thetaNorm_eq]
      unfold cableOf
      congr 2
      · exact Prod.ext h0.1 (Prod.ext h0.2 h1.1)
      · exact Prod.ext h2.1 (Prod.ext h2.2 h3.1)
    · obtain ⟨j, hj⟩ := not_forall.mp hall
      have : ∏ j, f j (u j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right_of_eq_false _ _ (eq_false hj))
      rw [this, zero_mul, zero_mul]
  have hsum : ∑ u : Fin 4 → Fin L.order, ∏ j, f j (u j) = (((C.h * 2 ^ C.e : ℕ) : ℂ)) ^ 4 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    have : ∀ j, ∑ w, f j w = ((C.h * 2 ^ C.e : ℕ) : ℂ) := by
      intro j
      simp only [hf]
      rw [Finset.sum_boole, card_fClass_fibre]
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc _ = ∑ u : Fin 4 → Fin L.order, (∏ j, f j (u j)) * thetaNorm C n u := rfl
    _ = ∑ u : Fin 4 → Fin L.order, (∏ j, f j (u j)) * thetaValue C n (i, p, k) (i', p', k') :=
        Finset.sum_congr rfl fun u _ => term u
    _ = _ := by rw [← Finset.sum_mul, hsum]

/-- The theta value lies in a conjugation-closed field containing the hidden
characters, the gauged moments and the Ising parameters. -/
theorem thetaValue_mem_range {K : Type} [Field K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z)) (n : ℕ)
    (hU : ∀ i a k, C.U i a k ∈ Set.range ι)
    (hfield : ∀ i p x a, field C n i p x a ∈ Set.range ι)
    (hρ : ∀ i c, ((C.ρ i c : ℝ) : ℂ) ∈ Set.range ι) (α β : Cable C) :
    thetaValue C n α β ∈ Set.range ι := by
  have hconj : ∀ z, z ∈ ι.fieldRange → conj z ∈ ι.fieldRange := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := conjι z
    exact ⟨z', hz'⟩
  have hcab : ∀ (b : Cable C) x, cab C n b x ∈ ι.fieldRange := by
    intro b x
    unfold cab reader
    refine ι.fieldRange.mul_mem (ι.fieldRange.inv_mem (natCast_mem ι.fieldRange _))
      (ι.fieldRange.sum_mem fun a _ => ι.fieldRange.mul_mem (hconj _ ?_) ?_)
    · obtain ⟨z, hz⟩ := hU b.1 a b.2.2
      exact ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := hfield b.1 b.2.1 x a
      exact ⟨z, hz⟩
  have hising : ∀ (i : Fin C.h) x y, ((ising (C.ρ i) x y : ℝ) : ℂ) ∈ ι.fieldRange := by
    intro i x y
    unfold ising
    push_cast
    refine ι.fieldRange.prod_mem fun c _ => ?_
    split_ifs
    · exact ι.fieldRange.one_mem
    · obtain ⟨z, hz⟩ := hρ i c
      exact ⟨z, hz⟩
  have h : thetaValue C n α β ∈ ι.fieldRange := by
    unfold thetaValue
    split_ifs
    · unfold isingForm
      refine ι.fieldRange.sum_mem fun x _ => ι.fieldRange.sum_mem fun y _ =>
        ι.fieldRange.mul_mem (ι.fieldRange.mul_mem (hconj _ ?_) (hising _ x y)) ?_
      · exact ι.fieldRange.mul_mem (hcab α x) (hconj _ (hcab β x))
      · exact ι.fieldRange.mul_mem (hcab α y) (hconj _ (hcab β y))
    · exact ι.fieldRange.zero_mem
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz⟩

/-- **The theta lines** (Lemma 37.4) at a number field containing the hidden
characters, the gauged moments and the Ising parameters, from the no-pump
and torsion conditions of the residual calculus and the mixed crossing of
an `F`-wire with an `O`-wire in the residual calculus. -/
theorem thetaLines_of (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι)
    {κ : ℂ} (hκ : κ ≠ 0) {χ : List (Fin C.h × Fin C.s) → ℂ} (hχ : χ ∈ (residualCalculus C ι).mem 4)
    (cross : ∀ a b c d : Fin C.h × Fin C.s, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
    (n : ℕ) (hU : ∀ i a k, C.U i a k ∈ Set.range ι)
    (hfield : ∀ i p x a, field C n i p x a ∈ Set.range ι)
    (hρ : ∀ i c, ((C.ρ i c : ℝ) : ℂ) ∈ Set.range ι) : ThetaLines C n := by
  have hΘ := thetaNorm_approxEven C nh hX hdiag n
  have hΘι : ∀ x, thetaNorm C n x ∈ Set.range ι := fun x => by
    rw [thetaNorm_eq]
    exact thetaValue_mem_range C ι conjι n hU hfield hρ _ _
  have hκf : (((C.h * 2 ^ C.e : ℕ) : ℂ)) ^ 4 ≠ 0 := by
    have : 0 < C.h := by have := C.two_le_h; omega
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mul_pos this (Nat.two_pow_pos _)).ne')
  exact schurRays_of_cableMember C ι conjι noPump torsion hκ hχ cross
    (f := compressF C (thetaNorm C n)) (PlaneGen.gen ⟨_, ⟨hΘ, hΘι⟩, rfl⟩) hκf
    (v := fun ab => thetaValue C n ab.1 ab.2)
    (fun i p k r i' p' k' r' => compressF_thetaNorm C n i p k r i' p' k' r')

end SymPlGH.Hardness.Ordinary.Moments
