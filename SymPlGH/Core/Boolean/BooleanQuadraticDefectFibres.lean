module

public import SymPlGH.Core.Boolean.BooleanModFourDefectLinearChoice
public import SymPlGH.Core.Boolean.BooleanTwoBitSignDefect

/-!
# Signed quadratic readouts at one free coordinate

The two first-coordinate sections of one Boolean quadratic have a
common polar form. Flipping the all-ones point changes just the
second section. A single linear sign twist on the other coordinates
produces two nonzero readouts of distinct magnitudes.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical

private def zeroConsLinear (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp
  map_smul' a x := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change 0 = a * 0
    simp

private theorem cons_eq_add_zeroCons {n : ℕ} (x : Fin n → ZMod 2) :
    Fin.cons 1 x = Fin.cons 1 (0 : Fin n → ZMod 2) + zeroConsLinear n x := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [zeroConsLinear]

private theorem booleanSign_int_cast (a : ZMod 2) :
    (booleanSign (K := ℤ) a : ℂ) = booleanSign a := by simp [booleanSign]

private theorem booleanSign_norm_complex (a : ZMod 2) :
    ‖booleanSign (K := ℂ) a‖ = 1 := by
  by_cases zero : a = 0 <;> simp [booleanSign, zero]

private theorem booleanTwoBitSignReadout_sum (f : (Fin 2 → ZMod 2) → ZMod 2)
    (w0 w1 : ZMod 2) :
    (∑ x : Fin 2 → ZMod 2, booleanSign (K := ℂ) (f x + ∑ i, (![w0,w1] : Fin 2 → ZMod 2) i * x i)) =
      (booleanTwoBitSignReadout (f ![0,0]) (f ![1,0]) (f ![0,1]) (f ![1,1]) w0 w1 : ℂ) := by
  let e := finTwoArrowEquiv (ZMod 2)
  have reindex (g : (Fin 2 → ZMod 2) → ℂ) :
      (∑ x, g x) = ∑ pair : ZMod 2 × ZMod 2, g ![pair.1,pair.2] := by
    apply Fintype.sum_equiv e
    intro x
    congr 1
    funext i
    fin_cases i <;> rfl
  have sumBit (g : ZMod 2 → ℂ) : (∑ b, g b) = g 0 + g 1 := by
    have all : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [all, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [reindex, Fintype.sum_prod_type, sumBit, sumBit, sumBit]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    mul_one, add_zero, zero_add, booleanTwoBitSignReadout, Int.cast_add, booleanSign_int_cast]
  simp only [add_assoc, add_left_comm, add_comm]

private theorem booleanQuad_twoBit_cross {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : BilinForm (ZMod 2) V} (q : BooleanQuadraticRefinement B) (a u v : V) :
    q a + q (a + u) + q (a + v) + q (a + (u + v)) = B u v := by
  rw [q.polar a u, q.polar a v, q.polar a (u + v), q.polar u v, map_add]
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  calc
    _ = B u v + ((q a + q a) + (q a + q a) + (q u + q u) +
        (q v + q v) + (B a u + B a u) + (B a v + B a v)) := by ac_rfl
    _ = _ := by simp only [twice, add_zero]

/-- Two free tail bits are sufficient for the signed-defect
distinction. The selected weights occur on the tail alone. -/
private theorem exists_twoBitDefect_fibre_readouts
    {B : BilinForm (ZMod 2) (Fin 3 → ZMod 2)}
    (phase : BooleanQuadraticRefinement B) :
    ∃ weights : Fin 2 → ZMod 2,
      let first := ∑ x : Fin 2 → ZMod 2, booleanSign (K := ℂ) (phase (Fin.cons 0 x) + ∑ i, weights i * x i)
      let last := ∑ x : Fin 2 → ZMod 2, booleanSign (K := ℂ)
        (phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) + ∑ i, weights i * x i)
      first ≠ 0 ∧ last ≠ 0 ∧ ‖last‖ ≠ ‖first‖ := by
  let q₀ := fun x : Fin 2 → ZMod 2 => phase (Fin.cons 0 x)
  let q₁ := fun x : Fin 2 → ZMod 2 => phase (Fin.cons 1 x)
  let u : Fin 3 → ZMod 2 := ![0,1,0]
  let v : Fin 3 → ZMod 2 := ![0,0,1]
  have tableCross (b : ZMod 2) :
      phase (Fin.cons b ![0,0]) + phase (Fin.cons b ![1,0]) +
        phase (Fin.cons b ![0,1]) + phase (Fin.cons b ![1,1]) = B u v := by
    have corner (x y : ZMod 2) :
        (Fin.cons b ![x,y] : Fin 3 → ZMod 2) = Fin.cons b (0 : Fin 2 → ZMod 2) + x • u + y • v := by
      funext i
      fin_cases i <;> simp [u, v] <;> rfl
    rw [corner, corner, corner, corner]
    simpa only [one_smul, zero_smul, add_zero, add_assoc (Fin.cons b (0 : Fin 2 → ZMod 2)) u v]
      using booleanQuad_twoBit_cross phase (Fin.cons b (0 : Fin 2 → ZMod 2)) u v
  have common : q₀ ![0,0] + q₀ ![1,0] + q₀ ![0,1] + q₀ ![1,1] =
      q₁ ![0,0] + q₁ ![1,0] + q₁ ![0,1] + q₁ ![1,1] :=
    (tableCross 0).trans (tableCross 1).symm
  obtain ⟨w0, w1, first, last, distinct⟩ := booleanTwoBitSignDefect_readouts
    (q₀ ![0,0]) (q₀ ![1,0]) (q₀ ![0,1]) (q₀ ![1,1])
    (q₁ ![0,0]) (q₁ ![1,0]) (q₁ ![0,1]) (q₁ ![1,1]) common
  let defect := fun x => q₁ x + (if x = fun _ => 1 then 1 else 0)
  have d00 : defect ![0,0] = q₁ ![0,0] := by
    have diff : (![0,0] : Fin 2 → ZMod 2) ≠ fun _ => 1 := by decide
    simp [defect, diff]
  have d10 : defect ![1,0] = q₁ ![1,0] := by
    have diff : (![1,0] : Fin 2 → ZMod 2) ≠ fun _ => 1 := by decide
    simp [defect, diff]
  have d01 : defect ![0,1] = q₁ ![0,1] := by
    have diff : (![0,1] : Fin 2 → ZMod 2) ≠ fun _ => 1 := by decide
    simp [defect, diff]
  have d11 : defect ![1,1] = q₁ ![1,1] + 1 := by
    have full : (![1,1] : Fin 2 → ZMod 2) = fun _ => 1 := by decide
    simp [defect, full]
  refine ⟨![w0,w1], ?_⟩
  dsimp only
  change (∑ x, booleanSign (K := ℂ) (q₀ x + ∑ i, (![w0,w1] : Fin 2 → ZMod 2) i * x i)) ≠ 0 ∧
    (∑ x, booleanSign (K := ℂ) (defect x + ∑ i, (![w0,w1] : Fin 2 → ZMod 2) i * x i)) ≠ 0 ∧ _
  rw [booleanTwoBitSignReadout_sum q₀, booleanTwoBitSignReadout_sum defect, d00, d10, d01, d11]
  rw [Complex.norm_intCast, Complex.norm_intCast]
  exact ⟨by exact_mod_cast first, by exact_mod_cast last, by exact_mod_cast Ne.symm distinct⟩

private theorem exists_largeDefect_fibre_readouts
    {n : ℕ} (large : 3 ≤ n) {B : BilinForm (ZMod 2) (Fin (n + 1) → ZMod 2)}
    (phase : BooleanQuadraticRefinement B) :
    ∃ weights : Fin n → ZMod 2,
      let first := ∑ x : Fin n → ZMod 2, booleanSign (K := ℂ) (phase (Fin.cons 0 x) + ∑ i, weights i * x i)
      let last := ∑ x : Fin n → ZMod 2, booleanSign (K := ℂ)
        (phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) + ∑ i, weights i * x i)
      first ≠ 0 ∧ last ≠ 0 ∧ ‖last‖ ≠ ‖first‖ := by
  let incl := zeroConsLinear n
  let point : Fin (n + 1) → ZMod 2 := Fin.cons 1 0
  let C := B.comp incl incl
  let q₀ : (Fin n → ZMod 2) → ZMod 2 := fun x => phase (incl x)
  let q₁ : (Fin n → ZMod 2) → ZMod 2 := fun x => phase (incl x) + B point (incl x)
  have shift (x : Fin n → ZMod 2) : phase (Fin.cons 1 x) = phase point + q₁ x := by
    rw [cons_eq_add_zeroCons, phase.polar]
    change phase point + phase (incl x) + B point (incl x) = _
    exact add_assoc _ _ _
  let Q₀ : BooleanModFourQuadratic C := {
    toFun := fun x => evenLift (q₀ x)
    polar := by
      intro x y
      simp only [q₀, map_add, phase.polar, evenLift_add]
      rfl }
  let Q₁ : BooleanModFourQuadratic C := {
    toFun := fun x => evenLift (q₁ x)
    polar := by
      intro x y
      change evenLift (phase (incl (x + y)) + B point (incl (x + y))) =
        evenLift (phase (incl x) + B point (incl x)) +
        evenLift (phase (incl y) + B point (incl y)) + evenLift (B (incl x) (incl y))
      rw [map_add incl, phase.polar, map_add (B point)]
      simp only [evenLift_add]
      ring }
  let top : Fin n → ZMod 2 := fun _ => 1
  let delta := fun w : Fin n → ZMod 2 =>
    -2 * booleanSign (K := ℤ) (q₁ top + ∑ i, w i * top i)
  have deltaCases (w : Fin n → ZMod 2) : delta w = 2 ∨ delta w = -2 := by
    by_cases h : q₁ top + ∑ i, w i * top i = 0 <;> simp [delta, booleanSign, h]
  obtain ⟨weights, nz₀, nz₁, unequal⟩ :=
    BooleanModFourQuadratic.exists_linear_onePointDefect_readouts large Q₀ Q₁ q₀ q₁
      (fun _ => rfl) (fun _ => rfl) delta deltaCases
  let lin := affineCoefficientLinear weights
  have phaseTwist (Q : BooleanModFourQuadratic C) (q : (Fin n → ZMod 2) → ZMod 2)
      (signed : ∀ x, Q x = evenLift (q x)) (x : Fin n → ZMod 2) :
      fourthPhase Complex.I ((Q.addEvenLinear lin) x) = booleanSign (K := ℂ) (q x + lin x) := by
    rw [BooleanModFourQuadratic.addEvenLinear_apply, signed, ← evenLift_add,
      fourthPhase_evenLift _ Complex.I_sq]
  simp only [show affineCoefficientLinear weights = lin by rfl, phaseTwist Q₀ q₀ (fun _ => rfl),
    phaseTwist Q₁ q₁ (fun _ => rfl)] at nz₀ nz₁ unequal
  have changed (x : Fin n → ZMod 2) :
      booleanSign (K := ℂ) (q₁ x + (if x = top then 1 else 0) + lin x) =
        booleanSign (q₁ x + lin x) + (if x = top then (delta weights : ℂ) else 0) := by
    by_cases equal : x = top
    · subst x
      rw [ite_eq_left rfl, ite_eq_left rfl, show q₁ top + 1 + lin top = q₁ top + lin top + 1 by ac_rfl,
        booleanSign_add]
      simp [delta, booleanSign, lin, affineCoefficientLinear]
      split_ifs <;> norm_num
    · simp [equal]
  have second :
      (∑ x : Fin n → ZMod 2, booleanSign (K := ℂ)
        (phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) + lin x)) =
      booleanSign (phase point) * ((∑ x : Fin n → ZMod 2, booleanSign (K := ℂ) (q₁ x + lin x)) +
        (delta weights : ℂ)) := by
    calc
      _ = ∑ x : Fin n → ZMod 2, booleanSign (phase point) *
          (booleanSign (q₁ x + lin x) + (if x = top then (delta weights : ℂ) else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        change booleanSign (K := ℂ) (phase (Fin.cons 1 x) +
          (if x = top then 1 else 0) + lin x) = _
        rw [shift, add_assoc (phase point), add_assoc (phase point),
          booleanSign_add (phase point), changed]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp
  have signNZ : booleanSign (K := ℂ) (phase point) ≠ 0 := by
    by_cases zero : phase point = 0 <;> simp [booleanSign, zero]
  refine ⟨weights, ?_⟩
  change (∑ x : Fin n → ZMod 2, booleanSign (K := ℂ) (q₀ x + lin x)) ≠ 0 ∧
    (∑ x : Fin n → ZMod 2, booleanSign (K := ℂ)
      (phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) + lin x)) ≠ 0 ∧
    ‖∑ x : Fin n → ZMod 2, booleanSign (K := ℂ)
      (phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) + lin x)‖ ≠
      ‖∑ x : Fin n → ZMod 2, booleanSign (K := ℂ) (q₀ x + lin x)‖
  rw [second, norm_mul, booleanSign_norm_complex, one_mul]
  exact ⟨nz₀, mul_ne_zero signNZ nz₁, unequal⟩

/-- The two sections of a quadratic Boolean phase with the top
entry flipped have nonzero, unequal-magnitude readouts under a
single tail sign twist, for any tail of at least two free bits. -/
theorem BooleanQuadraticRefinement.exists_defect_fibre_readouts
    {n : ℕ} (atLeast : 2 ≤ n) {B : BilinForm (ZMod 2) (Fin (n + 1) → ZMod 2)}
    (phase : BooleanQuadraticRefinement B) :
    ∃ weights : Fin n → ZMod 2,
      let first := ∑ x : Fin n → ZMod 2, booleanSign (K := ℂ) (phase (Fin.cons 0 x) + ∑ i, weights i * x i)
      let last := ∑ x : Fin n → ZMod 2, booleanSign (K := ℂ)
        (phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) + ∑ i, weights i * x i)
      first ≠ 0 ∧ last ≠ 0 ∧ ‖last‖ ≠ ‖first‖ := by
  by_cases two : n = 2
  · subst n
    exact exists_twoBitDefect_fibre_readouts phase
  · exact exists_largeDefect_fibre_readouts (by omega) phase

end SymPlGH.Core
