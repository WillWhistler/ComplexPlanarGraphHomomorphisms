module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatCrossed
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCopy

/-!
# The cable at one copy: the copy unit passes literally (Lemma 15.17)

See Lemma 15.17.

* A map `c` of the balanced square that passes a state `U` (value `η = U 1`) in the passed slot,
  `(X ◁ U) c = ρ λ⁻¹ (U ▷ X)`, reads flat as `Pb c Pb (u ⊗ η) = Pb (η ⊗ u)` (`flat_passed_state`), through the
  unitors `actR E`, `(actL E)ᴴ` and the action maps on the unit (`actR_kron_refOne`, `actL_refOne_kron`). It
  commutes with the right action on its second leg and turns the left action there into the right action on the
  first (`flat_right_comm`, `flat_bal_left`); so on a vector `u` with `l(p) u = r(p) u = u`, and with
  `l(p) η = r(p) η`, it passes the copy unit `a₀ = l(p) r(p) η` literally (`flat_passed_state_copy`).
* For a vector `a` of the copy, `L(a)` is right linear, so it commutes with the balancing projection on the first leg
  (`balancing_leftAction_comm`) and carries `a₀` to `a` (`leftAction_copyUnit_eq`); so `Pb (a₀ ⊗ w) = 0` forces
  `Pb (a ⊗ w) = 0` (`bal_copy_eq`, `bal_copy_zero`).
* At a cut: the host cable passes the copy unit literally on the copy vectors
  (`CutCrossingsCore.hostFlat_cable_copyUnit`, from `hostCable_passed_unit`), and the values of the centre
  projection at a copy commute once the cable blocks are scalars on them (`CutVacuumCentre.hostFlat_comm_copy`).
  The value of any state of the host natural for both strand detectors passes the cable literally
  (`CutCrossingsCore.hostFlat_cable_state`), so values of such states fixed by the loop projection commute with the
  vacuum (`CutVacuumCentre.hostFlat_comm_states`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Unit

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (X : BimCat F)

theorem tau_basis_right_apply (m n : X.bim.ι) :
    ∑ j, F.τ (F.b j) * X.bim.right (op (F.b j)) m n = (1 : Matrix X.bim.ι X.bim.ι ℂ) m n := by
  have e : ∑ j, F.τ (F.b j) • X.bim.right (op (F.b j)) = 1 := by
    have h := congrArg (fun x => X.bim.right (op x)) (F.expand 1)
    simp only [mul_one, map_one, op_one] at h
    have hop : op (∑ x, F.τ (F.b x) • F.b x) = ∑ x, op (F.τ (F.b x) • F.b x) :=
      map_sum (MulOpposite.opAddEquiv (α := K)) _ _
    rw [← h, hop, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MulOpposite.op_smul, map_smul]
  rw [← e, Matrix.sum_apply]
  rfl

theorem tau_basis_left_apply (m n : X.bim.ι) :
    ∑ j, F.τ (F.b j) * X.bim.left (F.b j) m n = (1 : Matrix X.bim.ι X.bim.ι ℂ) m n := by
  have e : ∑ j, F.τ (F.b j) • X.bim.left (F.b j) = 1 := by
    have h := congrArg (fun x => X.bim.left x) (F.expand 1)
    simp only [mul_one, map_one] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  rw [← e, Matrix.sum_apply]
  rfl

/-- The right action map takes `u ⊗ 1` to `u`. -/
theorem actR_kron_refOne (u : Matrix X.bim.ι Unit ℂ) :
    actR X * (u ⊗ₖ refOne F) = Matrix.of fun m (_ : Unit × Unit) => u m () := by
  ext m ⟨⟨⟩, ⟨⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, actR, refOne, Matrix.of_apply, Matrix.kroneckerMap_apply]
  have e : ∀ n, ∑ j, X.bim.right (op (F.b j)) m n * (u n () * F.τ (F.b j)) =
      (1 : Matrix X.bim.ι X.bim.ι ℂ) m n * u n () := fun n => by
    rw [← tau_basis_right_apply X m n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The left action map takes `1 ⊗ u` to `u`. -/
theorem actL_refOne_kron (u : Matrix X.bim.ι Unit ℂ) :
    actL X * (refOne F ⊗ₖ u) = Matrix.of fun m (_ : Unit × Unit) => u m () := by
  ext m ⟨⟨⟩, ⟨⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, actL, refOne, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  have e : ∀ n, ∑ j, X.bim.left (F.b j) m n * (F.τ (F.b j) * u n ()) =
      (1 : Matrix X.bim.ι X.bim.ι ℂ) m n * u n () := fun n => by
    rw [← tau_basis_left_apply X m n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A passage passing a state literally in the passed slot, read flat** (Lemma 15.17, the passed unit): if
`(X ◁ U) c = ρ λ⁻¹ (U ▷ X)` for a state `U` with value `η = U 1`, then `Pb c Pb (u ⊗ η) = Pb (η ⊗ u)`. -/
theorem flat_passed_state (U : unitObj F ⟶ X) (c : X ⊗ X ⟶ X ⊗ X)
    (hc : (X ◁ U) ≫ c = (ρ_ X).hom ≫ (λ_ X).inv ≫ (U ▷ X)) (u : Matrix X.bim.ι Unit ℂ) :
    Eb X X * mat c * (Eb X X)ᴴ * (u ⊗ₖ (mat U * refOne F)) =
      Eb X X * (Eb X X)ᴴ * ((mat U * refOne F) ⊗ₖ u) := by
  have hc' : mat c * mat (X ◁ U) = mat (U ▷ X) * (mat (λ_ X).inv * mat (ρ_ X).hom) := by
    have h := congrArg mat hc
    simp only [mat_comp, Matrix.mul_assoc] at h
    exact h
  have k1 := Eb_adj_kron (𝟙 X) U
  have k2 := Eb_adj_kron U (𝟙 X)
  rw [mat_id, MonoidalCategory.id_tensorHom] at k1
  rw [mat_id, MonoidalCategory.tensorHom_id] at k2
  have eu : u ⊗ₖ (mat U * refOne F) = ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ mat U) * (u ⊗ₖ refOne F) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have ev : (mat U * refOne F) ⊗ₖ u = (mat U ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (refOne F ⊗ₖ u) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hρ : mat (ρ_ X).hom * ((Eb X (unitObj F))ᴴ * (u ⊗ₖ refOne F)) = Matrix.of fun m (_ : Unit × Unit) => u m () := by
    rw [show mat (ρ_ X).hom = actR X * Eb X (unitObj F) from rfl, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Eb X (unitObj F)), Eb_range, ← Matrix.mul_assoc, actR_bal,
      actR_kron_refOne]
  have hlam : mat (λ_ X).inv * (Matrix.of fun m (_ : Unit × Unit) => u m ()) =
      (Eb (unitObj F) X)ᴴ * (refOne F ⊗ₖ u) := by
    rw [show mat (λ_ X).inv = (actL X * Eb (unitObj F) X)ᴴ from rfl, ← actL_refOne_kron X u, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (actL X)ᴴ, actL_adj_mul,
      ← Matrix.mul_assoc, Eb_adj_bal]
  rw [eu, ev]
  calc Eb X X * mat c * (Eb X X)ᴴ * (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ mat U) * (u ⊗ₖ refOne F))
      = Eb X X * (mat c * mat (X ◁ U)) * ((Eb X (unitObj F))ᴴ * (u ⊗ₖ refOne F)) := by
        rw [← Matrix.mul_assoc _ ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ mat U), Matrix.mul_assoc (Eb X X * mat c), k1]
        simp only [Matrix.mul_assoc]
    _ = Eb X X * mat (U ▷ X) * (mat (λ_ X).inv * (mat (ρ_ X).hom * ((Eb X (unitObj F))ᴴ * (u ⊗ₖ refOne F)))) := by
        rw [hc']; simp only [Matrix.mul_assoc]
    _ = Eb X X * ((Eb X X)ᴴ * (mat U ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ))) * (refOne F ⊗ₖ u) := by
        rw [hρ, hlam, k2]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **A map of the balanced square commutes with the right action on its second leg, read flat.** -/
theorem flat_right_comm (c : X ⊗ X ⟶ X ⊗ X) (b : K) :
    Eb X X * mat c * (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op b)) =
      ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op b)) * (Eb X X * mat c * (Eb X X)ᴴ) := by
  have hT : (X ⊗ X).bim.right (op b) =
      (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op b)) * Eb X X := rfl
  have hE : Eb X X * (X ⊗ X).bim.right (op b) =
      ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op b)) * Eb X X := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Eb_range, RefBimodule.balancing_right_comm,
      Matrix.mul_assoc, bal_Eb]
  have hA : (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op b)) =
      (X ⊗ X).bim.right (op b) * (Eb X X)ᴴ := E_adj_right X X b
  have hc : mat c * (X ⊗ X).bim.right (op b) = (X ⊗ X).bim.right (op b) * mat c := c.right_comm (op b)
  calc Eb X X * mat c * (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op b))
      = Eb X X * (mat c * (X ⊗ X).bim.right (op b)) * (Eb X X)ᴴ := by
        rw [Matrix.mul_assoc _ (Eb X X)ᴴ, hA]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc, ← Matrix.mul_assoc, hE]; simp only [Matrix.mul_assoc]

/-- **A map of the balanced square sees the left action on its second leg as the right action on its first.** -/
theorem flat_bal_left (c : X ⊗ X ⟶ X ⊗ X) (b : K) :
    Eb X X * mat c * (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.left b) =
      Eb X X * mat c * (Eb X X)ᴴ * (X.bim.right (op b) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) := by
  calc Eb X X * mat c * (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.left b)
      = Eb X X * mat c * ((Eb X X)ᴴ * X.bim.balancing X.bim F.toSeparability *
          ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.left b)) := by
        rw [Eb_adj_bal]; simp only [Matrix.mul_assoc]
    _ = Eb X X * mat c * ((Eb X X)ᴴ * X.bim.balancing X.bim F.toSeparability *
          (X.bim.right (op b) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ))) := by
        rw [Matrix.mul_assoc (Eb X X)ᴴ, Matrix.mul_assoc (Eb X X)ᴴ, ← RefBimodule.balancing_right_eq_left]
    _ = _ := by rw [Eb_adj_bal]; simp only [Matrix.mul_assoc]

/-- **The copy unit and the unit give the same balanced square** on a vector fixed by `l(p)`, when
`l(p) η = r(p) η`. -/
theorem bal_copyUnit_kron {p : K} {η u : Matrix X.bim.ι Unit ℂ} (hη : X.bim.left p * η = X.bim.right (op p) * η)
    (hl : X.bim.left p * u = u) :
    X.bim.balancing X.bim F.toSeparability * ((X.bim.left p * X.bim.right (op p) * η) ⊗ₖ u) =
      X.bim.balancing X.bim F.toSeparability * (η ⊗ₖ u) := by
  set B := X.bim.balancing X.bim F.toSeparability
  have e1 : (X.bim.left p * X.bim.right (op p) * η) ⊗ₖ u = (X.bim.left p ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
      ((X.bim.right (op p) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (η ⊗ₖ u)) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have e2 : ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.left p) * (η ⊗ₖ u) = η ⊗ₖ u := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hl]
  have e3 : (X.bim.left p ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (η ⊗ₖ u) =
      (X.bim.right (op p) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (η ⊗ₖ u) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hη]
  calc B * ((X.bim.left p * X.bim.right (op p) * η) ⊗ₖ u)
      = (X.bim.left p ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
          (B * ((X.bim.right (op p) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (η ⊗ₖ u))) := by
        rw [e1, ← Matrix.mul_assoc B, RefBimodule.balancing_left_comm, Matrix.mul_assoc]
    _ = (X.bim.left p ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (B * (η ⊗ₖ u)) := by
        rw [← Matrix.mul_assoc B, RefBimodule.balancing_right_eq_left, Matrix.mul_assoc, e2]
    _ = B * ((X.bim.right (op p) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) * (η ⊗ₖ u)) := by
        rw [← Matrix.mul_assoc, ← RefBimodule.balancing_left_comm, Matrix.mul_assoc, e3]
    _ = B * (η ⊗ₖ u) := by
        rw [← Matrix.mul_assoc, RefBimodule.balancing_right_eq_left, Matrix.mul_assoc, e2]

/-- **The passed state at one copy, read flat**: for `u` with `l(p) u = r(p) u = u` and `l(p) η = r(p) η`,
`Pb c Pb (u ⊗ a₀) = Pb (a₀ ⊗ u)` with `a₀ = l(p) r(p) η`. -/
theorem flat_passed_state_copy (U : unitObj F ⟶ X) (c : X ⊗ X ⟶ X ⊗ X)
    (hc : (X ◁ U) ≫ c = (ρ_ X).hom ≫ (λ_ X).inv ≫ (U ▷ X)) {p : K}
    (hη : X.bim.left p * (mat U * refOne F) = X.bim.right (op p) * (mat U * refOne F))
    {u : Matrix X.bim.ι Unit ℂ} (hl : X.bim.left p * u = u) (hr : X.bim.right (op p) * u = u) :
    Eb X X * mat c * (Eb X X)ᴴ * (u ⊗ₖ (X.bim.left p * X.bim.right (op p) * (mat U * refOne F))) =
      Eb X X * (Eb X X)ᴴ * ((X.bim.left p * X.bim.right (op p) * (mat U * refOne F)) ⊗ₖ u) := by
  set η := mat U * refOne F with hηdef
  have e1 : u ⊗ₖ (X.bim.left p * X.bim.right (op p) * η) = ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.left p) *
      (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (u ⊗ₖ η)) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have e2 : (X.bim.right (op p) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
      (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (u ⊗ₖ η)) =
      ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (u ⊗ₖ η) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, hr]
  have e3 : ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (η ⊗ₖ u) = η ⊗ₖ u := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hr]
  have base := flat_passed_state X U c hc u
  rw [← hηdef] at base
  calc Eb X X * mat c * (Eb X X)ᴴ * (u ⊗ₖ (X.bim.left p * X.bim.right (op p) * η))
      = Eb X X * mat c * (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.left p) *
          (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (u ⊗ₖ η)) := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = Eb X X * mat c * (Eb X X)ᴴ * (X.bim.right (op p) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
          (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (u ⊗ₖ η)) := by
        rw [flat_bal_left]
    _ = Eb X X * mat c * (Eb X X)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (u ⊗ₖ η) := by
        rw [Matrix.mul_assoc _ (X.bim.right (op p) ⊗ₖ _), e2, ← Matrix.mul_assoc]
    _ = ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ X.bim.right (op p)) * (Eb X X * (Eb X X)ᴴ * (η ⊗ₖ u)) := by
        rw [flat_right_comm, Matrix.mul_assoc, base]
    _ = Eb X X * (Eb X X)ᴴ * (η ⊗ₖ u) := by
        rw [Eb_range, ← Matrix.mul_assoc, ← RefBimodule.balancing_right_comm, Matrix.mul_assoc, e3]
    _ = _ := by rw [Eb_range, bal_copyUnit_kron X hη hl]

end Unit

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ) (laws : Hs.FrobeniusLaws)

include laws in
/-- A left multiplication of the flat host is right linear over the reference. -/
theorem leftAction_right_comm (a : Matrix Hs.H.bo.bim.ι Unit ℂ) (x : K) :
    frobeniusLeftAction (hostFlatMul Hs) a * Hs.H.bo.bim.right (op x) =
      Hs.H.bo.bim.right (op x) * frobeniusLeftAction (hostFlatMul Hs) a := by
  change hostFlatMul Hs * insertLeftUnit a * Hs.H.bo.bim.right (op x) =
    Hs.H.bo.bim.right (op x) * (hostFlatMul Hs * insertLeftUnit a)
  rw [Matrix.mul_assoc, ← one_kron_insertLeftUnit_comm, ← Matrix.mul_assoc, hostFlat_one_kron_right Hs laws,
    Matrix.mul_assoc]

include laws in
/-- **The balancing projection commutes with a left multiplication on the first leg.** -/
theorem balancing_leftAction_comm (a : Matrix Hs.H.bo.bim.ι Unit ℂ) :
    Hs.H.bo.bim.balancing Hs.H.bo.bim F.toSeparability *
        (frobeniusLeftAction (hostFlatMul Hs) a ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) =
      (frobeniusLeftAction (hostFlatMul Hs) a ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
        Hs.H.bo.bim.balancing Hs.H.bo.bim F.toSeparability := by
  simp only [RefBimodule.balancing, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, leftAction_right_comm Hs laws]

include laws in
/-- **The left multiplication by a vector of the copy carries the copy unit to it**: `a · (l(p) r(p) η) = a`. -/
theorem leftAction_copyUnit_eq {p : K} (hp2 : p * p = p) {a : Matrix Hs.H.bo.bim.ι Unit ℂ}
    (ha : Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * a = a) :
    frobeniusLeftAction (hostFlatMul Hs) a *
        (Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * hostFlatUnit Hs) = a := by
  have hR2 : Hs.H.bo.bim.right (op p) * Hs.H.bo.bim.right (op p) = Hs.H.bo.bim.right (op p) := by
    rw [← map_mul, ← op_mul, hp2]
  have hra : Hs.H.bo.bim.right (op p) * a = a := by
    rw [← ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Hs.H.bo.bim.commute p p, Matrix.mul_assoc _ _
      (Hs.H.bo.bim.right (op p)), hR2]
  have hLl : frobeniusLeftAction (hostFlatMul Hs) a * Hs.H.bo.bim.left p = frobeniusLeftAction (hostFlatMul Hs) a := by
    change hostFlatMul Hs * insertLeftUnit a * Hs.H.bo.bim.left p = hostFlatMul Hs * insertLeftUnit a
    conv_rhs => rw [← hra]
    rw [Matrix.mul_assoc, ← one_kron_insertLeftUnit_comm, ← Matrix.mul_assoc, ← hostFlat_balanced Hs p,
      Matrix.mul_assoc, kron_one_insertLeftUnit]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLl, leftAction_right_comm Hs laws, Matrix.mul_assoc,
    leftAction_unit (hostFlat_laws Hs laws), hra]

include laws in
/-- **The balanced square at a copy vector is read off the copy unit**:
`Pb (a ⊗ w) = (L(a) ⊗ 1) Pb (a₀ ⊗ w)` with `a₀ = l(p) r(p) η`. -/
theorem bal_copy_eq {p : K} (hp2 : p * p = p) {a : Matrix Hs.H.bo.bim.ι Unit ℂ}
    (ha : Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * a = a) (w : Matrix Hs.H.bo.bim.ι Unit ℂ) :
    Hs.H.bo.bim.balancing Hs.H.bo.bim F.toSeparability * (a ⊗ₖ w) =
      (frobeniusLeftAction (hostFlatMul Hs) a ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
        (Hs.H.bo.bim.balancing Hs.H.bo.bim F.toSeparability *
          ((Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * hostFlatUnit Hs) ⊗ₖ w)) := by
  rw [← Matrix.mul_assoc, ← balancing_leftAction_comm Hs laws, Matrix.mul_assoc, ← mul_kronecker_mul,
    leftAction_copyUnit_eq Hs laws hp2 ha, Matrix.one_mul]

include laws in
/-- **A balanced square vanishing at the copy unit vanishes at every copy vector.** -/
theorem bal_copy_zero {p : K} (hp2 : p * p = p) {w : Matrix Hs.H.bo.bim.ι Unit ℂ}
    (h0 : Hs.H.bo.bim.balancing Hs.H.bo.bim F.toSeparability *
      ((Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * hostFlatUnit Hs) ⊗ₖ w) = 0)
    {a : Matrix Hs.H.bo.bim.ι Unit ℂ} (ha : Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * a = a) :
    Hs.H.bo.bim.balancing Hs.H.bo.bim F.toSeparability * (a ⊗ₖ w) = 0 := by
  rw [bal_copy_eq Hs laws hp2 ha, h0, Matrix.mul_zero]

end HostFlat

section Cut

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R} {Cr : CutCrossingsCore Ks}

/-- The flat unit of the host of a cut, in the coordinates of its object. -/
def cutFlatUnit (Ks : CutStrands R) : Matrix Ks.hostObj.bo.bim.ι Unit ℂ :=
  mat (BalObj.hom ((λ_ (𝟙_ (BalObj A))).inv ≫ (Ks.KR.A.unit ⊗ₘ Ks.KL.A.unit))) * refOne F

/-- The flat unit is neutral: `l(x) η = r(x) η`. -/
theorem cutFlatUnit_neutral (laws : Ks.host.FrobeniusLaws) (x : K) :
    Ks.hostObj.bo.bim.left x * cutFlatUnit Ks = Ks.hostObj.bo.bim.right (op x) * cutFlatUnit Ks :=
  hostFlat_left_eq_right Ks.host laws x

/-- **The cable passes the copy unit literally on the copy vectors** (Lemma 15.17): for `u` with
`l(p) u = r(p) u = u`, `c (u ⊗ a₀) = Pb (a₀ ⊗ u)` with `a₀ = l(p) r(p) η`, from the passed unit of the host. -/
theorem CutCrossingsCore.hostFlat_cable_copyUnit (Cr : CutCrossingsCore Ks) (laws : Ks.host.FrobeniusLaws) (p : K)
    {u : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (hl : Ks.hostObj.bo.bim.left p * u = u)
    (hr : Ks.hostObj.bo.bim.right (op p) * u = u) :
    hostFlatCable Cr * (u ⊗ₖ (Ks.hostObj.bo.bim.left p * Ks.hostObj.bo.bim.right (op p) * cutFlatUnit Ks)) =
      cutFlatBal Ks * ((Ks.hostObj.bo.bim.left p * Ks.hostObj.bo.bim.right (op p) * cutFlatUnit Ks) ⊗ₖ u) :=
  flat_passed_state_copy Ks.hostObj.bo (BalObj.hom ((λ_ (𝟙_ (BalObj A))).inv ≫ (Ks.KR.A.unit ⊗ₘ Ks.KL.A.unit)))
    (BalObj.hom Cr.hostCable) Cr.hostCable_passed_unit (cutFlatUnit_neutral laws p) hl hr

/-- **The values of the centre projection at a copy commute** (Lemma 15.17, the input `hcomm` of the copy count): for
a set `Q` of copy vectors fixed by the loop projection containing the copy unit `a₀ = l(p) r(p) η`, on which the
cable blocks act by scalars (`hM`), `b · a = a · b` for `a ∈ Q` and `b` a copy vector of the vacuum. -/
theorem CutVacuumCentre.hostFlat_comm_copy (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) {p : K}
    (hp2 : p * p = p) (Q : Set (Matrix Ks.hostObj.bo.bim.ι Unit ℂ))
    (hQ : ∀ a ∈ Q, mat (BalObj.hom W.whole.loopProjH) * a = a)
    (hQc : ∀ a ∈ Q, Ks.hostObj.bo.bim.left p * Ks.hostObj.bo.bim.right (op p) * a = a)
    (ha₀ : Ks.hostObj.bo.bim.left p * Ks.hostObj.bo.bim.right (op p) * cutFlatUnit Ks ∈ Q)
    (M : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ)
    (hM : ∀ u : Matrix Ks.hostObj.bo.bim.ι Unit ℂ, mat (BalObj.hom W.V.e) * u = u →
      Ks.hostObj.bo.bim.left p * u = u → Ks.hostObj.bo.bim.right (op p) * u = u →
      ∀ a ∈ Q, hostFlatCable Cr * (u ⊗ₖ a) = cutFlatBal Ks * (a ⊗ₖ (M * u)))
    {a b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (ha : a ∈ Q) (hb : mat (BalObj.hom W.V.e) * b = b)
    (hbl : Ks.hostObj.bo.bim.left p * b = b) (hbr : Ks.hostObj.bo.bim.right (op p) * b = b) :
    frobeniusLeftAction (cutFlatMul Ks) b * a = frobeniusLeftAction (cutFlatMul Ks) a * b := by
  refine W.hostFlat_comm_of_scalar
    {u | mat (BalObj.hom W.V.e) * u = u ∧ Ks.hostObj.bo.bim.left p * u = u ∧
      Ks.hostObj.bo.bim.right (op p) * u = u} Q (fun u hu => hu.1) hQ M
    (fun u hu => hM u hu.1 hu.2.1 hu.2.2) ha₀ ?_ (fun u hu => Cr.hostFlat_cable_copyUnit laws p hu.2.1 hu.2.2)
    ha ⟨hb, hbl, hbr⟩
  intro w hw a' ha'
  have e : cutFlatBal Ks = Ks.hostObj.bo.bim.balancing Ks.hostObj.bo.bim F.toSeparability := Eb_range _ _
  rw [e] at hw ⊢
  exact bal_copy_zero Ks.host laws hp2 hw (hQc a' ha')

/-- **The cable passes the value of a state natural for the strands literally** (Lemma 15.17: the controls pass
literally): for a state `ψ` of the host natural for both strand detectors, `c (u ⊗ ψ 1) = Pb (ψ 1 ⊗ u)`. -/
theorem CutCrossingsCore.hostFlat_cable_state (Cr : CutCrossingsCore Ks) (ψ : 𝟙_ (BalObj A) ⟶ Ks.hostObj)
    (hψ : ∀ p, (Cr.Xs p).Natural ψ) (u : Matrix Ks.hostObj.bo.bim.ι Unit ℂ) :
    hostFlatCable Cr * (u ⊗ₖ (mat (BalObj.hom ψ) * refOne F)) =
      cutFlatBal Ks * ((mat (BalObj.hom ψ) * refOne F) ⊗ₖ u) := by
  have h := Cr.hostDetector_natural hψ
  unfold DetectorPassage.Natural at h
  rw [Cr.hostDetector.unit, Category.assoc] at h
  exact flat_passed_state Ks.hostObj.bo (BalObj.hom ψ) (BalObj.hom Cr.hostCable) h u

/-- **Values of strand-natural states commute with the vacuum** (Lemma 15.17 at one copy, the input `hcomm`): if every
vector of a set `Q` fixed by the loop projection is the value of a state natural for both strand detectors, then
`b · a = a · b` for `a ∈ Q` and `b` in the vacuum. -/
theorem CutVacuumCentre.hostFlat_comm_states (W : CutVacuumCentre Cr) (Q : Set (Matrix Ks.hostObj.bo.bim.ι Unit ℂ))
    (hQ : ∀ a ∈ Q, mat (BalObj.hom W.whole.loopProjH) * a = a)
    (hnat : ∀ a ∈ Q, ∃ ψ : 𝟙_ (BalObj A) ⟶ Ks.hostObj, (∀ p, (Cr.Xs p).Natural ψ) ∧
      mat (BalObj.hom ψ) * refOne F = a)
    {a b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (ha : a ∈ Q) (hb : mat (BalObj.hom W.V.e) * b = b) :
    frobeniusLeftAction (cutFlatMul Ks) b * a = frobeniusLeftAction (cutFlatMul Ks) a * b := by
  obtain ⟨ψ, hψ, rfl⟩ := hnat a ha
  exact leftAction_comm_of_crossed _ _ _ cutFlatMul_bal (W.hostFlat_crossed_vec hb (hQ _ ha))
    (Cr.hostFlat_cable_state ψ hψ b)

end Cut

end SymPlGH.Evaluation.Odd.Fine
