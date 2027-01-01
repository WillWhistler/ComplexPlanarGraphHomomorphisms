module

public import SymPlGH.Paper.Section14StepsDualCarrier
public import SymPlGH.Paper.Section15StepsComponents

/-!
# The orthogonal projection onto the dual of a numbered part (Section 14.3, before Lemma 14.33)

The dual of a numbered part, the range of the mate `Θ^∨`, is preserved by both actions of `N`; so the
orthogonal projection onto it commutes with them, the two actions being closed under adjoints.

* `orthProj_comm`: a Hermitian idempotent `E` with the range of an idempotent `Θ` commutes with every
  `A` such that `A` and `A^*` commute with `Θ`;
* `rightMulM_numStarR`: for a dagger Frobenius product the adjoint of a right multiplication is a right
  multiplication, `R(a)^* = R(a^♭)` (the mirror of `leftMulM_numStar`);
* `dualProj_comm`: the orthogonal projection onto the range of `Θ^∨` commutes with both actions, when
  the adjoint of each action by an element of `N` is the action by an element of `N`;
* `fam_dualProj_comm`: the statement for the family, where the two actions are closed under adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDualProjection

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilySingle SymPlGH.Paper.StepsDualParts SymPlGH.Paper.StepsDualCarrier
open SymPlGH.Paper.Section15Steps
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Projections onto invariant subspaces -/

section Proj

variable {M : Type} [Fintype M] [DecidableEq M]

theorem mul_eq_of_range_le {E Θ : Matrix M M ℂ} (Eidem : E * E = E)
    (h : LinearMap.range Θ.mulVecLin ≤ LinearMap.range E.mulVecLin) : E * Θ = Θ := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change (E * Θ) *ᵥ v = Θ *ᵥ v
  obtain ⟨x, hx⟩ := h ⟨v, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hx
  rw [← Matrix.mulVec_mulVec, ← hx, Matrix.mulVec_mulVec, Eidem]

/-- **The orthogonal projection onto an invariant subspace commutes with the operators that preserve
it together with their adjoints**: if `E` is a Hermitian idempotent with the range of an idempotent
`Θ`, and `A` and `A^*` commute with `Θ`, then `A` commutes with `E`. -/
theorem orthProj_comm {Θ E A : Matrix M M ℂ} (idem : Θ * Θ = Θ) (herm : Eᴴ = E) (Eidem : E * E = E)
    (range : LinearMap.range E.mulVecLin = LinearMap.range Θ.mulVecLin)
    (hA : A * Θ = Θ * A) (hA' : Aᴴ * Θ = Θ * Aᴴ) : A * E = E * A := by
  have EΘ : E * Θ = Θ := mul_eq_of_range_le Eidem range.ge
  have ΘE : Θ * E = E := mul_eq_of_range_le idem range.le
  have key : ∀ B : Matrix M M ℂ, B * Θ = Θ * B → E * B * E = B * E := by
    intro B hB
    calc E * B * E = E * B * (Θ * E) := by rw [ΘE]
      _ = E * (B * Θ) * E := by simp only [Matrix.mul_assoc]
      _ = (E * Θ) * B * E := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = Θ * B * E := by rw [EΘ]
      _ = B * (Θ * E) := by rw [← hB]; simp only [Matrix.mul_assoc]
      _ = B * E := by rw [ΘE]
  have k1 := key A hA
  have k2 := congrArg Matrix.conjTranspose (key Aᴴ hA')
  simp only [Matrix.conjTranspose_mul, herm, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at k2
  rw [← k1, Matrix.mul_assoc, ← k2]

end Proj

/-! ### The adjoint of a right multiplication -/

section Star

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

theorem numFrobeniusR_apply (frob : IsFrobenius A) (p q r s : K) :
    ∑ t, star (A.m t (p, q)) * A.m t (r, s) = ∑ j, A.m q (j, s) * star (A.m r (p, j)) := by
  have h := congrArg star (numFrobenius_apply A frob r s p q)
  simp only [star_sum, star_mul', star_star] at h
  rw [show ∑ t, star (A.m t (p, q)) * A.m t (r, s) = ∑ t, A.m t (r, s) * star (A.m t (p, q)) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `μ(e_r ⊗ e_s)` read through the form on the other side:
`μ_p(r, s) = ∑_j ε(j, s) \bar μ_r(p, j)`. -/
theorem m_eq_numFormR (frob : IsFrobenius A) (p r s : K) :
    A.m p (r, s) = ∑ j, numForm A j s * star (A.m r (p, j)) := by
  have e : ∑ q, star (A.u q) * ∑ t, star (A.m t (p, q)) * A.m t (r, s) =
      ∑ q, star (A.u q) * ∑ j, A.m q (j, s) * star (A.m r (p, j)) := by
    simp only [numFrobeniusR_apply A frob]
  have lhs : ∑ q, star (A.u q) * ∑ t, star (A.m t (p, q)) * A.m t (r, s) = A.m p (r, s) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ t, ∑ q, star (A.u q) * (star (A.m t (p, q)) * A.m t (r, s)) =
        star (A.O t p) * A.m t (r, s) := by
      intro t
      rw [← A.unit_right t p, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by rw [star_mul']; ring
    simp only [h1]
    have h2 : ∀ t, star (A.O t p) = A.O p t := by
      intro t
      have := congrFun (congrFun A.O_adj p) t
      rw [Matrix.conjTranspose_apply] at this
      exact this
    simp only [h2]
    exact A.out_apply p (r, s)
  rw [← lhs, e]
  simp only [numForm, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The mirror involution `a^♭_s = \overline{∑_j ε(s, j) a_j}`. -/
def numStarR (a : K → ℂ) : K → ℂ := fun s => star (∑ j, numForm A s j * a j)

theorem rightMulM_numStarR_adj (frob : IsFrobenius A) (a : K → ℂ) :
    (rightMulM A.m (numStarR A a))ᴴ = rightMulM A.m a := by
  ext q k
  simp only [Matrix.conjTranspose_apply, rightMulM, Matrix.of_apply, numStarR, star_sum, star_mul',
    star_star]
  simp only [m_eq_numFormR A frob q, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The adjoint of a right multiplication is a right multiplication**: `R(a)^* = R(a^♭)`. -/
theorem rightMulM_numStarR (frob : IsFrobenius A) (a : K → ℂ) :
    (rightMulM A.m a)ᴴ = rightMulM A.m (numStarR A a) := by
  rw [← rightMulM_numStarR_adj A frob a, Matrix.conjTranspose_conjTranspose]

end Star

/-! ### The orthogonal projection onto the dual of a numbered part -/

section Dual

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} {Y : Type} [Fintype Y] [DecidableEq Y]
  {P D : Matrix (Y × K) (K × Y) ℂ} (proj : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * P = P)
  (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coiso : P * Pᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
  (unit : ∀ y' v y, ∑ t, A.u t * P (y', v) (t, y) = if y' = y then A.u v else 0)
  (hu : A.InNum A.u) (hρ : ∀ w, A.InNum w → A.ract P w = rhoPass A P w)
  (hD : ∀ j h t i, D (j, h) (t, i) = star (P (j, t) (h, i)))

include proj iso coiso unit hu hρ hD in
/-- **The orthogonal projection onto the dual of a numbered part commutes with both actions**: the
range of `Θ^∨` is preserved by both actions; if the adjoint of the action of an element of `N` is the
action of an element of `N`, on each side, then the Hermitian idempotent `E` with that range commutes
with both actions. -/
theorem dualProj_comm
    (adjL : ∀ w, A.InNum w → ∃ w', A.InNum w' ∧ (A.lact (Y := Y) w)ᴴ = A.lact w')
    (adjR : ∀ w, A.InNum w → ∃ w', A.InNum w' ∧ (A.ract D w)ᴴ = A.ract D w')
    {Θ : Matrix (K × Y) (K × Y) ℂ} (hT : A.Commutes P P Θ) (idem : Θ * Θ = Θ)
    {E : Matrix (K × Y) (K × Y) ℂ} (herm : Eᴴ = E) (Eidem : E * E = E)
    (range : LinearMap.range E.mulVecLin = LinearMap.range (cupMate A P Θ).mulVecLin)
    {w : K → ℂ} (hw : A.InNum w) :
    E * A.lact w = A.lact w * E ∧ E * A.ract D w = A.ract D w * E := by
  have hc := cupMate_commutes proj iso coiso unit hu hρ hD hT
  have RT : RightLinear A P Θ := fun x hx => theta_rho hρ hT hx
  have idemD := cupMate_idem proj iso coiso unit hu RT hT.1.1 idem
  obtain ⟨w₁, hw₁, e₁⟩ := adjL w hw
  obtain ⟨w₂, hw₂, e₂⟩ := adjR w hw
  constructor
  · refine (orthProj_comm idemD herm Eidem range ((hc.2 w hw).1.symm) ?_).symm
    rw [e₁]; exact (hc.2 w₁ hw₁).1.symm
  · refine (orthProj_comm idemD herm Eidem range ((hc.2 w hw).2.symm) ?_).symm
    rw [e₂]; exact (hc.2 w₂ hw₂).2.symm

end Dual

/-! ### The family -/

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **The two actions of the algebra of numberings of the family are closed under adjoints**, on
`N ⊗ X` for every carrier `X`: `λ(w)^* = λ(w^*)` and `ρ(w)^* = ρ(w^♭)`. -/
theorem fam_actions_adjoint (P : F.Carrier Y) (w : Fin k → ℂ) :
    ((famAlg R).lact (Y := Y) w)ᴴ = (famAlg R).lact (numStar (famAlg R) w) ∧
      ((famAlg R).ract (F.compPass P sort R.ι) w)ᴴ =
        (famAlg R).ract (F.compPass P sort R.ι) (numStarR (famAlg R) w) := by
  constructor
  · rw [NumAlg.lact, NumAlg.lact, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      leftMulM_numStar _ (famAlg_frobenius R)]
  · rw [fam_ract_eq_rho, fam_ract_eq_rho, rhoPass, rhoPass, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, rightMulM_numStarR _ (famAlg_frobenius R), Matrix.mul_assoc]

include full in
/-- **The orthogonal projection onto the dual of a numbered part commutes with both actions**, for the
family: for a map `Θ` of `N ⊗ X` commuting with both actions, idempotent, and the Hermitian idempotent
`E` with the range of `Θ^∨` (the orthogonal projection onto the dual), `E` commutes with the left
action of `N` on `N ⊗ X^∨` and with the right action through the passage of the dual. -/
theorem fam_dualProj_comm (P : F.Carrier Y) {Θ : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) Θ) (idem : Θ * Θ = Θ)
    {E : Matrix (Fin k × Y) (Fin k × Y) ℂ} (herm : Eᴴ = E) (Eidem : E * E = E)
    (range : LinearMap.range E.mulVecLin =
      LinearMap.range (cupMate (famAlg R) (F.compPass P sort R.ι) Θ).mulVecLin) (w : Fin k → ℂ) :
    E * (famAlg R).lact w = (famAlg R).lact w * E ∧
      E * (famAlg R).ract (F.compPass (dualCarrier P) sort R.ι) w =
        (famAlg R).ract (F.compPass (dualCarrier P) sort R.ι) w * E :=
  dualProj_comm (famPass R full P).proj (famPass R full P).iso (famPass R full P).coiso
    (famPass R full P).unit (fam_unit_inNum R) (fun w _ => fam_ract_eq_rho R P w)
    (compPass_dualCarrier P sort R.ι)
    (fun w _ => ⟨_, fam_inNum R _, (fam_actions_adjoint R P w).1⟩)
    (fun w _ => ⟨_, fam_inNum R _, (fam_actions_adjoint R (dualCarrier P) w).2⟩)
    hT idem herm Eidem range (fam_inNum R w)

end Family

end SymPlGH.Paper.StepsDualProjection
