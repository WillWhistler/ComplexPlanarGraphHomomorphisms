module

public import SymPlGH.Paper.Section14StepsPermutedPassage
public import SymPlGH.Paper.Section13StepsDualYB
public import SymPlGH.Paper.Section13Renumberings
public import SymPlGH.Evaluation.Frames.CarrierUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# A family whose wires are permuted: renumberings, maps, strings (Lemma 14.26, clauses (ii)(c), (d),
# (iii), (iv))

For a family that passes a wire `Y` with the permutation `π` (`PermPasses`), with the passage `P_{NY}`
of its list wire (`PermPasses.Pn`):

* `renPerm`, `renPerm_slotAt`: the renumbering `g^σ` with `(g^σ)_{π(s)} = g_s`, as bijections of all
  numbers `g^σ = σ g σ⁻¹`;
* `Pn_ren` (**Lemma 14.26(ii)(c)**): `P_{NY} (ren_g ⊗ 1) = (1 ⊗ ren_{g^σ}) P_{NY}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermuted

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Opened Equiv
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open SymPlGH.Paper.StepsPermuted.PermPasses
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {π : Equiv.Perm σ}
  {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y) {n : ℕ}

/-! ### Compressing two intertwined maps -/

section Compression

variable {T Kc : Type} [Fintype T] [DecidableEq T] [Fintype Kc] [DecidableEq Kc]

/-- If `c (S ⊗ 1) = (1 ⊗ S') c` and `S`, `S'` commute with the range projection of `E`, the compression
of `c` intertwines the compressions of `S` and `S'`. -/
theorem compress_intertwine (c : Matrix (Y × T) (T × Y) ℂ) (E : Matrix T Kc ℂ) (S S' : Matrix T T ℂ)
    (iso : Eᴴ * E = 1) (hS : c * (S ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ S') * c)
    (hP : S * (E * Eᴴ) = (E * Eᴴ) * S) (hP' : S' * (E * Eᴴ) = (E * Eᴴ) * S') :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Eᴴ * S * E) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (Eᴴ * S' * E)) * (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have r : E * (Eᴴ * S * E) = S * E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hP, Matrix.mul_assoc, Matrix.mul_assoc, iso,
      Matrix.mul_one]
  have l : (Eᴴ * S' * E) * Eᴴ = Eᴴ * S' := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP', ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso,
      Matrix.one_mul]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Eᴴ * S * E) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * (c * (S ⊗ₖ (1 : Matrix Y Y ℂ))) * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (E ⊗ₖ _), ← mul_kronecker_mul, r, Matrix.one_mul,
          show (S * E) ⊗ₖ (1 : Matrix Y Y ℂ) = (S ⊗ₖ (1 : Matrix Y Y ℂ)) * (E ⊗ₖ (1 : Matrix Y Y ℂ)) by
            rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ S')) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hS]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← mul_kronecker_mul, Matrix.one_mul, ← l, ← Matrix.one_mul (1 : Matrix Y Y ℂ),
          Matrix.mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
        rw [iso, Matrix.mul_one]

end Compression

/-! ### Renumberings -/

section Renumberings

variable (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

theorem tau_conj_sort (g : SlotPerm (F.slotCount sort)) (i : Fin (n + 2)) :
    sort ((tau sort full eX * slotPerm sort g * (tau sort full eX)⁻¹) i) = sort i := by
  set τ := tau sort full eX
  simp only [Perm.mul_apply]
  rw [sort_tau sort full eX, sort_slotPerm sort, ← sort_tau sort full eX]
  exact congrArg sort ((tau sort full eX).apply_symm_apply i)

/-- **The renumbering `g^σ`**: as a bijection of the slots it is `τ g τ⁻¹`, that is, as a bijection of all
numbers, `σ g σ⁻¹`. -/
def renPerm (g : SlotPerm (F.slotCount sort)) : SlotPerm (F.slotCount sort) :=
  Classical.choose (slotPerm_surjective sort _ (tau_conj_sort sort full eX g))

theorem slotPerm_renPerm (g : SlotPerm (F.slotCount sort)) :
    slotPerm sort (renPerm sort full eX g) = tau sort full eX * slotPerm sort g * (tau sort full eX)⁻¹ :=
  Classical.choose_spec (slotPerm_surjective sort _ (tau_conj_sort sort full eX g))

/-- **`(g^σ)_{π(s)} = g_s`**: the number `numShift s j` of `L_{π(s)}` goes to the number `numShift s (g_s j)`. -/
theorem renPerm_slotAt (g : SlotPerm (F.slotCount sort)) (s : σ) (j : Fin (F.slotCount sort s)) :
    slotPerm sort (renPerm sort full eX g) (F.slotAt sort (π s) (numShift sort full eX s j)) =
      F.slotAt sort (π s) (numShift sort full eX s (g s j)) := by
  rw [slotPerm_renPerm, ← tau_slotAt, Perm.mul_apply, Perm.mul_apply,
    show (tau sort full eX)⁻¹ (tau sort full eX (F.slotAt sort s j)) = F.slotAt sort s j from
      (tau sort full eX).symm_apply_apply _, slotPerm_slotAt, tau_slotAt]

theorem fρ_renPerm (g : SlotPerm (F.slotCount sort)) :
    F.fρ n (slotPerm sort (renPerm sort full eX g)) * F.fρ n (tau sort full eX) =
      F.fρ n (tau sort full eX) * F.fρ n (slotPerm sort g) := by
  rw [← map_mul, ← map_mul, slotPerm_renPerm, inv_mul_cancel_right]

theorem listCable_ren (g : SlotPerm (F.slotCount sort)) :
    K.listCable n (tau sort full eX) * (F.fρ n (slotPerm sort g) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n (slotPerm sort (renPerm sort full eX g))) * K.listCable n (tau sort full eX) := by
  unfold PermPasses.listCable
  rw [Matrix.mul_assoc, K.cable_exchange, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    ← fρ_renPerm, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

theorem fρ_slotPerm_range (g : SlotPerm (F.slotCount sort)) :
    F.fρ n (slotPerm sort g) * (listCoords sort R * (listCoords sort R)ᴴ) = (listCoords sort R * (listCoords sort R)ᴴ) * F.fρ n (slotPerm sort g) := by
  have hQ : F.fρ n (slotPerm sort g) * F.fQ n = F.fQ n * F.fρ n (slotPerm sort g) :=
    physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural _
  have hΛ := fusedExchange_slotPerm_sort (F := F) (sort := sort) g
  rw [E_range]
  simp only [← Matrix.mul_assoc]
  rw [hΛ, Matrix.mul_assoc _ (F.fρ n _), hQ, ← Matrix.mul_assoc, Matrix.mul_assoc _ (F.fρ n _), hΛ]
  simp only [Matrix.mul_assoc]

theorem alpha_eq (g : SlotPerm (F.slotCount sort)) :
    R.α g = (listCoords sort R)ᴴ * F.fρ n (slotPerm sort g) * listCoords sort R := by
  rw [R.α_def, listCoords, Matrix.conjTranspose_mul]
  simp only [CodeFamily.slotExchange, Matrix.mul_assoc]
  rfl

/-- **Lemma 14.26(ii)(c)**: in the place of the last assertion of Lemma 13.27(b), for every renumbering
`g`, `P_{NY} (ren_g ⊗ 1) = (1 ⊗ ren_{g^σ}) P_{NY}`. -/
theorem Pn_ren (g : SlotPerm (F.slotCount sort)) :
    K.Pn sort R full eX * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ R.α (renPerm sort full eX g)) * K.Pn sort R full eX := by
  rw [alpha_eq, alpha_eq]
  exact compress_intertwine _ _ _ _ (E_iso sort R) (listCable_ren K sort full eX g)
    (fρ_slotPerm_range sort R g) (fρ_slotPerm_range sort R _)

end Renumberings

/-! ### The components of an edge led through the wire (Lemma 14.26(iii)) -/

section Components

variable (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

theorem mul_kron_one_apply' {P₀ Q Q' : Type} [Fintype Q] (X : Matrix P₀ (Q × Y) ℂ) (A : Matrix Q Q' ℂ)
    (p : P₀) (q' : Q') (z : Y) :
    (X * (A ⊗ₖ (1 : Matrix Y Y ℂ))) p (q', z) = ∑ q, X p (q, z) * A q q' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz; simp [Matrix.one_apply, hz]
  · simp

theorem succ_right_snd {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    (c : Matrix (Y × T₁) (T₁ × Y) ℂ) (c' : Matrix (Y × T₂) (T₂ × Y) ℂ) (B : Matrix T₂ T₂ ℂ) :
    successiveCablePassage c (c' * (B ⊗ₖ (1 : Matrix Y Y ℂ))) =
      successiveCablePassage c c' * (((1 : Matrix T₁ T₁ ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, z⟩
  have L : successiveCablePassage c (c' * (B ⊗ₖ (1 : Matrix Y Y ℂ))) (y, (u, v)) ((u', v'), z) =
      ∑ y₁, ∑ b, c (y, u) (u', y₁) * (c' (y₁, v) (b, z) * B b v') := by
    change (passageBlock c u u' * passageBlock (c' * (B ⊗ₖ (1 : Matrix Y Y ℂ))) v v') y z = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    simp only [passageBlock]
    rw [mul_kron_one_apply', Finset.mul_sum]
  have Rr : (successiveCablePassage c c' * (((1 : Matrix T₁ T₁ ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)))
      (y, (u, v)) ((u', v'), z) = ∑ y₁, ∑ b, c (y, u) (u', y₁) * (c' (y₁, v) (b, z) * B b v') := by
    rw [mul_kron_one_apply', Fintype.sum_prod_type, Finset.sum_eq_single u']
    · simp only [kronecker_apply, Matrix.one_apply_eq, one_mul]
      change ∑ b, (passageBlock c u u' * passageBlock c' v b) y z * B b v' = _
      simp only [Matrix.mul_apply, passageBlock, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [kronecker_apply, Matrix.one_apply, ha]
    · simp
  rw [L, Rr]

theorem succ_left_snd {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    (c : Matrix (Y × T₁) (T₁ × Y) ℂ) (c' : Matrix (Y × T₂) (T₂ × Y) ℂ) (B : Matrix T₂ T₂ ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix T₁ T₁ ℂ) ⊗ₖ B)) * successiveCablePassage c c' =
      successiveCablePassage c (((1 : Matrix Y Y ℂ) ⊗ₖ B) * c') := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, z⟩
  have L : (((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix T₁ T₁ ℂ) ⊗ₖ B)) * successiveCablePassage c c')
      (y, (u, v)) ((u', v'), z) = ∑ y₁, ∑ b, c (y, u) (u', y₁) * (B v b * c' (y₁, b) (v', z)) := by
    rw [oneKron_mul_entry, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [kronecker_apply, Matrix.one_apply_eq, one_mul]
      change ∑ b, B v b * (passageBlock c u u' * passageBlock c' b v') y z = _
      simp only [Matrix.mul_apply, passageBlock, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [kronecker_apply, Matrix.one_apply, Ne.symm ha]
    · simp
  have Rr : successiveCablePassage c (((1 : Matrix Y Y ℂ) ⊗ₖ B) * c') (y, (u, v)) ((u', v'), z) =
      ∑ y₁, ∑ b, c (y, u) (u', y₁) * (B v b * c' (y₁, b) (v', z)) := by
    change (passageBlock c u u' * passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ B) * c') v v') y z = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    simp only [passageBlock]
    rw [oneKron_mul_entry, Finset.mul_sum]
  rw [L, Rr]

namespace PermPasses

/-- `P^{(2)} = (P ⊗ 1)(1 ⊗ P)`: both factors of an edge led through `Y`. -/
def P2 : Matrix (Y × (Fin k × Fin k)) ((Fin k × Fin k) × Y) ℂ :=
  successiveCablePassage (K.Pn sort R full eX) (K.Pn sort R full eX)

/-- The projection `Q_g = π_g^* π_g` onto the component of `g` of an edge (Lemma 13.27(a)). -/
def permQg (g : SlotPerm (F.slotCount sort)) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g

theorem compPi_eq_mul (g : SlotPerm (F.slotCount sort)) :
    F.compPi sort R.ι R.α g = F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) := by
  rw [Renumberings.compPi_eq, Renumberings.pi_eq_mul]

theorem Pn_compPi (g : SlotPerm (F.slotCount sort)) :
    K.Pn sort R full eX * (F.compPi sort R.ι R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.compPi sort R.ι R.α (renPerm sort full eX g)) * K.P2 sort R full eX := by
  have hm : K.Pn sort R full eX * (F.compMulOf sort R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.compMulOf sort R.ι) * K.P2 sort R full eX := K.Pn_mul sort R full eX
  have hr := Pn_ren K sort R full eX g
  have h2 : K.P2 sort R full eX * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α (renPerm sort full eX g))) *
        K.P2 sort R full eX := by
    unfold P2
    rw [← succ_right_snd, hr, succ_left_snd]
  have split : (F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g)) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (F.compMulOf sort R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have join : ((1 : Matrix Y Y ℂ) ⊗ₖ F.compMulOf sort R.ι) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α (renPerm sort full eX g))) =
      (1 : Matrix Y Y ℂ) ⊗ₖ (F.compMulOf sort R.ι *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α (renPerm sort full eX g))) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [compPi_eq_mul, compPi_eq_mul, split, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, h2, ← Matrix.mul_assoc,
    join]

theorem P2_unitary : (K.P2 sort R full eX)ᴴ * K.P2 sort R full eX = 1 ∧
    K.P2 sort R full eX * (K.P2 sort R full eX)ᴴ = 1 := by
  obtain ⟨u1, u2⟩ := K.Pn_unitary sort R full eX
  have := successiveCablePassage_unitary _ _ u1 u2 u1 u2
  exact this

/-- **Lemma 14.26(iii)**: if both factors of an edge are led through `Y`, the component of `g` arrives in
the component of `g^σ`: `P^{(2)} (Q_g ⊗ 1) = (1 ⊗ Q_{g^σ}) P^{(2)}`. -/
theorem P2_Qg (g : SlotPerm (F.slotCount sort)) :
    K.P2 sort R full eX * (permQg sort R g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ permQg sort R (renPerm sort full eX g)) * K.P2 sort R full eX := by
  set π₁ := F.compPi sort R.ι R.α g
  set π₂ := F.compPi sort R.ι R.α (renPerm sort full eX g)
  have h4 := K.Pn_compPi sort R full eX g
  obtain ⟨p1, p2⟩ := K.Pn_unitary sort R full eX
  obtain ⟨q1, q2⟩ := K.P2_unitary sort R full eX
  -- the adjoint of `P (π_g ⊗ 1) = (1 ⊗ π_{g^σ}) P^{(2)}`
  have h5 : K.P2 sort R full eX * (π₁ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ π₂ᴴ) * K.Pn sort R full eX := by
    have a := congrArg Matrix.conjTranspose h4
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at a
    calc K.P2 sort R full eX * (π₁ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))
        = K.P2 sort R full eX * ((π₁ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (K.Pn sort R full eX)ᴴ) *
            K.Pn sort R full eX := by
          rw [Matrix.mul_assoc (K.P2 sort R full eX), Matrix.mul_assoc (π₁ᴴ ⊗ₖ _), p1, Matrix.mul_one]
      _ = K.P2 sort R full eX * ((K.P2 sort R full eX)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ π₂ᴴ)) *
            K.Pn sort R full eX := by rw [a]
      _ = _ := by rw [← Matrix.mul_assoc _ (K.P2 sort R full eX)ᴴ, q2, Matrix.one_mul]
  unfold permQg
  rw [← Matrix.mul_one (1 : Matrix Y Y ℂ), Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, h5,
    Matrix.mul_assoc, h4, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Lemma 14.26(iii), the branching**: at a juxtaposition where the second edge is led through `Y`, an
edge in the component of `g''` branches into the component of `g` and, beyond `Y`, the component of
`g' = h^σ` (that is, of `h = σ⁻¹ g' σ` before `Y`) only if `g'' = g h`. -/
theorem branch_through (g h g'' : SlotPerm (F.slotCount sort)) (hg : g'' ≠ g * h) :
    K.P2 sort R full eX * (permQg sort R h ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ permQg sort R (renPerm sort full eX h)) * K.P2 sort R full eX ∧
      Renumberings.branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h *
        (F.compPi sort R.ι R.α g'')ᴴ = 0 :=
  ⟨K.P2_Qg sort R full eX h, Renumberings.renumbering_branch_component R g h g'' hg⟩

end PermPasses

end Components

/-! ### A numbered label leg led across the wire (Lemma 14.26(ii)(b), second equation) -/

section LabelLeg

variable (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

namespace PermPasses

/-- `f_s : L_s ⊗ Y → Y ⊗ L_{π(s)}` as a matrix. -/
def fMat (s : σ) : Matrix (Y × F.X (π s)) (F.X s × Y) ℂ := fun p q => K.fBlock s p.2 q.1 p.1 q.2

/-- The successive passage of two passages with different labels in and out. -/
def succR {U U2 S S2 : Type} (L : Matrix (Y × U2) (U × Y) ℂ) (Rm : Matrix (Y × S2) (S × Y) ℂ) :
    Matrix (Y × (U2 × S2)) ((U × S) × Y) ℂ :=
  fun p q => ∑ y₁, L (p.1, p.2.1) (q.1.1, y₁) * Rm (y₁, p.2.2) (q.1.2, q.2)

theorem succR_eq {U S : Type} (L : Matrix (Y × U) (U × Y) ℂ) (Rm : Matrix (Y × S) (S × Y) ℂ) :
    succR L Rm = successiveCablePassage L Rm := by
  ext p q; simp [succR, successiveCablePassage, passageBlock, Matrix.mul_apply]

theorem succR_right {U U2 S S2 S3 : Type} [Fintype S] [Fintype U] [DecidableEq U]
    (L : Matrix (Y × U2) (U × Y) ℂ) (Rm : Matrix (Y × S2) (S × Y) ℂ) (B : Matrix S S3 ℂ) :
    succR L (Rm * (B ⊗ₖ (1 : Matrix Y Y ℂ))) = succR L Rm * (((1 : Matrix U U ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, z⟩
  rw [mul_kron_one_apply', Fintype.sum_prod_type, Finset.sum_eq_single u']
  · simp only [kronecker_apply, Matrix.one_apply_eq, one_mul, succR, mul_kron_one_apply', Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [kronecker_apply, Matrix.one_apply, ha]
  · simp

theorem succR_left {U U2 S S2 S4 : Type} [Fintype S2] [Fintype U2] [DecidableEq U2]
    (L : Matrix (Y × U2) (U × Y) ℂ) (Rm : Matrix (Y × S2) (S × Y) ℂ) (B : Matrix S4 S2 ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix U2 U2 ℂ) ⊗ₖ B)) * succR L Rm = succR L (((1 : Matrix Y Y ℂ) ⊗ₖ B) * Rm) := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, z⟩
  rw [oneKron_mul_entry, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [kronecker_apply, Matrix.one_apply_eq, one_mul, succR, oneKron_mul_entry, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [kronecker_apply, Matrix.one_apply, Ne.symm ha]
  · simp

/-- `(P ⊗ 1)(1 ⊗ f_s) : N ⊗ L_s ⊗ Y → Y ⊗ N ⊗ L_{π(s)}`: the label `L_s` passes `Y` first, then `N`. -/
def Pf (s : σ) : Matrix (Y × (Fin k × F.X (π s))) ((Fin k × F.X s) × Y) ℂ :=
  succR (K.Pn sort R full eX) (K.fMat s)

/-- **The slide in matrix form**: `P (γ_j^{(s)} ⊗ 1) = (1 ⊗ γ_j^{(π(s))}) f_s`. -/
theorem Pn_Gam (s : σ) (j : Fin (F.slotCount sort s)) :
    K.Pn sort R full eX * ((famWires R full).Gam s j ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (famWires R full).Gam (π s) (numShift sort full eX s j)) * K.fMat s := by
  ext ⟨y', v⟩ ⟨x, y⟩
  have h := congrFun (congrFun (K.Pn_slide sort R full eX s j x (Matrix.of fun y'' (_ : Unit) =>
    if y'' = y then 1 else 0)) (y', v)) ((), ())
  have l : (K.Pn sort R full eX * ((famWires R full).Gam s j ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (x, y) =
      (K.Pn sort R full eX * (StepsNumberedAlgebra.col (famγ R s j x) ⊗ₖ Matrix.of fun y'' (_ : Unit) =>
        if y'' = y then (1 : ℂ) else 0)) (y', v) ((), ()) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, Matrix.of_apply,
      NumWires.Gam, famWires, StepsNumberedAlgebra.col]
  rw [l, h]
  simp only [Matrix.sum_apply, kronecker_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, NumWires.Gam, famWires, StepsNumberedAlgebra.col, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, fMat, PermPasses.fBlock,
    passageBlock_passOf]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A numbered label leg passes `Y`** (the displayed equation of the proof of Lemma 14.26(ii)(b)):
`P (β^{(s)}_j ⊗ 1) = (1 ⊗ β^{(π(s))}_j) (P ⊗ 1)(1 ⊗ f_s)`. -/
theorem Pn_beta (s : σ) (j : Fin (F.slotCount sort s)) :
    K.Pn sort R full eX * ((famWires R full).beta s j ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (famWires R full).beta (π s) (numShift sort full eX s j)) * K.Pf sort R full eX s := by
  have hm : K.Pn sort R full eX * (F.compMulOf sort R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.compMulOf sort R.ι) * K.P2 sort R full eX := K.Pn_mul sort R full eX
  have hP2 : K.P2 sort R full eX = succR (K.Pn sort R full eX) (K.Pn sort R full eX) := (succR_eq _ _).symm
  have split : (F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (famWires R full).Gam s j)) ⊗ₖ
      (1 : Matrix Y Y ℂ) = (F.compMulOf sort R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (famWires R full).Gam s j) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have join : ((1 : Matrix Y Y ℂ) ⊗ₖ F.compMulOf sort R.ι) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (famWires R full).Gam (π s) (numShift sort full eX s j))) =
      (1 : Matrix Y Y ℂ) ⊗ₖ (F.compMulOf sort R.ι *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (famWires R full).Gam (π s) (numShift sort full eX s j))) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  change K.Pn sort R full eX * ((F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      (famWires R full).Gam s j)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ (F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      (famWires R full).Gam (π s) (numShift sort full eX s j)))) * K.Pf sort R full eX s
  rw [split, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, hP2, ← succR_right, K.Pn_Gam, ← succR_left,
    ← Matrix.mul_assoc, join]
  rfl

/-- `(P ⊗ 1)(1 ⊗ f_s)` resolved by the numbered wires of `L_{π(s)}`:
`(P ⊗ 1)(1 ⊗ f_s) = ∑_j (1 ⊗ β^{(π(s))*}_j) P (β^{(s)}_j ⊗ 1)`. -/
theorem Pf_resolution (s : σ) :
    K.Pf sort R full eX s = ∑ j, ((1 : Matrix Y Y ℂ) ⊗ₖ ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ) *
      K.Pn sort R full eX * ((famWires R full).beta s j ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hsum : ∑ j, ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ *
      (famWires R full).beta (π s) (numShift sort full eX s j) = 1 := by
    have h := (famWires R full).sum_beta_adjoint_mul (π s)
    have e : ∑ j, ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ *
        (famWires R full).beta (π s) (numShift sort full eX s j) =
        ∑ j', ((famWires R full).beta (π s) j')ᴴ * (famWires R full).beta (π s) j' :=
      Fintype.sum_equiv (finCongr (slotCount_perm sort full eX s)) _ _ (fun _ => rfl)
    rw [e, h]
    simp [famAlg]
  calc K.Pf sort R full eX s
      = ((1 : Matrix Y Y ℂ) ⊗ₖ ∑ j, ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ *
          (famWires R full).beta (π s) (numShift sort full eX s j)) * K.Pf sort R full eX s := by
        rw [hsum, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = ∑ j, ((1 : Matrix Y Y ℂ) ⊗ₖ ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ) *
          (((1 : Matrix Y Y ℂ) ⊗ₖ (famWires R full).beta (π s) (numShift sort full eX s j)) * K.Pf sort R full eX s) := by
        rw [SymPlGH.Paper.StepsNumbering.numKron_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← K.Pn_beta sort R full eX s j, Matrix.mul_assoc]

/-- **The label leg, read with the adjoints**: `(P ⊗ 1)(1 ⊗ f_s)(β^{(s)*}_j ⊗ 1) = (1 ⊗ β^{(π(s))*}_j) P`. -/
theorem Pf_beta_adjoint (s : σ) (j : Fin (F.slotCount sort s)) :
    K.Pf sort R full eX s * (((famWires R full).beta s j)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ) * K.Pn sort R full eX := by
  rw [Pf_resolution, Matrix.sum_mul]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, (famWires R full).beta_mul_adjoint, if_pos rfl]
    simp [famAlg]
  · intro j' _ hj
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, (famWires R full).beta_mul_adjoint, if_neg hj,
      Matrix.zero_kronecker, Matrix.mul_zero]
  · simp

/-- `1_N ⊗ f_s`, read on `N ⊗ L_s ⊗ Y → N ⊗ Y ⊗ L_{π(s)}`. -/
def oneF (s : σ) : Matrix ((Fin k × Y) × F.X (π s)) ((Fin k × F.X s) × Y) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K.fMat s).submatrix (Equiv.prodAssoc (Fin k) Y (F.X (π s)))
    (Equiv.prodAssoc (Fin k) (F.X s) Y)

/-- `P ⊗ 1`, read on `N ⊗ Y ⊗ L_{π(s)} → Y ⊗ N ⊗ L_{π(s)}`. -/
def PnOne (s : σ) : Matrix (Y × (Fin k × F.X (π s))) ((Fin k × Y) × F.X (π s)) ℂ :=
  (K.Pn sort R full eX ⊗ₖ (1 : Matrix (F.X (π s)) (F.X (π s)) ℂ)).submatrix
    (Equiv.prodAssoc Y (Fin k) (F.X (π s))).symm id

theorem Pf_eq (s : σ) : K.Pf sort R full eX s = K.PnOne sort R full eX s * K.oneF s := by
  ext ⟨y, t, b⟩ ⟨⟨η, x⟩, z⟩
  simp only [Pf, succR, PnOne, oneF, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    kronecker_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single η (fun a _ ha => by simp [ha]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

theorem PnOne_iso (s : σ) : (K.PnOne sort R full eX s)ᴴ * K.PnOne sort R full eX s = 1 := by
  unfold PnOne
  rw [Matrix.conjTranspose_submatrix]
  change ((K.Pn sort R full eX ⊗ₖ (1 : Matrix (F.X (π s)) (F.X (π s)) ℂ))ᴴ).submatrix (Equiv.refl _)
      (Equiv.prodAssoc Y (Fin k) (F.X (π s))).symm *
    (K.Pn sort R full eX ⊗ₖ (1 : Matrix (F.X (π s)) (F.X (π s)) ℂ)).submatrix
      (Equiv.prodAssoc Y (Fin k) (F.X (π s))).symm (Equiv.refl _) = 1
  rw [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← mul_kronecker_mul, (K.Pn_unitary sort R full eX).1, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- **Lemma 14.26(ii)(b), the second equation**: in the place of the last assertion of Lemma 13.18(b),
`(1_N ⊗ f_s)(β^{(s)*}_j ⊗ 1_Y) = (P_{NY}⁻¹ ⊗ 1)(1_Y ⊗ β^{(π(s))*}_j) P_{NY}`: a label leg of `L_s` led across
`Y` with the number `j` arrives with the number `j` of `L_{π(s)}`. -/
theorem oneF_beta_adjoint (s : σ) (j : Fin (F.slotCount sort s)) :
    K.oneF s * (((famWires R full).beta s j)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (K.PnOne sort R full eX s)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ ((famWires R full).beta (π s) (numShift sort full eX s j))ᴴ) *
        K.Pn sort R full eX) := by
  have h := K.Pf_beta_adjoint sort R full eX s j
  rw [Pf_eq] at h
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PnOne_iso, Matrix.one_mul]

end PermPasses

end LabelLeg

/-! ### Maps between two wires passed with the same permutation -/

section Maps

variable {Y' : Type} [Fintype Y'] [DecidableEq Y'] (K' : PermPasses F π Y')
  (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

theorem fpass_map {ψ : Matrix Y' Y ℂ} (hψ : ∀ s b a, K'.fBlock s b a * ψ = ψ * K.fBlock s b a) (a c : F.Pt) :
    passageBlock K'.fpass a c * ψ = ψ * passageBlock K.fpass a c := by
  by_cases h : a.1 = π c.1
  · obtain ⟨t, b⟩ := a
    obtain ⟨s, x⟩ := c
    simp only at h
    subst h
    exact hψ s b x
  · rw [K'.fpass_shift a c h, K.fpass_shift a c h, Matrix.zero_mul, Matrix.mul_zero]

/-- A map `ψ : Y → Y'` that commutes with the blocks of the two passages commutes with the passages of
the list wire: `P_{NY'} (1 ⊗ ψ) = (ψ ⊗ 1) P_{NY}`. -/
theorem Pn_map_fused {ψ : Matrix Y' Y ℂ} (hψ : ∀ a c, passageBlock K'.fpass a c * ψ = ψ * passageBlock K.fpass a c) :
    K'.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) =
      (ψ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * K.Pn sort R full eX := by
  have hb : K'.fpass * ((1 : Matrix F.Pt F.Pt ℂ) ⊗ₖ ψ) = (ψ ⊗ₖ (1 : Matrix F.Pt F.Pt ℂ)) * K.fpass :=
    (matrixCarrierNaturality_iff_block _ _ _).2 hψ
  have hc := orderedCablePassage_carrierNaturality K.fpass K'.fpass ψ hb (n + 2)
  have hL : K'.listCable n (tau sort full eX) * ((1 : Matrix (Fin (n + 2) → F.Pt) _ ℂ) ⊗ₖ ψ) =
      (ψ ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) _ ℂ)) * K.listCable n (tau sort full eX) := by
    unfold PermPasses.listCable
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  unfold PermPasses.Pn
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show listCoords sort R ⊗ₖ ψ = ((1 : Matrix (Fin (n + 2) → F.Pt) _ ℂ) ⊗ₖ ψ) * (listCoords sort R ⊗ₖ (1 : Matrix Y Y ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (K'.listCable n _), hL, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show ψ ⊗ₖ (listCoords sort R)ᴴ = (ψ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ (listCoords sort R)ᴴ) by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]

/-- A map `ψ : Y → Y'` with `f'_s (1 ⊗ ψ) = (ψ ⊗ 1) f_s` for every wire commutes with the passages of
the list wire: `P_{NY'} (1 ⊗ ψ) = (ψ ⊗ 1) P_{NY}`. -/
theorem Pn_map {ψ : Matrix Y' Y ℂ} (hψ : ∀ s b a, K'.fBlock s b a * ψ = ψ * K.fBlock s b a) :
    K'.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) =
      (ψ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * K.Pn sort R full eX :=
  Pn_map_fused K K' sort R full eX (fpass_map K K' hψ)

/-- Maps that commute with the blocks of the passages commute with both actions. -/
theorem map_commutes_fused {ψ : Matrix Y' Y ℂ}
    (hψ : ∀ a c, passageBlock K'.fpass a c * ψ = ψ * passageBlock K.fpass a c) (w : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) * (famAlg R).lact w =
        (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) * (famAlg R).ract (K.Pn sort R full eX) w =
        (famAlg R).ract (K'.Pn sort R full eX) w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) := by
  have inv := matrixCarrierNaturality_inverse _ _ ψ (Pn_map_fused K K' sort R full eX hψ)
    (K.Pn_unitary sort R full eX).2 (K'.Pn_unitary sort R full eX).1
  exact (famAlg R).kron_commutes _ _ ψ inv.symm w

/-- **Lemma 14.26(ii)(d)**: if `Y'` is a second wire that the family passes with the same permutation, by
passages `f'_s`, and `ψ : Y → Y'` satisfies `f'_s (1 ⊗ ψ) = (ψ ⊗ 1) f_s` for all `s`, then `1 ⊗ ψ`
commutes with both actions of `N`. -/
theorem map_commutes {ψ : Matrix Y' Y ℂ} (hψ : ∀ s b a, K'.fBlock s b a * ψ = ψ * K.fBlock s b a) (w : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) * (famAlg R).lact w =
        (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) * (famAlg R).ract (K.Pn sort R full eX) w =
        (famAlg R).ract (K'.Pn sort R full eX) w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) := by
  have inv := matrixCarrierNaturality_inverse _ _ ψ (Pn_map K K' sort R full eX hψ)
    (K.Pn_unitary sort R full eX).2 (K'.Pn_unitary sort R full eX).1
  exact (famAlg R).kron_commutes _ _ ψ inv.symm w

end Maps

/-! ### Strings and duals -/

section Strings

variable {Y' : Type} [Fintype Y'] [DecidableEq Y'] {π' : Equiv.Perm σ}

/-- **Lemma 14.26(iv), strings**: if the family passes `Y` with `π` and `Y'` with `π'`, it passes the
string `Y Y'` with `π' π`, by the composites. -/
def stringPasses (K : PermPasses F π Y) (K' : PermPasses F π' Y') : PermPasses F (π' * π) (Y × Y') where
  C := K.C.tensor K'.C
  shift := fun a c h => by
    change passageBlock (successiveCarrierPassage K.fpass K'.fpass) a c = 0
    rw [passageBlock_successiveCarrierPassage]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.1 = π c.1
    · have : a.1 ≠ π' b.1 := by
        rw [hb]; exact h
      rw [K'.fpass_shift a b this, Matrix.kronecker_zero]
    · rw [K.fpass_shift b c hb, Matrix.zero_kronecker]

theorem stringPasses_f (K : PermPasses F π Y) (K' : PermPasses F π' Y') (s : σ) (b : F.X (π' (π s)))
    (a : F.X s) :
    (stringPasses K K').fBlock s b a = ∑ h : F.X (π s), K.fBlock s h a ⊗ₖ K'.fBlock (π s) b h := by
  unfold PermPasses.fBlock stringPasses
  change passageBlock (successiveCarrierPassage K.fpass K'.fpass) _ _ = _
  rw [passageBlock_successiveCarrierPassage, sum_sigma_eq _ (π s)]
  · rfl
  · intro c hc
    rw [K.fpass_shift c ⟨s, a⟩ hc, Matrix.zero_kronecker]

theorem fpass_isPassage (K : PermPasses F π Y) : StepsDualYB.IsPassage K.fpass :=
  (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries K.fpass).2
    ⟨K.fpass_magic.hermitian, K.fpass_magic.idempotent, K.fpass_magic.rowSum, K.fpass_magic.columnSum⟩

/-- The Yang-Baxter relation for the mates, for a unitary crossing `C` (Lemma 13.10). -/
theorem mate_braid {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {C : Matrix (A × A) (A × A) ℂ} {g : Matrix (X × A) (A × X) ℂ} (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (hg : StepsDualYB.IsPassage g) (yb : ProbeHalfBraid C g g) :
    ProbeHalfBraid C (StepsDualYB.mate g) (StepsDualYB.mate g) := by
  have inv := StepsDualYB.probeHalfBraid_adjoint iso coiso yb
  have hgb := StepsDualYB.passageBlock_mate_of_hermitian g (StepsDualYB.blocks_of_isPassage hg).hermitian
  have hgH : ∀ a x, (passageBlock g a x)ᴴ = passageBlock g a x :=
    fun a x => ((StepsDualYB.blocks_of_isPassage hg).hermitian a x).eq
  intro p u q v
  have h := congrArg Matrix.conjTranspose (inv v q u p)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hgH, Matrix.conjTranspose_apply, star_star] at h
  simp only [hgb, ← Matrix.transpose_mul, ← Matrix.transpose_smul, ← Matrix.transpose_sum]
  exact congrArg Matrix.transpose h.symm

/-- **Lemma 14.26(iv), duals**: if the family passes `Y` with `π`, it passes the dual of `Y` (the same
space with the dual basis) with `π⁻¹`, by the mates of the `f_s`. -/
def dualPasses (K : PermPasses F π Y) : PermPasses F π⁻¹ Y where
  C :=
    { pass := fun _ => StepsDualYB.mate K.fpass
      unitary := fun _ => ⟨(StepsDualYB.mate_isPassage (fpass_isPassage K)).1,
        (StepsDualYB.mate_isPassage (fpass_isPassage K)).2.1⟩
      magic := fun _ => StepsDualYB.blocks_of_isPassage (StepsDualYB.mate_isPassage (fpass_isPassage K))
      braid := fun _ _ => mate_braid (F.fusedCross_magic.unitary).1 (F.fusedCross_magic.unitary).2
        (fpass_isPassage K) K.fpass_braid }
  shift := fun a c h => by
    change passageBlock (StepsDualYB.mate K.fpass) a c = 0
    rw [StepsDualYB.passageBlock_mate]
    have h' : c.1 ≠ π a.1 := by
      intro e; apply h; rw [e]; simp
    rw [K.fpass_shift c a h']
    ext; simp

end Strings

/-! ### The cup of a wire and the passages of the list wire (Lemma 14.26(iv)) -/

section Cups

/-- **The trivial wire `ℂ`**, passed by every wire of the family by the identity, read as a passage with the
permutation `π⁻¹ π`. -/
def trivialPass : PermPasses F (π⁻¹ * π) Unit where
  C := CodeFamily.Carrier.unitC F.fused
  shift := fun a c h => by
    have := CodeFamily.Carrier.unitC_block (F := F.fused) () a c
    rw [if_neg] at this
    · exact this
    · rintro rfl; exact h (by simp)

theorem trivialPass_block (a c : F.Pt) :
    passageBlock (trivialPass (F := F) (π := π)).fpass a c = if a = c then 1 else 0 :=
  CodeFamily.Carrier.unitC_block (F := F.fused) () a c

/-- The cup `∑_y e_y ⊗ e_y` of `Y ⊗ Ȳ`, as a map from the trivial wire. -/
def stringCupY : Matrix (Y × Y) Unit ℂ := StepsDualYB.mateCup

theorem kron_transpose_cup (X Z : Matrix Y Y ℂ) :
    (X ⊗ₖ Zᵀ) * stringCupY = Matrix.of fun p (_ : Unit) => (X * Z) p.1 p.2 := by
  ext ⟨u, v⟩ e
  simp only [stringCupY, StepsDualYB.mateCup, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem cup_transpose_kron (X Z : Matrix Y Y ℂ) :
    stringCupYᴴ * (X ⊗ₖ Zᵀ) = Matrix.of fun (_ : Unit) p => (Z * X) p.2 p.1 := by
  ext e ⟨u, v⟩
  simp only [stringCupY, StepsDualYB.mateCup, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cup_block (a c : F.Pt) :
    passageBlock (stringPasses K (dualPasses K)).fpass a c * stringCupY =
      stringCupY * passageBlock (trivialPass (F := F) (π := π)).fpass a c := by
  have hmate : ∀ a' h, passageBlock (StepsDualYB.mate K.fpass) a' h = (passageBlock K.fpass h a')ᵀ :=
    StepsDualYB.passageBlock_mate_of_hermitian _ K.fpass_magic.hermitian
  change passageBlock (successiveCarrierPassage K.fpass (StepsDualYB.mate K.fpass)) a c * stringCupY = _
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul, trivialPass_block]
  simp only [hmate, kron_transpose_cup, K.fpass_magic.rowProduct]
  ext ⟨u, v⟩ e
  simp only [Matrix.sum_apply, Matrix.of_apply]
  by_cases h : c = a
  · subst h
    simp only [ite_true, Matrix.mul_one]
    rw [← Matrix.sum_apply, K.fpass_magic.columnSum]
    rfl
  · simp [h, Ne.symm h]

theorem pairing_block (a c : F.Pt) :
    passageBlock (trivialPass (F := F) (π := π)).fpass a c * stringCupYᴴ =
      stringCupYᴴ * passageBlock (stringPasses K (dualPasses K)).fpass a c := by
  have hmate : ∀ a' h, passageBlock (StepsDualYB.mate K.fpass) a' h = (passageBlock K.fpass h a')ᵀ :=
    StepsDualYB.passageBlock_mate_of_hermitian _ K.fpass_magic.hermitian
  change _ = stringCupYᴴ * passageBlock (successiveCarrierPassage K.fpass (StepsDualYB.mate K.fpass)) a c
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, trivialPass_block]
  simp only [hmate, cup_transpose_kron, K.fpass_magic.rowProduct]
  ext e ⟨u, v⟩
  simp only [Matrix.sum_apply, Matrix.of_apply]
  by_cases h : a = c
  · subst h
    simp only [ite_true, Matrix.one_mul]
    rw [← Matrix.sum_apply, K.fpass_magic.columnSum]
    simp [stringCupY, StepsDualYB.mateCup, Matrix.one_apply, eq_comm]
  · simp [h]

variable (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX2 : ∀ s, F.X s ≃ F.X ((π⁻¹ * π) s))

/-- **Lemma 14.26(iv), the cup**: the family passes the string `Y Ȳ` with `π⁻¹ π` by the composites of the
`f_s` and their mates, and the cup of `Y` commutes with the passages of the list wire:
`P_{N, Y Ȳ} (1 ⊗ cup) = (cup ⊗ 1) P_{N, ℂ}`, and `1 ⊗ cup` commutes with both actions of `N`. -/
theorem cup_commutes (w : Fin k → ℂ) :
    (stringPasses K (dualPasses K)).Pn sort R full eX2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))) =
        ((stringCupY (Y := Y)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (trivialPass (F := F) (π := π)).Pn sort R full eX2 ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))) * (famAlg R).lact w =
        (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))) ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))) * (famAlg R).ract ((trivialPass (F := F) (π := π)).Pn sort R full eX2) w =
        (famAlg R).ract ((stringPasses K (dualPasses K)).Pn sort R full eX2) w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))) :=
  ⟨Pn_map_fused trivialPass (stringPasses K (dualPasses K)) sort R full eX2 (cup_block K),
    map_commutes_fused trivialPass (stringPasses K (dualPasses K)) sort R full eX2 (cup_block K) w⟩

/-- **Lemma 14.26(iv), the pairing**: the pairing of `Y` commutes with the passages of the list wire. -/
theorem pairing_commutes (w : Fin k → ℂ) :
    (trivialPass (F := F) (π := π)).Pn sort R full eX2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))ᴴ) =
        ((stringCupY (Y := Y))ᴴ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (stringPasses K (dualPasses K)).Pn sort R full eX2 ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))ᴴ) * (famAlg R).lact w =
        (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))ᴴ) ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))ᴴ) * (famAlg R).ract ((stringPasses K (dualPasses K)).Pn sort R full eX2) w =
        (famAlg R).ract ((trivialPass (F := F) (π := π)).Pn sort R full eX2) w *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (stringCupY (Y := Y))ᴴ) :=
  ⟨Pn_map_fused (stringPasses K (dualPasses K)) trivialPass sort R full eX2 (pairing_block K),
    map_commutes_fused (stringPasses K (dualPasses K)) trivialPass sort R full eX2 (pairing_block K) w⟩

end Cups

end SymPlGH.Paper.StepsPermuted
