module

public import SymPlGH.Paper.Section14StepsOtherPassageChannel
public import SymPlGH.Paper.Section14StepsSquareRange

/-!
# The passage of the square classes through a displacement wire: the channel (Lemma 14.24 (C))

Let `c_{J'J}` be an array of orthogonal projections on the colours with sum `1` in every row and column,
carrying the constant vector across (`c_{J'J} 𝟙 = [J = J'] 𝟙`): the entries of a passage `c ∈ 𝒱` of the
wire of the square classes through the colour wire of a side. Its induced passage on the matrices of the
colour wire is `ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}` (`chat`). For a displacement wire `𝕄 = W 𝒜`,
the family `m^{-1/2} ĉ_{J'J}(W E_g)` (`chatFamilyW`, `m` the number of square classes) is unital, preserves
the trace and fixes `𝟙𝟙^*`; when it has a normal form, `ĉ_{J'J}` carries `𝕄` into itself
(`chat_mem_of_normal`), "with `c` in place of the passage of `C`" in the argument of Lemma 14.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsClassChannel

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsOtherPassageChannel SymPlGH.Paper.StepsSquareRange
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

local notation "mm" => (Fintype.card Λ : ℂ)

/-- **The induced passage on the matrices**: `ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}`. -/
def chat (c : Λ → Λ → Matrix ι ι ℂ) (J' J : Λ) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ J'', c J'' J * Z * c J'' J'

variable {c : Λ → Λ → Matrix ι ι ℂ} (hc : PassageArray c)
  (hones : ∀ J' J, c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))

theorem chat_smul (J' J : Λ) (a : ℂ) (Y : Matrix ι ι ℂ) : chat c J' J (a • Y) = a • chat c J' J Y := by
  simp only [chat, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

include hc in
theorem sum_c_mul_c (J₁ J₂ : Λ) : ∑ J, c J₁ J * c J₂ J = if J₁ = J₂ then 1 else 0 := by
  simp only [hc.col]
  split_ifs with h
  · exact hc.rowSum J₁
  · simp

include hc in
theorem sum_chat (X : Matrix ι ι ℂ) : ∑ J', ∑ J, chat c J' J X = mm • X := by
  simp only [chat]
  have e1 : ∀ J', ∑ J, ∑ J'', c J'' J * X * c J'' J' = ∑ J'', X * c J'' J' := fun J' => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J'' _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hc.rowSum J'', Matrix.one_mul]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, hc.rowSum, Matrix.mul_one, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ _ X).symm

include hc in
theorem sum_chat_adj_mul (J' : Λ) (F : Matrix ι ι ℂ) :
    ∑ J, (chat c J' J F)ᴴ * chat c J' J F = ∑ a, c a J' * (Fᴴ * F) * c a J' := by
  have e : ∀ J, (chat c J' J F)ᴴ * chat c J' J F =
      ∑ a, ∑ b, c a J' * Fᴴ * (c a J * c b J) * F * c b J' := by
    intro J
    simp only [chat, conjTranspose_sum, conjTranspose_mul, hc.herm, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    exact Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_c_mul_c hc]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mul_assoc]

include hc in
theorem sum_chat_mul_adj (J : Λ) (F : Matrix ι ι ℂ) :
    ∑ J', chat c J' J F * (chat c J' J F)ᴴ = ∑ a, c a J * (F * Fᴴ) * c a J := by
  have e : ∀ J', chat c J' J F * (chat c J' J F)ᴴ =
      ∑ a, ∑ b, c a J * F * (c a J' * c b J') * Fᴴ * c b J := by
    intro J'
    simp only [chat, conjTranspose_sum, conjTranspose_mul, hc.herm, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    exact Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_c_mul_c hc]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mul_assoc]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d} (M : DisplacementWire A)

variable (c) in
/-- **The Kraus family of the map closed with the square classes**: `m^{-1/2} ĉ_{J'J}(W E_g)`. -/
def chatFamilyW : Λ × Λ × Fin r → Matrix ι ι ℂ := fun p =>
  (sqd (Fintype.card Λ))⁻¹ • chat c p.1 p.2.1 (M.W * A.E p.2.2)

theorem sqd_cardΛ_inv_sq [Nonempty Λ] :
    star ((sqd (Fintype.card Λ))⁻¹) * (sqd (Fintype.card Λ))⁻¹ = mm⁻¹ := by
  rw [star_inv₀, show star (sqd (Fintype.card Λ)) = sqd (Fintype.card Λ) from conj_sqd, ← mul_inv, sqd_sq]

include hc in
/-- **The closed map preserves the trace.** -/
theorem chatFamilyW_tp [Nonempty Λ] : ∑ p, (chatFamilyW c M p)ᴴ * chatFamilyW c M p = 1 := by
  simp only [chatFamilyW, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fintype.sum_prod_type]
  simp only [← Finset.smul_sum]
  rw [show (∑ J', ∑ J, ∑ g, (chat c J' J (M.W * A.E g))ᴴ * chat c J' J (M.W * A.E g)) =
      ∑ J', ∑ g, ∑ J, (chat c J' J (M.W * A.E g))ᴴ * chat c J' J (M.W * A.E g) from
    Finset.sum_congr rfl fun J' _ => Finset.sum_comm]
  simp only [sum_chat_adj_mul hc]
  have e : ∀ J', ∑ g, ∑ a, c a J' * ((M.W * A.E g)ᴴ * (M.W * A.E g)) * c a J' = 1 := by
    intro J'
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, WE_adj_sum, Matrix.mul_one]
    simp only [hc.col, if_pos rfl]
    exact hc.colSum J'
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, sqd_cardΛ_inv_sq]
  have hn : mm ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_one, show ((Fintype.card Λ : Matrix ι ι ℂ)) = mm • (1 : Matrix ι ι ℂ) from
    ((Nat.cast_smul_eq_nsmul ℂ _ _).trans (nsmul_one _)).symm, smul_smul, inv_mul_cancel₀ hn, one_smul]

include hc in
/-- **The closed map is unital.** -/
theorem chatFamilyW_unital [Nonempty Λ] : ∑ p, chatFamilyW c M p * (chatFamilyW c M p)ᴴ = 1 := by
  simp only [chatFamilyW, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fintype.sum_prod_type]
  simp only [← Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [show (∑ J, ∑ J', ∑ g, chat c J' J (M.W * A.E g) * (chat c J' J (M.W * A.E g))ᴴ) =
      ∑ J, ∑ g, ∑ J', chat c J' J (M.W * A.E g) * (chat c J' J (M.W * A.E g))ᴴ from
    Finset.sum_congr rfl fun J _ => Finset.sum_comm]
  simp only [sum_chat_mul_adj hc]
  have e : ∀ J, ∑ g, ∑ a, c a J * ((M.W * A.E g) * (M.W * A.E g)ᴴ) * c a J = 1 := by
    intro J
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, WE_sum_adj, Matrix.mul_one]
    simp only [hc.col, if_pos rfl]
    exact hc.colSum J
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sqd_cardΛ_inv_sq]
  have hn : mm ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_one, show ((Fintype.card Λ : Matrix ι ι ℂ)) = mm • (1 : Matrix ι ι ℂ) from
    ((Nat.cast_smul_eq_nsmul ℂ _ _).trans (nsmul_one _)).symm, smul_smul, inv_mul_cancel₀ hn, one_smul]

include hones in
theorem chat_mulVec_one (J' J : Λ) (F : Matrix ι ι ℂ) :
    chat c J' J F *ᵥ (fun _ : ι => (1 : ℂ)) = c J' J *ᵥ (F *ᵥ fun _ : ι => (1 : ℂ)) := by
  simp only [chat, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hones]
  rw [Finset.sum_eq_single J' (fun b _ hb => by simp [hb]) (by simp)]
  simp

include hones in
/-- **The closed map fixes `𝟙𝟙^*`.** -/
theorem chatFamilyW_ones [Nonempty Λ] : kraus (chatFamilyW c M) ones = ones := by
  have v : ∀ p : Λ × Λ × Fin r, chatFamilyW c M p *ᵥ (fun _ => (1 : ℂ)) =
      if p.1 = p.2.1 ∧ p.2.2 = 0 then (sqd (Fintype.card Λ))⁻¹ • (fun _ => (1 : ℂ)) else 0 := by
    rintro ⟨J', J, g⟩
    simp only [chatFamilyW, smul_mulVec, chat_mulVec_one hones, ← Matrix.mulVec_mulVec, E_mulVec_one]
    by_cases hg : g = 0
    · simp only [hg, if_true, M.fixOne, hones]
      by_cases hy : J' = J <;> simp [hy]
    · simp [hg]
  simp only [kraus, mul_ones_mul_adj, v]
  ext i j
  simp only [Matrix.sum_apply, Matrix.of_apply, Fintype.sum_prod_type, ones]
  rw [Finset.sum_comm]
  simp only [apply_ite (fun w : ι → ℂ => w i), apply_ite (fun w : ι → ℂ => star (w j)), Pi.smul_apply, smul_eq_mul,
    mul_one, Pi.zero_apply, star_zero, ite_and]
  have hn : mm ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc _ = ∑ _x : Λ, star (sqd (Fintype.card Λ))⁻¹ * (sqd (Fintype.card Λ))⁻¹ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
        rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
        simp only [if_true]
        ring
    _ = 1 := by
        rw [sqd_cardΛ_inv_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

include hc hones in
/-- **`ĉ_{J'J}` carries `𝕄` into itself**, when the closed map (the family `chatFamilyW`) has a normal form. -/
theorem chat_mem_of_normal [Nonempty ι] [Nonempty Λ]
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi (chatFamilyW c M)))
    (hleast : ∀ Y ∈ comm {X | psi (chatFamilyW c M) X = X}, ∃ e, Y = comb A e) (J' J : Λ) (g : Fin r) :
    chat c J' J (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  obtain ⟨W₁, _, _, hform⟩ := normal_form A (chatFamilyW c M) (chatFamilyW_tp hc M)
    (chatFamilyW_unital hc M) finite (chatFamilyW_ones hones M) hleast
  set B := {X | psi (chatFamilyW c M) X = X}
  have hspan : Submodule.span ℂ (Set.range (chatFamilyW c M)) =
      Submodule.span ℂ (Set.range fun k : Cls A B => W₁ * Ep A B k) :=
    kraus_span_eq _ _ fun X => by
      rw [hform]; simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]
  have dn : d ≠ 0 := by
    intro h0
    have cd := card_eq A
    rw [h0, mul_zero] at cd
    exact Fintype.card_ne_zero cd
  have hn : sqd (Fintype.card Λ) ≠ 0 := sqd_ne_zero' Fintype.card_ne_zero
  have hd : sqd d ≠ 0 := sqd_ne_zero' dn
  have nn0 : mm ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have le : Submodule.span ℂ (Set.range (basis M)) ≤ Submodule.span ℂ (Set.range (chatFamilyW c M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨g', rfl⟩
    have e : basis M g' = ((sqd d)⁻¹ * (sqd (Fintype.card Λ))⁻¹) •
        ∑ J', ∑ J, chatFamilyW c M (J', J, g') := by
      simp only [chatFamilyW, ← Finset.smul_sum, smul_smul, sum_chat hc, basis]
      congr 1
      have s2 := sqd_sq (d := Fintype.card Λ)
      field_simp
      linear_combination s2
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun J' _ => Submodule.sum_mem _ fun J _ =>
      Submodule.subset_span ⟨_, rfl⟩)
  have eq : Submodule.span ℂ (Set.range (basis M)) = Submodule.span ℂ (Set.range (chatFamilyW c M)) := by
    refine Submodule.eq_of_le_of_finrank_le le ?_
    rw [finrank_span_eq_card (basis_linearIndependent M), Fintype.card_fin, hspan]
    refine (finrank_range_le_card _).trans ?_
    exact (Fintype.card_le_of_surjective (Quotient.mk (rel A B)) Quotient.mk_surjective).trans
      (by rw [Fintype.card_fin])
  rw [eq]
  have : chat c J' J (basis M g) = ((sqd d)⁻¹ * sqd (Fintype.card Λ)) • chatFamilyW c M (J', J, g) := by
    simp only [chatFamilyW, basis, chat_smul, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end SymPlGH.Paper.StepsClassChannel
