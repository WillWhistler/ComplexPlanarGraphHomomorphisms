module

public import SymPlGH.Problem.FourierStarReadout
public import SymPlGH.Problem.Odd.OddSweepCubeKernel
public import SymPlGH.Problem.Flat.FlatPowerSums

/-!
# Phases of the Fourier star

If the translated third side accounts for the norm of a star slice,
Parseval forces all phases in each column restriction fibre to agree.
The normalized Fourier value then has one unit phase per character.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {A G I : Type*}
variable [AddCommGroup A] [Fintype A] [AddCommGroup G] [Finite G] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ} {side₁ side₂ side₃ : AddSubgroup A}

/-- A single full slice and a third-side character chart force constant
phase on the restriction fibres of all columns. -/
theorem exists_spectrumAverage_of_star_slice
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (base₁ base₂ base₃ : G) (embed : A →+ G)
    (column : Fin q → AddChar G ℂ) (label : Fin q → I)
    (entry₁ : ∀ a j, H (row₁ a) j = column j (base₁ + embed a.val))
    (entry₂ : ∀ a j, H (row₂ a) j = column j (base₂ + embed a.val))
    (entry₃ : ∀ a j, H (row₃ a) j = column j (base₃ + embed a.val))
    (restricts : ∀ u j, column j (embed u) = spectrum (label j) u)
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (thirdRead : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (full : (∑ c, ‖universalStar H (row₁ 0) (row₂ 0) (row₃ c)‖ ^ 2) = 1) :
    ∃ phase : I → ℂ,
      (∀ i, ∃ j, label j = i ∧ column j (2 • base₂ - base₁ - base₃) = phase i) ∧
      (∀ j, column j (2 • base₂ - base₁ - base₃) = phase (label j)) ∧
      (∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
        spectrumAverage spectrum phase (2 • b.val - a.val - c.val)) := by
  let δ (j : Fin q) := column j (2 • base₂ - base₁ - base₃)
  let raw (i : I) : ℂ := ∑ j : {j // label j = i}, δ j.val
  let i₀ := third.coords.symm 0
  let _ : Nonempty I := ⟨i₀⟩
  let width := Nat.card {j // label j = i₀}
  have read (i : I) (c : side₃) : spectrum i c.val = third.coords i c := by
    rw [← third.agrees, thirdRead, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype]
  have counts (i : I) : Nat.card {j // label j = i} * Fintype.card I = q :=
    card_characterColumnFibre_mul_eq_order H hadamard row₃ base₃ embed column label third.coords entry₃
      (fun a j => (restricts _ j).trans (read _ a)) i
  have order : width * Fintype.card I = q := counts i₀
  have cardLive : 0 < Fintype.card I := Fintype.card_pos
  have qPositive : 0 < q := (row₃ 0).isLt.pos
  have widthPositive : 0 < width := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, zero_mul] at order
    exact qPositive.ne' order.symm
  have common (i : I) : Nat.card {j // label j = i} = width :=
    Nat.eq_of_mul_eq_mul_right cardLive ((counts i).trans order.symm)
  let weight (ψ : AddChar side₃ ℂ) := raw (third.coords.symm ψ)
  have slice (c : side₃) : universalStar H (row₁ 0) (row₂ 0) (row₃ c) =
      (q : ℂ)⁻¹ * spectrumFourier weight c := by
    rw [universalStar_eq_spectrumSum_characterFibres H row₁ row₂ row₃ base₁ base₂ base₃ embed
      column label spectrum entry₁ entry₂ entry₃ restricts]
    have fourier : spectrumFourier weight c = ∑ i, raw i * conj (third.coords i c) := by
      unfold spectrumFourier
      rw [← third.coords.sum_comp (fun ψ => weight ψ * conj (ψ c))]
      simp only [weight, Equiv.symm_apply_apply]
    rw [fourier]
    change (q : ℂ)⁻¹ * (∑ i, raw i * spectrum i (2 • (0 : A) - 0 - c.val)) = _
    simp only [nsmul_zero, sub_zero, zero_sub, AddChar.map_neg_eq_conj, read]
  have normTotal := full
  simp only [slice, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum,
    sum_norm_sq_spectrumFourier] at normTotal
  have card : Fintype.card side₃ = Fintype.card I :=
    AddChar.card_eq.symm.trans (Fintype.card_congr third.coords).symm
  have qLive : (q : ℝ) ≠ 0 := by exact_mod_cast qPositive.ne'
  rw [card, ← third.coords.sum_comp (fun ψ => ‖weight ψ‖ ^ 2)] at normTotal
  simp only [weight, Equiv.symm_apply_apply, inv_pow, inv_mul_eq_div] at normTotal
  have energy : (Fintype.card I : ℝ) * ∑ i, ‖raw i‖ ^ 2 = (q : ℝ) ^ 2 := by
    exact (div_eq_one_iff_eq (pow_ne_zero _ qLive)).mp normTotal
  have upper (i : I) : ‖raw i‖ ≤ (width : ℝ) := by
    unfold raw
    calc
      _ ≤ ∑ j : {j // label j = i}, ‖δ j.val‖ := norm_sum_le _ _
      _ = _ := by simp only [δ, AddChar.norm_apply, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, common]
  have equality : (∑ i, ‖raw i‖ ^ 2) = ∑ _ : I, (width : ℝ) ^ 2 := by
    have realCard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast cardLive.ne'
    apply mul_left_cancel₀ realCard
    have realOrder : (width : ℝ) * Fintype.card I = q := by exact_mod_cast order
    rw [energy, ← realOrder, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have squared (i : I) : ‖raw i‖ ^ 2 = (width : ℝ) ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun j _ => pow_le_pow_left₀ (norm_nonneg (raw j)) (upper j) 2).mp
      equality i (Finset.mem_univ _)
  have saturated (i : I) : ‖raw i‖ = Fintype.card {j // label j = i} := by
    rw [← Nat.card_eq_fintype_card, common]
    exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp (squared i)
  have inhabited (i : I) : Nonempty {j // label j = i} := by
    apply Fintype.card_pos_iff.mp
    rwa [← Nat.card_eq_fintype_card, common]
  let pick (i : I) := Classical.choice (inhabited i)
  let phase (i : I) := δ (pick i).val
  have same (i : I) (j : {j // label j = i}) : δ j.val = phase i := by
    let _ : Nonempty {j // label j = i} := inhabited i
    exact eq_of_norm_sum_eq_card (fun j : {j // label j = i} => δ j.val)
      (fun j => (column j.val).norm_apply _) (saturated i) j (pick i)
  have coefficient (i : I) : raw i = (width : ℂ) * phase i := by
    simp only [raw, same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, common]
  refine ⟨phase, fun i => ⟨(pick i).val, (pick i).property, rfl⟩,
    fun j => same (label j) ⟨j, rfl⟩, ?_⟩
  intro a b c
  rw [universalStar_eq_spectrumSum_characterFibres H row₁ row₂ row₃ base₁ base₂ base₃ embed
    column label spectrum entry₁ entry₂ entry₃ restricts]
  change (q : ℂ)⁻¹ * (∑ i, raw i * spectrum i (2 • b.val - a.val - c.val)) = _
  simp only [coefficient, mul_assoc, ← Finset.mul_sum, spectrumAverage, spectrumSum]
  have complexOrder : (width : ℂ) * Fintype.card I = q := by exact_mod_cast order
  have widthLive : (width : ℂ) ≠ 0 := by exact_mod_cast widthPositive.ne'
  rw [← complexOrder, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ widthLive, div_eq_mul_inv]
  exact mul_comm _ _

end SymPlGH.TwoSorted
