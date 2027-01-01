module

public import SymPlGH.Problem.Odd.OddStarHadamard
public import SymPlGH.Problem.Odd.OddSweepCharacterBasis

/-!
# Character restrictions in a Hadamard star

A row chart on a subgroup detects the size of each column restriction
fibre. The star on three translated charts reads the sums of their
phase factors over those fibres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {A G I : Type*}
variable [AddCommGroup A] [Fintype A] [AddCommGroup G] [Finite G] [Fintype I]

/-- A chart reading the full dual of a row subgroup gives column
restriction fibres of size (q/|I|). -/
theorem card_characterColumnFibre_mul_eq_order
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    {side : AddSubgroup A} (row : side ↪ Fin q) (offset : G) (embed : A →+ G)
    (column : Fin q → AddChar G ℂ) (label : Fin q → I)
    (read : I ≃ AddChar side ℂ)
    (entry : ∀ a j, H (row a) j = column j (offset + embed a.val))
    (restricts : ∀ a j, column j (embed a.val) = read (label j) a)
    (i : I) : Nat.card {j // label j = i} * Fintype.card I = q := by
  have rowSum (a : side) : (∑ j, read (label j) a) = if a = 0 then (q : ℂ) else 0 := by
    calc
      _ = complexRowPairing H (row a) (row 0) := by
        unfold complexRowPairing
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have unit : column j offset * conj (column j offset) = 1 := by
          rw [Complex.mul_conj', (column j).norm_apply]
          norm_num
        rw [entry, entry, show (0 : side).val = (0 : A) from rfl, map_zero, add_zero, AddChar.map_add_eq_mul, restricts]
        rw [Complex.star_def, mul_right_comm, unit, one_mul]
      _ = _ := by simpa only [row.injective.eq_iff] using
        complexRowPairing_hadamard H hadamard (row a) (row 0)
  have card : Fintype.card side = Fintype.card I :=
    AddChar.card_eq.symm.trans (Fintype.card_congr read).symm
  apply Nat.cast_inj (R := ℂ).mp
  calc
    (↑(Nat.card {j // label j = i} * Fintype.card I) : ℂ) =
        ∑ j : Fin q, ∑ a : side, conj (read i a) * read (label j) a := by
      simp only [addChar_sum_conj_mul, read.injective.eq_iff]
      rw [← card, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
      have filter_eq : (Finset.univ.filter fun j : Fin q => i = label j) =
          (Finset.univ.filter fun j : Fin q => label j = i) := by
        ext j
        simp only [Finset.mem_filter, eq_comm]
      rw [filter_eq]
    _ = ∑ a : side, conj (read i a) * ∑ j, read (label j) a := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = q := by simp [rowSum, mul_ite]

omit [Fintype A] in
/-- The star over translated subgroup rows is the Fourier sum of
the average phase contribution of the actual columns of each
restricted character. -/
theorem universalStar_eq_spectrumSum_characterFibres
    (H : Matrix (Fin q) (Fin q) ℂ) {side₁ side₂ side₃ : AddSubgroup A}
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (base₁ base₂ base₃ : G) (embed : A →+ G)
    (column : Fin q → AddChar G ℂ) (label : Fin q → I) (spectrum : I ↪ AddChar A ℂ)
    (entry₁ : ∀ a j, H (row₁ a) j = column j (base₁ + embed a.val))
    (entry₂ : ∀ a j, H (row₂ a) j = column j (base₂ + embed a.val))
    (entry₃ : ∀ a j, H (row₃ a) j = column j (base₃ + embed a.val))
    (restricts : ∀ u j, column j (embed u) = spectrum (label j) u)
    (a : side₁) (b : side₂) (c : side₃) :
    universalStar H (row₁ a) (row₂ b) (row₃ c) =
      (q : ℂ)⁻¹ * ∑ i, (∑ j : {j // label j = i}, column j.val (2 • base₂ - base₁ - base₃)) *
        spectrum i (2 • b.val - a.val - c.val) := by
  let shift := (2 : ℕ) • base₂ - base₁ - base₃
  let u := (2 : ℕ) • b.val - a.val - c.val
  have split :
      2 • (base₂ + embed b.val) - (base₁ + embed a.val) - (base₃ + embed c.val) =
        shift + embed u := by
    dsimp only [shift, u]
    simp only [map_sub, map_nsmul, nsmul_add]
    abel
  have factor (j : Fin q) : star (H (row₁ a) j) * H (row₂ b) j ^ 2 * star (H (row₃ c) j) =
      column j shift * spectrum (label j) u := by
    rw [← restricts u j, ← AddChar.map_add_eq_mul, ← split]
    simp only [entry₁, entry₂, entry₃, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_nsmul_eq_pow, AddChar.map_neg_eq_conj, Complex.star_def]
    ring
  unfold universalStar
  simp only [factor]
  congr 1
  rw [← (Equiv.sigmaFiberEquiv label).sum_comp (fun j => column j shift * spectrum (label j) u),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have read : label j.val = i := j.property
  change column j.val shift * spectrum (label j.val) u = column j.val shift * spectrum i u
  rw [read]

end SymPlGH.TwoSorted
