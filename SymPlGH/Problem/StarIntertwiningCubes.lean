module

public import SymPlGH.Problem.MinimalStarCube

/-!
# Flat star cubes from diagonal intertwiners

The diagonal mixed star products force rows that meet a column to
have equal moduli. A common nonzero entry forces two middle
colours to use the same rectangle, whose width is their number.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical ComplexConjugate

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}

/-- The entry identity obtained by diagonalizing the mixed product
of two unitary star slices with one diagonal column weight. -/
def StarIntertwining (H : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ h k c d : Fin q, ∃ scalar : ℂ, ∀ a : Fin q,
    universalStar H a h c * conj (universalStar H a k c) * universalStar H a k d =
      scalar * universalStar H a h d

namespace StarIntertwining

variable (laws : StarIntertwining H)

include laws

/-- Stars sharing a column have equal modulus. -/
theorem norm_eq_of_shared_column {a b h c : Fin q}
    (liveA : universalStar H a h c ≠ 0) (liveB : universalStar H b h c ≠ 0) (d : Fin q) :
    ‖universalStar H a h d‖ = ‖universalStar H b h d‖ := by
  obtain ⟨scalar, read⟩ := laws h h d c
  have eq := (mul_right_cancel₀ liveA (read a)).trans (mul_right_cancel₀ liveB (read b)).symm
  rw [Complex.mul_conj', Complex.mul_conj'] at eq
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective eq)

/-- Stars sharing a column are nonzero together. -/
theorem live_iff_of_shared_column {a b h c : Fin q}
    (liveA : universalStar H a h c ≠ 0) (liveB : universalStar H b h c ≠ 0) (d : Fin q) :
    universalStar H a h d ≠ 0 ↔ universalStar H b h d ≠ 0 := by
  calc
    _ ↔ ‖universalStar H a h d‖ ≠ 0 := norm_ne_zero_iff.symm
    _ ↔ ‖universalStar H b h d‖ ≠ 0 := by rw [laws.norm_eq_of_shared_column liveA liveB d]
    _ ↔ _ := norm_ne_zero_iff

/-- The rows meeting a common column are the same for the two
slices through a shared nonzero entry. -/
theorem column_live_of_shared_cell {a h k c : Fin q}
    (liveH : universalStar H a h c ≠ 0) (LiveK : universalStar H a k c ≠ 0)
    {b : Fin q} (liveB : universalStar H b h c ≠ 0) : universalStar H b k c ≠ 0 := by
  obtain ⟨scalar, read⟩ := laws h k c c
  have weight (x : Fin q) (live : universalStar H x h c ≠ 0) :
      conj (universalStar H x k c) * universalStar H x k c = scalar := by
    apply mul_right_cancel₀ live
    rw [← read x]
    ring
  have coefficient : scalar ≠ 0 := by
    rw [← weight a liveH]
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr LiveK) LiveK
  intro zero
  have contradiction := weight b liveB
  rw [zero, mul_zero] at contradiction
  exact coefficient contradiction.symm

/-- The columns meeting a common row are the same for the two
slices through a shared nonzero entry. -/
theorem row_live_of_shared_cell {a h k c : Fin q}
    (liveH : universalStar H a h c ≠ 0) (LiveK : universalStar H a k c ≠ 0)
    {d : Fin q} (liveD : universalStar H a k d ≠ 0) : universalStar H a h d ≠ 0 := by
  obtain ⟨scalar, read⟩ := laws h k c d
  intro zero
  have contradiction := read a
  rw [zero, mul_zero] at contradiction
  exact mul_ne_zero (mul_ne_zero liveH ((map_ne_zero (starRingEnd ℂ)).mpr LiveK)) liveD contradiction

omit laws in
private theorem sum_norm_sq_on_support {V : Type*} [Fintype V] (S : Finset V) (f : V → ℂ)
    (total : ∑ i, ‖f i‖ ^ 2 = 1) (zero : ∀ i ∉ S, f i = 0) :
    ∑ i ∈ S, ‖f i‖ ^ 2 = 1 := by
  rw [← total]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ off
  simp [zero i off]

/-- Diagonal intertwiners supply the flat cube cover of all
nonzero nonsaturated star values. -/
theorem covers_of_intertwining (hadamard : H.IsHadamard)
    (period : ℕ) (odd : Odd period) (torsion : ∀ i j, H i j ^ period = 1) :
    FlatStarCube.Covers H := by
  intro a h c live unsaturated
  let U := universalStar H
  let X := Finset.univ.filter (fun x => U x h c ≠ 0)
  let Y := Finset.univ.filter (fun b => U a b c ≠ 0)
  let Z := Finset.univ.filter (fun z => U a h z ≠ 0)
  have firstMember (x : Fin q) : x ∈ X ↔ U x h c ≠ 0 := by simp [X]
  have middleMember (b : Fin q) : b ∈ Y ↔ U a b c ≠ 0 := by simp [Y]
  have lastMember (z : Fin q) : z ∈ Z ↔ U a h z ≠ 0 := by simp [Z]
  have aIn := (firstMember a).mpr live
  have hIn := (middleMember h).mpr live
  have cIn := (lastMember c).mpr live
  have countPositive : 0 < X.card := Finset.card_pos.mpr ⟨a, aIn⟩
  have countLive : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr countPositive.ne'
  have xSupport (b : Fin q) (bIn : b ∈ Y) (x : Fin q) : x ∈ X ↔ U x b c ≠ 0 := by
    have liveB := (middleMember b).mp bIn
    exact ⟨fun inside => laws.column_live_of_shared_cell live liveB ((firstMember x).mp inside),
      fun nz => (firstMember x).mpr (laws.column_live_of_shared_cell liveB live nz)⟩
  have zSupport (b : Fin q) (bIn : b ∈ Y) (z : Fin q) : z ∈ Z ↔ U a b z ≠ 0 := by
    have liveB := (middleMember b).mp bIn
    exact ⟨fun inside => laws.row_live_of_shared_cell liveB live ((lastMember z).mp inside),
      fun nz => (lastMember z).mpr (laws.row_live_of_shared_cell live liveB nz)⟩
  have cell (b : Fin q) (bIn : b ∈ Y) (z : Fin q) (zIn : z ∈ Z) (x : Fin q) :
      U x b z ≠ 0 ↔ x ∈ X := by
    have liveZ := (zSupport b bIn z).mp zIn
    have liveB := (middleMember b).mp bIn
    constructor
    · intro nz
      apply (xSupport b bIn x).mpr
      exact (laws.live_iff_of_shared_column nz liveZ c).mpr liveB
    · intro xIn
      have liveX := (xSupport b bIn x).mp xIn
      exact (laws.live_iff_of_shared_column liveX liveB z).mpr liveZ
  have flat (x : Fin q) (xIn : x ∈ X) (b : Fin q) (bIn : b ∈ Y) (z : Fin q) (zIn : z ∈ Z) :
      ‖U x b z‖ ^ 2 = (X.card : ℝ)⁻¹ := by
    have total : ∑ y, ‖U y b z‖ ^ 2 = 1 := by
      simp only [U, universalStar_swap_outer H _ b z]
      exact sum_norm_sq_universalStar_last H hadamard period odd.pos torsion z b
    have inside := sum_norm_sq_on_support X (fun y => U y b z) total
      (fun y outside => by by_contra nz; exact outside ((cell b bIn z zIn y).mp nz))
    have norms (y : Fin q) (yIn : y ∈ X) : ‖U y b z‖ = ‖U a b z‖ :=
      laws.norm_eq_of_shared_column ((xSupport b bIn y).mp yIn) ((middleMember b).mp bIn) z
    have sum : (∑ y ∈ X, ‖U y b z‖ ^ 2) = ∑ _ ∈ X, ‖U a b z‖ ^ 2 :=
      Finset.sum_congr rfl (fun y hy => by rw [norms y hy])
    rw [sum, Finset.sum_const, nsmul_eq_mul] at inside
    rw [norms x xIn]
    calc
      _ = (X.card : ℝ)⁻¹ * ((X.card : ℝ) * ‖U a b z‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ countLive, one_mul]
      _ = _ := by rw [inside, mul_one]
  have equalCard (S : Finset (Fin q)) (f : Fin q → ℂ) (total : ∑ i, ‖f i‖ ^ 2 = 1)
      (support : ∀ i, i ∈ S ↔ f i ≠ 0) (same : ∀ i ∈ S, ‖f i‖ ^ 2 = (X.card : ℝ)⁻¹) :
      S.card = X.card := by
    have sum := sum_norm_sq_on_support S f total (fun i out => by by_contra nz; exact out ((support i).mpr nz))
    rw [show (∑ i ∈ S, ‖f i‖ ^ 2) = ∑ _ ∈ S, (X.card : ℝ)⁻¹ from Finset.sum_congr rfl same,
      Finset.sum_const, nsmul_eq_mul] at sum
    apply (Nat.cast_inj (R := ℝ)).mp
    exact mul_right_cancel₀ (inv_ne_zero countLive) (sum.trans (mul_inv_cancel₀ countLive).symm)
  have lastCard : Z.card = X.card :=
    equalCard Z (U a h) (sum_norm_sq_universalStar_last H hadamard period odd.pos torsion a h)
      lastMember (flat a aIn h hIn)
  have middleCard : Y.card = X.card :=
    equalCard Y (fun b => U a b c) (sum_norm_sq_universalStar_middle H hadamard period odd torsion a c)
      middleMember (fun b hb => flat a aIn b hb c cIn)
  have large : 1 < X.card := by
    by_contra! small
    have one : X.card = 1 := by omega
    have square := flat a aIn h hIn c cIn
    rw [one, Nat.cast_one, inv_one] at square
    exact unsaturated ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using square))
  exact ⟨⟨X, Y, Z, middleCard, lastCard, large, flat⟩, aIn, hIn, cIn⟩

end StarIntertwining

end SymPlGH.TwoSorted
