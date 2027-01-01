module

public import SymPlGH.Paper.EvenWeightsExample
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The phases of the smallest instance and the sums of the channel of the weight

For the instance `C = (i^{xy})` on `ℤ/4` with the weight `i^{x²}`, every entry and every value of the
weight is a power `i^r` with `r ∈ ℤ/4` (`ip`). This file records the rules of these powers and the
three sums out of which the channel of the weight (Step 5 of the proof of Lemma 14.13,
with `a = 3`, `b = 1`) is assembled: the Gauss sums `Σ_k i^{k² + 3sk}`, `Σ_k i^{3k² + tk}` and the
character sum `Σ_y i^{uy} = 4 [u = 0]`. Their products, the entries of the channel, are
`32 [s = t, s even]` (`phiSum_closed`, `phiStarSum_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open SymPlGH.Paper.OrderEight SymPlGH.Paper.EvenWeights

/-- The power `i^r` in the Gaussian integers. -/
def ipZ (r : ZMod 4) : GaussianInt := ⟨0, 1⟩ ^ r.val

/-- The power `i^r` in the Gaussian rationals. -/
def ip (r : ZMod 4) : GaussianRat := gaussI ^ r.val

/-- The Gaussian integers inside the Gaussian rationals. -/
def gaussIntToRat : GaussianInt →+* GaussianRat :=
  Zsqrtd.lift ⟨gaussI, by rw [← sq, gaussI_sq]; simp⟩

theorem gaussIntToRat_ipZ (r : ZMod 4) : gaussIntToRat (ipZ r) = ip r := by
  unfold ipZ ip
  rw [map_pow]
  congr 1
  change ((0 : ℤ) : GaussianRat) + ((1 : ℤ) : GaussianRat) * gaussI = gaussI
  simp

theorem gaussI_pow_mod (n : ℕ) : gaussI ^ n = gaussI ^ (n % 4) :=
  pow_eq_pow_mod n gaussI_pow_four

theorem ip_zero : ip 0 = 1 := by simp [ip]

theorem ip_add (u v : ZMod 4) : ip (u + v) = ip u * ip v := by
  unfold ip
  rw [← pow_add, gaussI_pow_mod (u.val + v.val), ZMod.val_add]

theorem ip_nsmul (u : ZMod 4) (n : ℕ) : ip u ^ n = ip ((n : ZMod 4) * u) := by
  induction n with
  | zero => simp [ip_zero]
  | succ n ih => rw [pow_succ, ih, ← ip_add]; push_cast; ring_nf

theorem ip_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) : ip (∑ i ∈ s, f i) = ∏ i ∈ s, ip (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ip_add, ih]

theorem gaussPhase_eq_ip (x y : ZMod 4) : gaussPhase x y = ip (x * y) := rfl

theorem squarePhase_eq_ip (x : ZMod 4) : squarePhase x = ip (x * x) := rfl

theorem sum_ip_eq (f : ZMod 4 → ZMod 4) : ∑ k, ip (f k) = gaussIntToRat (∑ k, ipZ (f k)) := by
  rw [map_sum]
  simp only [gaussIntToRat_ipZ]

/-- The sum `Σ_k i^{k² + 3sk}` (the matrix `V_y` of the weight, at the left pair of colours). -/
def gaussSumOne (s : ZMod 4) : GaussianInt := ∑ k : ZMod 4, ipZ (3 * s * k + k * k)

/-- The sum `Σ_k i^{3k² + tk}` (the conjugate of `V_y`, at the right pair of colours). -/
def gaussSumThree (t : ZMod 4) : GaussianInt := ∑ k : ZMod 4, ipZ (t * k + 3 * (k * k))

/-- The character sum `Σ_y i^{uy}`. -/
def charSum (u : ZMod 4) : GaussianInt := ∑ y : ZMod 4, ipZ (u * y)

/-- The indicator of the support of the channel: `[s = t]` with `s` even. -/
def phiInd (s t : ZMod 4) : ℕ := if s = t ∧ (s = 0 ∨ s = 2) then 1 else 0

/-- **The entries of the channel of the weight**: the product of the three sums is
`32 [s = t, s even]`. -/
theorem phiSum_closed :
    ∀ s t : ZMod 4, gaussSumOne s * charSum (s - t) * gaussSumThree t = ((32 * phiInd s t : ℕ) : GaussianInt) := by
  decide

/-- **The entries of the adjoint channel**: the same product with the roles of the pairs exchanged. -/
theorem phiStarSum_closed :
    ∀ s t : ZMod 4, gaussSumThree s * charSum (t - s) * gaussSumOne t = ((32 * phiInd s t : ℕ) : GaussianInt) := by
  decide

end SymPlGH.Paper.Examples14
