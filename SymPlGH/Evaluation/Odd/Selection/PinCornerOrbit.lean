module

public import SymPlGH.Evaluation.Odd.Selection.CentralBlocksPin
public import SymPlGH.Evaluation.Odd.Selection.PinCornerFull
public import SymPlGH.Evaluation.Odd.Selection.BlockDims

/-!
# The blocks met by a pin block, counted from the dimension of the host (Lemma 15.17)

See Lemmas 15.17 and 15.16.

For a matching cut `A` on the strand and pin blocks `Q_t` (orthogonal projections summing to `1`, commuting with every
grade, of traces `c_t`) with `Σ_t c_t² ≤ dim C`, every pin corner of `C` is full (`PinCorners.corner_mem_of_finrank`),
so every idempotent of `C_0` commuting with all grades cuts each pin block to the block or to zero
(`MatchingCutAlgebra.pin_minimal_of_finrank`, the hypothesis `hmin` of `CentralBlocks.pinSupport_eq_orbit`). Hence for
any family of block units `Z` the blocks met by a pin block form one orbit, and their number times the order of the
stabilizer of one of them is the number of grades (`CentralBlocks.card_pinSupport_mul_card_stab_of_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra) {T : Type} [Fintype T] [DecidableEq T] (Q : T → Matrix A.ι A.ι ℂ)

/-- **A pin block of the strand is a minimal central projection** (Lemma 15.17): with full pin corners
(`Σ_t c_t² ≤ dim C`), every idempotent of `C_0` commuting with all grades multiplies the pin block `Q_o` to `Q_o` or
to `0`. -/
theorem pin_minimal_of_finrank (hherm : ∀ t, (Q t)ᴴ = Q t)
    (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0) (hsum : ∑ t, Q t = 1)
    (hQ : ∀ t g, ∀ c ∈ A.part g, Q t * c = c * Q t) (cs : T → ℕ) (htr : ∀ t, (Q t).trace = cs t)
    (hdim : ∑ t, cs t ^ 2 ≤ Module.finrank ℂ A.C) (o : T) :
    ∀ z ∈ A.part 0, (∀ g, ∀ c ∈ A.part g, z * c = c * z) → z * z = z → Q o * z = Q o ∨ Q o * z = 0 := by
  intro z _ hz hzz
  have hQC : ∀ t, ∀ x ∈ A.C, Q t * x = x * Q t := fun t => A.commute_C_of (hQ t)
  have hzC : ∀ x ∈ A.C, z * x = x * z := A.commute_C_of hz
  have hQo : Q o ∈ A.C := by
    have h := PinCorners.corner_mem_of_finrank Q hherm horth hsum A.C hQC cs htr hdim o 1
    rwa [Matrix.mul_one, horth, ite_eq_left rfl] at h
  rw [← hzC _ hQo]
  exact PinCorners.idem_mul_pin_of_central Q hherm horth hsum A.C hQC cs htr hdim hzC hzz o

end MatchingCutAlgebra

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) {T : Type} [Fintype T] [DecidableEq T]
  (Q : T → Matrix A.ι A.ι ℂ)

/-- **The blocks met by a pin block, counted** (Lemma 15.17): for pin blocks commuting
with every grade, with `Σ_t c_t² ≤ dim C`, the blocks met by the pin block `Q_o` form one orbit, and their number times
the order of the stabilizer of one of them is the number of grades. -/
theorem card_pinSupport_mul_card_stab_of_pins (hherm : ∀ t, (Q t)ᴴ = Q t)
    (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0) (hsum : ∑ t, Q t = 1)
    (hQ : ∀ t g, ∀ c ∈ A.part g, Q t * c = c * Q t) (cs : T → ℕ) (htr : ∀ t, (Q t).trace = cs t)
    (hdim : ∑ t, cs t ^ 2 ≤ Module.finrank ℂ A.C) (o : T) {a₀ : Fin Z.r} (ha₀ : a₀ ∈ Z.pinSupport (Q o)) :
    (Z.pinSupport (Q o)).card * Fintype.card {g : A.G // Z.move g a₀ = a₀} = Fintype.card A.G :=
  Z.card_pinSupport_mul_card_stab (hQ o) (A.pin_minimal_of_finrank Q hherm horth hsum hQ cs htr hdim o) ha₀

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection
