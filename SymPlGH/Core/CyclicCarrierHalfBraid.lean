module

public import SymPlGH.Core.CyclicCarrierProducts
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal

/-!
# Half-braids through the cyclic carrier powers

An ordered pair of carrier passages satisfies the half-braid by
cabling. The diagonal inclusion reads the sum of its charges, and the
positive period reads the neutral charge on the original cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]

private theorem one_carrier_power {D : Type} [Fintype D] [DecidableEq D]
    (P : Matrix (X × D) (D × X) ℂ)
    (normal : ∀ a b, let M := carrierCodePassageBlock P a b; Mᴴ * M = M * Mᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P))) :
    carrierPowerPassage P 1 = P := by
  ext ⟨a,j⟩ ⟨i,b⟩
  exact congrFun (congrFun (supportedCarrierPower_one (carrierCodePassageBlock P a b)
    (normal a b) (magic.idempotent a b)) j) i

/-- A fixed original colour column stays fixed at every power,
including the support projection at power zero. -/
theorem carrierPowerPassage_fixedSupport
    (P : Matrix (X × A) (A × X) ℂ) (support : Set X)
    (fixed : ∀ b ∈ support, ∀ a, carrierCodePassageBlock P a b = if a = b then 1 else 0)
    (v : X → ℂ) (vanishes : ∀ b ∉ support, v b = 0) (n : ℕ) (j i : A) :
    passageBlock (carrierPowerPassage P n) j i *ᵥ v = if j = i then v else 0 := by
  have column (b : X) (inside : b ∈ support) (a : X) :
      carrierCodePassageBlock (carrierPowerPassage P n) a b = if a = b then 1 else 0 := by
    rw [carrierPowerPassage_block,fixed b inside a]
    by_cases same : a = b <;> simp [same,supportedCarrierPower]
  have read : passageBlock (carrierPowerPassage P n) j i *ᵥ v =
      (if j = i then (1 : Matrix X X ℂ) else 0) *ᵥ v := by
    funext a
    simp only [Matrix.mulVec_apply,dotProduct,Matrix.row]
    apply Finset.sum_congr rfl
    intro b _
    by_cases inside : b ∈ support
    · have atEntry := congrFun (congrFun (column b inside a) j) i
      change passageBlock (carrierPowerPassage P n) j i a b = _ at atEntry
      rw [atEntry]
      by_cases c : a = b <;> by_cases d : j = i <;> simp [c,d,Matrix.one_apply]
    · rw [vanishes b inside,mul_zero,mul_zero]
  rw [read]
  by_cases same : j = i <;> simp [same]

/-- Every multiple of the positive seam reads the neutral passage. -/
theorem carrierPowerPassage_periodMultiple
    (P : Matrix (X × A) (A × X) ℂ)
    (normal : ∀ a b, let M := carrierCodePassageBlock P a b; Mᴴ * M = M * Mᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P)))
    (N : ℕ) (seam : carrierPowerPassage P N = carrierPowerPassage P 0) (m : ℕ) :
    carrierPowerPassage P (m*N) = carrierPowerPassage P 0 := by
  ext ⟨a,j⟩ ⟨i,b⟩
  have neutral : supportedCarrierPower (carrierCodePassageBlock P a b) N =
      (carrierCodePassageBlock P a b)ᴴ * carrierCodePassageBlock P a b := by
    simpa only [carrierPowerPassage_block,supportedCarrierPower_zero] using
      congrArg (fun V => carrierCodePassageBlock V a b) seam
  have periodic := supportedCarrierPower_mod (carrierCodePassageBlock P a b) (normal a b)
    (magic.idempotent a b) N neutral (m*N)
  have remainder : m*N % N = 0 := Nat.mod_eq_zero_of_dvd ⟨m,Nat.mul_comm m N⟩
  rw [remainder] at periodic
  exact congrFun (congrFun periodic.symm j) i

/-- Advancing both signed grades by their prescribed steps preserves
the half-braid. The common positive seam also reads grade zero. -/
theorem ProbeHalfBraid.cyclic_carrier_multiples
    {C : Matrix (B × A) (A × B) ℂ}
    {P : Matrix (X × A) (A × X) ℂ} {Q : Matrix (X × B) (B × X) ℂ}
    (r s : ℕ) (braid : ProbeHalfBraid C (carrierPowerPassage P r) (carrierPowerPassage Q s))
    (normalP : ∀ a b, let M := carrierCodePassageBlock P a b; Mᴴ * M = M * Mᴴ)
    (normalQ : ∀ a b, let M := carrierCodePassageBlock Q a b; Mᴴ * M = M * Mᴴ)
    (magicP : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P)))
    (magicQ : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock Q)))
    (N : ℕ) (positive : 0 < N)
    (seamP : carrierPowerPassage P (r*N) = carrierPowerPassage P 0)
    (seamQ : carrierPowerPassage Q (s*N) = carrierPowerPassage Q 0) (n : ℕ) :
    ProbeHalfBraid C (carrierPowerPassage P (r*n)) (carrierPowerPassage Q (s*n)) := by
  let Δ := coordinateCopy (C := X)
  have first : ProbeHalfBraid C (carrierPowerPassage P (r*1)) (carrierPowerPassage Q (s*1)) := by
    simpa only [Nat.mul_one] using braid
  have append {i j : ℕ}
      (f : ProbeHalfBraid C (carrierPowerPassage P (r*i)) (carrierPowerPassage Q (s*i)))
      (g : ProbeHalfBraid C (carrierPowerPassage P (r*j)) (carrierPowerPassage Q (s*j))) :
      ProbeHalfBraid C (carrierPowerPassage P (r*(i+j))) (carrierPowerPassage Q (s*(i+j))) := by
    have joined := f.successiveCarrier g
    simp only [Nat.mul_add]
    exact joined.restrict Δ coordinateCopy_isometry
      ((matrixCarrierNaturality_iff_block _ _ Δ).mp (carrierPowerPassage_copyCoproduct P normalP magicP (r*i) (r*j)))
      ((matrixCarrierNaturality_iff_block _ _ Δ).mp (carrierPowerPassage_copyCoproduct Q normalQ magicQ (s*i) (s*j)))
  have allPositive (i : ℕ) :
      ProbeHalfBraid C (carrierPowerPassage P (r*(i+1))) (carrierPowerPassage Q (s*(i+1))) := by
    induction i with
    | zero => exact first
    | succ i ih => exact append ih first
  cases n with
  | zero =>
    simp only [Nat.mul_zero]
    rw [← seamP,← seamQ,show N = (N-1)+1 from (Nat.sub_add_cancel positive).symm]
    exact allPositive (N-1)
  | succ n => exact allPositive n

/-- A half-braid of the charge-one carriers holds on every powered
charge of the same two carriers, including zero at the period seam. -/
theorem ProbeHalfBraid.cyclic_carrier_powers
    {C : Matrix (B × A) (A × B) ℂ}
    {P : Matrix (X × A) (A × X) ℂ} {Q : Matrix (X × B) (B × X) ℂ}
    (braid : ProbeHalfBraid C P Q)
    (normalP : ∀ a b, let M := carrierCodePassageBlock P a b; Mᴴ * M = M * Mᴴ)
    (normalQ : ∀ a b, let M := carrierCodePassageBlock Q a b; Mᴴ * M = M * Mᴴ)
    (magicP : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P)))
    (magicQ : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock Q)))
    (N : ℕ) (positive : 0 < N)
    (seamP : carrierPowerPassage P N = carrierPowerPassage P 0)
    (seamQ : carrierPowerPassage Q N = carrierPowerPassage Q 0) (n : ℕ) :
    ProbeHalfBraid C (carrierPowerPassage P n) (carrierPowerPassage Q n) := by
  have first : ProbeHalfBraid C (carrierPowerPassage P 1) (carrierPowerPassage Q 1) := by
    simpa only [one_carrier_power P normalP magicP,one_carrier_power Q normalQ magicQ] using braid
  simpa only [Nat.one_mul] using first.cyclic_carrier_multiples 1 1 normalP normalQ magicP magicQ
    N positive (by simpa only [Nat.one_mul] using seamP) (by simpa only [Nat.one_mul] using seamQ) n

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A unitary transport of the charge-one host preserves both
paths of the half-braid in their original code order. -/
theorem ProbeHalfBraid.transportCarrier
    {C : Matrix (B × A) (A × B) ℂ}
    {P : Matrix (X × A) (A × X) ℂ} {Q : Matrix (X × B) (B × X) ℂ}
    (braid : ProbeHalfBraid C P Q) (U : Matrix Y X ℂ) (iso : Uᴴ * U = 1) (onto : U * Uᴴ = 1) :
    ProbeHalfBraid C (transportCodePassage U P) (transportCodePassage U Q) := by
  have slide {D : Type} [Fintype D] [DecidableEq D]
      (R : Matrix (X × D) (D × X) ℂ) (a b : D) :
      passageBlock R a b * Uᴴ = Uᴴ * passageBlock (transportCodePassage U R) a b := by
    rw [transportCodePassage_block,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,iso,Matrix.one_mul]
  exact braid.restrict Uᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using onto)
    (slide P) (slide Q)

end SymPlGH.CopyPartition
