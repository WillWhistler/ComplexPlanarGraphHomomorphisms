module

public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.CyclicCarrierProducts
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# Probe COPY at all cyclic carrier grades

The probe product passes two successive carriers when it passes each
one. Restriction to their copied colour diagonal adds the two grades.
The positive period supplies the same law at the neutral seam.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]
  [DecidableEq D] [DecidableEq X] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] in
/-- Naturality of coordinate probe COPY is preserved at every cyclic
power of a normal supported carrier. -/
theorem carrierPowerPassage_probeCopy
    (P : Matrix (X × D) (D × X) ℂ)
    (normal : ∀ a b, let A := carrierCodePassageBlock P a b; Aᴴ * A = A * Aᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P)))
    (copy : MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := D))ᴴ)
    (N : ℕ) (positive : 0 < N) (seam : carrierPowerPassage P N = carrierPowerPassage P 0)
    (n : ℕ) :
    let Q := carrierPowerPassage P n
    MatrixPassNatural (successiveCablePassage Q Q) Q (coordinateCopy (C := D))ᴴ := by
  let Δ := coordinateCopy (C := X)
  have powerOne : carrierPowerPassage P 1 = P := by
    ext ⟨a,j⟩ ⟨i,b⟩
    exact congrFun (congrFun (supportedCarrierPower_one (carrierCodePassageBlock P a b)
      (normal a b) (magic.idempotent a b)) j) i
  have append {i j : ℕ}
      (first : MatrixPassNatural (successiveCablePassage (carrierPowerPassage P i) (carrierPowerPassage P i))
        (carrierPowerPassage P i) (coordinateCopy (C := D))ᴴ)
      (last : MatrixPassNatural (successiveCablePassage (carrierPowerPassage P j) (carrierPowerPassage P j))
        (carrierPowerPassage P j) (coordinateCopy (C := D))ᴴ) :
      let S := carrierPowerPassage P (i + j)
      MatrixPassNatural (successiveCablePassage S S) S (coordinateCopy (C := D))ᴴ := by
    intro S
    let A := carrierPowerPassage P i
    let B := carrierPowerPassage P j
    let Q := successiveCarrierPassage A B
    have joined := first.successiveCarrier last
    rw [successiveCarrierPassage_successiveCablePassage] at joined
    have slide (a b : D) : passageBlock Q a b * Δ = Δ * passageBlock S a b :=
      (matrixCarrierNaturality_iff_block S Q Δ).mp (carrierPowerPassage_copyCoproduct P normal magic i j) a b
    have keeps (a b : D) (v : X → ℂ) :
        ∃ w : X → ℂ, passageBlock Q a b *ᵥ (Δ *ᵥ v) = Δ *ᵥ w := by
      refine ⟨passageBlock S a b *ᵥ v, ?_⟩
      rw [Matrix.mulVec_mulVec, slide, ← Matrix.mulVec_mulVec]
    have cut := joined.restrict_probe_product Δ coordinateCopy_isometry keeps
    have read : restrictProbePassage Δ Q = S := by
      ext ⟨a,j⟩ ⟨i,b⟩
      change passageBlock (restrictProbePassage Δ Q) j i a b = passageBlock S j i a b
      have iso : Δᴴ * Δ = 1 := coordinateCopy_isometry
      rw [restrictProbePassage_block, Matrix.mul_assoc, slide, ← Matrix.mul_assoc, iso, Matrix.one_mul]
    rwa [read] at cut
  have allPositive (i : ℕ) :
      let Q := carrierPowerPassage P (i+1)
      MatrixPassNatural (successiveCablePassage Q Q) Q (coordinateCopy (C := D))ᴴ := by
    induction i with
    | zero => simpa only [Nat.zero_add, powerOne] using copy
    | succ i ih => exact append ih (by simpa only [powerOne] using copy)
  cases n with
  | zero =>
    dsimp only
    rw [← seam, show N = (N-1)+1 from (Nat.sub_add_cancel positive).symm]
    exact allPositive (N-1)
  | succ n => exact allPositive n

/-- Conjugating the host by an isometric chart preserves the probe
product on the new host, with its original probe coefficients. -/
theorem MatrixPassNatural.transport_probe_copy {P : Matrix (X × D) (D × X) ℂ}
    (copy : MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := D))ᴴ)
    (U : Matrix Y X ℂ) (iso : Uᴴ * U = 1) :
    let Q := transportCodePassage U P
    MatrixPassNatural (successiveCablePassage Q Q) Q (coordinateCopy (C := D))ᴴ := by
  intro Q
  rw [matrixPassNatural_copyProduct_iff] at copy ⊢
  intro a b c
  change passageBlock (transportCodePassage U P) a b * passageBlock (transportCodePassage U P) a c = _
  simp only [Q, transportCodePassage_block]
  calc
    _ = U * (passageBlock P a b * passageBlock P a c) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul]
    _ = _ := by rw [copy]; split <;> simp

end SymPlGH.CopyPartition
