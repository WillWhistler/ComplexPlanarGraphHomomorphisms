module

public import SymPlGH.Paper.Section14StepsClassChannelAt
public import SymPlGH.Evaluation.Frames.CodeFamily

/-!
# Section 15.11, group D10: a carrier compressed to the range of an isometry

A carrier `W` of a family of codes, and an isometry `B : L → W` whose range is kept by every block of every passage,
give a carrier on `L`: the passages compressed by `B` are unitary and magic and satisfy the braid relations
(proof of Lemma 15.57: the coarse label wires pass the bundle, the passages of the list wires through the space of
the lift compressed to the lift).

* `carrierCompress`: the compressed carrier;
* `carrierCompress_pass`, `carrierCompress_block`: its passages and their blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsClassChannelAt
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {W L : Type} [Fintype W] [DecidableEq W]
  [Fintype L] [DecidableEq L]

/-- The range of `B` is kept by every block of every passage of the carrier. -/
def KeepsRange (Cw : F.Carrier W) (B : Matrix W L ℂ) : Prop :=
  ∀ s (a b : F.X s), B * Bᴴ * passageBlock (Cw.pass s) a b * B = passageBlock (Cw.pass s) a b * B

/-- **A carrier compressed to the range of an isometry** whose range every block keeps. -/
def carrierCompress (Cw : F.Carrier W) (B : Matrix W L ℂ) (iso : Bᴴ * B = 1) (keep : KeepsRange Cw B) :
    F.Carrier L where
  pass s := dispCompress (Cw.pass s) B
  unitary s := (compressPass_blocks (Cw.magic s) iso (keep s)).unitary
  magic s := compressPass_blocks (Cw.magic s) iso (keep s)
  braid s t := (Cw.braid s t).restrict B iso
    (fun a b => by rw [passageBlock_dispCompress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, keep s a b])
    (fun a b => by rw [passageBlock_dispCompress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, keep t a b])

theorem carrierCompress_pass (Cw : F.Carrier W) (B : Matrix W L ℂ) (iso : Bᴴ * B = 1)
    (keep : KeepsRange Cw B) (s : σ) :
    (carrierCompress Cw B iso keep).pass s = (Bᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * Cw.pass s *
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) := rfl

theorem carrierCompress_block (Cw : F.Carrier W) (B : Matrix W L ℂ) (iso : Bᴴ * B = 1)
    (keep : KeepsRange Cw B) (s : σ) (a b : F.X s) :
    passageBlock ((carrierCompress Cw B iso keep).pass s) a b = Bᴴ * passageBlock (Cw.pass s) a b * B :=
  passageBlock_dispCompress _ _ _ _

theorem crange_passageBlock_kron_one_mul {C : Type} [Fintype C] [DecidableEq C] (Pm : Matrix W W ℂ)
    (T : Matrix (W × C) (C × W) ℂ) (a b : C) :
    passageBlock ((Pm ⊗ₖ (1 : Matrix C C ℂ)) * T) a b = Pm * passageBlock T a b := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [Finset.sum_ite_eq]

theorem crange_passageBlock_mul_one_kron {C : Type} [Fintype C] [DecidableEq C] (Pm : Matrix W W ℂ)
    (T : Matrix (W × C) (C × W) ℂ) (a b : C) :
    passageBlock (T * ((1 : Matrix C C ℂ) ⊗ₖ Pm)) a b = passageBlock T a b * Pm := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **The range is kept when its projection commutes with every passage.** -/
theorem keepsRange_of_comm (Cw : F.Carrier W) (B : Matrix W L ℂ) (iso : Bᴴ * B = 1)
    (h : ∀ s, ((B * Bᴴ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * Cw.pass s =
      Cw.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (B * Bᴴ))) :
    KeepsRange Cw B := by
  intro s a b
  have e := congrArg (fun T => passageBlock T a b) (h s)
  simp only [crange_passageBlock_kron_one_mul, crange_passageBlock_mul_one_kron] at e
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, iso, Matrix.mul_one]

section CommConj

variable {A B Cc Lq : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Cc] [DecidableEq Cc]
  [Fintype Lq] [DecidableEq Lq]

theorem kron1_mul (X : Matrix A B ℂ) (Y : Matrix B Lq ℂ) :
    (X * Y) ⊗ₖ (1 : Matrix Cc Cc ℂ) = (X ⊗ₖ (1 : Matrix Cc Cc ℂ)) * (Y ⊗ₖ (1 : Matrix Cc Cc ℂ)) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]

theorem one_kron_mul (X : Matrix A B ℂ) (Y : Matrix B Lq ℂ) :
    (1 : Matrix Cc Cc ℂ) ⊗ₖ (X * Y) = ((1 : Matrix Cc Cc ℂ) ⊗ₖ X) * ((1 : Matrix Cc Cc ℂ) ⊗ₖ Y) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]

/-- **A passage commuting with `K K^*` and, compressed by `K`, with `Π`, commutes with `K Π K^*`.** -/
theorem comm_compress_proj (Q : Matrix (A × Cc) (Cc × A) ℂ) (K : Matrix A B ℂ) (Pi : Matrix B B ℂ) (hK : Kᴴ * K = 1)
    (hKK : ((K * Kᴴ) ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q = Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ (K * Kᴴ)))
    (hPi : (Pi ⊗ₖ (1 : Matrix Cc Cc ℂ)) * ((Kᴴ ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ K)) =
      ((Kᴴ ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ K)) * ((1 : Matrix Cc Cc ℂ) ⊗ₖ Pi)) :
    ((K * Pi * Kᴴ) ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q = Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ (K * Pi * Kᴴ)) := by
  have e1 : (Kᴴ ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q =
      ((Kᴴ ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ K)) * ((1 : Matrix Cc Cc ℂ) ⊗ₖ Kᴴ) := by
    rw [Matrix.mul_assoc _ ((1 : Matrix Cc Cc ℂ) ⊗ₖ K), ← one_kron_mul, Matrix.mul_assoc, ← hKK, ← Matrix.mul_assoc,
      ← kron1_mul, ← Matrix.mul_assoc, hK, Matrix.one_mul]
  have e2 : (K ⊗ₖ (1 : Matrix Cc Cc ℂ)) * ((Kᴴ ⊗ₖ (1 : Matrix Cc Cc ℂ)) * Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ K)) =
      Q * ((1 : Matrix Cc Cc ℂ) ⊗ₖ K) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kron1_mul, hKK, Matrix.mul_assoc, ← one_kron_mul,
      Matrix.mul_assoc, hK, Matrix.mul_one]
  rw [kron1_mul, kron1_mul, Matrix.mul_assoc, Matrix.mul_assoc, e1, ← Matrix.mul_assoc (Pi ⊗ₖ _), hPi,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, one_kron_mul, one_kron_mul]
  simp only [Matrix.mul_assoc]

end CommConj

end SymPlGH.Paper.Section15Steps
