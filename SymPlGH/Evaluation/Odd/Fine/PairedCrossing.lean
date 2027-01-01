module

public import SymPlGH.Problem.Ordinary.OrdinaryPairedCodeSymmetry
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# The crossing of two codes on two strands, in coordinates (Lemma 15.16)

Lemma 15.16, for two codes on two possibly different strands.

A code `K_s` on a strand `D_s` is the range of an isometric chart `J : D_s D_s ← A`; it passes a
strand `D_t` by a unitary `C₀` that the cable of the physical crossing `R` of `D_s` through `D_t`
carries along the chart (`MatrixPassNatural C₀ (successiveCablePassage R R) J`). If the physical
crossing of `D_s` through the pair `D_t D_t` commutes with a projection `Q` on that pair (the code
projection of `D_t`, Lemma 15.16), so does the passage of `K_s` through the pair
(`pairedCode_support`). The passage of `K_s` through the pair, compressed to a chart of `Q`, is the
compression of the physical crossing of the two pairs by both charts (`pairedPassage_compress₂`),
and the physical crossing of two pairs with the inverse crossing is the adjoint
(`pairedCable_adjoint`).

Two lemmas on half-braids: a unitary crossing may be inverted with the roles of the two codes
exchanged (`ProbeHalfBraid.inverse_cross`), and both passing codes may be compressed along charts
that their passages carry (`ProbeHalfBraid.compress_probes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Support

variable {Cs Ct A : Type} [Fintype Cs] [DecidableEq Cs] [Fintype Ct] [DecidableEq Ct]
  [Fintype A] [DecidableEq A]

/-- The physical crossing of the pair `D_s D_s` through the pair `D_t D_t`, cabled from the crossing
`R` of `D_s` through `D_t`. -/
def pairedCable (R : Matrix (Ct × Cs) (Cs × Ct) ℂ) :
    Matrix ((Ct × Ct) × (Cs × Cs)) ((Cs × Cs) × (Ct × Ct)) ℂ :=
  successiveCarrierPassage (successiveCablePassage R R) (successiveCablePassage R R)

/-- The paired cable is the successive cable of the successive passages. -/
theorem pairedCable_eq (R : Matrix (Ct × Cs) (Cs × Ct) ℂ) :
    pairedCable R = successiveCablePassage (successiveCarrierPassage R R) (successiveCarrierPassage R R) :=
  successiveCarrierPassage_successiveCablePassage R R R R

/-- **The inverse crossing of two pairs is the adjoint.** -/
theorem pairedCable_adjoint (R : Matrix (Ct × Cs) (Cs × Ct) ℂ) :
    pairedCable Rᴴ = (pairedCable R)ᴴ := by
  rw [pairedCable, pairedCable, successiveCarrierPassage_adjoint]
  have h : (successiveCablePassage R R)ᴴ = successiveCarrierPassage Rᴴ Rᴴ := by
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  rw [h, successiveCarrierPassage_successiveCablePassage]

/-- **The passage of a code through the pair of another strand keeps the code of that pair**
(Lemma 15.16), when the physical crossing of the first strand through that pair keeps it. -/
theorem pairedCode_support
    (R : Matrix (Ct × Cs) (Cs × Ct) ℂ) (J : Matrix (Cs × Cs) A ℂ) (iso : Jᴴ * J = 1)
    (C₀ : Matrix (Ct × A) (A × Ct) ℂ)
    (forward : MatrixPassNatural C₀ (successiveCablePassage R R) J)
    (Q : Matrix (Ct × Ct) (Ct × Ct) ℂ)
    (transport : successiveCarrierPassage R R * ((1 : Matrix Cs Cs ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix Cs Cs ℂ)) * successiveCarrierPassage R R) :
    successiveCarrierPassage C₀ C₀ * ((1 : Matrix A A ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix A A ℂ)) * successiveCarrierPassage C₀ C₀ := by
  let D := successiveCarrierPassage C₀ C₀
  let W := pairedCable R
  let L := J ⊗ₖ (1 : Matrix (Ct × Ct) (Ct × Ct) ℂ)
  let P := (1 : Matrix (Ct × Ct) (Ct × Ct) ℂ) ⊗ₖ J
  have natural : W * L = P * D := forward.successiveCarrier forward
  have moved : W * ((1 : Matrix (Cs × Cs) (Cs × Cs) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix (Cs × Cs) (Cs × Cs) ℂ)) * W := by
    change pairedCable R * _ = _ * pairedCable R
    rw [pairedCable_eq]
    exact successiveCablePassage_carrierNaturality _ _ _ _ Q transport transport
  have pIso : Pᴴ * P = 1 := by
    simp only [P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have inRead : L * ((1 : Matrix A A ℂ) ⊗ₖ Q) = ((1 : Matrix (Cs × Cs) (Cs × Cs) ℂ) ⊗ₖ Q) * L := by
    simp only [L, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have outRead : (Q ⊗ₖ (1 : Matrix (Cs × Cs) (Cs × Cs) ℂ)) * P = P * (Q ⊗ₖ (1 : Matrix A A ℂ)) := by
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have same : P * (D * ((1 : Matrix A A ℂ) ⊗ₖ Q)) = P * ((Q ⊗ₖ (1 : Matrix A A ℂ)) * D) := by
    calc
      _ = W * (L * ((1 : Matrix A A ℂ) ⊗ₖ Q)) := by rw [← Matrix.mul_assoc, ← natural, Matrix.mul_assoc]
      _ = (Q ⊗ₖ (1 : Matrix (Cs × Cs) (Cs × Cs) ℂ)) * (W * L) := by
        rw [inRead, ← Matrix.mul_assoc, moved, Matrix.mul_assoc]
      _ = _ := by rw [natural, ← Matrix.mul_assoc, outRead, Matrix.mul_assoc]
  have remove := congrArg (Pᴴ * ·) same
  simpa only [← Matrix.mul_assoc Pᴴ P, pIso, Matrix.one_mul] using remove

/-- **The crossing of two codes is the compression of the crossing of their pairs** by the charts
of both codes. -/
theorem pairedPassage_compress₂ {B : Type} [Fintype B] [DecidableEq B]
    (R : Matrix (Ct × Cs) (Cs × Ct) ℂ) (J : Matrix (Cs × Cs) A ℂ) (iso : Jᴴ * J = 1)
    (K : Matrix (Ct × Ct) B ℂ)
    (C₀ : Matrix (Ct × A) (A × Ct) ℂ)
    (forward : MatrixPassNatural C₀ (successiveCablePassage R R) J) :
    (K ⊗ₖ J)ᴴ * pairedCable R * (J ⊗ₖ K) = restrictProbePassage K (successiveCarrierPassage C₀ C₀) := by
  let H := successiveCarrierPassage C₀ C₀
  let I₀t := (1 : Matrix (Ct × Ct) (Ct × Ct) ℂ)
  have slide : pairedCable R * (J ⊗ₖ I₀t) = (I₀t ⊗ₖ J) * H := forward.successiveCarrier forward
  have lift : J ⊗ₖ K = (J ⊗ₖ I₀t) * ((1 : Matrix A A ℂ) ⊗ₖ K) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have adjoint : (K ⊗ₖ J)ᴴ * (I₀t ⊗ₖ J) = Kᴴ ⊗ₖ (Jᴴ * J) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [lift, ← Matrix.mul_assoc, Matrix.mul_assoc _ (pairedCable R), slide, ← Matrix.mul_assoc,
    adjoint, iso, restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

end Support

section HalfBraid

variable {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype X] [DecidableEq X]

/-- **A unitary crossing inverted**: if the crossing `C` of `P` through `Q` satisfies the half-braid
with the passages `R`, `S` through a carrier, the inverse crossing `Cᴴ` of `Q` through `P`
satisfies it with `S`, `R`. -/
theorem ProbeHalfBraid.inverse_cross {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C R S) (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1) :
    ProbeHalfBraid Cᴴ S R := by
  rw [probeHalfBraid_iff_cableNatural] at h ⊢
  unfold MatrixPassNatural at h ⊢
  have e1 : (C ⊗ₖ (1 : Matrix X X ℂ)) * (Cᴴ ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, coiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have e2 : ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
  have key := congrArg (fun M => ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * M * (Cᴴ ⊗ₖ (1 : Matrix X X ℂ))) h
  simp only at key
  rw [Matrix.mul_assoc _ (successiveCablePassage S R * _), Matrix.mul_assoc (successiveCablePassage S R),
    e1, Matrix.mul_one, ← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ), e2, Matrix.one_mul] at key
  exact key.symm

/-- **Compressing both passing codes of a half-braid** along isometric charts carried by their
passages and by their crossing. -/
theorem ProbeHalfBraid.compress_probes {P' Q' : Type} [Fintype P'] [DecidableEq P'] [Fintype Q']
    [DecidableEq Q'] {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C R S)
    (JP : Matrix P P' ℂ) (JQ : Matrix Q Q' ℂ) (isoP : JPᴴ * JP = 1) (isoQ : JQᴴ * JQ = 1)
    {C' : Matrix (Q' × P') (P' × Q') ℂ} {R' : Matrix (X × P') (P' × X) ℂ} {S' : Matrix (X × Q') (Q' × X) ℂ}
    (hR : MatrixPassNatural R' R JP) (hS : MatrixPassNatural S' S JQ)
    (hC : C * (JP ⊗ₖ JQ) = (JQ ⊗ₖ JP) * C') :
    ProbeHalfBraid C' R' S' := by
  rw [probeHalfBraid_iff_cableNatural] at h ⊢
  unfold MatrixPassNatural at h ⊢
  have rs : MatrixPassNatural (successiveCablePassage R' S') (successiveCablePassage R S) (JP ⊗ₖ JQ) :=
    hR.kronecker hS
  have sr : MatrixPassNatural (successiveCablePassage S' R') (successiveCablePassage S R) (JQ ⊗ₖ JP) :=
    hS.kronecker hR
  unfold MatrixPassNatural at rs sr
  let Lft := (1 : Matrix X X ℂ) ⊗ₖ (JQ ⊗ₖ JP)
  have lIso : Lftᴴ * Lft = 1 := by
    simp only [Lft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, isoP, isoQ, Matrix.one_kronecker_one]
  have key : Lft * (successiveCablePassage S' R' * (C' ⊗ₖ (1 : Matrix X X ℂ))) =
      Lft * (((1 : Matrix X X ℂ) ⊗ₖ C') * successiveCablePassage R' S') := by
    calc
      _ = successiveCablePassage S R * ((JQ ⊗ₖ JP) ⊗ₖ (1 : Matrix X X ℂ)) * (C' ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [← Matrix.mul_assoc, ← sr]
      _ = successiveCablePassage S R * (C ⊗ₖ (1 : Matrix X X ℂ)) * ((JP ⊗ₖ JQ) ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hC,
          Matrix.mul_one]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ C) * (((1 : Matrix X X ℂ) ⊗ₖ (JP ⊗ₖ JQ)) * successiveCablePassage R' S') := by
        rw [h, Matrix.mul_assoc, rs]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hC, ← Matrix.mul_assoc Lft]
        congr 1
        simp only [Lft, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have cut := congrArg (Lftᴴ * ·) key
  simpa only [← Matrix.mul_assoc Lftᴴ Lft, lIso, Matrix.one_mul] using cut

end HalfBraid

end SymPlGH.Evaluation.Odd.Fine
