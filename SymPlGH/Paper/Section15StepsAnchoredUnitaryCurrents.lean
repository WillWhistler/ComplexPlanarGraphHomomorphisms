module

public import SymPlGH.Paper.Section15StepsGradesCurrents

/-! # Lemma 15.28(i) and (ii) for an auxiliary wire with arbitrary port currents -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

section Host

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {k : ℕ}

/-- Closing the auxiliary wire cancels its current against that of its dual. -/
theorem unitaryHostChannel_memC (side : Bool) (wU : Fin k → Bool) (pU : Fin k → R.PortCurrent)
    (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (real : ∀ x i, star (J x i) = J x i) (isoJ : Jᴴ * J = 1) (isoK : Kᴴ * K = 1)
    (wireJ : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (wireK : (1 : Matrix Z Z ℂ) ∈ R.currentCodeMapBank wU wU pU pU K K)
    {W : Matrix (I × Z) (I × Z) ℂ}
    (actual : W ∈ R.currentCodeMapBank (Fin.append (fun _ : Fin 1 => side) wU)
      (Fin.append (fun _ : Fin 1 => side) wU) (Fin.append 0 pU) (Fin.append 0 pU)
      (orderedProductChart J K) (orderedProductChart J K)) :
    unitaryHostChannel W ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := by
  have h := R.currentCodeMapBank_invNatSmul
    (closedPair_memC side wU pU J K M conj keep edge left right real isoJ isoK wireJ wireK actual)
    (Fintype.card_ne_zero : Fintype.card Z ≠ 0)
  rw [closedPair_eq, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul] at h
  exact h

end Host

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsNumbering
  SymPlGH.Evaluation.Odd.Structure MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker ComplexOrder

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- Lemma 15.28(i) for every current assignment to the auxiliary wire. -/
theorem fine_anchoredUnitaryC (i : Bool) {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (wU : Fin k → Bool) (pU : Fin k → X.palette.PortCurrent) (K : Matrix (Fin k → (Fin q ⊕ Fin q)) Z ℂ) (isoK : Kᴴ * K = 1)
    (wireK : (1 : Matrix Z Z ℂ) ∈ X.palette.currentCodeMapBank wU wU pU pU K K)
    {W : Matrix (fineWire d i × Z) (fineWire d i × Z) ℂ}
    (actual : W ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) wU)
      (Fin.append (fun _ : Fin 1 => d.F.shore i) wU) (Fin.append 0 pU) (Fin.append 0 pU) (orderedProductChart (d.F.chart i) K)
      (orderedProductChart (d.F.chart i) K))
    (source : Wᴴ * W = 1) (target : W * Wᴴ = 1)
    (ξ : Z → ℂ) (live : ξ ≠ 0) (fix : ∀ x : fineWire d i → ℂ, W *ᵥ (fun p => x p.1 * ξ p.2) = fun p => x p.1 * ξ p.2)
    (υ : Matrix Z Z ℂ) (carry : ∀ c : Z → ℂ, W *ᵥ (fun p => c p.2) = fun p => (υ *ᵥ c) p.2) :
    ∀ a b : Z, (Matrix.of fun x y => W (x, a) (y, b)) ∈ fineAlgebra d i := by
  have : Nonempty (fineWire d i) := d.nonempty i
  have front := unitaryHostChannel_memC (d.F.shore i) wU pU (d.F.chart i) K X.mirror X.conj X.keep X.edge X.left
    X.right (d.real i) (d.F.isometry i) isoK (d.F.wire i) wireK actual
  have anchored := anchored_of_hostUnitary (d.F.chart i) X.mirror X.conj X.keep X.edge X.left X.right
    (d.F.isometry i) front source target υ carry ξ live fix (X.finite _)
  intro a b
  exact SupportedAnchoredExpectation.kraus_mem_commonCode (d.D i) (fun B hB => (d.common i B hB).2)
    (unitaryHostKraus W) Fintype.card_pos anchored (a, b)

/-- Lemma 15.28(ii) for every current assignment, including the zero projection. -/
theorem fine_transportedProjectionC_all (i : Bool) {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (wU : Fin k → Bool) (pU : Fin k → X.palette.PortCurrent) (K : Matrix (Fin k → (Fin q ⊕ Fin q)) Z ℂ) (isoK : Kᴴ * K = 1)
    (wireK : (1 : Matrix Z Z ℂ) ∈ X.palette.currentCodeMapBank wU wU pU pU K K)
    {V : Matrix (Z × fineWire d i) (fineWire d i × Z) ℂ}
    (actual : V ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) wU)
      (Fin.append wU (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 pU) (Fin.append pU 0) (orderedProductChart (d.F.chart i) K)
      (orderedProductChart K (d.F.chart i)))
    (source : Vᴴ * V = 1) (target : V * Vᴴ = 1)
    (carry : ∀ c : Z → ℂ, V *ᵥ (fun p => c p.2) = fun p => c p.1)
    {qU : Matrix Z Z ℂ} (hq : qU ∈ X.palette.currentCodeMapBank wU wU pU pU K K) (qherm : qUᴴ = qU)
    (qidem : qU * qU = qU) :
    ∀ s t : Z, (Matrix.of fun x y => (V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) * Vᴴ) (s, x) (t, y))
      ∈ fineAlgebra d i := by
  by_cases qne : qU = 0
  · subst qne
    intro s t
    have e : (Matrix.of fun x y => (V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ (0 : Matrix Z Z ℂ)) * Vᴴ)
        (s, x) (t, y)) = 0 := by
      ext x y
      rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
      rfl
    rw [e]
    show (d.D i).commutantChannel *ᵥ entries 0 = entries 0
    have e0 : entries (0 : Matrix (fineWire d i) (fineWire d i) ℂ) = 0 := by
      funext p
      rfl
    rw [e0, Matrix.mulVec_zero]
  · exact fine_transportedProjectionC d i wU pU K isoK wireK actual source target carry hq qherm qidem qne

end Fine

end SymPlGH.Paper.Section15Steps
