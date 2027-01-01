module

public import SymPlGH.Paper.Section14StepsWeightWireKap

/-!
# The projection onto the wire of a weight (Section 14.6, Lemma 14.17 (c), Lemma 14.18)

* `conj_basis_mem` : the conjugate of the displacement wire of a channel lies in the displacement wire of the
  conjugate channel, the algebra of the side being closed under conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeightWireFrame

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsWeight
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **The conjugate of the wire of a channel lies in the wire of the conjugate channel.** -/
theorem conj_basis_mem [Nonempty ι] (hconj : ∀ g, ∃ h, (A.E g).map star = A.E h) {L : Type} [Fintype L]
    [DecidableEq L] (G : L → Matrix ι ι ℂ) (M N : DisplacementWire A) (B B' : Set (Matrix ι ι ℂ))
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, M.W * Ep A B k * X * Ep A B k * M.Wᴴ)
    (hformN : ∀ X, kraus (fun l => (G l).map star) X = ∑ k : Cls A B', N.W * Ep A B' k * X * Ep A B' k * N.Wᴴ)
    (g : Fin r) : (basis M g).map star ∈ Submodule.span ℂ (Set.range (basis N)) := by
  have h1 : basis M g ∈ Submodule.span ℂ (Set.range (compFamily A G)) := by
    rw [span_compFamily A G B hform, span_WE_eq]
    exact Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h1
  rw [← hc, ← span_WE_eq, ← span_compFamily A (fun l => (G l).map star) B' hformN]
  have e : (∑ p, c p • compFamily A G p).map star = ∑ p, star (c p) • ((compFamily A G p).map star) := by
    ext x z
    simp [Matrix.sum_apply, Matrix.smul_apply, star_sum]
  rw [e]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  obtain ⟨h, hh⟩ := hconj p.2
  have e2 : (compFamily A G p).map star = compFamily A (fun l => (G l).map star) (p.1, h) := by
    simp only [compFamily]
    rw [← hh]
    ext x z
    simp [Matrix.mul_apply, star_sum]
  rw [e2]
  exact Submodule.subset_span ⟨_, rfl⟩

section Bank

open SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The projection onto a displacement wire from the conjugated Choi matrix of a channel of the conjugate
wire.** -/
theorem dispProj_of_choi_conj [Nonempty ι] (V : FramedWire D ι) (M N : DisplacementWire A) {k : ℂ} (hk : k ≠ 0)
    (h : RealisableOnMatrices V (k • (StepsChannelBridge.choi (fun g => M.W * A.E g)).map star))
    (mem : ∀ g, (basis M g).map star ∈ Submodule.span ℂ (Set.range (basis N))) :
    RealisableOnMatrices V (dispProj N) := by
  rw [choi_WE] at h
  have e : k • ((d : ℂ) • dispProj M).map star = (k * d) • (dispProj M).map star := by
    ext p q; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, star_mul', star_natCast]; ring
  rw [e] at h
  have dne : (k * d) ≠ 0 := mul_ne_zero hk (Nat.cast_ne_zero.mpr (sideParts_ne_zero A))
  have h' := D.neutralCodeMapBank_smul h _ (inv_ne_zero dne)
  rw [smul_smul, inv_mul_cancel₀ dne, one_smul, dispProj_map_star] at h'
  have iso₁ : ((dispBasis M).map star)ᴴ * (dispBasis M).map star = 1 := by
    ext g g'
    have := congrArg star (congrFun (congrFun (dispBasis_iso M) g) g')
    simpa [Matrix.mul_apply, Matrix.one_apply, star_sum, mul_comm, apply_ite star] using this
  have col : ∀ g, (dispBasis N * (dispBasis N)ᴴ) *ᵥ (fun p => star (basis M g p.1 p.2)) =
      fun p => star (basis M g p.1 p.2) := by
    intro g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem g)
    have v : (fun p : ι × ι => star (basis M g p.1 p.2)) = dispBasis N *ᵥ c := by
      funext p
      have := congrFun (congrFun hc p.1) p.2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at this
      rw [← this]
      simp [dispBasis, mulVec, dotProduct, mul_comm]
    rw [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, dispBasis_iso, Matrix.mul_one]
  have memB : dispBasis N * (dispBasis N)ᴴ * (dispBasis M).map star = (dispBasis M).map star := by
    ext p g
    have := congrFun (col g) p
    simpa [Matrix.mul_apply, mulVec, dotProduct, dispBasis] using this
  rw [proj_eq_of_mem _ _ iso₁ (dispBasis_iso N) memB] at h'
  exact h'

end Bank

section Datum

open SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted SymPlGH.CopyPartition MarkedRectangularOperator
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsChargedChannel SymPlGH.Paper.StepsWeightWireKap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

/-- **The conjugated Choi matrix of a map with a charged Stinespring isometry is realisable on the matrices of a
colour wire.** -/
theorem choi_conj_onMatrices {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)] {L : Type} [Fintype L]
    [DecidableEq L] (K : ChargedWire D L) (H : L → Matrix (Fin q) (Fin q) ℂ)
    (hS : RealisableC (controlWire D c).toCharged (prodC (controlWire D c).toCharged K) (stinespring H)) :
    RealisableOnMatrices (controlWire D c) ((StepsChannelBridge.choi H).map star) := by
  have h := choi_conj_realisableC c _ K H hS
  unfold RealisableC at h
  have z : (prodC (controlWire D c).toCharged.dual (controlWire D c).toCharged).cur = 0 := by
    change Fin.append (fun i : Fin (controlWire D c).len => -(0 : Fin (controlWire D c).len → D.residuePalette.PortCurrent) i.rev)
      (0 : Fin (controlWire D c).len → D.residuePalette.PortCurrent) = 0
    simp only [Pi.zero_apply, neg_zero]
    exact appendZero
  rw [z] at h
  have h0 := neutralBank_of_currentBank h
  unfold RealisableOnMatrices FramedWire.matricesWord FramedWire.matricesChart
  rw [controlWire_dualChart, controlWire_dualWord]
  change _ ∈ D.neutralCodeMapBank (Fin.append ((controlWire D c).word ∘ Fin.rev) (controlWire D c).word)
    (Fin.append ((controlWire D c).word ∘ Fin.rev) (controlWire D c).word)
    (orderedProductChart (reverseDualProbeChart (controlWire D c).chart) (controlWire D c).chart)
    (orderedProductChart (reverseDualProbeChart (controlWire D c).chart) (controlWire D c).chart) at h0
  rw [show reverseDualProbeChart (controlWire D c).chart = (controlWire D c).chart from controlWire_dualChart D c,
    show (controlWire D c).word ∘ Fin.rev = (controlWire D c).word from controlWire_dualWord D c] at h0
  exact h0

end Datum

end SymPlGH.Paper.StepsWeightWireFrame
