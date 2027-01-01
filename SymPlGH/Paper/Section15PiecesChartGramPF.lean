module

public import SymPlGH.Paper.Section15PrintedFamilyLiftPositivity
public import SymPlGH.Paper.Section15PiecesChartGramNaturality
public import SymPlGH.Paper.Section15PiecesChartGramReal

/-!
# The positivity principle through an intertwining isometry
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  {l r : ℕ} {Pr : Presentation l r} {Rp : ResiduePalette Pr}

/-- It suffices to have a realisable operator on the whole list space which
intertwines a positive semidefinite operator through the selected isometry. -/
theorem chart_pf_of_extension (W : WordChart Rp X)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour W.side W.side)).Finite)
    {ι : Matrix X K ℂ} (hι : ιᴴ * ι = 1)
    {F : Matrix X X ℂ} (hF : ∃ c : ℂ, c ≠ 0 ∧ W.Realisable W (c • F))
    {T : Matrix K K ℂ} (h : ι * T = F * ι) (hs : T.PosSemidef) :
    ∃ l : ℝ, 0 ≤ l ∧ T * T = (l : ℂ) • T := by
  obtain ⟨c,hc,hX⟩ := hF
  have h1 := finitePowerRays_of_mem_bank Rp W.iso finite hX
  have h2 := SymPlGH.Evaluation.Odd.finitePowerRays_smul c⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have e : ∀ n : ℕ, ιᴴ * (F ^ n) * ι = T ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hι]
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc (F ^ n),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ih]
  have ht : FinitePowerRays T := by
    let Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix K K ℂ :=
      { toFun := fun A => ιᴴ * A * ι
        map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    unfold FinitePowerRays at h2 ⊢
    refine (h2.image (fun S => S.map Ψ)).subset ?_
    rintro _ ⟨n,rfl⟩
    refine ⟨projectiveRay ℂ (F ^ (n + 1)), ⟨n,rfl⟩, ?_⟩
    dsimp only
    rw [← e]
    simp only [projectiveRay]
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  rcases powers_rule hs ht with h0 | ⟨l, hl, E, hE, hTE⟩
  · exact ⟨0, le_rfl, by simp [h0]⟩
  · refine ⟨l, hl.le, ?_⟩
    rw [hTE, Matrix.smul_mul, Matrix.mul_smul, hE.idempotent]
end SymPlGH.Paper.Section15Steps

