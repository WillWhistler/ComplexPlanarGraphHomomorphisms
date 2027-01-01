module

public import SymPlGH.Problem.DyadicProductCyclic
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseQuery

/-!
# The paid cyclic comparison at an extracted two-primary palette
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped BigOperators Matrix

private abbrev V (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}

/-- The exact inverse Gram of the retained factor gives the complex
Hadamard law after absorbing its two reference phases. -/
theorem projectedBlock_isHadamard (D : TwoPrimaryMarkLift (m := m) (n := n) P R) (positive : 0 < n) :
    (show Matrix (Fin n) (Fin n) ℂ from fun i j =>
      P.field.complexEmbedding (D.projectedBlock i j)).IsHadamard := by
  let e := P.field.complexEmbedding
  have unitOfRoot {z : P.field.K} (root : z ^ D.period.twoPeriod = 1) : e z ∈ unitary ℂ := by
    have pow : e z ^ D.period.twoPeriod = 1 := by rw [← map_pow,root,map_one]
    have norm := Complex.norm_eq_one_of_pow_eq_one pow D.period.twoPeriod_pos.ne'
    have inv := Complex.inv_eq_conj norm
    have unit : e z * star (e z) = 1 := by
      change e z * (starRingEnd ℂ) (e z) = 1
      rw [← inv,mul_inv_cancel₀ (by
        intro zero
        exact zero_ne_one (by simpa only [zero,zero_pow D.period.twoPeriod_pos.ne'] using pow))]
    exact Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans unit,unit⟩
  let H : Matrix (Fin n) (Fin n) ℂ := fun i j => e (D.powered.core i j)
  have coreHadamard : H.IsHadamard := by
    apply hadamard_of_reindexed_rowGram (Equiv.refl (Fin n)) H
    · intro i j
      exact unitOfRoot (D.powered.coreRoot i j)
    · intro i j
      have hstar (k : Fin n) : star (H j k) = (H j k)⁻¹ :=
        eq_inv_of_mul_eq_one_right (Unitary.mul_star_self_of_mem (unitOfRoot (D.powered.coreRoot j k)))
      simp_rw [hstar]
      have raw := congrArg e (D.powered.rowGram i j)
      change e (∑ k, D.powered.core i k * (D.powered.core j k)⁻¹) = _ at raw
      unfold H
      by_cases same : i = j <;>
        simpa only [scaledEqualityConnector,map_sum,map_mul,map_inv₀,map_natCast,map_zero,Fintype.card_fin,
          same,ite_true,ite_false,mul_one,mul_zero] using raw
    · simpa using positive
  have gauge := gaugeCore_isHadamard H coreHadamard positive (fun i => e (D.phase false i))
    (fun j => e (D.phase true j)) (fun i => unitOfRoot (D.phase_root false i))
    (fun j => unitOfRoot (D.phase_root true j))
  have reads : (fun i j : Fin n => e (D.projectedBlock i j)) =
      gaugeCore H (fun i => e (D.phase false i)) (fun j => e (D.phase true j)) := by
    funext i j
    simp only [projectedBlock,gaugeCore,H,map_mul]
  rw [show P.field.complexEmbedding = e from rfl,reads]
  exact gauge

end SymPlGH.TwoSorted.TwoPrimaryMarkLift

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.TwoSorted.ResidueBoundaryGadget

/-- The odd case of the two-primary cyclic evaluation theorem.
The chart supplies the tag-one word and an actual nonzero odd outlet. -/
def OddCyclicEvaluators : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {frame : FramedProductData P R}
    {s : ℕ} (cyclic : FramedCyclicPresentation frame (2 ^ s)),
      let palette := FramedCyclicPresentation.localPalette frame (2 ^ s)
      cyclic.HasFiniteRawType → HasLocalTagOneWord palette → HasUnmarkedOddLeaf palette → cyclic.ValueInFP

namespace FramedCyclicPresentation

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P} {frame : FramedProductData P R}

end FramedCyclicPresentation
end SymPlGH.TwoSorted
