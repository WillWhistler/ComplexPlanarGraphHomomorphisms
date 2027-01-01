module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableSemantic
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithNumericPhasePacketProgram
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithTotalGramProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurRow
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithRadicalCharacterProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithNumericPolarSound
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramWidthTransport
public import SymPlGH.Core.Finite.FiniteGroupCopyAffineSolutionKernel
public import SymPlGH.Problem.HolographicRows
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGaussNorm
public import SymPlGH.Core.Finite.FiniteFixedExponentRadicalQuotientPrimary

/-!
# Primary data from the official group-copy quadratic phase

The paid radical-character result is joined to the same feasible
base and surjective Smith word used by the official field table.
The normalized phase then descends to the nondegenerate radical
quotient, and each canonical primary component has nondegenerate
polarization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open scoped Classical

variable {X : Type*} [AddCommGroup X]

/-- Regard a quadratic phase on a subgroup as a phase on the top
subgroup of its own additive group. This is the presentation used by
the primary source-state constructor. -/
theorem GroupCopyQuadraticPhase.as_top
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase) :
    GroupCopyQuadraticPhase (⊤ : AddSubgroup L)
      (fun x => phase x.val) := by
  convert hphase.comp
    (AddSubgroup.topEquiv.toAddMonoidHom :
      (⊤ : AddSubgroup L) →+ L) using 1
  funext x
  rfl

/-- The top-subgroup presentation has exactly the original
circle-valued phase at each underlying group element. -/
theorem GroupCopyQuadraticPhase.asTop_circle_eq
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (x : L) :
    groupCopyCirclePhase
        (SymPlGH.Bridge.GroupCopyQuadraticPhase.as_top
          hphase).norm_one ⟨x, trivial⟩ =
      groupCopyCirclePhase hphase.norm_one x := by
  apply Circle.coe_injective
  rfl

/-- A fixed-exponent quadratic phase with trivial radical character
descends to a normalized nondegenerate quotient. Its primary
restrictions are nondegenerate, and the exact sum keeps the radical
cardinality factor. -/
theorem GroupCopyQuadraticPhase.fixedExponent_descended_primary_data
    {L : AddSubgroup X} [Fintype L]
    {phase : L → ℂ} (hphase : GroupCopyQuadraticPhase L phase)
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : L, e • x = 0)
    [quotientFintype : Fintype (L ⧸ hphase.radical)]
    (htrivial : ∀ r ∈ hphase.radical, phase r = 1) :
    ∃ qbar : L ⧸ hphase.radical → Circle,
      ∃ hbarzero : qbar 0 = 1,
      ∃ hbarleft : ∀ x y z,
          groupPolar qbar (x + y) z =
            groupPolar qbar x z * groupPolar qbar y z,
        (∀ x y z,
          groupPolar qbar x (y + z) =
            groupPolar qbar x y * groupPolar qbar x z) ∧
        (∀ x : L,
          qbar ((QuotientAddGroup.mk' hphase.radical) x) =
            groupCopyCirclePhase hphase.norm_one x) ∧
        groupQuadraticRadical qbar hbarzero hbarleft = ⊥ ∧
        (∀ p : e.primeFactors,
          ∀ v : AddCommGroup.primaryComponent
              (L ⧸ hphase.radical) p.val,
            (∀ w : AddCommGroup.primaryComponent
                (L ⧸ hphase.radical) p.val,
              groupPolar qbar v.val w.val = 1) → v = 0) ∧
        (∑ x : L, phase x) =
          (Nat.card hphase.radical : ℂ) *
            ∑ c : L ⧸ hphase.radical, (qbar c : ℂ) := by
  have htrivialCircle :
      ∀ r ∈ hphase.radical,
        groupCopyCirclePhase hphase.norm_one r = 1 := by
    intro r hr
    apply Circle.coe_injective
    simpa using htrivial r hr
  obtain ⟨qbar, hbarzero, hbarleft, hbarright,
      hdesc, _hkillQuotient, hprimary, hsum⟩ :=
    fixedExponent_radical_quotient_primary_data
      e he hkill
      (groupCopyCirclePhase hphase.norm_one)
      hphase.circle_at_zero
      hphase.circle_polar_left
      hphase.circle_polar_right
      htrivialCircle
  have hradical :
      groupQuadraticRadical qbar hbarzero hbarleft = ⊥ :=
    groupQuadraticRadical_quotient_eq_bot
      (groupCopyCirclePhase hphase.norm_one)
      hphase.circle_at_zero hphase.circle_polar_left
      qbar hdesc hbarzero hbarleft
  refine ⟨qbar, hbarzero, hbarleft,
    hbarright, hdesc, hradical, hprimary, ?_⟩
  convert hsum using 1
  all_goals simp only [GroupCopyQuadraticPhase.radical,
    groupCopyCirclePhase_coe]
  all_goals
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.sum_congr
    · ext c
      exact ⟨fun _ => @Finset.mem_univ _
          (QuotientAddGroup.fintype hphase.radical) c,
        fun _ => @Finset.mem_univ _ quotientFintype c⟩
    · intro c hc
      rfl

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
variable {G : Type*} [AddCommGroup G] [Fintype G]

end SymPlGH.Bridge
