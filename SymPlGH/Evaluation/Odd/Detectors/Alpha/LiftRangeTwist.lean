module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossTwist

/-!
# The twisted unitary of the ranges of two lifts under the slot action (Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16 (the lifts realized by their inclusions).

For the slot action at two sub-objects of powers of probes (`LiftTwist`), the compression of the twisted unitary of
the powers to the sub-objects is a twisted unitary of the sub-objects (`LiftTwist.subTwist`), and it intertwines
their realizations, the inclusions followed by the realizations of the powers, with the twisted unitary of the power
words (`LiftTwist.subTwist_real`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

variable {L : Type} {read : L → BimCat F} {act : ActualClass (dagger read (bimMonoidalDagger (F := F)))}
  {D : ChainData (dagger read (bimMonoidalDagger (F := F))) act}
  {uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.letter b))
    (SymPlGH.Decision.Spaces.Words.real read (D.letter b))}
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {UR : ∀ k, D.UnitRealization (S k)}

namespace LiftTwist

variable {m : ℕ} {k₁ k₂ : Pk} {X₁ X₂ : Words read} {j₁ : X₁ ⟶ (S k₁).power m} {j₂ : X₂ ⟶ (S k₂).power m}
  (T : LiftTwist D uL UR m k₁ k₂ j₁ j₂)
  (iso₁ : j₁ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₁ = 𝟙 X₁)
  (iso₂ : j₂ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₂ = 𝟙 X₂)

/-- **The twisted unitary of the sub-objects**: the compression of that of the powers. -/
def subTwist : TwistIso a (SymPlGH.Decision.Spaces.Words.real read X₁) (SymPlGH.Decision.Spaces.Words.real read X₂) :=
  (powTwist D T.uP m).compressTo j₁.hom j₂.hom (congrArg InducedCategory.Hom.hom iso₁)
    (congrArg InducedCategory.Hom.hom iso₂) T.proj

/-- **The realizations of the sub-objects are intertwined** by the twisted unitary of the sub-objects and that of the
power words (Lemmas 15.16 and 13.27). -/
theorem subTwist_real :
    TwistIso.Intertwines (T.subTwist iso₁ iso₂) (wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] m))
      (j₁ ≫ Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom
      (j₂ ≫ Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom :=
  TwistIso.Intertwines.comp (uY := powTwist D T.uP m)
    ((powTwist D T.uP m).compressTo_comm j₁.hom j₂.hom (congrArg InducedCategory.Hom.hom iso₁)
      (congrArg InducedCategory.Hom.hom iso₂) T.proj)
    (powIncl_twist D uL UR k₁ k₂ T.uP T.real m)

end LiftTwist

end BimCat

end SymPlGH.Evaluation.Odd.Chains
