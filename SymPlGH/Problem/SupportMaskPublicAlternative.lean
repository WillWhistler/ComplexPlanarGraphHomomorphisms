module

public import SymPlGH.Problem.SupportMaskPublicHardness
public import SymPlGH.Problem.Rational.RationalRealLanguage

/-!
# Public support-mask alternative for an arbitrary exact GH interaction

The numerical support is rational even when the original interaction
has complex algebraic entries. Its rational presentation in the original
fixed field is literally the support-mask presentation, so the checked
zero-one source theorem applies without changing the public codecs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open Classical

/-- The rational zero-one matrix of the original interaction's support. -/
def rationalSupportInteraction {q : ℕ} (P : Presentation q) :
    SymmetricInteraction ℚ q where
  table i j := if P.interaction.table i j = 0 then 0 else 1
  symmetric i j := by rw [P.interaction.symmetric i j]

/-- The support mask presentation is the rational support presentation. -/
theorem supportMaskPresentation_eq_rationalSupport {q : ℕ}
    (P : Presentation q) :
    ({ P with interaction := supportMaskInteraction P } : Presentation q) =
      rationalPresentationInField P.field
        (rationalSupportInteraction P) := by
  have hinteraction :
      supportMaskInteraction P =
        rationalInteractionInField P.field
          (rationalSupportInteraction P) := by
    apply SymmetricInteraction.ext_table
    intro i j
    by_cases h : P.interaction.table i j = 0 <;>
      simp [supportMaskInteraction, rationalInteractionInField,
        rationalSupportInteraction, h]
  change ({ field := P.field, interaction := supportMaskInteraction P } :
      Presentation q) =
    ({ field := P.field, interaction :=
      rationalInteractionInField P.field
        (rationalSupportInteraction P) } : Presentation q)
  rw [hinteraction]

/-- Symmetry of the literal real zero-one support matrix used by the
source's connected-component criterion. -/
theorem rationalSupport_real_symmetric {q : ℕ}
    (P : Presentation q) :
    ∀ i j,
      (rationalRealLanguage (rationalSupportInteraction P)).matrices 0 i j =
        (rationalRealLanguage (rationalSupportInteraction P)).matrices 0 j i := by
  intro i j
  exact congrArg (fun x : ℚ => (x : ℝ))
    ((rationalSupportInteraction P).symmetric i j)

/-- A nonbasic numerical-support component is hard at the source's
charged promised-oracle strength, on the exact public support-mask
codewords of the original presentation. -/
theorem supportMask_publicPromisedHard_of_nonbasic {q : ℕ}
    (P : Presentation q)
    (hbad : ∃ c :
      (PlanarHom.RootedRestriction.colorSupport
        ((rationalRealLanguage (rationalSupportInteraction P)).matrices 0)
        (rationalSupport_real_symmetric P)).ConnectedComponent,
      ¬PlanarHom.ZeroOneBasicStructure.BasicZeroOneComponent
        (fun i j : c.supp =>
          (rationalRealLanguage (rationalSupportInteraction P)).matrices 0
            i.val j.val)) :
    PromisedSharpPHard
      (publicBitProblem
        { P with interaction := supportMaskInteraction P }) := by
  let B := rationalSupportInteraction P
  let L := rationalRealLanguage B
  have h01 : ∀ i j, L.matrices 0 i j = 0 ∨
      L.matrices 0 i j = 1 := by
    intro i j
    by_cases h : P.interaction.table i j = 0
    · left
      change (B.table i j : ℝ) = 0
      simp [B, rationalSupportInteraction, h]
    · right
      change (B.table i j : ℝ) = 1
      simp [B, rationalSupportInteraction, h]
  have h := zeroOne_nonbasic_publicBit_promisedSharpPHard_of_realLanguage
    (rationalPresentationInField P.field B) L
    (rationalRealLanguageIntoField P.field B)
    (rationalRealLanguage_intoField_matrix P.field B)
    (fun _ => rfl) (rationalSupport_real_symmetric P) h01 hbad
  rw [← supportMaskPresentation_eq_rationalSupport P] at h
  exact h

end SymPlGH.GHStatement
