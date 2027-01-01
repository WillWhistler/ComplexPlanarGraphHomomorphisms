module

public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtension
public import SymPlGH.Literature.CompactOpeningFunctorDagger

/-!
# The change of ambient to the extras commutes with the coend daggers

See Section 17. The inclusion of the ranges into the ranges
with the extras is strictly monoidal and preserves the adjoint, and the central image with the
extras is the inclusion of the central image on the nose, so the change of ambient from the first
opening commutes with the coend daggers (`ext_map_adjoint`, an instance of
`CompactOpening.mapHom_openedAdjoint`). Hence every family of extras passed by every sector gives an
extension of the first opening (`extensionOfPassing`), and extras passed by the code give one for a
realization of the literal code category (`CodeRealization.extrasExtension`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin) (E : Word Unit → Word Unit → Type)
  (t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := E) (t := t) ((centralImage K.J).obj A))

attribute [local instance] extJBraided extτ_monoidal

/-- **The change of ambient to the extras commutes with the coend daggers.** -/
theorem ext_map_adjoint : K.ExtMapAdjoint E t hG := by
  intro A B f
  exact mapHom_openedAdjoint (rangeInclusion E t Φ) (K.extτ E t hG) Φ.rangeDagger
    (extRangeDagger (extendAlphabet F₁ E t)) (fun g => rangeInclusion_adjoint E t Φ g)
    (fun _ _ => (extRangeDagger (extendAlphabet F₁ E t)).adjoint_id _)
    (fun _ => (extRangeDagger (extendAlphabet F₁ E t)).adjoint_id _)
    K.daggerFibre.vectors K.daggerFibre.preserves (K.ext_preserves E t hG) f

/-- **The extension of the first opening by extras passed by every sector.** -/
def extensionOfPassing : K.Extension :=
  K.extensionOf E t hG (K.ext_map_adjoint E t hG)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric.CodeRealization

open SymPlGH.Decision.Spaces

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {n : ℕ} {x₀ : Fin n} (R : CodeRealization Φ Kin n x₀) (X : CodeExtras Φ Kin)

/-- **The extension of the first opening of a realized code by extras passed by the code.** -/
def extrasExtension : R.toData.Extension :=
  R.extension X (R.toData.ext_map_adjoint X.E X.t (fun A => R.sector_passesExtras X A))

end SymPlGH.Evaluation.Symmetric.CodeRealization
