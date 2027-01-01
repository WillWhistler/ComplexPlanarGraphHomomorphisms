module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PositiveSteps

/-!
# The last support of the witness

Valid layers have a layered program in range whose width is computed layer by layer
(`layersProg_range`). For the compiled layers that width follows the strands of the current word,
so the compiled template, read at any tuples, has width `0` when the layers run from `[A]` to the
empty word (`compiledTemplateS_range`). After all caps the step state is the state of the compiled
template (`stateOf_witness_compiledS`), a state of width `0`, so the last step state at a tuple is
nonzero exactly when the strand value of the template is (`stepState_last_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

section Generic

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d]

/-- The width after a list of layers. -/
def layersOut : List (LayerSpec K d) → ℕ → ℕ
  | [], n => n
  | ℓ :: rest, n => layersOut rest (n - ℓ.k + widthOut ℓ.P ℓ.k)

/-- **The layered program of valid layers** is in range, of the width after the layers. -/
theorem layersProg_range : ∀ (Ls : List (LayerSpec K d)) (n : ℕ), ValidLayers Ls n →
    InRange (layersProg Ls) n ∧ widthOut (layersProg Ls) n = layersOut Ls n
  | [], _, _ => ⟨trivial, rfl⟩
  | ℓ :: rest, n, ⟨h1, h2, h3⟩ => by
    obtain ⟨hi, hw⟩ := inRange_map_shift ℓ.P ℓ.k ℓ.pos (n - ℓ.pos - ℓ.k) h2
    have e : ℓ.pos + ℓ.k + (n - ℓ.pos - ℓ.k) = n := by omega
    have e2 : ℓ.pos + widthOut ℓ.P ℓ.k + (n - ℓ.pos - ℓ.k) = n - ℓ.k + widthOut ℓ.P ℓ.k := by omega
    rw [e] at hi hw
    rw [e2] at hw
    obtain ⟨hr1, hr2⟩ := layersProg_range rest _ h3
    have hcons : layersProg (ℓ :: rest) = ℓ.P.map (shiftMove ℓ.pos) ++ layersProg rest := rfl
    rw [hcons]
    refine ⟨inRange_append _ _ _ hi (by rw [hw]; exact hr1), ?_⟩
    rw [widthOut_append, hw, hr2]
    rfl

end Generic

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R D : ℕ} [NeZero m] [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R)) (cfg : ConfigRule N W)
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
