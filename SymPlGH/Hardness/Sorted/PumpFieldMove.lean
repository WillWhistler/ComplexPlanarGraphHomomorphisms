module

public import SymPlGH.Hardness.Sorted.PumpLabels
public import SymPlGH.Problem.Primary.PrimaryPhaseFieldMap

/-!
# (Section 28): the lift moved to a larger exact field

See Section 28. The data of a drawn palette live over the field of
the palette. Moving the dephased lift along a field embedding compatible
with the complex embeddings (`TwinPhaseCompletionData.mapField`) keeps the
classes, the period, the native amplitudes (`nativeAmplitude_mapField`) and
therefore the normalized phase moments (`phaseMoment_mapField`), so every
drawing over the lift is a drawing over the moved lift
(`atomDrawn_mapField`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel Pump
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {e : ℕ} {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (E : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] E.K)

/-- Moving the lift along a field map maps its phases. -/
theorem phaseAt_mapField (x : Fin (l + r)) : (D.mapField E φ).phaseAt x = φ (D.phaseAt x) := by
  unfold phaseAt physicalPhase
  rcases finSumFinEquiv.symm x with a | b <;> rfl

/-- Moving the lift along a field map keeps its quotient classes. -/
theorem quotientClass_mapField (x : Fin (l + r)) :
    (D.mapField E φ).quotientClass x = D.quotientClass x := rfl

variable {E φ}

/-- Moving the lift along a compatible field map keeps the native amplitudes. -/
theorem nativeAmplitude_mapField (hφ : ∀ z, E.complexEmbedding (φ z) = F.complexEmbedding z)
    (x : Fin (l + r)) : nativeAmplitude (D.mapField E φ) x = nativeAmplitude D x := by
  unfold nativeAmplitude
  congr 1
  ext
  simp only [Units.val_mk0, phaseAt_mapField, hφ]

/-- Moving the lift along a compatible field map keeps the phase moments. -/
theorem phaseMoment_mapField (hφ : ∀ z, E.complexEmbedding (φ z) = F.complexEmbedding z)
    (w : Fin 2 → ℕ) : phaseMoment (D.mapField E φ) w = phaseMoment D w := by
  funext s n c
  simp only [phaseMoment, nativeMoment, nativeAmplitude_mapField D hφ, quotientClass_mapField]

/-- A drawing over the lift is a drawing over the moved lift. -/
theorem atomDrawn_mapField (hφ : ∀ z, E.complexEmbedding (φ z) = F.complexEmbedding z)
    {w : Fin 2 → ℕ} {k a b d : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {S : Type} {tag : Fin q → S} {s₀ : S}
    {tables : Fin b → Matrix (Fin q) (Fin q) ℂ} {charge : Fin b → ℤ} {sides : Fin b → Fin 2 × Fin 2}
    {cube : Fin d ≃ Cube e} {blk : Fin k} {f : Cycles.Tensor e}
    (h : ThreadPumpAtom.AtomDrawn D w lab tag s₀ tables charge sides cube blk f) :
    ThreadPumpAtom.AtomDrawn (D.mapField E φ) w lab tag s₀ tables charge sides cube blk f := by
  unfold ThreadPumpAtom.AtomDrawn at h ⊢
  rw [phaseMoment_mapField D hφ]
  exact h

/-- A physical label moved along the field reads as before. -/
theorem read_mapField (hφ : ∀ z, E.complexEmbedding (φ z) = F.complexEmbedding z)
    (M : Matrix (Fin (l + r)) (Fin (l + r)) F.K) (c : F.K) (s t : Fin 2) (n : ℤ)
    (G : Matrix (Fin q) (Fin q) ℂ)
    (h : ∀ x y, F.complexEmbedding (M x y) = F.complexEmbedding c *
      (if nativeColourTag x = s ∧ nativeColourTag y = t then 1 else 0) *
        (((nativeAmplitude D x / nativeAmplitude D y) ^ n : ℂˣ) : ℂ) *
          G (D.quotientClass x) (D.quotientClass y)) (x y : Fin (l + r)) :
    E.complexEmbedding (φ (M x y)) = E.complexEmbedding (φ c) *
      (if nativeColourTag x = s ∧ nativeColourTag y = t then 1 else 0) *
        (((nativeAmplitude (D.mapField E φ) x / nativeAmplitude (D.mapField E φ) y) ^ n : ℂˣ) : ℂ) *
          G ((D.mapField E φ).quotientClass x) ((D.mapField E φ).quotientClass y) := by
  rw [hφ, hφ, nativeAmplitude_mapField D hφ, nativeAmplitude_mapField D hφ]
  exact h x y

end SymPlGH.Hardness.Sorted.PumpCtor
