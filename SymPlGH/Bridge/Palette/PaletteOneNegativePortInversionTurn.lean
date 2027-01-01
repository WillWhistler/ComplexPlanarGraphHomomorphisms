module

public import SymPlGH.Bridge.Palette.PaletteOnePortInversionTurn

/-!
# Turn a single negative boundary port through an inversion cap

Joining a negative unary boundary to a positive binary cap leaves
one positive exposed port. This is the one-port counterpart of the
multiport inversion cycle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

def oneNegativePortTurnWord : Fin (1+2) → Bool :=
  Fin.append (fun _ : Fin 1 => false)
    (fun _ : Fin 2 => true)

theorem oneNegativePortTurnWord_deleted :
    PaletteFormalBoundary.deleteBoundaryWord oneNegativePortTurnWord
      (0 : Fin 3) (1 : Fin 3) (by decide) =
        (fun _ : Fin 1 => true) := by
  funext i
  fin_cases i
  rfl

/-- One actual negative-to-positive port turn with a supplied
positive inversion cap. -/
def turnOneNegativePort
    (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 1 => true) :=
  let joined := (host.juxtapose cap).relabelColour
    (show Fin.append (fun _ : Fin 1 => false)
      (fun _ : Fin 2 => true) = oneNegativePortTurnWord from rfl)
  (joined.closeAdjacentCanonical
    (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    (by decide) (by decide) (by decide)
    (by apply (finRotate 3).symm_apply_eq.mpr
        exact (finRotate_last' (n := 2)).symm)
    (by apply (finRotate 3).symm_apply_eq.mpr
        exact (finRotate_of_lt (n := 2) (k := 0) (by decide)).symm)
    (by decide)).relabelColour oneNegativePortTurnWord_deleted

/-- The one-port turn is the exact one-label contraction of the
negative unary host with the positive inversion cap. -/
theorem turnOneNegativePort_value
    (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (assignment : Fin 1 → Domain d) :
    (turnOneNegativePort palette host cap).sourceValue assignment =
      ∑ x : Domain d,
        host.sourceValue (fun _ => x) *
          cap.sourceValue (Fin.cons x assignment) := by
  unfold turnOneNegativePort
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  have hassign :
      extendBoundaryAssignment (0 : Fin 3) (1 : Fin 3)
        (assignment ∘ removeTwoEquivOfDistinct
          (0 : Fin 3) (1 : Fin 3) (by decide)) x =
        Fin.append
          (Fin.snoc (Fin.elim0 : Fin 0 → Domain d) x)
          (Fin.cons x assignment) := by
    funext i
    fin_cases i <;>
      simp [extendBoundaryAssignment, Fin.append, Fin.snoc,
        Fin.cons, Fin.addCases]
    have hremove :
        (removeTwoEquivOfDistinct (0 : Fin 3) (1 : Fin 3)
          (by decide) ⟨2, by decide⟩) = (0 : Fin 1) :=
      Fin.ext rfl
    rw [hremove]
    rfl
  rw [hassign]
  unfold juxtaposeBoundaryTensor
  have hhost :
      (Fin.append
        (Fin.snoc (Fin.elim0 : Fin 0 → Domain d) x)
        (Fin.cons x assignment)) ∘ Fin.castAdd 2 =
          (fun _ : Fin 1 => x) := by
    funext i
    fin_cases i
    rfl
  have hcap :
      (Fin.append
        (Fin.snoc (Fin.elim0 : Fin 0 → Domain d) x)
        (Fin.cons x assignment)) ∘ Fin.natAdd 1 =
          Fin.cons x assignment := by
    funext i
    simp
  rw [hhost, hcap]

end SymPlGH.Bridge
