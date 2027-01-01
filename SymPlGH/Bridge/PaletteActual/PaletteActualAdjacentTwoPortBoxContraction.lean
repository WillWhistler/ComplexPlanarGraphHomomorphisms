module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxCorolla
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue

/-!
# Ordered value of a two-port palette attachment

The surviving box port becomes output zero; the host tail follows it.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

/-- The old host prefix and surviving box port in the unrotated
boundary after attachment. -/
private theorem twoPortLast_survivor_assignment
    (n : ℕ) (assignment : Fin (n + 1) → Domain d) :
    assignment ∘ finRotate (n + 1) =
      Fin.append (Fin.tail assignment)
        (fun _ : Fin 1 => assignment 0) := by
  have hsingle : (fun _ : Fin 1 => assignment 0) =
      Fin.cons (assignment 0) Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  rw [hsingle, ← Fin.snoc_eq_append, Fin.snoc_eq_cons_rotate,
    Fin.cons_self_tail]
  rfl

/-- Algebraic contraction of a host's last port with a binary box's
first port, with the box's free port placed first. -/
def twoPortLastContract {n : ℕ}
    (hostValue : (Fin (n + 1) → Domain d) → F)
    (boxValue : (Fin 2 → Domain d) → F) :
    (Fin (n + 1) → Domain d) → F :=
  fun assignment => ∑ x : Domain d,
    hostValue (Fin.snoc (Fin.tail assignment) x) *
      boxValue (Fin.cons x (fun _ : Fin 1 => assignment 0))

private theorem rotateTensor_apply (m : ℕ)
    (value : (Fin m → Domain d) → F)
    (assignment : Fin m → Domain d) :
    (rotateBoundaryTensorLinear m value) assignment =
      value (assignment ∘ finRotate m) := rfl

private theorem twoPortLast_cast
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0)
    (assignment : Fin (n + 1) → Domain d) :
    (host.attachTwoPortAtLast box hcolour).sourceValue assignment =
      (host.attachTwoPortAtLastRaw box hcolour).sourceValue
        (assignment ∘ Fin.cast
          (by omega : ((n + 1) + 2) - 2 = n + 1)) := by
  have hcast := sourceValue_castPortCount
    (by omega : ((n + 1) + 2) - 2 = n + 1)
    (host.attachTwoPortAtLastRaw box hcolour)
  exact congrArg (fun value => value assignment) hcast

/-- Physical adjacent attachment realizes the one-label contraction. -/
theorem sourceValue_attachTwoPortAtLast
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool}
    {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0)
    (assignment : Fin (n + 1) → Domain d) :
    (host.attachTwoPortAtLast box hcolour).sourceValue assignment =
      twoPortLastContract host.sourceValue box.sourceValue assignment := by
  rw [twoPortLast_cast]
  unfold attachTwoPortAtLastRaw
  rw [sourceValue_rotate]
  rw [rotateTensor_apply]
  rw [sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair twoPortLastContract
  apply Finset.sum_congr rfl
  intro x _
  rw [sourceValue_juxtapose]
  have hsurv :
      (assignment ∘ Fin.cast
          (by omega : ((n + 1) + 2) - 2 = n + 1)) ∘
        finRotate (((n + 1) + 2) - 2) =
        Fin.append (Fin.tail assignment)
          (fun _ : Fin 1 => assignment 0) := by
    change assignment ∘ finRotate (n + 1) = _
    exact twoPortLast_survivor_assignment n assignment
  rw [hsurv]
  have hassign :
      extendBoundaryAssignment (twoPortLastFirst n)
          (twoPortLastSecond n)
          ((Fin.append (Fin.tail assignment)
              (fun _ : Fin 1 => assignment 0)) ∘
            removeTwoEquivOfDistinct
              (twoPortLastFirst n) (twoPortLastSecond n)
              (twoPortLastFirst_ne_second n)) x =
        Fin.append (Fin.snoc (Fin.tail assignment) x)
          (Fin.cons x (fun _ : Fin 1 => assignment 0)) := by
    convert lastFirstJoin_extendedAssignment n 1
      (Fin.tail assignment) (fun _ : Fin 1 => assignment 0) x using 1
    funext j
    simp only [Function.comp_apply]
    congr 1
  rw [hassign]
  unfold juxtaposeBoundaryTensor
  congr 1
  · congr 1
    funext i
    simp
  · congr 1
    funext i
    simp

end PaletteFormalBoundary
end SymPlGH.Bridge
