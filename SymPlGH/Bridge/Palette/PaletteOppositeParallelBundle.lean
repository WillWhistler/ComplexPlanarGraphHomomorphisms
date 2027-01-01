module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoinValue

/-!
# A planar bundle between opposite shores

Consecutive ports at the end of a negative boundary are joined to
consecutive ports at the beginning of a positive boundary. Every join
is adjacent on the current outer boundary, so the remaining negative
and positive blocks keep their cyclic order. A positive negative
survivor supplies the predecessor required by the canonical closure.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

/-- Close `m` pairs between consecutive opposite-shore blocks,
leaving `a` negative ports and `b` positive ports. -/
def closeOppositeParallelBundle (palette : Palette F d)
    (a b : ℕ) (ha : 0 < a) :
    (m : ℕ) →
      PaletteFormalBoundary palette
        (oppositeParallelWord (a+m) (b+m)) →
      PaletteFormalBoundary palette (oppositeParallelWord a b)
  | 0, diagram => diagram
  | m+1, diagram =>
      closeOppositeParallelBundle palette a b ha m
        (oppositeParallelJoinStep (a+m) (b+m) (by omega)
          palette diagram)

/-- Place two actual boundaries side by side and tie one consecutive
bundle of opposite-shore ports. -/
def joinNegativePositiveBundle (palette : Palette F d)
    (a b m : ℕ) (ha : 0 < a)
    (negative : PaletteFormalBoundary palette
      (fun _ : Fin (a+m) => false))
    (positive : PaletteFormalBoundary palette
      (fun _ : Fin (b+m) => true)) :
    PaletteFormalBoundary palette (oppositeParallelWord a b) :=
  closeOppositeParallelBundle palette a b ha m
    ((negative.juxtapose positive).relabelColour
      (oppositeParallelWord_eq_append (a+m) (b+m)).symm)

/-- The exact value operation performed by the consecutive closures.
The recursion retains every intermediate external boundary assignment. -/
def parallelBundleContract (a b : ℕ) :
    (m : ℕ) →
      ((Fin ((a+m)+(b+m)) → Domain d) → F) →
      ((Fin (a+b) → Domain d) → F)
  | 0, tensor => tensor
  | m+1, tensor =>
      parallelBundleContract a b m
        (fun assignment =>
          ∑ x : Domain d,
            tensor (Fin.append
              (Fin.snoc (assignment ∘ Fin.castAdd (b+m)) x)
              (Fin.cons x (assignment ∘ Fin.natAdd (a+m)))))

/-- The geometric bundle join has exactly the recursively specified
finite contraction value, with no normalization scalar. -/
theorem closeOppositeParallelBundle_value
    (palette : Palette F d) (a b : ℕ) (ha : 0 < a) :
    ∀ (m : ℕ)
      (diagram : PaletteFormalBoundary palette
        (oppositeParallelWord (a+m) (b+m))),
      (closeOppositeParallelBundle palette a b ha m diagram).sourceValue =
        parallelBundleContract a b m diagram.sourceValue := by
  intro m
  induction m with
  | zero =>
      intro diagram
      rfl
  | succ m ih =>
      intro diagram
      change
        (closeOppositeParallelBundle palette a b ha m
          (oppositeParallelJoinStep (a+m) (b+m) (by omega)
            palette diagram)).sourceValue = _
      rw [ih]
      change parallelBundleContract a b m
        (oppositeParallelJoinStep (a+m) (b+m) (by omega)
          palette diagram).sourceValue =
        parallelBundleContract a b m
          (fun assignment =>
            ∑ x : Domain d,
              diagram.sourceValue (Fin.append
                (Fin.snoc (assignment ∘ Fin.castAdd (b+m)) x)
                (Fin.cons x (assignment ∘ Fin.natAdd (a+m)))))
      congr 1
      funext assignment
      let left : Fin (a+m) → Domain d :=
        assignment ∘ Fin.castAdd (b+m)
      let right : Fin (b+m) → Domain d :=
        assignment ∘ Fin.natAdd (a+m)
      have hsplit : Fin.append left right = assignment :=
        Fin.append_castAdd_natAdd
      rw [← hsplit]
      have hleft :
          Fin.append left right ∘ Fin.castAdd (b+m) = left := by
        funext i
        simp
      have hright :
          Fin.append left right ∘ Fin.natAdd (a+m) = right := by
        funext i
        simp
      rw [hleft, hright]
      exact oppositeParallelJoinStep_value
        (a+m) (b+m) (by omega) palette diagram left right

/-- The source tensor of a joined negative and positive boundary is
their product followed by the exact bundle contraction. -/
theorem joinNegativePositiveBundle_value
    (palette : Palette F d) (a b m : ℕ) (ha : 0 < a)
    (negative : PaletteFormalBoundary palette
      (fun _ : Fin (a+m) => false))
    (positive : PaletteFormalBoundary palette
      (fun _ : Fin (b+m) => true)) :
    (joinNegativePositiveBundle palette a b m ha negative positive).sourceValue =
      parallelBundleContract a b m
        (juxtaposeBoundaryTensor (a+m) (b+m)
          negative.sourceValue positive.sourceValue) := by
  unfold joinNegativePositiveBundle
  rw [closeOppositeParallelBundle_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]

end SymPlGH.Bridge
