module

public import SymPlGH.Bridge.Palette.PaletteMirrorPrefixFold

/-!
# Value of partial context gluing

The certified partial closure has the expected sum over its joined
boundary assignment, with the context suffix left exposed.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {K L : Type} [Field K] [Field L] {d : ℕ}
variable {first : Palette K d} (second : Palette L d)

end SymPlGH.Bridge.PaletteFlagGadget

namespace SymPlGH.Bridge.PaletteFormalBoundary

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d m right : ℕ}

/-- The physical partial context contraction is the ordinary tensor
contraction on the joined mirrored prefix. -/
theorem sourceValue_partialContextContract
    (palette : Palette F d)
    (word : Fin m → Bool) (suffix : Fin right → Bool)
    (probe : PaletteFormalBoundary palette word)
    (context : PaletteFormalBoundary palette
      (Fin.append (oppositeReversedWord word) suffix))
    (outer : Fin right → Domain d) :
    (probe.partialContextContract palette word suffix context).sourceValue outer =
      ∑ middle : Fin m → Domain d,
        probe.sourceValue (middle ∘ Fin.revPerm) *
          context.sourceValue (Fin.append middle outer) := by
  let first := probe.gadget.castPortCount (Nat.zero_add m).symm
  have h := evaluate_rectangularVerticalCompose_operator first
    context.gadget (outer ∘ Fin.revPerm) (Fin.elim0)
  have hfirst (middle : Fin m → Domain d) :
      first.evaluate
          (rectangularOperatorAssignment 0 m middle Fin.elim0) =
        probe.sourceValue (middle ∘ Fin.revPerm) := by
    simp only [first, rectangularOperatorAssignment,
      sourceValue, evaluate_castPortCount]
    congr 1
    funext index
    have hindex : (Fin.cast (Nat.zero_add m).symm index : Fin (0 + m)) =
        Fin.natAdd 0 index := by
      apply Fin.ext
      simp
    change Fin.append Fin.elim0 (middle ∘ Fin.revPerm)
      (Fin.cast (Nat.zero_add m).symm index) =
        (middle ∘ Fin.revPerm) index
    rw [hindex, Fin.append_right]
  have hsecond (middle : Fin m → Domain d) :
      context.gadget.evaluate
          (rectangularOperatorAssignment m right
            (outer ∘ Fin.revPerm) middle) =
        context.sourceValue (Fin.append middle outer) := by
    simp [rectangularOperatorAssignment, sourceValue,
      Function.comp_def]
  have hgeom :
      (probe.partialContextContract palette word suffix context).gadget =
        (first.rectangularVerticalCompose context.gadget).castPortCount
          (Nat.zero_add right) := by
    rfl
  have hleft :
      (probe.partialContextContract palette word suffix context).sourceValue outer =
        (first.rectangularVerticalCompose context.gadget).evaluate
          (rectangularOperatorAssignment 0 right
            (outer ∘ Fin.revPerm) Fin.elim0) := by
    rw [sourceValue, hgeom, evaluate_castPortCount]
    congr 1
    funext index
    simp [rectangularOperatorAssignment, Function.comp_def]
  rw [hleft, h]
  apply Finset.sum_congr rfl
  intro middle _
  rw [hfirst, hsecond]

end SymPlGH.Bridge.PaletteFormalBoundary
