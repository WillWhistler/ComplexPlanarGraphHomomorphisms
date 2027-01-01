module

public import SymPlGH.Diagram.OrderedGadgetBinary

/-! Series gluing joins two distinct components and creates no free circle. -/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

variable {R : Type*} {d : ℕ}

/-- Joining the second port of one binary gadget to the first port of
another cannot create a vertex-free circle. Existing circles add. -/
theorem series_circles (first second : OrderedGadget R d 2) :
    (first.series second).shape.circles =
      first.shape.circles + second.shape.circles := by
  let joined := first.juxtapose second
  let left : Fin first.shape.boundaryCount :=
    Fin.cast first.boundaryCount_eq.symm 1
  let right : Fin second.shape.boundaryCount :=
    Fin.cast second.boundaryCount_eq.symm 0
  have hport1 : (joined.codePort 1).val = 1 := by
    calc
      (joined.codePort 1).val =
          (joined.boundaryEquiv (joined.codePort 1)).val :=
        (joined.boundaryEquiv_val (joined.codePort 1)).symm
      _ = 1 := by simp [codePort]
  have hport2 : (joined.codePort 2).val = 2 := by
    calc
      (joined.codePort 2).val =
          (joined.boundaryEquiv (joined.codePort 2)).val :=
        (joined.boundaryEquiv_val (joined.codePort 2)).symm
      _ = 2 := by simp [codePort]
  have hleft : joined.codePort 1 =
      Fin.castAdd second.shape.boundaryCount left := by
    apply Fin.ext
    simpa only [Fin.val_castAdd, left, Fin.val_cast, Fin.val_one] using hport1
  have hright : joined.codePort 2 =
      Fin.natAdd first.shape.boundaryCount right := by
    apply Fin.ext
    simp only [Fin.val_natAdd, right, Fin.val_cast, Fin.val_zero]
    rw [first.boundaryCount_eq]
    exact hport2
  have hopen : joined.shape.pairing
        (joined.shape.boundaryFlag (joined.codePort 1)) ≠
      joined.shape.boundaryFlag (joined.codePort 2) := by
    change (first.shape.disjointUnion second.shape).pairing
        ((first.shape.disjointUnion second.shape).boundaryFlag
          (joined.codePort 1)) ≠
      (first.shape.disjointUnion second.shape).boundaryFlag
        (joined.codePort 2)
    rw [hleft, hright,
      ShapeCode.disjointUnion_boundaryFlag_castAdd,
      ShapeCode.disjointUnion_boundaryFlag_natAdd,
      ShapeCode.disjointUnion_pairing_castAdd]
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  change (joined.closePair 1 2 (by decide)).shape.circles = _
  change (joined.shape.gluePair joined.wellFormed
    (joined.codePort 1) (joined.codePort 2)
    (joined.codePort_ne (by decide))).circles = _
  rw [ShapeCode.gluePair_circles, ite_eq_right hopen]
  rfl

end SymPlGH.Diagram.OrderedGadget
