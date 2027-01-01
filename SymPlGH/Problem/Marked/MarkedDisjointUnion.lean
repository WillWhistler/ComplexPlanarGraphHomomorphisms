module

public import SymPlGH.Problem.Marked.MarkedTwoSidedReturn
public import SymPlGH.Problem.Native.NativeRectangularSeams

/-!
# Ordered disjoint union of marked gadgets

The empty seam places the two components consecutively and keeps
every marked incidence. Reflecting the second input cut before
the join gives both components in their original contour orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {a c l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin c → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

theorem empty_seam_tags :
    ∀ j : Fin 0, u (Fin.natAdd a j) = (v ∘ Fin.rev) (Fin.natAdd c j) :=
  fun i => i.elim0

theorem empty_seam_law :
    G.MarkedSeamLaw (a := a) (b := 0) (c := c) H.reverseOrderedMarked :=
  fun i => i.elim0

theorem disjoint_word :
    boundarySeamWord (a := a) (b := 0) (c := c) u (v ∘ Fin.rev) = Fin.append u v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [boundarySeamWord,Fin.append_left]
    rfl
  · simp only [boundarySeamWord,Fin.append_right,Function.comp_apply]
    have same (j : Fin c) : Fin.castAdd 0 j = j := rfl
    rw [same,Fin.rev_rev]

/-- The disjoint placement has the two original words in order. -/
def disjointMarked : ResidueBoundaryGadget R (Fin.append u v) :=
  disjoint_word ▸ G.joinMarkedSeam H.reverseOrderedMarked empty_seam_tags (G.empty_seam_law H)

/-- The actual empty-seam join underlying the disjoint operator. -/
def disjointMarkedJoin :
    ResidueBoundaryGadget R (boundarySeamWord (a := a) (b := 0) (c := c) u (v ∘ Fin.rev)) :=
  G.joinMarkedSeam H.reverseOrderedMarked empty_seam_tags (G.empty_seam_law H)

/-- The disjoint union and the disjoint marked join have the same input. -/
theorem disjointMarkedJoin_input :
    (G.disjointMarked H).input = (G.disjointMarkedJoin H).input := by
  unfold disjointMarked disjointMarkedJoin
  rw [castMarkedWord_input]

/-- The disjoint union and the disjoint marked join have the same local socket number at every
    port. -/
theorem disjointMarkedJoin_portNumber (i : Fin (a+c)) :
    NativeRailPiece.localSocketNumber ((G.disjointMarked H).ports i) =
      NativeRailPiece.localSocketNumber ((G.disjointMarkedJoin H).ports i) := by
  unfold disjointMarked disjointMarkedJoin
  rw [castMarkedWord_portNumber]

/-- The port currents of a disjoint union are the appended currents. -/
theorem disjointMarked_portCurrent :
    (G.disjointMarked H).portCurrent = Fin.append G.portCurrent H.portCurrent := by
  let J := G.joinMarkedSeam H.reverseOrderedMarked empty_seam_tags (G.empty_seam_law H)
  funext i
  refine (castMarkedWord_current disjoint_word J i).trans ?_
  change J.portCurrent i = _
  rw [G.joinMarkedSeam_portCurrent H.reverseOrderedMarked empty_seam_tags (G.empty_seam_law H)]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [boundarySeamWord,Fin.append_left]
    rfl
  · simp only [boundarySeamWord,Fin.append_right]
    change H.portCurrent (Fin.castAdd 0 j.rev).rev = H.portCurrent j
    exact congrArg H.portCurrent (Fin.rev_rev j)

/-- The tensor of a disjoint union is the product of the tensors. -/
theorem disjointMarked_tensor (pins : Fin (a+c) → Fin l ⊕ Fin r) :
    (G.disjointMarked H).tensor pins =
      G.tensor (pins ∘ Fin.castAdd c) * H.tensor (pins ∘ Fin.natAdd a) := by
  let J := G.joinMarkedSeam H.reverseOrderedMarked empty_seam_tags (G.empty_seam_law H)
  refine (castMarkedWord_tensor disjoint_word J pins).trans ?_
  change J.tensor pins = _
  rw [G.joinMarkedSeam_tensor H.reverseOrderedMarked empty_seam_tags (G.empty_seam_law H)]
  let _ : Unique (Fin 0 → Fin l ⊕ Fin r) := ⟨⟨Fin.elim0⟩,fun f => funext fun i => i.elim0⟩
  unfold boundarySeamContraction
  rw [Fintype.sum_unique]
  have leftRead :
      Fin.append (pins ∘ Fin.castAdd c) (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) = pins ∘ Fin.castAdd c := by
    funext i
    exact Fin.append_left _ _ i
  have rightRead :
      Fin.append (fun j : Fin c => pins (Fin.natAdd a j.rev)) (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) ∘ Fin.rev =
        pins ∘ Fin.natAdd a := by
    funext i
    have pasted : Fin.append (fun j : Fin c => pins (Fin.natAdd a j.rev))
        (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) i.rev = pins (Fin.natAdd a i.rev.rev) :=
      Fin.append_left _ _ i.rev
    exact pasted.trans (congrArg (pins ∘ Fin.natAdd a) (Fin.rev_rev i))
  change G.tensor (Fin.append (pins ∘ Fin.castAdd c) Fin.elim0) *
    H.reverseOrderedMarked.tensor (Fin.append (fun j : Fin c => pins (Fin.natAdd a j.rev)) Fin.elim0) = _
  rw [leftRead,H.reverseOrderedMarked_tensor,rightRead]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
