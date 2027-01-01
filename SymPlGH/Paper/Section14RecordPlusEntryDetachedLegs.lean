module

public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeForcedTable

/-!
# The legs of the inclusion of a detached tree (Section 14.10)

The listed readouts of a detached tree are its local tensors from the second on (`le_of_mem_readoutLegs`), so the
inclusion, its local tensor `0`, carries no wire across and selects no label (`fwdNode_detached_zero`). Its colour legs
start no run (their letters are colours), so they are identities (`stdLegS_detached_colour`), and the chain of its
colour legs is a chain of identities (`isIdChain_inclusionTarget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
theorem le_of_mem_readoutLegs (ws : WordProgram) : ∀ (t : RTree) (j : ℕ),
    (∀ jp ∈ (RTree.readoutLegs ws t j).1, j ≤ jp.1) ∧ j ≤ (RTree.readoutLegs ws t j).2
  | .equality cs, j => le_of_mem_forestReadoutLegs ws cs j
  | .crossing _ _ _ c, j => le_of_mem_readoutLegs ws c j
  | .readout _ _ _ d, j => ⟨fun jp hjp => by
      simp only [RTree.readoutLegs, List.mem_singleton] at hjp
      subst hjp
      exact le_refl _, by simp only [RTree.readoutLegs]; omega⟩
  | .corner _, j => ⟨fun jp hjp => by simp [RTree.readoutLegs] at hjp, le_refl _⟩

theorem le_of_mem_forestReadoutLegs (ws : WordProgram) : ∀ (cs : RForest) (j : ℕ),
    (∀ jp ∈ (RForest.readoutLegs ws cs j).1, j ≤ jp.1) ∧ j ≤ (RForest.readoutLegs ws cs j).2
  | .nil, j => ⟨fun jp hjp => by simp [RForest.readoutLegs] at hjp, le_refl _⟩
  | .cons t .nil, j => le_of_mem_readoutLegs ws t j
  | .cons t (.cons t' rest), j => by
      obtain ⟨h₁, h₂⟩ := le_of_mem_readoutLegs ws t (j + 1)
      obtain ⟨h₃, h₄⟩ := le_of_mem_forestReadoutLegs ws (.cons t' rest) (RTree.readoutLegs ws t (j + 1)).2
      refine ⟨fun jp hjp => ?_, by simp only [RForest.readoutLegs]; omega⟩
      simp only [RForest.readoutLegs, List.mem_append] at hjp
      rcases hjp with h | h
      · have := h₁ jp h; omega
      · have := h₃ jp h; omega
end

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The inclusion of a detached tree carries no wire across.** -/
theorem fwdNode_detached_zero {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) :
    Record.fwdNode r i 0 = false := by
  unfold Record.fwdNode
  rw [hi]
  simp only [List.any_eq_false, beq_iff_eq]
  intro jp hjp h0
  have := (le_of_mem_readoutLegs [] t 2).1 jp hjp
  omega

/-- **The colour legs of the inclusion of a detached tree are identities** at the legs of `D⁺`. -/
theorem stdLegS_detached_colour {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) (c : Bool) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0
        ((Cat.wl m).length + (if c then 0 else 1)) (Cat.colourLetter (Cat.side m) c) =
      .identity (Cat.leafAddr r.program (Cat.colourLetter (Cat.side m) c), false) := by
  have hsel : Record.fwdOut Cat K r i 0 ((Cat.wl m).length + (if c then 0 else 1)) = false := by
    unfold Record.fwdOut
    rw [fwdNode_detached_zero r hi, Bool.false_and]
  have hw : Record.legWords Cat K r i 0 = some (Cat.wl m, [Cat.colourLetter (Cat.side m) true,
      Cat.colourLetter (Cat.side m) false]) := by
    unfold Record.legWords
    rw [hi]
    simp only [hm, ↓reduceIte]
  have haux : Record.legAux Cat K r i 0 ((Cat.wl m).length + (if c then 0 else 1)) = false := by
    unfold Record.legAux Record.legLetter
    rw [hw]
    have hl : ((Cat.wl m ++ [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])[
        (Cat.wl m).length + (if c then 0 else 1)]?) = some (Cat.colourLetter (Cat.side m) c) := by
      rw [List.getElem?_append_right (by omega)]
      cases c <;> simp
    simp only [Option.bind_some, hl]
    unfold PlusCatalogue.isColour PlusCatalogue.colourLetter
    cases c <;> cases Cat.side m <;> simp
  have hst : Record.runStarts Cat K r i 0 ((Cat.wl m).length + (if c then 0 else 1)) = false := by
    unfold Record.runStarts
    rw [haux, Bool.and_false]
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [hsel, hst]
  rfl

/-- **The chain of the colour legs of the inclusion of a detached tree is a chain of identities.** -/
theorem isIdChain_inclusionTarget {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) :
    isIdChain (Cat.readsAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0)
      (Cat.wl m).length [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) = true := by
  have h1 := stdLegS_detached_colour Cat K r hi hm true
  have h0 := stdLegS_detached_colour Cat K r hi hm false
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true] at h1 h0
  simp only [PlusCatalogue.readsAt, h1, h0, isIdChain]

end SymPlGH.Paper.Section14Record
