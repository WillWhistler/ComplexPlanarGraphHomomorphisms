module

public import SymPlGH.Even.Direct.Even.EvenRootPlacement
public import SymPlGH.Even.Direct.Even.EvenRouteBankLetters

/-!
# The placement of the member frame of the even datum

Lemma 14.24 (the codes and the letters placed on the palette), Theorem 14.1
(Section 14: every generator realised at a boundary by retaining the range projections), Lemma 17.24.

Placements of the codes and of the letters of a record datum on a residue palette place its member frame
(`placementOfPorts`): the codes and the letters on their typed words with their charts. For the even datum the letters
are placed on the words of their names in their orientations (the mate for the dual orientation, `letterPlacement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)

section Ports

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) {q : ℕ} {P : Presentation q q}
  {R : ResiduePalette P}

/-- **The placement of a member frame from placements of its codes and letters** (Lemma 17.24): every code and every
letter on the typed word of its placement. -/
def placementOfPorts (codePl : ∀ s, PortPlacement R (F.X s)) (letterPl : ∀ a, PortPlacement R (Fin (D.letterDim a)))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ R.currentCodeMapBank
      (SymPlGH.Evaluation.Odd.Typed.shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter R)))
      (SymPlGH.Evaluation.Odd.Typed.shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter R)))
      (SymPlGH.Evaluation.Odd.Typed.currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter R)))
      (SymPlGH.Evaluation.Odd.Typed.currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter R)))
      (emptyChart q) (emptyChart q)) :
    SlotPlacementData D F (Rp := R) where
  codeWord s := (codePl s).word
  codeChart s := (codePl s).wordChart
  codeIso s := (codePl s).wordChart_iso
  codeTyped s := (codePl s).wordChart_typed
  codeWire s := (codePl s).wordChart_wire
  letterWord a := (letterPl a).word
  letterChart a := (letterPl a).wordChart
  letterIso a := (letterPl a).wordChart_iso
  letterTyped a := (letterPl a).wordChart_typed
  letterWire a := (letterPl a).wordChart_wire
  emptyWire := emptyWire

end Ports

/-- The point readers of a letter at a point of its sort are its action. -/
theorem readerPts_self {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {P' : F.Carrier Y} {s : σ} (ρ : F.Reader P' s) (x : F.X s) : readerPts ρ ⟨s, x⟩ = ρ.proj x := by
  unfold readerPts
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have : (⟨s, x⟩ : F.Pt) ≠ ⟨s, y⟩ := fun h => hy (eq_of_heq (Sigma.mk.inj h).2).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **The coaction of a letter in point-reader form is its coaction matrix** (the field `hδ`). -/
theorem readerPts_coaction {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] {P' : F.Carrier Y} {s : σ} (ρ : F.Reader P' s) :
    (fun (cy : F.X s × Y) y => readerPts ρ ⟨s, cy.1⟩ cy.2 y) = SymPlGH.Evaluation.Frames.coactionMatrix ρ.proj := by
  funext cy y
  rw [readerPts_self]
  rfl

end SymPlGH.Record.Direct
