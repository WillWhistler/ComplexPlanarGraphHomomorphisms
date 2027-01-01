module

public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Problem.CurrentFiveRailReturn
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Problem.CurrentDoubledProbe
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost
public import SymPlGH.Even.Direct.BentCupChart
public import SymPlGH.Evaluation.Odd.Record.PaletteRanges

/-!
# Wires with charged legs, and Lemma 14.14 for them

A leg of a gadget has a kind, a side and a degree class (Section 13.1); the range of the squares lives on a
leg of degree class `2`. Here a wire carries the currents of its legs (`ChargedWire`): the realisable maps are
those of `currentCodeMapBank`, the placed operators at the prescribed currents.

* `ChargedWire D X`: a string `word` with the currents `cur` of its legs and an isometric chart whose
  projection is realisable at these currents; `ChargedWire.dual` (the reversed string with the opposite
  currents and the dual chart), `ChargedWire.matrices` (the wire of the matrices `X ⊗ X^∨`),
  `ChargedWire.cupS_holds`.
* `RealisableC`, `RealisablePassageC`: realisable maps and passages between charged wires.
* `realisablePassageC_mate`, `realisablePassageC_induced`: the passage of a colour through the dual wire and
  through the wire of the matrices.
* `runsFrom_of_realisableC` (**Lemma 14.14**, Step 1, for charged wires).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r
local notation "Cur" => D.residuePalette.PortCurrent

/-- **A wire with charged legs** at the datum `D`: a string `word` with the currents `cur` of its legs, an
isometric chart of the space `X`, whose projection is realisable at these currents. -/
structure ChargedWire (D : FramedProductData P R) (X : Type) [Fintype X] [DecidableEq X] where
  len : ℕ
  word : Fin len → Bool
  cur : Fin len → D.residuePalette.PortCurrent
  chart : Matrix (Fin len → Colour) X ℂ
  iso : chartᴴ * chart = 1
  unit : (1 : Matrix X X ℂ) ∈ D.residuePalette.currentCodeMapBank word word cur cur chart chart

/-- **A realisable map** between charged wires. -/
def RealisableC {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (V : ChargedWire D X) (W : ChargedWire D Y) (T : Matrix Y X ℂ) : Prop :=
  T ∈ D.residuePalette.currentCodeMapBank V.word W.word V.cur W.cur V.chart W.chart

/-- **A realisable passage** of the charged wire `A` through the charged wire `X`. -/
def RealisablePassageC {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (V : ChargedWire D A) (W : ChargedWire D X) (f : Matrix (X × A) (A × X) ℂ) : Prop :=
  f ∈ D.residuePalette.currentCodeMapBank (Fin.append V.word W.word) (Fin.append W.word V.word)
    (Fin.append V.cur W.cur) (Fin.append W.cur V.cur)
    (orderedProductChart V.chart W.chart) (orderedProductChart W.chart V.chart)

namespace ChargedWire

variable {X : Type} [Fintype X] [DecidableEq X] (W : ChargedWire D X)

/-- The currents of the dual string: opposite, in the reverse order. -/
def dualCur : Fin W.len → Cur := fun i => -W.cur i.rev

/-- **The dual wire**: the reversed string, the opposite currents, the dual chart. -/
def dual : ChargedWire D X where
  len := W.len
  word := W.word ∘ Fin.rev
  cur := W.dualCur
  chart := reverseDualProbeChart W.chart
  iso := reverseDualProbeChart_isometry W.chart W.iso
  unit := ResiduePalette.currentCodeMapBank_dualWire (R := D.residuePalette) W.unit

/-- **The wire of the matrices** `X ⊗ X^∨`. -/
def matrices : ChargedWire D (X × X) where
  len := W.len + W.len
  word := Fin.append W.word W.dual.word
  cur := Fin.append W.cur W.dual.cur
  chart := orderedProductChart W.chart W.dual.chart
  iso := orderedProductChart_isometry _ _ W.iso W.dual.iso
  unit := by
    have h := D.residuePalette.currentCodeMapBank_parallel W.unit W.dual.unit
    rwa [one_kronecker_one] at h

/-- **The cup `s` of `X ⊗ X^∨` is realisable.** -/
theorem cupS_holds [Nonempty X] :
    coordinateCupColumn ∈ D.residuePalette.currentCodeMapBank Fin.elim0 W.matrices.word Fin.elim0 W.matrices.cur
      emptyPacketChart W.matrices.chart := by
  have h := D.residuePalette.currentCodeMapBank_bendIdentity W.chart W.unit
  rw [bentCupInclusion_eq_orderedProductChart] at h
  exact h

end ChargedWire

theorem negRev_append {a b : ℕ} (p : Fin a → Cur) (q : Fin b → Cur) :
    (fun i => -(Fin.append p q) i.rev) ∘ Fin.cast (Nat.add_comm b a) =
      Fin.append (fun i => -q i.rev) (fun i => -p i.rev) := by
  have e : (fun i => -(Fin.append p q) i.rev) = (Fin.append (fun i => -p i) (fun i => -q i)) ∘ Fin.rev := by
    funext i
    simp only [Function.comp_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i.rev <;> simp
  rw [e, rev_append]
  rfl

/-- **The mate of a realisable passage is realisable**, between the dual wires. -/
theorem realisablePassageC_mate {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {V : ChargedWire D A} {W : ChargedWire D X} {f : Matrix (X × A) (A × X) ℂ}
    (h : RealisablePassageC V W f) : RealisablePassageC V.dual W.dual (mateMat f) := by
  have t := ResiduePalette.currentCodeMapBank_dualTranspose D.residuePalette h
  have t1 := D.residuePalette.currentCodeMapBank_recastCuts t (Nat.add_comm V.len W.len) rfl (rev_append _ _) rfl
    (negRev_append _ _) rfl (Equiv.prodComm A X) (Equiv.refl _)
    (MarkedRectangularOperator.reverseDualProbeChart_orderedProductChart W.chart V.chart) (by ext; rfl)
  have t2 := D.residuePalette.currentCodeMapBank_recastCuts t1 rfl (Nat.add_comm W.len V.len) rfl (rev_append _ _)
    rfl (negRev_append _ _) (Equiv.refl _) (Equiv.prodComm X A) (by ext; rfl)
    (MarkedRectangularOperator.reverseDualProbeChart_orderedProductChart V.chart W.chart)
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp] at t2
  exact t2

/-- **The induced passage on the matrices is realisable**, for a wire `A` equal to its dual (a colour
wire). -/
theorem realisablePassageC_induced {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {V : ChargedWire D A} {W : ChargedWire D X} {f : Matrix (X × A) (A × X) ℂ}
    (selfWord : V.word ∘ Fin.rev = V.word) (selfCur : V.dualCur = V.cur)
    (selfChart : reverseDualProbeChart V.chart = V.chart)
    (h : RealisablePassageC V W f) : RealisablePassageC V W.matrices (inducedPass (passageBlock f)) := by
  have g := realisablePassageC_mate h
  unfold RealisablePassageC at g
  change mateMat f ∈ D.residuePalette.currentCodeMapBank (Fin.append (V.word ∘ Fin.rev) W.dual.word)
    (Fin.append W.dual.word (V.word ∘ Fin.rev)) (Fin.append V.dualCur W.dual.cur) (Fin.append W.dual.cur V.dualCur)
    (orderedProductChart (reverseDualProbeChart V.chart) W.dual.chart)
    (orderedProductChart W.dual.chart (reverseDualProbeChart V.chart)) at g
  rw [selfWord, selfCur, selfChart] at g
  have p1 := D.residuePalette.currentCodeMapBank_parallel h W.dual.unit
  have p2 := D.residuePalette.currentCodeMapBank_assocOutputRight (D.residuePalette.currentCodeMapBank_assocInputRight p1)
  have q1 := D.residuePalette.currentCodeMapBank_parallel W.unit g
  have s1 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W.iso (orderedProductChart_isometry _ _ V.iso W.dual.iso)) p2 q1
  have s2 := D.residuePalette.currentCodeMapBank_assocOutputLeft s1
  rw [inducedPass_eq]
  unfold RealisablePassageC
  convert s2 using 2
  all_goals first | rfl | exact HEq.rfl

end SymPlGH.Paper.StepsFiveWire
