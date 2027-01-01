module

public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Diagram.CodeRawBackedGlueMachine
public import SymPlGH.Bridge.Palette.PaletteUnaryCollar
public import SymPlGH.Core.PortOrder

/-!
A standard polynomial-time machine for the two physical parity-deposit joins, with its run
equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

theorem first_ports_distinct (n : ℕ) :
    (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2)) ≠
      (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

theorem second_ports_distinct (n : ℕ) :
    (⟨n, by omega⟩ : Fin (n + 2)) ≠
      (⟨n + 1, by omega⟩ : Fin (n + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

/-- A standard polynomial-time machine for the exact two physical joins.
The two encoded inputs are the host gadget and the supplied actual epsilon
gadget.  The program does not need to decide a planarity certificate: its
validity as a palette gadget is supplied by the actual-boundary theorem. -/
noncomputable def parityDepositGadgetProgramRawBacked (n : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      (OrderedGadget R d (n + 2) × OrderedGadget R d 2)
      (OrderedGadget R d ((n + 2) - 2))
      (prodBitEncoding
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding))
      (rawBackedBitEncoding signatureEncoding) := by
  let union := juxtaposeProgramRawBacked
    (m := n + 2) (n := 2) signatureEncoding
  let closeFirst := closePairProgramRawBacked signatureEncoding
    (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2))
    (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2))
    (first_ports_distinct n)
  let castFirst := castPortCountProgramRawBacked
    (R := R) (d := d)
    (show ((n + 2) + 2) - 2 = n + 2 by omega)
    signatureEncoding
  let closeSecond := closePairProgramRawBacked signatureEncoding
    (⟨n, by omega⟩ : Fin (n + 2))
    (⟨n + 1, by omega⟩ : Fin (n + 2))
    (second_ports_distinct n)
  exact closeSecond.comp
    ((castFirst.comp closeFirst).comp union)

/-- The raw-backed parity deposit program computes the parity deposit gadget. -/
@[simp] theorem parityDepositGadgetProgramRawBacked_run (n : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (host : OrderedGadget R d (n + 2))
    (epsilon : OrderedGadget R d 2) :
    (parityDepositGadgetProgramRawBacked n signatureEncoding).run
        (host, epsilon) =
      ((((host.juxtapose epsilon).closePair
        (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2))
        (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2))
        (first_ports_distinct n)).castPortCount
          (show ((n + 2) + 2) - 2 = n + 2 by omega)).closePair
        (⟨n, by omega⟩ : Fin (n + 2))
        (⟨n + 1, by omega⟩ : Fin (n + 2))
        (second_ports_distinct n)) := by
  simp [parityDepositGadgetProgramRawBacked, Program.comp_run,
    juxtaposeProgramRawBacked]

variable {K : Type} [Field K] {Γ : Grading d}
variable {sort : Fin Γ.sortCount} {colour : Fin 2 → Bool}

set_option maxHeartbeats 1000000

end SymPlGH.Bridge
