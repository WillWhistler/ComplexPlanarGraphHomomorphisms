module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ClosedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OrdinaryParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCompiled
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledCouponParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainLetters
public import SymPlGH.Evaluation.Ordinary.Record.RecordCodePrograms
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBlocks

/-!
# The inputs of the strand data from the roles and the blocks of the palette

Lemmas 17.9, 17.19 and 17.27.

* **Coupons and roles.** When the coupons of the tables are the roles, one coupon per role
  (`ρ.coupon` bijective), the role of a coupon is the inverse (`roleOfBij`).
* **Parities.** The parity of a real strand coordinate is the parity of its matrix index, and a ghost
  is even (`parOf`, `parOf_crd`).
* **Configuration-free letters.** The unit is a graded letter at the trivial transition,
  a line cup a graded letter at the trivial transition too (the coordinates of a line carry no transition),
  and the letters of the swaps and blocks keep transitions with invertible even blocks (`plainOf`); the facts
  of the strand data on these letters follow from the blocks (`plainOf_*`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary LabelProp
open Strand Matrix

/-! ## Coupons and roles -/

section Roles

variable {L : ExactFieldPresentation} {Tb : TypedRecordTables L} {N : ℕ} {W : Type} (ρ : CompiledRoles Tb N W)
  (hbij : Function.Bijective ρ.coupon)

end Roles

/-! ## Parities of strand coordinates -/

section Parity

variable {G : Type} [DecidableEq G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd) (parI : Fin n → ZMod 2)

/-- **The parity of a strand coordinate**: that of its matrix index; a ghost is even. -/
def parOf (c : Fin sd) : ZMod 2 := match dec crd c with
  | some p => parI p.2
  | none => 0

end Parity

/-! ## The configuration-free letters -/

/-- **The blocks of the configuration-free letters**: the unit matrix, the blocks of the swaps and block
coupons at every transition, and the cup matrix of every line. -/
structure PlainBlocks (G : Type) (n N C : ℕ) (K : Type) where
  unit : Matrix (Fin n) (Fin n) K
  swap : LineLetter N → LineLetter N → G → Matrix (Fin n) (Fin n) K
  block : Fin C → Fin 2 → G → Matrix (Fin n) (Fin n) K
  cup : LineLetter N → Matrix (Fin n) (Fin n) K

section Plain

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] {N L C : ℕ} (B : PlainBlocks G n N C K)

end Plain

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
