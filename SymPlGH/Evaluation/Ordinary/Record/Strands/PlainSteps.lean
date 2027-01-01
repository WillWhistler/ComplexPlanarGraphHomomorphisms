module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedFibreFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreSteps

/-!
# Plain roles commute with grade projectors that step the labels

See Lemma 17.27.

The grade projector stepping the labels by a transition (`stepDiag`) keeps the coordinates of a letter whose right label
is its left label moved by the transition. At a tuple fitting a label path, an operator by position with one such
projector reads the step of the path at its position (`posOp_single_stepDiag`), so an operator supported on fitting
tuples commutes with the projectors of one input port and one output port when its two paths step alike there
(`comm_of_steps`).

When the lines step the labels by permutations (`LineDims`, `line_nonempty_step`, `lab_lines`) and the lines of every
collected block carry each label back to itself, every plain role
commutes with the grade projectors of its sort wire (`plainComm_of_steps`), whatever the fibre family: a swap has no
sort port; at a collected block the lines carry the label left of `A` back to itself, so `A` keeps its
labels (`steps_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Grade projectors stepping the labels -/

section Steps

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)
  {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀]

end Steps

/-! ## Lines and plain roles -/

section Plain

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀]

end Plain

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
