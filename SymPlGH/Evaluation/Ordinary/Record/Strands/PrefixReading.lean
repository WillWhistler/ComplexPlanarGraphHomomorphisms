module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerRefExprs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LastStep
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledTemplatePhysical

/-!
# The squared norms of the first layers as fibre readings

See Lemmas 17.24 and 17.26. The expression of the first `j`
template layers of the compiled expression (`prefixRefE`) exists when the layers run from `[A]` to the empty word, its
template is the template of the first `j` layers (`prefixT`), and its atoms are atoms of the operations of the
compiled expression (`prefixRefE_spec`). The squared norm of the state of a flattened expression is the squared norm
of the coordinate state (`normSq_flatten`). Hence the squared norm of the state of the first `j` layers, read at
tuples of tags, is a fibre reading when the atoms of the operations have frames with reflections
(`prefix_mem_frames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-! ## The expressions of layers -/

variable {m R : ℕ} (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-! ## The squared norms of the first layers -/

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {d : ℕ} [NeZero d] (κ : L.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (par : Fin sd → ZMod 2) (σ : L.K →+* L.K)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)

variable [NeZero R]

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
