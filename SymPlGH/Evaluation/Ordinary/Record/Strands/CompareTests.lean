module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KernelLayer
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayerFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison tests of the layer caps as fibre readings

See Lemmas 17.26 and 17.24. The comparison template of a template on a block of legs, read at the two
halves of a tuple, is the comparison program of the two readings (`run_compareTW_eq_value`). For the template of the
first `j` layers of the compiled expression on the input word of the layer `j`, the state is the expression of the
first `j` layers, on the word before the layer, its input word and the rest (`layersRefE_getElem`); for a bent layer
it is the bent expression on its dual input word and its output word. Both comparison values are fibre readings
when the atoms of the operations of the compiled expression and the cups of the letters have frames with
reflections (`cmpPrefix_mem_frames`, `cmpBent_mem_frames`: the hypotheses `hcmpP`, `hcmpB` of
`stepKernelL_mem_compiled`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix PlanarCounting.Statement
open scoped Matrix BigOperators

namespace Ribbon

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-! ## The operation of a layer and the word before it -/

variable {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R)) (readerL : Fin T.letters → List (LocalEntry m R))

/-! ## The comparison template as a comparison program -/

section Run

variable {d : ℕ} [NeZero d] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (σ : L.K →+* L.K)
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

end Run

/-! ## The comparison tests -/

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {d : ℕ} [NeZero d] (κ : L.K →+* ℂ) {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (par : Fin sd → ZMod 2) (σ : L.K →+* L.K)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) {n' : ℕ}

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
