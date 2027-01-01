module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreTemplate

/-!
# The compiled template function is a fibre reading

The scalar table `F` and the averaged norm and insertion tests belong to one closed family of finite type, the
common fixed-boundary bound coming from the finiteness of the signatures at a fixed arity (Lemma 17.24).

Read at the tuples of tags, the compiled template is a function of the tags. It is a fibre reading
(`compiledTemplate_mem_readingFunctions`): the compiled template is the template of the compiled
expression with references (`template_compiledRefExpr`), whose kernels are in ribbon form
(`ribbonFormAt_withReaders`), and such templates are fibre readings
(`refTemplate_mem_readingFunctions_strands`). The fibre readings have finitely many rays at every
arity (`readingFamily_rays_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs

namespace Ribbon

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {m R : ℕ} [NeZero R]
  (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) P.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (par : Fin sd → ZMod 2)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
