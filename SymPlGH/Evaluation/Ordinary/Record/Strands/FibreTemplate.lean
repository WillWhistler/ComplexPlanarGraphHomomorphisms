module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledTemplatePhysical

@[expose] public section

attribute [local simp] Function.swap

/-!
# Template functions are fibre readings

See Lemmas 17.24 and 17.27 and Section 12.

A closed plane expression with references `E`, read at tuples of tags, is a **fibre reading**
(`refTemplate_mem_readingFunctions`) when:

* at every tuple `t` its atoms are read by fibre families of blocks `Ψ a (tagOf t a)`: a reader at the
  opened point of its tag, any other atom by its generated map, and the frames and the configurations
  of the template are those of these families (`hW`, `ConfiguredAsFibre`);
* every atom `a` has a ray-realized map with free code legs `G a` decomposing at the opened points with
  the families `Ψ a` (`LegDecomp`);
* the legs of every occurrence read the tags through a map of positions `pos`.

The template value is then the fibre value of the expression at the unit point
(`refTemplateValue_eq_fval`), which is the occurrence value at the points of the tags (`fvalL_occ`),
which is the value of the adjoint of the routed state of `E` at those points (`closed_rval`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  {n : ℕ} (σ' : Fin n → ι)
  {d : ℕ} (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] {m R D : ℕ} [NeZero R] [NeZero D]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) P.K) (tab : Fin R → Config D → Fin m × ZMod 2)
  (s : Fin n → ℕ) {S : CouponSignature n} (couponL : Fin S.coupons → List (LocalEntry m R))
  (par : Fin sd → ZMod 2)
  (matAt : Config D → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) (S.output c))
    (WordIdx (strandDim (d := sd) s) (S.input c)) P.K)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end SymPlGH.Evaluation.Ordinary.TypedRecord
