module

public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWLPEmission

/-!
# The unshaded doubled leaf with the operations of the kit at the matrix of the datum (Lemma 14.11)

The emission and the move at an unshaded doubled leaf do not depend on how the banks of the operations on forms are
written: read through an equal bank, they are the same (`leafEmission_cast`, `wlpStep_cast`). So the emission of the
kit at the matrix of the datum is the emission for the operations `concreteFormOps` (`routeLeafEmission_eq`), and the
move for `routeFormOps` is the move for `concreteFormOps` (`wlpStep_concrete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- The emission does not depend on how the banks of the operations are written. -/
theorem leafEmission_cast {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) :
    leafEmission (e ▸ ops) cT dT = leafEmission ops cT dT := by
  subst e
  rfl

/-- The move does not depend on how the banks of the operations are written. -/
theorem wlpStep_cast {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) (lk : LeafEmission) :
    wlpStep (e ▸ ops) lk = wlpStep ops lk := by
  subst e
  rfl

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The emission of the kit at the matrix of the datum is the emission for the operations `concreteFormOps`.** -/
theorem routeLeafEmission_eq :
    routeLeafEmission X rk = leafEmission (concreteFormOps X rk) vacScalar routeDecoder := by
  unfold routeLeafEmission concreteFormOps
  exact (leafEmission_cast _ _ _ _).symm

/-- **The move for `routeFormOps` is the move for `concreteFormOps`.** -/
theorem wlpStep_concrete (lk : LeafEmission) : wlpStep (routeFormOps X rk) lk = wlpStep (concreteFormOps X rk) lk := by
  unfold concreteFormOps
  exact (wlpStep_cast _ _ _).symm

end Route

end SymPlGH.Paper.Section14Record
