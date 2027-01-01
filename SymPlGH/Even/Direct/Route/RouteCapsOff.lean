module

public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteIslandLabels
public import SymPlGH.Even.Direct.Route.RouteDatumFacts

/-!
# The caps of the owners of the route outside their island cores

For Lemma 14.37: the rails are never selected at a block; the genuine
cap of a word of rails reads no slot, the cap of every other word is read; the enlarged leaf of a decoder closes the
dual strand between the two rails, inside the island core.

The closure labels of a table (`ReplayTable.coreClose`) are the labels of kind `cl` of its island core coupons when the
labels of the cores are distinct (`ReplayTable.coreClose_eq_coreCloseL`), the closure test of the island cores of the
compiled expression. The shapes of the owners of the route carry the caps of the owners outside their island cores off
the rails, so at a respelled state of the route with the shapes, every cap of an owner outside the composites on a
closure coupon closes a word off the rails (`routeCapsOff_respell`, `routeCapsOff_terminal`); along the replay of the
route this holds at the respelled final states (`routeCapsOff_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

/-- **The closure labels of a table are the closure labels of its island cores** (Lemma 14.37) when the labels of the
island cores are distinct: a label is the closure of a chart of a shore exactly when its kind is a closure. -/
theorem ReplayTable.coreClose_eq_coreCloseL {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup) :
    T.coreClose = coreCloseL (routeCoreOf T T.islandLabel) := by
  funext l
  apply Bool.eq_iff_iff.mpr
  rw [T.coreClose_iff]
  constructor
  · rintro ⟨s, ch, hch, rfl⟩
    have hk : CoreKind.cl s ch ∈ coreKinds T := mem_coreKinds (T := T) (Or.inr ⟨ch, hch, rfl⟩)
    have e := routeCoreOf_coreLabel hnd hk
    show coreCloseL (routeCoreOf T T.islandLabel) (coreLabel T T.islandLabel (.cl s ch)) = true
    simp [coreCloseL, e]
  · intro h
    obtain ⟨s, ch, hk⟩ := exists_cl_of_coreCloseL (routeCoreOf T T.islandLabel) h
    obtain ⟨e, hmem⟩ := routeCoreOf_mem hk
    refine ⟨s, ch, ?_, e.symm⟩
    unfold coreKinds at hmem
    obtain ⟨s', -, hs'⟩ := List.mem_flatMap.mp hmem
    rcases List.mem_append.mp hs' with h' | h'
    · simp at h'
    · obtain ⟨ch', hch', e'⟩ := List.mem_map.mp h'
      cases e'
      exact hch'

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end Route

end SymPlGH.Record.Direct
