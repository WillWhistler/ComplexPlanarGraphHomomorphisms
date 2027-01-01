module

public import SymPlGH.Problem.PhasedCoreNativeSchur
public import PlanarHom.PlanarGadgetInsertion
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.OrientedBoundaryTorsion
public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Problem.Actual.ActualTwinIndicators

/-!
# Public torsion for rooted oriented gadgets

Occurrence labels enforce vertex shores on all incident vertices.
Private isolates contribute a common nonzero scalar. A nonzero
rooted value reads the original typed unary, whose ratios are
controlled by public nonhardness.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical Matrix

/-- Relabel every colour in the original rooted graph and at its
exposed vertex, preserving the exact scalar. -/
theorem PlanarUnaryGraphValue.reindexColours
    {C C' K : Type} [Fintype C] [Fintype C'] [Field K]
    {tables : Set (Matrix C C K)} {f : C → K}
    (actual : PlanarUnaryGraphValue tables f) (index : C' ≃ C)
    (target : Set (Matrix C' C' K))
    (labels : ∀ W ∈ tables, W.submatrix index index ∈ target) :
    PlanarUnaryGraphValue target (f ∘ index) := by
  obtain ⟨V,E,_,_,G,D,outer,W,mem,scale,rfl⟩ := actual
  refine ⟨V,E,inferInstance,inferInstance,G,D,outer,fun e => (W e).submatrix index index,
    fun e => labels (W e) (mem e),scale,?_⟩
  funext a
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  apply congrArg ((scale : K) * ·)
  unfold rootedGraphValue
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) index.symm)
  intro f
  let renamed := (Equiv.refl V).arrowCongr index.symm f
  have same (v : Unit ⊕ V) :
      index (Sum.elim (fun _ : Unit => a) renamed v) =
        Sum.elim (fun _ : Unit => index a) f v := by
    rcases v with ⟨⟩ | v
    · rfl
    · exact index.apply_symm_apply (f v)
  exact Finset.prod_congr rfl (fun e _ => by
    change _ = W e (index (Sum.elim (fun _ : Unit => a) renamed (G.src e)))
      (index (Sum.elim (fun _ : Unit => a) renamed (G.dst e)))
    rw [same,same])

end SymPlGH

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement PlanarHom
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
  [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
