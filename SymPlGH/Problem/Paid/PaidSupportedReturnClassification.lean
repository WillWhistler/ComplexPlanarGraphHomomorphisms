module

public import SymPlGH.Problem.Paid.PaidSameShorePublicQuery
public import SymPlGH.Problem.ClassIncidenceGrid
public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.NonnegativeTensorTwinQuotient

/-!
# The supported twin quotient of a paid positive return

The public nonnegative theorem applies before removing zero rows.
The positive diagonal support is a union of complete blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.Structures
open scoped Classical Matrix

variable {q b u dt hostSize : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Uniform physical fibres pay the classified class table, with
zero rows still present in the public statement. -/
theorem nonnegativeClass_of_paidClassReturn
    (F : ExactFieldPresentation) (host : SymPlGH.GHStatement.Presentation hostSize)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (label : Fin b) (tag : Fin dt) (placed : B label tag tag)
    {n : ℕ} (cls : D tag → Fin n) (onto : Function.Surjective cls)
    (width : ℕ) (widthPos : 0 < width) (fibres : ∀ i, Nat.card {x // cls x = i} = width)
    (A : Matrix (Fin n) (Fin n) ℝ) (symmetric : ∀ i j, A i j = A j i)
    (nonnegative : ∀ i j, 0 ≤ A i j)
    (read : ∀ x y : D tag, F.complexEmbedding (M label x.val y.val) = (A (cls x) (cls y) : ℂ))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (value host))
    (nonhard : ¬ IsTuringHard host) :
    NonnegativeClass A := by
  let rep := Function.surjInv onto
  let K : Matrix (Fin n) (Fin n) F.K := fun i j => M label (rep i).val (rep j).val
  have Kread (i j : Fin n) : F.complexEmbedding (K i j) = (A i j : ℂ) := by
    change F.complexEmbedding (M label (rep i).val (rep j).val) = _
    rw [read]
    rw [Function.surjInv_eq onto,Function.surjInv_eq onto]
  let source : SymPlGH.GHStatement.Presentation n := ⟨F,K,fun i j => F.complexEmbedding.injective
    ((Kread i j).trans ((congrArg Complex.ofReal (symmetric i j)).trans (Kread j i).symm))⟩
  let descend := constantDomainClassPaletteStructuredFiniteQuery F.planarHomBasis M U D B T
    (fun _ : Fin 1 => label) tag (fun _ => placed) cls width widthPos fibres (fun _ => K)
    (fun _ x y => F.complexEmbedding.injective ((read x y).trans (Kread _ _).symm))
  exact nonnegativeClass_of_paidNumberedMatrix A nonnegative source host (Equiv.refl _) Kread
    (paid.comp (descend.comp (publicToOneLabelMixedFiniteQuery source))) nonhard

end SymPlGH.TwoSorted
