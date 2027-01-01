module

public import SymPlGH.Problem.Paid.PaidNeutralReturnReadouts

/-!
# Positive row caps of an overfield table

A placed same-shore pendant uses the supplied binary table at
one edge. Its row sum is a paid unary in the extended field.
The public nonhardness obstruction applies when that unary is
invariant under the original twin relation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r
set_option backward.isDefEq.respectTransparency false in
/-- For a reduced zero-free core that is not Turing hard, a paid same-shore label that embeds as a
    nonnegative real matrix with equal row sums on native twins has equal row sums at any two
    colours with positive row sum. -/
theorem eq_of_overfieldPaidSameShoreCap_positive
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original : Fin b) (originalRead : M original = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (originalPlaced : B original 0 1)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    (label : Fin b) (tag : Fin 2) (placed : B label tag tag)
    (S : Matrix (Dom tag) (Dom tag) ℝ)
    (read : ∀ x y : Dom tag, E.complexEmbedding (M label x.val y.val) = (S x y : ℂ))
    (nonnegative : ∀ x y, 0 ≤ S x y)
    (twin : ∀ x y : Dom tag, D.NativeTwins tag x y → (∑ k, S x k) = ∑ k, S y k)
    (x y : Dom tag) (hx : 0 < ∑ k, S x k) (hy : 0 < ∑ k, S y k) :
    (∑ k, S x k) = ∑ k, S y k := by
  let mark := Fin.last u
  let cap := unaryTable M Dom label tag
  let U₁ := appendOne U cap
  let T₁ := appendOne T (· = tag)
  have placeMark : T₁ mark tag := by
    rw [show T₁ mark = (· = tag) from appendOne_aux _ _]
  have capRead (a : Dom tag) : E.complexEmbedding (U₁ mark a.val) = (((∑ k, S a k) : ℝ) : ℂ) := by
    rw [show U₁ mark = cap from appendOne_aux _ _, show cap = unaryTable M Dom label tag from rfl,
      unaryTable_eq_domain_sum, map_sum]
    simp only [read, Complex.ofReal_sum]
  let access := paid.comp (SymPlGH.TypedPendant.structuredFiniteQuery E.planarHomBasis
    M U Dom B T label tag tag placed)
  exact D.eq_of_overfieldPaidNeutralUnary_positive reduced zeroFree notHard E lift fieldRead
    M U₁ B T₁ original originalRead originalPlaced access mark tag placeMark
    (fun a => ∑ k, S a k) capRead (fun _ => Finset.sum_nonneg (fun _ _ => nonnegative _ _)) twin x y hx hy

end SymPlGH.TwoSorted.TwinPhaseCompletionData
