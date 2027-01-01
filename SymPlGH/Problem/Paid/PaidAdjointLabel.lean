module

public import SymPlGH.Problem.Paid.PaidCoefficientLabel
public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Statement.QbarConjugation

/-!
# Joint exact payment of a label and its adjoint

A fixed coefficient map of the algebraic closure preserves the
product classes of an existing label. Conjugation is therefore
one fixed-field specialization. Typed transpose substitution
adds the reverse orientation with every earlier label retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.TypedBipartiteContext
open scoped Classical Matrix

variable {Q W : Type} {q b u dt : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- A domain product query can be extended over a larger exact field by two new labels, the
    entrywise conjugate of a chosen table and its transpose, with the same oracle. -/
theorem exists_fixedFieldAdjointLabelQuery
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (fallback : Fin dt)
    (access : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K)
      (conjugate : Matrix (Fin q) (Fin q) E.K),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      (∀ x y, E.intoQbar (conjugate x y) = SymPlGH.Statement.qbarConj (F.intoQbar (M old x y))) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendOne (appendOne (fun i x y => lift (M i x y)) conjugate) conjugateᵀ)
        (fun i x => lift (U i x)) (fun _ => 1) D
        (appendOne (appendOne B (B old)) (fun x y => B old y x)) T qbits wbits oracle) := by
  obtain ⟨E,lift,C,fieldRead,matrixRead,⟨paid⟩⟩ := exists_fixedFieldCoefficientLabelQuery
    F M U D B T old SymPlGH.Statement.qbarConj.toMonoidWithZeroHom access
  let M₁ := appendOne (fun i x y => lift (M i x y)) C
  let B₁ := appendOne B (B old)
  let conjLabel := Fin.last b
  let expanded := paid.comp (transposeAppendStructuredFiniteQuery E.planarHomBasis
    M₁ (fun i x => lift (U i x)) D B₁ T conjLabel fallback)
  have reversedTable : (M₁ conjLabel)ᵀ = Cᵀ := congrArg Matrix.transpose (appendOne_aux _ _)
  have reversedPolicy : (fun x y => B₁ conjLabel y x) = fun x y => B old y x := by
    funext x y
    rw [show B₁ conjLabel = B old from appendOne_aux _ _]
  rw [reversedTable, reversedPolicy] at expanded
  exact ⟨E,lift,C,fieldRead,matrixRead,⟨expanded⟩⟩

end SymPlGH.TwoSorted
