module

public import SymPlGH.Problem.TorusProductPayment

/-!
# Appending a multiplicative coefficient read

A multiplicative map on algebraic coefficients preserves the
collision classes needed for finite-product interpolation.
The exact field extension retains all original entries and
oracle answer encodings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

variable {Q W : Type} {q b u dt : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- Given a domain product query and a multiplicative map `coeff` fixing zero, there is a field
    extension containing the values of `coeff` on one table, such that appending that image table
    with the policy of the original table still gives a domain product query. -/
theorem exists_fixedFieldCoefficientLabelQuery
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (coeff : Qbar →*₀ Qbar)
    (access : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K)
      (table : Matrix (Fin q) (Fin q) E.K),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      (∀ x y, E.intoQbar (table x y) = coeff (F.intoQbar (M old x y))) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendOne (fun i x y => lift (M i x y)) table)
        (fun i x => lift (U i x)) (fun _ => 1) D
        (appendOne B (B old)) T qbits wbits oracle) := by
  obtain ⟨E,lift,C,liftRead,entryRead,⟨paid⟩⟩ := exists_fixedFieldProductSpecializationQuery F M U
    (fun _ => 1) D B T (fun _ : Fin 1 => old) (fun _ => coeff) (B old) (fun _ _ _ h => h) access
  have one : (fun _ : Fin q => lift (1 : F.K)) = fun _ => (1 : E.K) := funext (fun _ => map_one lift)
  rw [one] at paid
  exact ⟨E,lift,C,liftRead,fun x y => (entryRead x y).trans (Fin.prod_univ_one _),⟨paid⟩⟩

end SymPlGH.TwoSorted
