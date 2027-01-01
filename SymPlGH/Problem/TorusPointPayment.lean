module

public import SymPlGH.Problem.TorusProductPayment

/-!
# Paying a point given by its Laurent relations

The relation test is imposed on the slice of an available
finite family. The selected factors specialize the entire tables,
so the other placements and zero entries cause no new product
collision in the fixed-field compiler.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open scoped Classical BigOperators Matrix

variable {Q W I : Type} [Fintype I] {q b u dt a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- A target on a designated finite slice is adjoinable to the
whole paid language if it satisfies the common Laurent relations
of the selected labels on the slice. -/
theorem exists_fixedFieldTorusPointQuery
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin a → Fin b) (allowed : Fin dt → Fin dt → Prop)
    (places : ∀ l s t, allowed s t → B (old l) s t)
    (left right : I → Fin q) (source : Fin a → I → Qbarˣ) (target : I → Qbarˣ)
    (source_read : ∀ l i, (source l i : Qbar) = F.intoQbar (M (old l) (left i) (right i)))
    (relations : ∀ e : I → ℤ, (∀ l, torusCharacter e (source l) = 1) → torusCharacter e target = 1)
    (access : DomainProductQuery F.planarHomBasis M U w D B T qbits wbits oracle) :
    ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
      (result : Matrix (Fin q) (Fin q) E.K),
      (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
      (∀ i, E.intoQbar (result (left i) (right i)) = (target i : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendOne (fun l x y => embed (M l x y)) result)
        (fun l x => embed (U l x)) (fun x => embed (w x)) D
        (appendOne B allowed) T qbits wbits oracle) := by
  obtain ⟨factors, product⟩ := exists_torusCharacterFactors_of_algebraicClosure source target relations
  let ψ (l : Fin a) := zeroExtendedUnitCharacter (factors l)
  obtain ⟨E, embed, result, fieldRead, tableRead, paid⟩ :=
    exists_fixedFieldProductSpecializationQuery F M U w D B T old ψ allowed places access
  refine ⟨E, embed, result, fieldRead, fun i => ?_, paid⟩
  have read := congrArg (Units.coeHom Qbar) (product i)
  rw [map_prod] at read
  change (target i : Qbar) = ∏ l, (factors l (source l i) : Qbar) at read
  rw [tableRead, read]
  apply Finset.prod_congr rfl
  intro l _
  rw [← source_read]
  exact zeroExtendedUnitCharacter_unit (factors l) (source l i)

end SymPlGH.TwoSorted
