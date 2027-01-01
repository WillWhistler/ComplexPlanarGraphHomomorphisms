module

public import SymPlGH.Problem.TorusProductSpecialization
public import SymPlGH.Problem.Source.SourceDomainProductWord
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import SymPlGH.Statement.PlanarCountingExactFieldExtension

/-!
# Exact payment of products of unit-character factors

The finitely many specialized table entries generate one exact
extension of the source field. Every factor shares its source
placement and product classes. Appending their parallel product
therefore preserves the entire original typed language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {Q W : Type} {q b u dt a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- Pay one product table from a finite roster of source labels and
algebraic unit characters. The product's denotation is fixed
in the same algebraic closure used by the source field. -/
theorem exists_fixedFieldProductSpecializationQuery
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin a → Fin b) (ψ : Fin a → Qbar →*₀ Qbar) (allowed : Fin dt → Fin dt → Prop)
    (places : ∀ i x y, allowed x y → B (old i) x y)
    (access : DomainProductQuery F.planarHomBasis M U w D B T qbits wbits oracle) :
    ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
      (result : Matrix (Fin q) (Fin q) E.K),
      (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
      (∀ x y, E.intoQbar (result x y) = ∏ i, ψ i (F.intoQbar (M (old i) x y))) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendOne (fun l x y => embed (M l x y)) result)
        (fun l x => embed (U l x)) (fun x => embed (w x)) D
        (appendOne B allowed) T qbits wbits oracle) := by
  let value (i : Fin a) (x y : Fin q) := ψ i (F.intoQbar (M (old i) x y))
  let constants := Finset.univ.image (fun p : Fin a × Fin q × Fin q => value p.1 p.2.1 p.2.2)
  let E := F.extendFiniteQbarConstants constants
  let embed : F.K →ₐ[ℚ] E.K := F.intoExtendedQbarField constants
  let N (i : Fin a) (x y : Fin q) : E.K :=
    ⟨value i x y, F.constant_mem_extendedQbarField constants _ (Finset.mem_image.mpr
      ⟨(i,x,y), Finset.mem_univ _, rfl⟩)⟩
  let M' (i : Fin b) (x y : Fin q) := embed (M i x y)
  let result (x y : Fin q) := ∏ i, N i x y
  have source := access.comp (domainFieldMapStructuredFiniteQuery F.planarHomBasis
    E.planarHomBasis embed M U w D B T)
  have zero (i : Fin a) (x y : Fin q) (he : M' (old i) x y = 0) : N i x y = 0 := by
    apply E.intoQbar.injective
    change ψ i (F.intoQbar (M (old i) x y)) = E.intoQbar 0
    have vanished : M (old i) x y = 0 := embed.injective (he.trans (map_zero embed).symm)
    rw [vanished, map_zero, map_zero, map_zero]
  have compatible (i : Fin a) :
      HasProductMaps (fun p : Fin q × Fin q => M' (old i) p.1 p.2)
        (fun p => N i p.1 p.2) :=
    hasProductMaps_of_embedded_monoidWithZeroHom E.intoQbar _ _ (ψ i) (fun _ => rfl)
  refine ⟨E, embed, result, fun _ => rfl, fun x y => ?_, ⟨?_⟩⟩
  · rw [show E.intoQbar (result x y) =  E.intoQbar (∏ i, N i x y) from rfl, map_prod]
    rfl
  · exact domainAppendSpecializedProductStructuredFiniteQuery E.planarHomBasis
      M' _ _ D B T N old allowed places zero compatible source

end SymPlGH.TwoSorted
