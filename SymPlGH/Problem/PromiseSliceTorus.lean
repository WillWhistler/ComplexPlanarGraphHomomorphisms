module

public import SymPlGH.Problem.PromisePayment

/-!
# A table prescribed on a slice, paid in a finite extension

Lemma 21.2 on any `ChargePromise`, for a target prescribed only on a slice of
pairs of colours. If the target satisfies every torus relation of finitely
many neutral labels read on the slice, the product of zero-extended
characters of these labels is a new neutral label over a finite extension
of the exact field that reads the target on the slice
(`exists_promiseSliceTorusLabels`); it depends on a pair of colours only
through the values of the labels there. Off the slice the new label is the same
product of characters of the labels, which in general needs the extension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.EdgeSubstitution
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open scoped Classical BigOperators Matrix

variable (Pr : ChargePromise) {C : Type} [Fintype C] {a b : ℕ}

/-- **Neutral labels prescribed on a slice**, paid in one finite extension:
for finitely many targets, each satisfying every torus relation of the
labels on the slice, one new label per target. -/
theorem exists_promiseSliceTorusLabels {I : Type} [Fintype I] {m : ℕ}
    (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (old : Fin a → Fin b) (neutral : ∀ l, charge (old l) = 0)
    (left right : I → C) (source : Fin a → I → F.Kˣ) (target : Fin m → I → Qbarˣ)
    (reads : ∀ l i, (source l i : F.K) = M (old l) (left i) (right i))
    (relations : ∀ j (e : I → ℤ),
      (∀ l, torusCharacter e (fun i => Units.map F.intoQbar.toMonoidHom (source l i)) = 1) →
        torusCharacter e (target j) = 1) :
    ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K) (R : Fin m → Matrix C C E.K),
      (∀ z, E.intoQbar (embed z) = F.intoQbar z) ∧
      (∀ j i, E.intoQbar (R j (left i) (right i)) = (target j i : Qbar)) ∧
      (∀ j x y x' y', (∀ l, M (old l) x y = M (old l) x' y') → R j x y = R j x' y') ∧
      Nonempty (PromiseGraphQuery Pr E.planarHomBasis
        (appendFamily (fun l x y => embed (M l x y)) R) (appendFamily charge (fun _ => 0))
        (fun l x y => embed (M l x y)) charge) := by
  let lift := Units.map F.intoQbar.toMonoidHom
  have hfac := fun j => exists_torusCharacterFactors_of_algebraicClosure
    (fun l i => lift (source l i)) (target j) (relations j)
  choose factors product using hfac
  let ψ (j : Fin m) (l : Fin a) := zeroExtendedUnitCharacter (factors j l)
  let value (j : Fin m) (l : Fin a) (x y : C) := ψ j l (F.intoQbar (M (old l) x y))
  let constants := Finset.univ.image (fun t : Fin m × Fin a × C × C => value t.1 t.2.1 t.2.2.1 t.2.2.2)
  let E := F.extendFiniteQbarConstants constants
  let embed : F.K →ₐ[ℚ] E.K := F.intoExtendedQbarField constants
  let N (j : Fin m) (l : Fin a) (x y : C) : E.K :=
    ⟨value j l x y, F.constant_mem_extendedQbarField constants _ (Finset.mem_image.mpr
      ⟨(j,l,x,y), Finset.mem_univ _, rfl⟩)⟩
  let M' (l : Fin b) : Matrix C C E.K := fun x y => embed (M l x y)
  have zero (j : Fin m) (l : Fin a) (x y : C) (hz : M' (old l) x y = 0) : N j l x y = 0 := by
    apply E.intoQbar.injective
    change ψ j l (F.intoQbar (M (old l) x y)) = E.intoQbar 0
    have vanishes : M (old l) x y = 0 := embed.injective (hz.trans (map_zero embed).symm)
    rw [vanishes, map_zero, map_zero, map_zero]
  have compatible (j : Fin m) (l : Fin a) :
      HasProductMaps (fun p : C × C => M' (old l) p.1 p.2) (fun p => N j l p.1 p.2) :=
    hasProductMaps_of_embedded_monoidWithZeroHom E.intoQbar _ _ (ψ j l) (fun _ => rfl)
  obtain ⟨paid⟩ := exists_promiseAppendSpecializedProductRosterQuery Pr
    E.planarHomBasis M' charge N old neutral zero compatible
  refine ⟨E, embed, fun j => Matrix.of fun x y => ∏ l, N j l x y, fun _ => rfl, fun j i => ?_,
    fun j x y x' y' h => ?_, ⟨paid⟩⟩
  · simp only [Matrix.of_apply]
    rw [map_prod]
    have exactProduct := congrArg (Units.coeHom Qbar) (product j i)
    rw [map_prod] at exactProduct
    change (target j i : Qbar) = ∏ l, (factors j l (lift (source l i)) : Qbar) at exactProduct
    change (∏ l, ψ j l (F.intoQbar (M (old l) (left i) (right i)))) = (target j i : Qbar)
    rw [exactProduct]
    apply Finset.prod_congr rfl
    intro l _
    rw [← reads l i]
    exact zeroExtendedUnitCharacter_unit (factors j l) (lift (source l i))
  · simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun l _ => ?_
    apply E.intoQbar.injective
    change ψ j l (F.intoQbar (M (old l) x y)) = ψ j l (F.intoQbar (M (old l) x' y'))
    rw [h l]

end SymPlGH.TwoSorted
