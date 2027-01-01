module

public import SymPlGH.Problem.Balanced.BalancedFieldTransport
public import SymPlGH.Problem.Balanced.BalancedNeutralProductFamily
public import SymPlGH.Problem.AllOnesTorusRoster

/-!
# Saturated points of a balanced neutral roster

Characters give an entrywise product of table specializations in
one finite field extension. The extended field is used internally:
both the new instance and the original oracle use the original
rational-coordinate presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.EdgeSubstitution
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open scoped Classical BigOperators Matrix

variable {C : Type} [Fintype C] {a b : ℕ}

/-- Pay for a zero-free target table satisfying the saturated relations of
fixed zero-free neutral labels. All original labels remain available,
including those with nonzero charge. -/
theorem exists_balancedSaturatedTorusPointQuery
    (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (old : Fin a → Fin b) (neutral : ∀ l, charge (old l) = 0)
    (source : Fin a → C × C → F.Kˣ) (target : C × C → F.Kˣ)
    (reads : ∀ l x y, (source l (x,y) : F.K) = M (old l) x y)
    (relations : ∀ e : C × C → ℤ,
      (∀ l, IsOfFinOrder (torusCharacter e (source l))) → torusCharacter e target = 1) :
    Nonempty (BalancedGraphQuery F.planarHomBasis
      (appendOne M (fun x y => (target (x,y) : F.K))) (appendOne charge 0) M charge) := by
  let lift := Units.map F.intoQbar.toMonoidHom
  have inj : Function.Injective lift := Units.map_injective F.intoQbar.injective
  have respects (e : C × C → ℤ)
      (h : ∀ l, torusCharacter e (fun i => lift (source l i)) = 1) :
      torusCharacter e (fun i => lift (target i)) = 1 := by
    rw [torusCharacter_map, relations e, map_one]
    intro l
    have exactRel := h l
    rw [torusCharacter_map, ← map_one lift] at exactRel
    rw [inj exactRel]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
  obtain ⟨factors, product⟩ :=
    exists_torusCharacterFactors_of_algebraicClosure (fun l i => lift (source l i))
      (fun i => lift (target i)) respects
  let ψ (l : Fin a) := zeroExtendedUnitCharacter (factors l)
  let value (l : Fin a) (x y : C) := ψ l (F.intoQbar (M (old l) x y))
  let constants := Finset.univ.image (fun t : Fin a × C × C => value t.1 t.2.1 t.2.2)
  let E := F.extendFiniteQbarConstants constants
  let embed : F.K →ₐ[ℚ] E.K := F.intoExtendedQbarField constants
  let N (l : Fin a) (x y : C) : E.K :=
    ⟨value l x y, F.constant_mem_extendedQbarField constants _ (Finset.mem_image.mpr
      ⟨(l,x,y), Finset.mem_univ _, rfl⟩)⟩
  let M' (l : Fin b) : Matrix C C E.K := fun x y => embed (M l x y)
  let result : Matrix C C F.K := fun x y => (target (x,y) : F.K)
  have zero (l : Fin a) (x y : C) (hz : M' (old l) x y = 0) : N l x y = 0 := by
    apply E.intoQbar.injective
    change ψ l (F.intoQbar (M (old l) x y)) = E.intoQbar 0
    have vanishes : M (old l) x y = 0 := embed.injective (hz.trans (map_zero embed).symm)
    rw [vanishes, map_zero, map_zero, map_zero]
  have compatible (l : Fin a) :
      HasProductMaps (fun p : C × C => M' (old l) p.1 p.2)
        (fun p => N l p.1 p.2) :=
    hasProductMaps_of_embedded_monoidWithZeroHom E.intoQbar _ _ (ψ l) (fun _ => rfl)
  have resultRead : (fun x y => ∏ l, N l x y) = fun x y => embed (result x y) := by
    funext x y
    apply E.intoQbar.injective
    rw [map_prod]
    have exactProduct := congrArg (Units.coeHom Qbar) (product (x,y))
    rw [map_prod] at exactProduct
    change F.intoQbar (target (x,y) : F.K) =
      ∏ l, (factors l (lift (source l (x,y))) : Qbar) at exactProduct
    change (∏ l, ψ l (F.intoQbar (M (old l) x y))) =
      F.intoQbar (target (x,y) : F.K)
    rw [exactProduct]
    apply Finset.prod_congr rfl
    intro l _
    rw [← reads l x y]
    exact zeroExtendedUnitCharacter_unit (factors l) (lift (source l (x,y)))
  obtain ⟨paid⟩ := exists_balancedAppendSpecializedProductQuery
    E.planarHomBasis M' charge N old neutral zero compatible
  rw [resultRead] at paid
  have evaluateOriginal := balancedFieldDescentStructuredFiniteQuery F.planarHomBasis E.planarHomBasis
    embed (appendOne M result) (appendOne charge 0)
  let tableMap (A : Matrix C C F.K) : Matrix C C E.K :=
    fun x y => embed (A x y)
  have source_read : tableMap ∘ appendOne M result = appendOne M' (tableMap result) := by
    funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact (congrArg tableMap (appendOne_aux M result)).trans
        (appendOne_aux M' (tableMap result)).symm
    · rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      exact (congrArg tableMap (appendOne_old M result i)).trans
        (appendOne_old M' (tableMap result) i).symm
  change BalancedFieldQuery F.planarHomBasis E.planarHomBasis (appendOne M result)
    (tableMap ∘ appendOne M result) (appendOne charge 0) (appendOne charge 0) at evaluateOriginal
  rw [source_read] at evaluateOriginal
  let back := balancedFieldMapStructuredFiniteQuery F.planarHomBasis E.planarHomBasis embed M charge
  exact ⟨back.comp (paid.comp evaluateOriginal)⟩

end SymPlGH.TwoSorted
