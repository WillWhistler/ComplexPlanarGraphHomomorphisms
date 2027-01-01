module

public import SymPlGH.FiniteType.Powers
public import SymPlGH.Decision.Arithmetic.Torsion
public import SymPlGH.Decision.Arithmetic.Degree

/-!
# Negative witnesses: a two-mark table with a ratio of infinite order

See Lemma 39.6 and Section 7. Under finite raw type every two-mark table
of a plane graph with its two marks in order on one face has torsion ratios: its pointwise
powers are two-mark tables again (`pow_mem_orderedBoundaryGraphValues_two`, `rowTensors_pow`),
and finitely many rays of powers force torsion ratios (`exactFlat_of_powers`). No degree, period
or connectivity condition enters.

* `torsion_of_ordinaryFRT`, `torsion_of_sortedFRT`: the two modes.
* `not_isOfFinOrder_of_pow_ne`: a ratio of two field elements whose complex images lie in a
  number field of degree at most `D` inside `ℂ`, with different `torsionExp D`-th powers, has
  infinite order. This is the exact test of a negative witness.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Decision.Arithmetic
open scoped Classical

section Torsion

variable {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K]

/-- **Ordinary mode**: under FRT the two-mark table of a graph with its marks in order on one
face has torsion ratios. -/
theorem torsion_of_ordinaryFRT (M : Matrix C C K) (frt : OrdinaryFRT M) {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) :
    HasTorsionRatios fun p : C × C => boundaryGraphValue G (fun _ => M) (fun _ => 1) ![p.1, p.2] := by
  let f : (Fin 2 → C) → K := boundaryGraphValue G (fun _ => M) (fun _ => 1)
  have hf : f ∈ ordinaryMarkedTensors M 2 :=
    ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩
  let t : Matrix C C K := Matrix.of fun x y => f ![x, y]
  have key := exactFlat_of_powers {t} _ ((ordinaryFRT_iff_distinct M).mp frt 2)
    (fun t' ht' j => by
      rw [Set.mem_singleton_iff.mp ht']
      convert pow_mem_orderedBoundaryGraphValues_two _ hf j using 2 with x
      simp only [t, Matrix.of_apply]
      congr 2
      funext i
      fin_cases i <;> rfl) t rfl
  exact key

/-- **Sorted mode**: under FRT the two-mark table, at row colours, of a graph with its marks in
order on one face, both on the row shore, has torsion ratios. -/
theorem torsion_of_sortedFRT (B : Matrix L R K) (frt : SortedFRT B) {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2) :
    HasTorsionRatios fun p : L × L => typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
      (Sum.elim (fun _ => 0) sort) ![Sum.inl p.1, Sum.inl p.2] := by
  let f : (Fin 2 → L ⊕ R) → K :=
    typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim (fun _ => 0) sort)
  have hf : f ∈ rowTensors B 2 := ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩
  let t : Matrix (L ⊕ R) (L ⊕ R) K := Matrix.of fun x y => f ![x, y]
  have key := exactFlat_of_powers {t} _ ((sortedFRT_iff_distinct B).mp frt 2 _)
    (fun t' ht' j => by
      rw [Set.mem_singleton_iff.mp ht']
      convert rowTensors_pow B hf j using 2 with x
      simp only [t, Matrix.of_apply]
      congr 2
      funext i
      fin_cases i <;> rfl) t rfl
  intro p p' hp hp'
  exact key (Sum.inl p.1, Sum.inl p.2) (Sum.inl p'.1, Sum.inl p'.2) hp hp'

end Torsion

/-- **The exact test of a negative witness**: if the complex images of `u` and `v` are nonzero,
lie in a subfield of `ℂ` of degree at most `D` over `ℚ`, and have different `torsionExp D`-th
powers, then `u / v` has infinite order. -/
theorem not_isOfFinOrder_of_pow_ne {K : Type} [Field K] (φ : K →+* ℂ)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {D : ℕ}
    (hD : Module.finrank ℚ F ≤ D) {u v : K} (hu : φ u ∈ F) (hv : φ v ∈ F) (hv0 : φ v ≠ 0)
    (hpow : φ u ^ torsionExp D ≠ φ v ^ torsionExp D) : ¬ IsOfFinOrder (u / v) := by
  intro hfin
  have hz : IsOfFinOrder (φ u / φ v) := by
    rw [← map_div₀]
    exact (MonoidHom.isOfFinOrder (φ : K →* ℂ) hfin)
  let z : F := ⟨φ u / φ v, F.div_mem hu hv⟩
  have hzF : IsOfFinOrder z := by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa [z] using h)⟩
  have h1 := pow_torsionExp_eq_one hD hzF
  have h2 : (φ u / φ v) ^ torsionExp D = 1 := by
    have := congrArg Subtype.val h1
    simpa [z] using this
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hv0)] at h2
  exact hpow h2

end SymPlGH.Decision.Negative
