module

public import SymPlGH.FiniteType.TwoMarkGadgets
public import SymPlGH.FiniteType.Powers
public import SymPlGH.Paper.FiniteType.NormalFormStatement

/-!
# Finite type makes the binary gadget values flat

If `M` has finite raw type, the value of every two-mark series-parallel
gadget is flat: its positive entrywise powers are the values of parallel
copies of the gadget, which lie on finitely many rays, so all ratios of
nonzero entries are roots of unity. In particular the single edge and the
paths of two bundles of parallel edges have flat values, which are the
hypotheses of the Normal form lemma.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.FiniteType SymPlGH

section

variable {C K : Type} [Fintype C] [Field K]

/-- **Parallel powers.** Under finite raw type the value of every two-mark
series-parallel gadget has torsion ratios. -/
theorem hasTorsionRatios_sig_of_ordinaryFRT (M : Matrix C C K) (hM : OrdinaryFRT M) (A : Gad) :
    HasTorsionRatios (fun p : C × C => A.sig M p.1 p.2) := by
  have hmem : (fun x : Fin 2 → C => A.sig M (x 0) (x 1)) ∈ ordinaryMarkedTensors M 2 :=
    ⟨A.I, A.E, inferInstance, inferInstance, A.toGraph, A.toGraph_drawing, fun _ => M,
      fun _ => rfl, funext fun x => (A.toGraph_value M x).symm⟩
  have hf : HasTorsionRatios (fun x : Fin 2 → C => A.sig M (x 0) (x 1)) := by
    apply hasTorsionRatios_of_finite_powerRays
    apply ((ordinaryFRT_iff_distinct M).mp hM 2).subset
    rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, pow_mem_orderedBoundaryGraphValues_two _ hmem j, rfl⟩
  intro p p' hp hp'
  exact hf ![p.1, p.2] ![p'.1, p'.2] hp hp'

/-- Torsion ratios survive a ring homomorphism into `ℂ`. -/
theorem hasTorsionRatios_map {I : Type*} {f : I → K} (h : HasTorsionRatios f) (φ : K →+* ℂ) :
    HasTorsionRatios fun i => φ (f i) := by
  intro i j hi hj
  simp only at hi hj ⊢
  have hi' : f i ≠ 0 := fun h0 => hi (by rw [h0, map_zero])
  have hj' : f j ≠ 0 := fun h0 => hj (by rw [h0, map_zero])
  have := φ.toMonoidHom.isOfFinOrder (h i j hi' hj')
  simpa [map_div₀] using this

theorem pathValue_map (M : Matrix C C K) (φ : K →+* ℂ) (a b : ℕ) (x y : C) :
    pathValue (M.map φ) a b x y = φ (((Gad.edges a).series (Gad.edges b)).sig M x y) := by
  simp only [pathValue, Matrix.of_apply, Gad.sig_series, Gad.sig_edges, Matrix.map_apply, map_sum,
    map_mul, map_pow]

/-- **Flatness of the gadgets of the Normal form lemma.** If `M` has finite
raw type, then for every ring homomorphism into `ℂ` the image of `M` and
every path of two bundles of parallel edges over it have flat values. -/
theorem flat_of_ordinaryFRT (M : Matrix C C K) (φ : K →+* ℂ) (hM : OrdinaryFRT M) :
    Flat (M.map φ) ∧ ∀ a b : ℕ, 0 < a → 0 < b → Flat (pathValue (M.map φ) a b) := by
  refine ⟨?_, fun a b _ _ => ?_⟩
  · have h := hasTorsionRatios_map (hasTorsionRatios_sig_of_ordinaryFRT M hM (Gad.edges 1)) φ
    simpa [Flat, Gad.sig_edges] using h
  · have h := hasTorsionRatios_map
      (hasTorsionRatios_sig_of_ordinaryFRT M hM ((Gad.edges a).series (Gad.edges b))) φ
    simpa only [Flat, pathValue_map] using h

end

end SymPlGH.Paper.FiniteType
