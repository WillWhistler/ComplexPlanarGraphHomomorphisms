module

public import SymPlGH.Hardness.Ordinary.ChartBank
public import SymPlGH.FiniteType.OrdinaryConnect

/-!
# The selected pump as a class value (Lemma 38.3, first steps)

See Section 38.

* `exists_classValue_of_extremal`: the selected pump is a nonzero multiple
  of the class value `ordinaryClassValue G (i, j)` of a plane two-mark graph
  `G` with both marks of degree exactly the period (the connection step of
  Lemma 7.5, `ordinaryConnect`, and the phase factorization).
* `sum_colour_eq_sum_class`: summing physical colours with phases to fixed
  degrees is summing classes with the class moments `W(d)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Grouping colours by classes**: with phases to fixed degrees, the sum over
physical colourings is the sum over class colourings weighted by the class
moments. -/
theorem sum_colour_eq_sum_class {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (F : (V → Fin L.order) → ℂ) :
    ∑ col : V → Fin q, (∏ v, L.rowPhase (col v) ^ d v) * F (L.rowClass ∘ col) =
      ∑ κ : V → Fin L.order, (∏ v, classMoment L (d v) (κ v)) * F κ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun col : V → Fin q => L.rowClass ∘ col)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [classMoment]
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  symm
  apply Finset.sum_congr
  · ext col
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h; funext v; exact h v
    · intro h v; rw [← h]; rfl
  · intro col hcol
    have : L.rowClass ∘ col = κ := (Finset.mem_filter.mp hcol).2
    rw [this]

/-- **The selected pump as a class value.** -/
theorem exists_classValue_of_extremal {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ GraphConnected G ∧
      (∀ i, G.degree (.inl i) = L.period) ∧ ∃ κ0 : ℂ, κ0 ≠ 0 ∧ ∀ i j,
        (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j] := by
  obtain ⟨hpump, T, hT, c, hc, hTX⟩ := hX
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hT.1
  set ι := P.field.complexEmbedding
  have hu : ι (u : P.field.K) ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  -- the ordered value is twin constant
  have tw : TwinConstant L.rowClass (Matrix.of fun x y => ι (f ![x, y])) := by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply]
    have e1 := eq_res_of_even hT.2.1 hT.2.2 x y
    have e2 := eq_res_of_even hT.2.1 hT.2.2 x' y'
    rw [hx, hy, ← e2, hfu, hfu] at e1
    have := congrArg ι e1
    rw [map_mul, map_mul] at this
    exact mul_left_cancel₀ hu this
  obtain ⟨t, ht, c', hc'⟩ := ordinaryConnect (M := edge P) L f hf tw
  obtain ⟨V, E, _, _, G, hD, hconn, hdeg, rfl⟩ := ht
  refine ⟨V, E, inferInstance, inferInstance, G, hD, hconn, hdeg, ?_⟩
  have hX : ∀ i j, (X i j : ℂ) = (c⁻¹ * ι (u : P.field.K) * c' * L.scale ^ Fintype.card E) *
      ordinaryClassValue ι (M := edge P) L G ![i, j] := by
    intro i j
    have h1 := congrFun (congrFun hTX i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
      res] at h1
    have h2 := congrFun (congrFun hc' (classRep P L i)) (classRep P L j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h2
    have h3 := ordinary_phase_factorization ι (M := edge P) L G ![classRep P L i, classRep P L j]
    have hph : ∏ k : Fin 2, L.rowPhase (![classRep P L i, classRep P L j] k) ^ G.degree (.inl k) = 1 := by
      have a := phase_pow_period P L (classRep P L i)
      have b := phase_pow_period P L (classRep P L j)
      simp only [Fin.prod_univ_two, hdeg, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (congrArg₂ (· * ·) a b).trans (one_mul 1)
    have hcl : L.rowClass ∘ ![classRep P L i, classRep P L j] = ![i, j] := by
      funext k; fin_cases k <;> simp [classRep_spec]
    rw [hph, mul_one, hcl] at h3
    rw [hfu, map_mul, h2] at h1
    have h4 : (X i j : ℂ) = c⁻¹ * (ι (u : P.field.K) * (c' * ι (boundaryGraphValue G (fun _ => edge P)
        (fun _ => 1) ![classRep P L i, classRep P L j]))) := by
      rw [h1]; field_simp
    rw [h4, h3]
    ring
  refine ⟨_, ?_, hX⟩
  intro h0
  apply (isPump_iff hpump.1 hpump.2.1).mp hpump
  refine ⟨0, ?_⟩
  have hz : ∀ i j, X i j = 0 := by
    intro i j
    have := hX i j
    rw [h0, zero_mul] at this
    exact_mod_cast this
  ext i j
  simp [Matrix.mul_apply, hz]

end SymPlGH.Hardness.Ordinary
