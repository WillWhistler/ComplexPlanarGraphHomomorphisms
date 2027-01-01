module

public import SymPlGH.FiniteType.ReturnOrdinary

/-!
# The actual return of a sorted sheet

Theorem 26.7 in sorted mode, with the row shore as the
chosen shore. The connected tables at two row marks both of degree
exactly the full period `h` (`sortedExactTables (Matrix.of B) h`):

* are constant on row twin classes (`sorted_exact_twinConstant`);
* pass the row and column unary tests of all entrywise powers, given the
  unary test of Theorem 26.1 at one row mark (`sorted_rowColTest`);
* are closed, up to complex scalars, under `t ↦ t tᵗ` (seam join at one
  row mark, an internal vertex of the row shore) and `t ↦ t ∘ t̄`
  (parallel product with the conjugate bundle), after the reset of
  `SortedConnect` (`sorted_gramClosed`, `sorted_schurClosed`).

Hence failure of FRT gives an actual return (`sorted_actualReturn`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators ComplexConjugate

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- Every sorted exact table is the restriction to left colours of some binary row tensor. -/
theorem sorted_exact_mem {h : ℕ} {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables (Matrix.of B) h) :
    ∃ f ∈ rowTensors (Matrix.of B) 2, ∀ x y, t x y = f ![Sum.inl x, Sum.inl y] := by
  obtain ⟨V, E, _, _, G, hD, -, -, sort, rfl⟩ := ht
  exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩, fun _ _ => rfl⟩

/-- A table with both row marks of degree `h` is constant on row twin classes. -/
theorem sorted_exact_twinConstant {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables (Matrix.of B) P.period) :
    TwinConstant P.rowClass (Matrix.of fun x y => ι (t x y)) := by
  obtain ⟨V, E, _, _, G, -, -, hdeg, sort, rfl⟩ := ht
  intro x x' y y' hx hy
  have tw := sorted_twin ι P G (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y]
    ![Sum.inl x', Sum.inl y'] (fun i => by fin_cases i <;> simp [sClass_inl, hx, hy])
  simp only [hdeg, Fin.prod_univ_two, sPhase_pow_period, mul_one] at tw
  simpa only [Matrix.of_apply] using tw

/-- A cap of the first mark of a two-mark row tensor is an actual unary
at one row mark. -/
theorem sorted_capFirst {f : (Fin 2 → Fin l ⊕ Fin r) → K} (hf : f ∈ rowTensors (Matrix.of B) 2) :
    ∃ u ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      ∀ y : Fin l, u ![Sum.inl y] = ∑ x, f ![Sum.inl x, Sum.inl y] := by
  obtain ⟨d, hd⟩ := sDeg_of_sortedMarked hf
  obtain ⟨V, E, _, _, G, hD, -, sort, hval⟩ := sDeg_hide hd
  refine ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩, fun y => ?_⟩
  rw [← hval _ (fun i => by fin_cases i; rfl)]
  simp only
  rw [sum_shore_zero]
  rfl

/-- **The unary tests of the exact tables** (Theorem 26.1 for the readings). -/
theorem sorted_rowColTest
    (unary : ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      HasTorsionRatios f) :
    RowColTest (sortedExactTables (Matrix.of B) P.period) := by
  intro t ht k hk
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp := rowTensors_pow _ hf j
  have hr := rowTensors_reflect _ hp
  obtain ⟨u1, hu1, e1⟩ := sorted_capFirst hp
  obtain ⟨u2, hu2, e2⟩ := sorted_capFirst hr
  constructor
  · intro x x' h1 h2
    have e : ∀ z, ∑ y, t z y ^ (j + 1) = u2 ![Sum.inl z] := by
      intro z
      rw [e2]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [htf]
      congr 2
      funext i; fin_cases i <;> rfl
    simp only [e] at h1 h2 ⊢
    exact unary u2 hu2 _ _ h1 h2
  · intro y y' h1 h2
    have e : ∀ z, ∑ x, t x z ^ (j + 1) = u1 ![Sum.inl z] := by
      intro z
      rw [e1]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [htf]
    simp only [e] at h1 h2 ⊢
    exact unary u1 hu1 _ _ h1 h2

/-- **`t ↦ t tᵗ`** (the return `B Bᵗ`): the seam join of a table with itself
at its second row mark, reset to degree `h`. -/
theorem sorted_gramClosed : GramClosed ι (sortedExactTables (Matrix.of B) P.period) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht
  have hc := rowTensors_joinSeam (a := 1) (b := 1) (c := 1) (Matrix.of B) hf hf
  have hval : ∀ x y, boundarySeamContraction (a := 1) (b := 1) (c := 1) f f
      ![Sum.inl x, Sum.inl y] = ∑ z, t x z * t y z := by
    intro x y
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq']
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)) _
      (fun w => f ![Sum.inl x, w] * f ![Sum.inl y, w]) fun z => rfl).trans ?_
    rw [Fintype.sum_sum_type]
    have hz : ∑ w : Fin r, f ![Sum.inl x, Sum.inr w] * f ![Sum.inl y, Sum.inr w] = 0 :=
      Finset.sum_eq_zero fun w _ => by
        rw [rowTensors_zero hf _ 1 w rfl, zero_mul]
    rw [hz, add_zero]
    simp only [htf]
  have tw := sorted_exact_twinConstant P ht
  have key := sortedConnect P _ hc (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply, hval, map_sum, map_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 := tw x x' z z hx rfl
    have e2 := tw y y' z z hy rfl
    simp only [Matrix.of_apply] at e1 e2
    rw [e1, e2])
  convert key using 2
  ext x y
  simp only [Matrix.of_apply, hval]

/-- **`t ↦ t ∘ t̄`** (the return `D ∘ D̄`): the parallel product with the
conjugate bundle, reset to degree `h`. -/
theorem sorted_schurClosed : SchurClosed ι (sortedExactTables (Matrix.of B) P.period) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht
  obtain ⟨g, hg, s, hs, hconj⟩ := sorted_conj P hf
  have hm := rowTensors_mul _ hf hg
  have hval : ∀ x y, (Complex.normSq (ι (t x y)) : ℂ) =
      s * ι (f ![Sum.inl x, Sum.inl y] * g ![Sum.inl x, Sum.inl y]) := by
    intro x y
    rw [← Complex.mul_conj, htf, hconj, map_mul]
    ring
  have tw := sorted_exact_twinConstant P ht
  have key := sortedConnect P _ hm (by
    intro x x' y y' hx hy
    have e := tw x x' y y' hx hy
    simp only [Matrix.of_apply] at e ⊢
    apply mul_left_cancel₀ hs
    rw [← hval, ← hval, e])
  have e : (Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ)) =
      s • Matrix.of fun x y => ι (f ![Sum.inl x, Sum.inl y] * g ![Sum.inl x, Sum.inl y]) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hval]
  rw [e]
  exact realizedBy_smul key s

/-- **The actual return of a sorted sheet** (Theorem 26.7): if the unary
test holds at one row mark and FRT fails, there is an actual return among
the connected tables at two row marks both of degree exactly `h`. -/
theorem sorted_actualReturn [NumberField K]
    (unary : ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      HasTorsionRatios f)
    (notFRT : ¬ SortedFRT (Matrix.of B)) :
    ActualReturn ι (sortedExactTables (Matrix.of B) P.period) := by
  rw [sortedFRT_iff_distinct] at notFRT
  push Not at notFRT
  obtain ⟨m, word, hm⟩ := notFRT
  obtain ⟨k, len, Λ, -, -, henc⟩ := sortedEncoding_of_lift P m word
  exact actualReturn_of_encoding ι _ (sorted_rowColTest P unary) (sorted_gramClosed P)
    (sorted_schurClosed P) _ (sortedDegreeOneTensors (Matrix.of B)) k len Λ henc
    (sortedReadings_of_lift P) hm

end SymPlGH.FiniteType
