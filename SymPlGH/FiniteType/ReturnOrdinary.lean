module

public import SymPlGH.FiniteType.ReturnCore

/-!
# The actual return of an ordinary sheet

Theorem 26.7 in ordinary mode. The connected tables with both
marks of degree exactly the full period `h` (`ordinaryExactTables M h`):

* are constant on twin classes, since a mark of degree `h` changes inside
  its class by `ξ^h = 1` (`ordinary_exact_twinConstant`);
* pass the row and column unary tests of all entrywise powers, given the
  unary test of Theorem 26.1 (`ordinary_rowColTest`): the powers are
  parallel copies, the sums close one mark;
* are closed, up to complex scalars, under `t ↦ t tᵗ` (seam join at one
  mark) and `t ↦ t ∘ t̄` (parallel product with the conjugate bundle),
  after the reset of `OrdinaryConnect` (`ordinary_gramClosed`,
  `ordinary_schurClosed`).

Hence failure of FRT gives an actual return (`ordinary_actualReturn`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

omit [Field K] in
/-- Appending `z` to the first entry of `![x, y]` gives `![x, z 0]`. -/
theorem vec_two_eq {C : Type*} (x y : C) (z : Fin 1 → C) :
    Fin.append (fun i : Fin 1 => (![x, y] : Fin 2 → C) (Fin.castAdd 1 i)) z = ![x, z 0] := by
  funext i; fin_cases i <;> rfl

omit [Field K] in
/-- Appending `z` to the second entry of `![x, y]` gives `![y, z 0]`. -/
theorem vec_two_eq' {C : Type*} (x y : C) (z : Fin 1 → C) :
    Fin.append (fun j : Fin 1 => (![x, y] : Fin 2 → C) (Fin.natAdd 1 j.rev)) z = ![y, z 0] := by
  funext i; fin_cases i <;> rfl

/-- The ordinary table is a boundary graph value. -/
theorem ordinary_exact_mem {h : ℕ} {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ ordinaryExactTables M h) :
    ∃ f ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2,
      ∀ x y, t x y = f ![x, y] := by
  obtain ⟨V, E, _, _, G, hD, -, -, rfl⟩ := ht
  exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩,
    fun _ _ => rfl⟩

/-- A table with both marks of degree `h` is constant on twin classes. -/
theorem ordinary_exact_twinConstant {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ ordinaryExactTables M L.period) :
    TwinConstant L.rowClass (Matrix.of fun x y => ι (t x y)) := by
  obtain ⟨V, E, _, _, G, -, -, hdeg, rfl⟩ := ht
  intro x x' y y' hx hy
  have tw := ordinary_twin ι L G ![x, y] ![x', y'] (fun i => by fin_cases i <;> simpa)
  simp only [hdeg, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, L.rowPhase_torsion', mul_one] at tw
  simpa only [Matrix.of_apply] using tw

/-- A column cap of a two-mark value is an actual unary. -/
theorem ordinary_capFirst {f : (Fin 2 → Fin q) → K}
    (hf : f ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2) :
    (fun p : Fin 1 → Fin q => ∑ c, f (Fin.cons c p)) ∈ ordinaryMarkedTensors M 1 := by
  obtain ⟨d, hd⟩ := degTensors_of_mem hf
  exact degTensors_mem_values (degTensors_hide (n := 0) hd)

/-- **The unary tests of the exact tables** (Theorem 26.1 for the readings). -/
theorem ordinary_rowColTest (unary : ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f) :
    RowColTest (ordinaryExactTables M L.period) := by
  intro t ht k hk
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp := pow_mem_orderedBoundaryGraphValues_two _ hf j
  have hr := reflectBoundaryTensor_actual _ hp
  have u1 := unary _ (ordinary_capFirst hp)
  have u2 := unary _ (ordinary_capFirst hr)
  constructor
  · intro x x' h1 h2
    have e : ∀ z, ∑ y, t z y ^ (j + 1) =
        ∑ c, (fun p : Fin 2 → Fin q => f (p ∘ Fin.rev) ^ (j + 1)) (Fin.cons c ![z]) := by
      intro z
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [htf]
      congr 2
      funext i; fin_cases i <;> rfl
    simp only [e] at h1 h2 ⊢
    exact u2 ![x] ![x'] h1 h2
  · intro y y' h1 h2
    have e : ∀ z, ∑ x, t x z ^ (j + 1) =
        ∑ c, (fun p : Fin 2 → Fin q => f p ^ (j + 1)) (Fin.cons c ![z]) := by
      intro z
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [htf]
      rfl
    simp only [e] at h1 h2 ⊢
    exact u1 ![y] ![y'] h1 h2

/-- **`t ↦ t tᵗ`** (the return `B Bᵗ`): the seam join of a table with itself
at its second mark, reset to degree `h`. -/
theorem ordinary_gramClosed : GramClosed ι (ordinaryExactTables M L.period) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht
  have hc := ordinaryBoundaryGraphValues_joinSeam (a := 1) (b := 1) (c := 1)
    ({M} : Set (Matrix (Fin q) (Fin q) K)) hf hf
  have hval : ∀ x y, boundarySeamContraction (a := 1) (b := 1) (c := 1) f f ![x, y] =
      ∑ z, t x z * t y z := by
    intro x y
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq', htf]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun z => rfl
  have tw := ordinary_exact_twinConstant L ht
  have key := ordinaryConnect L _ hc (by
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
theorem ordinary_schurClosed : SchurClosed ι (ordinaryExactTables M L.period) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht
  obtain ⟨g, hg, s, hs, hconj⟩ := ordinary_conj L hf
  have hm := mul_mem_orderedBoundaryGraphValues_two _ hf hg
  have hval : ∀ x y, (Complex.normSq (ι (t x y)) : ℂ) = s * ι (f ![x, y] * g ![x, y]) := by
    intro x y
    rw [← Complex.mul_conj, htf, hconj, map_mul]
    ring
  have tw := ordinary_exact_twinConstant L ht
  have key := ordinaryConnect L _ hm (by
    intro x x' y y' hx hy
    have e := tw x x' y y' hx hy
    simp only [Matrix.of_apply] at e ⊢
    apply mul_left_cancel₀ hs
    rw [← hval, ← hval, e])
  have e : (Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ)) =
      s • Matrix.of fun x y => ι (f ![x, y] * g ![x, y]) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hval]
  rw [e]
  exact realizedBy_smul key s

/-- **The actual return of an ordinary sheet** (Theorem 26.7): if the unary
test holds and FRT fails, there is an actual return among the connected
tables with both marks of degree exactly `h`. -/
theorem ordinary_actualReturn [NumberField K]
    (unary : ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f) (notFRT : ¬ OrdinaryFRT M) :
    ActualReturn ι (ordinaryExactTables M L.period) := by
  rw [ordinaryFRT_iff_distinct] at notFRT
  push Not at notFRT
  obtain ⟨m, hm⟩ := notFRT
  obtain ⟨k, len, Λ, -, -, henc⟩ := ordinaryEncoding_of_lift L m
  exact actualReturn_of_encoding ι _ (ordinary_rowColTest L unary) (ordinary_gramClosed L)
    (ordinary_schurClosed L) _ (ordinaryDegreeOneTensors M) k len Λ henc
    (ordinaryReadings_of_lift L) hm

end SymPlGH.FiniteType
