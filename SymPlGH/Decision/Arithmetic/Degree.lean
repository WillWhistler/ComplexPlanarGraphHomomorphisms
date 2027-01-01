module

public import SymPlGH.Decision.Run.Numbers
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# The number field of the described numbers

Lemma 17.29 and Section 40 (the degree bound).

Every real number with an isolating description is a root of its nonzero
integer polynomial (`describes_poly`). Hence the field `genField L`
generated over `ℚ` by `i` and the described reals `L` is a number field of
degree at most `degBound ds = 2 ∏ (length of the coefficient lists)`
(`finrank_genField_le`), computed from the descriptions alone. Every
fraction of complex polynomials in the described reals with nonzero
denominator takes its value in that field (`val_mem_genField`).
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open Polynomial IntermediateField SymPlGH.Decision.RealTest SymPlGH.Decision.Run

/-! ### Degrees of adjoined lists -/

/-- Adjoining a list of algebraic numbers with degree bounds. -/
theorem finrank_adjoin_list_le : ∀ (xs : List ℂ) (ms : List ℕ),
    List.Forall₂ (fun x m => ∃ p : ℚ[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree ≤ m) xs ms →
    FiniteDimensional ℚ (adjoin ℚ {z | z ∈ xs}) ∧
      Module.finrank ℚ (adjoin ℚ {z | z ∈ xs}) ≤ ms.prod
  | [], [], .nil => by
    have : adjoin ℚ {z : ℂ | z ∈ ([] : List ℂ)} = ⊥ := by simp
    rw [this]
    exact ⟨inferInstance, by simp⟩
  | x :: xs, m :: ms, .cons ⟨p, hp0, hpx, hpm⟩ h => by
    obtain ⟨fin, le⟩ := finrank_adjoin_list_le xs ms h
    have hint : IsIntegral ℚ x := (IsAlgebraic.isIntegral ⟨p, hp0, hpx⟩)
    have hset : {z : ℂ | z ∈ x :: xs} = {x} ∪ {z | z ∈ xs} := by
      ext z; simp
    rw [hset, adjoin_union]
    have := fin
    have : FiniteDimensional ℚ (adjoin ℚ ({x} : Set ℂ)) := adjoin.finiteDimensional hint
    refine ⟨inferInstance, (finrank_sup_le _ _).trans ?_⟩
    rw [List.prod_cons]
    refine Nat.mul_le_mul ?_ le
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ x hpx) hp0).trans hpm

/-! ### Described reals are algebraic -/

/-- Evaluating the rational polynomial of an integer coefficient list at a real `x` gives its
    integer evaluation. -/
theorem aeval_toPoly_int (f : List ℤ) (x : ℝ) :
    aeval (x : ℂ) (toPoly (f.map (Int.cast : ℤ → ℚ))) = (evalZ f x : ℂ) := by
  have h : aeval x (toPoly (f.map (Int.cast : ℤ → ℚ))) = evalZ f x := by
    rw [evalZ, aeval_def, eval₂_eq_eval_map, toPoly_map, List.map_map]
    congr 3
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply, h]
  rfl

/-- A described real is a root of its nonzero polynomial. -/
theorem describes_poly {d : Iso} {x : ℝ} (h : Describes d x) :
    ∃ p : ℚ[X], p ≠ 0 ∧ aeval (x : ℂ) p = 0 ∧ p.natDegree ≤ d.1.length := by
  refine ⟨toPoly (d.1.map (Int.cast : ℤ → ℚ)), fun h0 => ?_, ?_, ?_⟩
  · -- every point of the open interval would be a root
    obtain ⟨-, hin, huniq⟩ := h
    have hopen : IsOpen {z : ℝ | InIso d z} := by
      have : {z : ℝ | InIso d z} = {z : ℝ | 0 < (d.2.1.2 : ℝ) * z - d.2.1.1} ∩
          {z : ℝ | 0 < (d.2.2.1 : ℝ) - d.2.2.2 * z} := by ext z; rfl
      rw [this]
      exact (isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hin
    have hz : x + ε / 2 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have hroot : evalZ d.1 (x + ε / 2) = 0 := by
      have := aeval_toPoly_int d.1 (x + ε / 2)
      rw [h0, map_zero] at this
      exact_mod_cast this.symm
    have := huniq _ hroot (hball hz)
    linarith
  · rw [aeval_toPoly_int, h.1]; simp
  · by_cases h0 : toPoly (d.1.map (Int.cast : ℤ → ℚ)) = 0
    · rw [h0]; simp
    have := degree_toPoly_lt (d.1.map (Int.cast : ℤ → ℚ))
    rw [degree_eq_natDegree h0, List.length_map] at this
    exact_mod_cast this.le

/-! ### The generated field -/

/-- The field generated over `ℚ` by `i` and a list of reals. -/
noncomputable def genField (L : List ℝ) : IntermediateField ℚ ℂ :=
  adjoin ℚ {z | z ∈ Complex.I :: L.map (fun x : ℝ => (x : ℂ))}

/-- The degree bound read from the descriptions. -/
def degBound (ds : List Iso) : ℕ := 2 * (ds.map fun d => d.1.length).prod

/-- Every number described by an isolating description is a root of a nonzero rational polynomial
    of bounded degree. -/
theorem forall₂_describes_poly : ∀ {ds : List Iso} {L : List ℝ}, List.Forall₂ Describes ds L →
    List.Forall₂ (fun x m => ∃ p : ℚ[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree ≤ m)
      (L.map (fun x : ℝ => (x : ℂ))) (ds.map fun d => d.1.length)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (describes_poly h) (forall₂_describes_poly t)

/-- **The degree bound**: the generated field is a number field of degree at
most `degBound ds`. -/
theorem finrank_genField_le {ds : List Iso} {L : List ℝ} (h : List.Forall₂ Describes ds L) :
    FiniteDimensional ℚ (genField L) ∧ Module.finrank ℚ (genField L) ≤ degBound ds := by
  have hI : ∃ p : ℚ[X], p ≠ 0 ∧ aeval Complex.I p = 0 ∧ p.natDegree ≤ 2 := by
    refine ⟨X ^ 2 + 1, ?_, by simp, ?_⟩
    · intro h0
      have := congrArg (fun p : ℚ[X] => p.coeff 0) h0
      simp at this
    · have : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
      omega
  have := finrank_adjoin_list_le _ _ (.cons hI (forall₂_describes_poly h))
  rw [List.prod_cons] at this
  exact this

/-- The imaginary unit lies in the field generated by the described numbers. -/
theorem I_mem_genField (L : List ℝ) : Complex.I ∈ genField L :=
  subset_adjoin _ _ (by simp)

/-- Every described number lies in the field it generates. -/
theorem env_mem_genField (L : List ℝ) (i : ℕ) : ((envOf L i : ℝ) : ℂ) ∈ genField L := by
  unfold envOf
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact subset_adjoin _ _ (by simp [List.getElem_mem])
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

/-- Ring maps commute with monomial evaluation. -/
theorem map_monoEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ (y : ℕ → R) (e : List ℕ), f (MPoly.monoEval y e) = MPoly.monoEval (fun i => f (y i)) e
  | _, [] => by simp
  | y, k :: e => by
    simp only [MPoly.monoEval, map_mul, map_pow]
    rw [map_monoEval f (fun i => y (i + 1)) e]

/-- Ring maps commute with polynomial evaluation. -/
theorem map_mpolyEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R)
    (p : MPoly) : f (MPoly.eval y p) = MPoly.eval (fun i => f (y i)) p := by
  simp only [MPoly.eval, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [map_monoEval]

/-- Evaluating a monomial at a point all of whose coordinates lie in an intermediate field `F` of
    `ℂ / ℚ` gives an element of `F`. -/
theorem monoEval_mem (F : IntermediateField ℚ ℂ) :
    ∀ (z : ℕ → ℂ), (∀ i, z i ∈ F) → ∀ e : List ℕ, MPoly.monoEval z e ∈ F
  | _, _, [] => by simp [MPoly.monoEval]
  | z, hz, k :: e => by
    simp only [MPoly.monoEval]
    exact F.mul_mem (F.pow_mem (hz 0) k) (monoEval_mem F _ (fun i => hz (i + 1)) e)

/-- A polynomial evaluated at a point of an intermediate field lies in that field. -/
theorem mpolyEval_mem (F : IntermediateField ℚ ℂ) (z : ℕ → ℂ) (hz : ∀ i, z i ∈ F) (p : MPoly) :
    MPoly.eval z p ∈ F := by
  unfold MPoly.eval
  refine F.list_sum_mem fun x hx => ?_
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
  exact F.mul_mem (F.intCast_mem m.1) (monoEval_mem F z hz m.2)

/-- Every complex polynomial evaluated at the described numbers lies in the field they generate. -/
theorem cpEval_mem (L : List ℝ) (p : CP) : p.eval (envOf L) ∈ genField L := by
  have h1 : ((MPoly.eval (envOf L) p.1 : ℝ) : ℂ) ∈ genField L := by
    rw [show ((MPoly.eval (envOf L) p.1 : ℝ) : ℂ) = Complex.ofRealHom (MPoly.eval (envOf L) p.1)
      from rfl, map_mpolyEval]
    exact mpolyEval_mem _ _ (env_mem_genField L) _
  have h2 : ((MPoly.eval (envOf L) p.2 : ℝ) : ℂ) ∈ genField L := by
    rw [show ((MPoly.eval (envOf L) p.2 : ℝ) : ℂ) = Complex.ofRealHom (MPoly.eval (envOf L) p.2)
      from rfl, map_mpolyEval]
    exact mpolyEval_mem _ _ (env_mem_genField L) _
  rw [CP.eval, Complex.mk_eq_add_mul_I]
  exact (genField L).add_mem h1 ((genField L).mul_mem h2 (I_mem_genField L))

/-- The value of every fraction lies in the generated field. -/
theorem val_mem_genField (L : List ℝ) (a : NumC) : NumC.val (envOf L) a ∈ genField L :=
  (genField L).div_mem (cpEval_mem L a.1) (cpEval_mem L a.2)

end SymPlGH.Decision.Arithmetic
