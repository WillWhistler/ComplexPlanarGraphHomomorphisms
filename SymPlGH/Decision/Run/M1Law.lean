module

public import SymPlGH.Decision.Run.M1Code
public import SymPlGH.Decision.Arithmetic.Torsion

/-!
# The profile law decided on a specialized code

Section 40, Stage 2: the two ranks and every profile are checked by the
cross equations of Section 20 over one period `T(D)` for the degree bound `D` of the described
numbers. Any failure is rejected (Section 40). The period is `N = torsionExp d`, `d` the degree bound of the described
numbers: the phases and the ratios of profile coefficients lie in the field of the described numbers, where every
root of unity has `N`-th power one. `profB_iff`: the computed test is `RowProfileLaw` of the table
of a specialized zero-free code.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure

namespace M1

/-- Vanishing at the described numbers. -/
def isZ (c : SheetCode) (a : NumC) : Bool := isE c a zeroN

/-- The profile test at residue `n` with period `N`. -/
def lawB (c : SheetCode) (m : List (List (ℕ × ℕ))) (N n : ℕ) : Bool :=
  ((List.range c.rows).all fun x => (List.range c.rows).all fun x'' => isZ c (profN c m n x x'')) ||
  (List.range c.rows).any fun x₀ => (List.range c.rows).any fun x₁ =>
    !isZ c (profN c m n x₀ x₁) && (List.range c.rows).all fun x =>
      ((List.range c.rows).all fun x'' =>
        isE c (NumC.mul (profN c m n x x'') (profN c m n x₀ x₁))
          (NumC.mul (profN c m n x x₁) (profN c m n x₀ x''))) &&
      (isZ c (profN c m n x x₁) ||
        isE c (NumC.npow (NumC.mul (profN c m n x x₁) (NumC.inv (profN c m n x₀ x₁))) N) NumC.one)

/-- The profile test on one shore at all residues below the period. -/
def profB (c : SheetCode) (m : List (List (ℕ × ℕ))) : Bool :=
  (List.range (Spec.tExp c)).all fun n => lawB c m (Spec.tExp c) n

/-- A statement for all members of `range n` is the statement for all of `Fin n`. -/
theorem forall_range_fin {n : ℕ} {P : ℕ → Prop} : (∀ x ∈ List.range n, P x) ↔ ∀ x : Fin n, P x := by
  simp only [List.mem_range]
  exact ⟨fun h x => h x x.isLt, fun h x hx => h ⟨x, hx⟩⟩

/-- A statement for some member of `range n` is the statement for some element of `Fin n`. -/
theorem exists_range_fin {n : ℕ} {P : ℕ → Prop} : (∃ x ∈ List.range n, P x) ↔ ∃ x : Fin n, P x := by
  simp only [List.mem_range]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x, x.isLt, h⟩⟩

/-- Roots of unity among the values of fractions at described numbers. -/
theorem pow_tExp {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) {w : ℂ}
    (hw : w ∈ genField L) (ht : IsOfFinOrder w) : w ^ Spec.tExp c = 1 := by
  obtain ⟨fin, deg⟩ := finrank_genField_le hL
  have : NumberField (genField L) := { to_finiteDimensional := fin }
  let g : genField L := ⟨w, hw⟩
  have hg : IsOfFinOrder g := by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Subtype.ext (by simpa [g] using hp)⟩
  have := congrArg Subtype.val (pow_torsionExp_eq_one deg hg)
  simpa [g, Spec.tExp] using this

section Sem

variable {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
  {A : Fin c.rows → Fin c.cols → ℂ}
  (hL : List.Forall₂ Describes c.vars L) (hT : Table c L A) (hM : Moduli c m A)
  (hz : ∀ x y, A x y ≠ 0) (hc : 0 < c.cols)

include hL hT hM hz hc in
/-- The zero test of the described profile passes exactly when the row profile vanishes at the
    level of `x''`. -/
theorem isZ_prof (n : ℕ) (x x'' : Fin c.rows) :
    isZ c (profN c m n x x'') = true ↔ rowProfile A x n (rowLevel A x'') = 0 := by
  rw [isZ, isE_iff hL (profN_spec hL hT hM hz hc n x x'').1 (good_zeroN _),
    (profN_spec hL hT hM hz hc n x x'').2, val_zeroN]

include hL hT hM hz hc in
/-- **The profile test at one residue.** -/
theorem lawB_iff (N n : ℕ) :
    lawB c m N n = true ↔ M1.LawAt (fun x => rowProfile A x n) (rowLevel A) N := by
  set y := envOf L
  have g : ∀ x x'' : Fin c.rows, NumC.Good y (profN c m n x x'') := fun x x'' =>
    (profN_spec hL hT hM hz hc n x x'').1
  have v : ∀ x x'' : Fin c.rows,
      NumC.val y (profN c m n x x'') = rowProfile A x n (rowLevel A x'') :=
    fun x x'' => (profN_spec hL hT hM hz hc n x x'').2
  have hZ := isZ_prof hL hT hM hz hc n
  have hE : ∀ x x'' x₀ x₁ : Fin c.rows,
      isE c (NumC.mul (profN c m n x x'') (profN c m n x₀ x₁))
        (NumC.mul (profN c m n x x₁) (profN c m n x₀ x'')) = true ↔
      rowProfile A x n (rowLevel A x'') * rowProfile A x₀ n (rowLevel A x₁) =
        rowProfile A x n (rowLevel A x₁) * rowProfile A x₀ n (rowLevel A x'') := by
    intro x x'' x₀ x₁
    rw [isE_iff hL (NumC.good_mul y (g _ _) (g _ _)) (NumC.good_mul y (g _ _) (g _ _)),
      NumC.val_mul, NumC.val_mul, v, v, v, v]
  have hR : ∀ x x₀ x₁ : Fin c.rows, rowProfile A x₀ n (rowLevel A x₁) ≠ 0 →
      (isE c (NumC.npow (NumC.mul (profN c m n x x₁) (NumC.inv (profN c m n x₀ x₁))) N)
        NumC.one = true ↔ (rowProfile A x n (rowLevel A x₁) / rowProfile A x₀ n (rowLevel A x₁)) ^ N = 1) := by
    intro x x₀ x₁ hne
    have gi : NumC.Good y (NumC.inv (profN c m n x₀ x₁)) := NumC.good_inv y (by rw [v]; exact hne)
    rw [isE_iff hL (NumC.good_npow y (NumC.good_mul y (g _ _) gi) _) (NumC.good_one y),
      NumC.val_npow, NumC.val_mul, NumC.val_inv, v, v, NumC.val_one, div_eq_mul_inv]
  unfold lawB M1.LawAt
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', Bool.or_eq_true]
  rw [forall_range_fin, exists_range_fin]
  simp only [forall_range_fin, exists_range_fin]
  apply or_congr
  · exact forall_congr' fun x => forall_congr' fun x'' => hZ x x''
  · refine exists_congr fun x₀ => exists_congr fun x₁ => ?_
    have hz' : isZ c (profN c m n x₀ x₁) = false ↔ rowProfile A x₀ n (rowLevel A x₁) ≠ 0 := by
      rw [← Bool.not_eq_true, hZ]
    rw [hz']
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun x => ⟨fun x'' => (hE x x'' x₀ x₁).1 ((h x).1 x''), ?_⟩⟩
      rcases (h x).2 with h1 | h1
      · exact Or.inl ((hZ x x₁).1 h1)
      · exact Or.inr ((hR x x₀ x₁ hne).1 h1)
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun x => ⟨fun x'' => (hE x x'' x₀ x₁).2 ((h x).1 x''), ?_⟩⟩
      rcases (h x).2 with h1 | h1
      · exact Or.inl ((hZ x x₁).2 h1)
      · exact Or.inr ((hR x x₀ x₁ hne).2 h1)

include hL hT hM hz hc in
/-- Every row profile value lies in the field generated by the described numbers. -/
theorem rowProfile_mem (n : ℕ) (x : Fin c.rows) (ℓ : ℝ) : rowProfile A x n ℓ ∈ genField L := by
  by_cases h : ∃ x'', ℓ = rowLevel A x''
  · obtain ⟨x'', rfl⟩ := h
    rw [← (profN_spec hL hT hM hz hc n x x'').2]
    exact val_mem_genField L _
  · rw [M1.rowProfile_supp A x n ℓ fun x'' e => h ⟨x'', e⟩]
    exact (genField L).zero_mem

include hL hT hM hz hc in
/-- **The profile test decided**, for a specialized table. -/
theorem profB_iff (hsp : ∀ x y, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ A x y = φ * q) :
    profB c m = true ↔ RowProfileLaw A := by
  have hN := torsionExp_pos (degBound c.vars)
  have hph : ∀ x, rowPhase A x ^ Spec.tExp c = 1 := by
    intro x
    refine pow_tExp hL ?_ ?_
    · rw [← (phN_spec hL hT hM hz hc x).2]; exact val_mem_genField L _
    · rw [M1.rowPhase_eq_moduli A (fun x y => rho m x y) (norm_eq_rho hM) hz ⟨0, hc⟩ x]
      obtain ⟨φ1, q1, t1, p1, e1⟩ := hsp x ⟨0, hc⟩
      obtain ⟨φ2, q2, t2, p2, e2⟩ := hsp (rowRep A x) ⟨0, hc⟩
      have n1 : ‖φ1‖ = 1 := by
        obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 t1
        exact Complex.norm_eq_one_of_pow_eq_one hp hk.ne'
      have n2 : ‖φ2‖ = 1 := by
        obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 t2
        exact Complex.norm_eq_one_of_pow_eq_one hp hk.ne'
      have r1 : rho m x 0 = q1 := by
        rw [← norm_eq_rho hM x ⟨0, hc⟩, e1, norm_mul, n1, one_mul, Complex.norm_ratCast,
          abs_of_pos (by exact_mod_cast p1)]
      have r2 : rho m (rowRep A x) 0 = q2 := by
        rw [← norm_eq_rho hM (rowRep A x) ⟨0, hc⟩, e2, norm_mul, n2, one_mul, Complex.norm_ratCast,
          abs_of_pos (by exact_mod_cast p2)]
      have hφ2 : φ2 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
      have hq1 : (q1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
      have hq2 : (q2 : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
      have : A x ⟨0, hc⟩ * ((rho m (rowRep A x) 0 : ℝ) : ℂ) /
          (A (rowRep A x) ⟨0, hc⟩ * ((rho m x 0 : ℝ) : ℂ)) = φ1 * φ2⁻¹ := by
        rw [e1, e2, r1, r2]
        push_cast
        field_simp
      simp only at this ⊢
      rw [this]
      exact t1.mul ((isOfFinOrder_iff_pow_eq_one.1 t2).elim fun k ⟨hk, hp⟩ =>
        isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [inv_pow, hp, inv_one]⟩)
  have htor : ∀ n x x₀ ℓ, IsOfFinOrder (rowProfile A x n ℓ / rowProfile A x₀ n ℓ) →
      (rowProfile A x n ℓ / rowProfile A x₀ n ℓ) ^ Spec.tExp c = 1 := fun n x x₀ ℓ ht =>
    pow_tExp hL ((genField L).div_mem (rowProfile_mem hL hT hM hz hc n x ℓ)
      (rowProfile_mem hL hT hM hz hc n x₀ ℓ)) ht
  rw [M1.rowProfileLaw_iff A (Spec.tExp c) hN hph htor, profB, List.all_eq_true]
  simp only [List.mem_range]
  exact forall₂_congr fun n _ => lawB_iff hL hT hM hz hc _ n

end Sem

end M1

end SymPlGH.Decision.Run
