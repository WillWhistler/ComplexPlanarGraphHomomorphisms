module

public import SymPlGH.Hardness.Ordinary.Channel.Split

/-!
# The coordinates and the two matrices of a split

Lemma 33.6 of the paper splits a symmetric Hadamard matrix `U` with unit
diagonal along a partition `X` and its annihilator `ann(X)` (in the library:
`splitData_of_pair`, with the conclusions collected in `SplitData`). The proof
gives more, as the named step after the lemma records:

* the first coordinate of an index is its part in `X` and the second its part
  in `ann(X)`: two indices have the same first coordinate exactly when they lie
  in one part of `X`, and the same second coordinate exactly when they lie in
  one part of `ann(X)`;
* the two matrices `U₁` and `U₂` are symmetric Hadamard matrices, of the
  orders `|ann(X)|` and `|X|` (the common sizes of the parts).

That the two matrices of a split are symmetric Hadamard matrices holds for
every `SplitData` (`SplitData.U_isHadamard`, `SplitData.U_symm`,
`SplitData.V_isHadamard`, `SplitData.V_symm`); the coordinates and the orders
are those of the split constructed in the proof (`exists_splitData_parts`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Paper.SplitParts

open Matrix SymPlGH.TwoSorted SymPlGH.Core SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Lv : ChannelLevel ι}

/-- A complex number whose square is one has absolute value one. -/
theorem star_mul_self_of_mul_self_eq_one {z : ℂ} (h : z * z = 1) : star z * z = 1 := by
  have n1 : Complex.normSq z * Complex.normSq z = 1 := by
    rw [← map_mul, h, map_one]
  have n2 : Complex.normSq z = 1 := by nlinarith [Complex.normSq_nonneg z]
  change (starRingEnd ℂ) z * z = 1
  rw [← Complex.normSq_eq_conj_mul_self, n2, Complex.ofReal_one]

namespace SplitData

variable (S : SplitData Lv)

/-- The split with its two coordinates exchanged. -/
def swap : SplitData Lv where
  α := S.β
  β := S.α
  φ := S.φ.trans (Equiv.prodComm S.α S.β)
  g := S.g
  U := S.V
  V := S.U
  formula y y' := by
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [S.formula y y']
    ring
  g_sq := S.g_sq
  U_diag := S.V_diag
  V_diag := S.U_diag
  cardα := S.cardβ
  cardβ := S.cardα
  avFst := by
    have e : (Setoid.ker fun y => ((S.φ.trans (Equiv.prodComm S.α S.β)) y).1) =
        Setoid.ker fun y => (S.φ y).2 := by
      ext y y'
      simp [Setoid.ker_def]
    rw [e]; exact S.avSnd
  avSnd := by
    have e : (Setoid.ker fun y => ((S.φ.trans (Equiv.prodComm S.α S.β)) y).2) =
        Setoid.ker fun y => (S.φ y).1 := by
      ext y y'
      simp [Setoid.ker_def]
    rw [e]; exact S.avFst

theorem g_unit (y : ι) : star (S.g y) * S.g y = 1 :=
  star_mul_self_of_mul_self_eq_one (S.g_sq y)

/-- The formula in the coordinates. -/
theorem formula_symm (p p' : S.α) (x x' : S.β) :
    Lv.H (S.φ.symm (p, x)) (S.φ.symm (p', x')) =
      S.g (S.φ.symm (p, x)) * S.g (S.φ.symm (p', x')) * S.U p p' * S.V x x' := by
  rw [S.formula]
  simp only [Equiv.apply_symm_apply]

/-- A split has a second coordinate as soon as it has a first one. -/
theorem nonempty_β (p : S.α) : Nonempty S.β := by
  by_contra h
  rw [not_nonempty_iff] at h
  have c := S.cardα
  have z : Fintype.card ι = 0 := by
    rw [Fintype.card_congr S.φ, Fintype.card_prod, Fintype.card_eq_zero (α := S.β), mul_zero]
  have : 0 < Fintype.card S.α := Fintype.card_pos_iff.mpr ⟨p⟩
  omega

theorem U_symm (p p' : S.α) : S.U p p' = S.U p' p := by
  obtain ⟨x⟩ := (nonempty_β S) p
  have h1 := (formula_symm S) p p' x x
  have h2 := (formula_symm S) p' p x x
  rw [Lv.symm, h2, S.V_diag] at h1
  have u : S.g (S.φ.symm (p, x)) * S.g (S.φ.symm (p', x)) ≠ 0 := by
    intro h0
    have := S.g_sq (S.φ.symm (p, x))
    have := S.g_sq (S.φ.symm (p', x))
    rcases mul_eq_zero.mp h0 with h | h <;> simp_all
  apply mul_left_cancel₀ u
  linear_combination -h1

theorem U_entry_unit (p p' : S.α) : S.U p p' * star (S.U p p') = 1 := by
  obtain ⟨x⟩ := (nonempty_β S) p
  have h := Unitary.mul_star_self_of_mem
    (Lv.hadamard.apply_mem (S.φ.symm (p, x)) (S.φ.symm (p', x)))
  rw [(formula_symm S), S.V_diag, star_mul', star_mul', star_mul', star_one] at h
  have g1 := (g_unit S) (S.φ.symm (p, x))
  have g2 := (g_unit S) (S.φ.symm (p', x))
  linear_combination h - (S.U p p' * star (S.U p p') * (star (S.g (S.φ.symm (p', x))) *
    S.g (S.φ.symm (p', x)))) * g1 - S.U p p' * star (S.U p p') * g2

theorem V_entry_unit (x x' : S.β) : S.V x x' * star (S.V x x') = 1 :=
  U_entry_unit (swap S) x x'

/-- The rows of `U` are orthogonal. -/
theorem U_row_orthogonal {p q : S.α} (hpq : p ≠ q) :
    ∑ p', S.U p p' * star (S.U q p') = 0 := by
  obtain ⟨x⟩ := (nonempty_β S) p
  have yz : S.φ.symm (p, x) ≠ S.φ.symm (q, x) := by
    intro h
    exact hpq (congrArg Prod.fst (S.φ.symm.injective h))
  have hH := congrFun (congrFun Lv.hadamard.mul_conjTranspose (S.φ.symm (p, x)))
    (S.φ.symm (q, x))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    yz, ite_false, smul_zero] at hH
  rw [← S.φ.symm.sum_comp, Fintype.sum_prod_type] at hH
  set c := S.g (S.φ.symm (p, x)) * star (S.g (S.φ.symm (q, x))) with hc
  have term (p' : S.α) (x' : S.β) :
      Lv.H (S.φ.symm (p, x)) (S.φ.symm (p', x')) * star (Lv.H (S.φ.symm (q, x)) (S.φ.symm (p', x'))) =
        c * (S.U p p' * star (S.U q p')) := by
    rw [(formula_symm S), (formula_symm S), star_mul', star_mul', star_mul']
    have gw := (g_unit S) (S.φ.symm (p', x'))
    have vv := (V_entry_unit S) x x'
    rw [hc]
    linear_combination (S.g (S.φ.symm (p, x)) * star (S.g (S.φ.symm (q, x))) * S.U p p' *
      star (S.U q p')) * (S.V x x' * star (S.V x x')) * gw +
      (S.g (S.φ.symm (p, x)) * star (S.g (S.φ.symm (q, x))) * S.U p p' * star (S.U q p')) * vv
  simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hH
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hH
  have cβ : (Fintype.card S.β : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have cne : c ≠ 0 := by
    intro h0
    have g1 := (g_unit S) (S.φ.symm (p, x))
    have g2 := (g_unit S) (S.φ.symm (q, x))
    rcases mul_eq_zero.mp h0 with h | h
    · rw [h, mul_zero] at g1; exact zero_ne_one g1
    · rw [star_eq_zero] at h; rw [h, mul_zero] at g2; exact zero_ne_one g2
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hH).resolve_left cβ)).resolve_left cne)

/-- **The first matrix of a split is a Hadamard matrix.** -/
theorem U_isHadamard : S.U.IsHadamard := by
  have entry (p p' : S.α) : S.U p p' ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    exact ⟨by rw [mul_comm]; exact (U_entry_unit S) p p', (U_entry_unit S) p p'⟩
  have hmul : S.U * S.Uᴴ = (Fintype.card S.α : ℂ) • (1 : Matrix S.α S.α ℂ) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [U_entry_unit S, ite_true]
      simp
    · rw [(U_row_orthogonal S) hpq]
      simp [hpq]
  rcases isEmpty_or_nonempty S.α with h | h
  · refine ⟨entry, hmul, ?_⟩
    ext p
    exact h.elim p
  · exact IsHadamard.of_mul_conjTranspose entry hmul
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- **The second matrix of a split is a Hadamard matrix.** -/
theorem V_isHadamard : S.V.IsHadamard := U_isHadamard (swap S)

theorem V_symm (x x' : S.β) : S.V x x' = S.V x' x := U_symm (swap S) x x'

end SplitData

/-- **The coordinates and the two matrices** (the step after Lemma 33.6):
under the hypotheses of `splitData_of_pair` (a partition `F` into parts of
`f ≥ 2` indices whose annihilator `D(F)` has parts of `e ≥ 2` indices,
`f e = m`, `D(D(F)) = F`, `F ⊓ D(F)` trivial, both indicators insertable),
there is a split whose first coordinate is the part in `F` and whose second
coordinate is the part in `D(F)`, and whose matrices `U` and `V` are
symmetric Hadamard matrices of the orders `e` and `f`. -/
theorem exists_splitData_parts (Lv : ChannelLevel ι) {F : Setoid ι} {f e : ℕ}
    (wF : ClassAverageWidth F f) (wD : ClassAverageWidth (hadamardColumnDual Lv.H Lv.hadamard F) e)
    (avF : Lv.Av (indicator F)) (avD : Lv.Av (indicator (hadamardColumnDual Lv.H Lv.hadamard F)))
    (size : f * e = Fintype.card ι)
    (dd : hadamardColumnDual Lv.H Lv.hadamard (hadamardColumnDual Lv.H Lv.hadamard F) = F)
    (meet : F ⊓ hadamardColumnDual Lv.H Lv.hadamard F = ⊥) (two_f : 2 ≤ f) (two_e : 2 ≤ e)
    (base : ι) :
    ∃ S : SplitData Lv,
      (∀ y y', (S.φ y).1 = (S.φ y').1 ↔ F.r y y') ∧
      (∀ y y', (S.φ y).2 = (S.φ y').2 ↔ (hadamardColumnDual Lv.H Lv.hadamard F).r y y') ∧
      S.U.IsHadamard ∧ (∀ p p', S.U p p' = S.U p' p) ∧
      S.V.IsHadamard ∧ (∀ x x', S.V x x' = S.V x' x) ∧
      Fintype.card S.α = e ∧ Fintype.card S.β = f := by
  have hH := Lv.hadamard
  set D := hadamardColumnDual Lv.H hH F with hDdef
  have cα : Fintype.card (Quotient F) = e := by
    have h1 := card_quotient_mul wF
    rw [← size, mul_comm f e] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have cβ : Fintype.card (Quotient D) = f := by
    have h1 := card_quotient_mul wD
    rw [← size] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  let m : ι → Quotient F × Quotient D := fun y => (Quotient.mk F y, Quotient.mk D y)
  have inj : Function.Injective m := by
    intro y y' h
    have h1 : F y y' := Quotient.exact (congrArg Prod.fst h)
    have h2 : D y y' := Quotient.exact (congrArg Prod.snd h)
    have h3 : (F ⊓ D) y y' := Setoid.inf_iff_and.mpr ⟨h1, h2⟩
    rw [meet, Setoid.bot_def] at h3
    exact h3
  have bij : Function.Bijective m := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [Fintype.card_prod, cα, cβ, mul_comm, size]
  let φ : ι ≃ Quotient F × Quotient D := Equiv.ofBijective m bij
  have φfst : ∀ y, (φ y).1 = Quotient.mk F y := fun y => rfl
  have φsnd : ∀ y, (φ y).2 = Quotient.mk D y := fun y => rfl
  let A : Quotient F × Quotient D → Quotient F × Quotient D → ℂ :=
    fun u v => Lv.H (φ.symm u) (φ.symm v)
  have unit : ∀ i j, Lv.H i j * star (Lv.H i j) = 1 := fun i j =>
    Unitary.mul_star_self_of_mem (hH.apply_mem i j)
  have ne : ∀ u v, A u v ≠ 0 := fun u v h => by
    have := unit (φ.symm u) (φ.symm v); simp only [A] at h; rw [h, zero_mul] at this
    exact zero_ne_one this
  have sym : ∀ u v, A u v = A v u := fun u v => Lv.symm _ _
  have one : ∀ u, A u u = 1 := fun u => Lv.diag _
  have ratio : ∀ {Y : Setoid ι} {y y' a b : ι}, (hadamardColumnDual Lv.H hH Y).r y y' →
      Y a b → Lv.H a y' / Lv.H a y = Lv.H b y' / Lv.H b y := by
    intro Y y y' a b hyy hab
    have h := hyy a b hab
    simp only [diamondColumnPhase] at h
    rw [div_eq_mul_inv, div_eq_mul_inv, ← star_eq_inv_of_unit (unit a y),
      ← star_eq_inv_of_unit (unit b y)]
    exact h
  have coordF : ∀ u : Quotient F × Quotient D, Quotient.mk F (φ.symm u) = u.1 := fun u => by
    rw [← φfst, Equiv.apply_symm_apply]
  have coordD : ∀ u : Quotient F × Quotient D, Quotient.mk D (φ.symm u) = u.2 := fun u => by
    rw [← φsnd, Equiv.apply_symm_apply]
  have R1 : ∀ (x : Quotient D) (p p' : Quotient F) (a b : Quotient F × Quotient D), a.1 = b.1 →
      A a (p', x) / A a (p, x) = A b (p', x) / A b (p, x) := by
    intro x p p' a b hab
    have hyy : D (φ.symm (p, x)) (φ.symm (p', x)) := by
      apply Quotient.exact; rw [coordD, coordD]
    have hrows : F (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordF, coordF, hab]
    exact ratio hyy hrows
  have R2 : ∀ (p : Quotient F) (x x' : Quotient D) (a b : Quotient F × Quotient D), a.2 = b.2 →
      A a (p, x') / A a (p, x) = A b (p, x') / A b (p, x) := by
    intro p x x' a b hab
    have hyy : (hadamardColumnDual Lv.H hH D) (φ.symm (p, x)) (φ.symm (p, x')) := by
      rw [dd]; apply Quotient.exact; rw [coordF, coordF]
    have hrows : D (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordD, coordD, hab]
    exact ratio hyy hrows
  let p₀ := (φ base).1
  let x₀ := (φ base).2
  have e1 : indicator (Setoid.ker fun y => (φ y).1) = indicator F := by
    ext a b
    simp only [indicator, Matrix.of_apply]
    have : (Setoid.ker fun y => (φ y).1) a b ↔ F a b := by
      change (φ a).1 = (φ b).1 ↔ _
      rw [φfst, φfst, Quotient.eq]
    rw [this]
  have e2 : indicator (Setoid.ker fun y => (φ y).2) = indicator D := by
    ext a b
    simp only [indicator, Matrix.of_apply]
    have : (Setoid.ker fun y => (φ y).2) a b ↔ D a b := by
      change (φ a).2 = (φ b).2 ↔ _
      rw [φsnd, φsnd, Quotient.eq]
    rw [this]
  let S : SplitData Lv := SplitData.mk (Quotient F) (Quotient D) φ
    (fun y => splitGauge A p₀ x₀ (φ y))
    (fun p p' => A (p, x₀) (p', x₀)) (fun x x' => A (p₀, x) (p₀, x'))
    (fun y y' => by
      have := split_formula A ne sym one R1 R2 p₀ x₀ (φ y).1 (φ y').1 (φ y).2 (φ y').2
      simpa [A] using this)
    (fun y => splitGauge_sq A ne sym one R1 R2 p₀ x₀ (φ y)) (fun p => one _) (fun x => one _)
    (by rw [cα, ← size]; nlinarith) (by rw [cβ, ← size]; nlinarith)
    (by rw [e1]; exact avF) (by rw [e2]; exact avD)
  refine ⟨S, fun y y' => ?_, fun y y' => ?_, SplitData.U_isHadamard S, SplitData.U_symm S, SplitData.V_isHadamard S, SplitData.V_symm S,
    cα, cβ⟩
  · change (φ y).1 = (φ y').1 ↔ _
    rw [φfst, φfst, Quotient.eq]
  · change (φ y).2 = (φ y').2 ↔ _
    rw [φsnd, φsnd, Quotient.eq]

end SymPlGH.Paper.SplitParts
