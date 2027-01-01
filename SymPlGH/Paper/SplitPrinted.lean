module

public import SymPlGH.Paper.SplitRootsOfUnity

/-!
# The split (Lemma 33.6)

Let `U` be a symmetric Hadamard matrix with unit diagonal and `X` a partition of
its indices into parts of one size `f ≥ 2`, whose annihilator `ann(X)` has parts
of one size `e ≥ 2`, with `f e = m_U`, `ann(ann(X)) = X` and `X ⊓ ann(X)` the
partition into single indices. Then the map sending an index to its part in `X`
and its part in `ann(X)` is a bijection onto the pairs of parts, and there are
symmetric Hadamard matrices `U₁` of order `e` and `U₂` of order `f` with unit
diagonal, and signs `γ = ±1`, with

  `U((b,k),(b',k')) = γ(b,k) γ(b',k') U₁(b,b') U₂(k,k')`.

This first assertion is proved here for every such `U` (`split_of_partition`);
it needs no insertability. The second assertion of the lemma, at a level of the
Hadamard factor where the indicators of `X` and `ann(X)` are insertable, is
`SplitParts.exists_splitData_parts`: the equality of the first coordinate is the
relation `X` and that of the second the relation `ann(X)`, and both indicators
are insertable (`SplitData.avFst`, `SplitData.avSnd`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Paper.SplitPrinted

open Matrix SymPlGH.TwoSorted SymPlGH.Core SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Paper.SplitParts
open scoped BigOperators Matrix Classical

section Factor

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (φ : ι ≃ α × β) (g : ι → ℂ) (U : Matrix α α ℂ)
  (V : Matrix β β ℂ)
  (formula : ∀ y y', H y y' = g y * g y' * U (φ y).1 (φ y').1 * V (φ y).2 (φ y').2)
  (g_sq : ∀ y, g y * g y = 1)

include formula in
theorem formula_coord (p p' : α) (x x' : β) : H (φ.symm (p, x)) (φ.symm (p', x')) =
    g (φ.symm (p, x)) * g (φ.symm (p', x')) * U p p' * V x x' := by
  rw [formula]; simp only [Equiv.apply_symm_apply]

include hH formula g_sq in
/-- The entries of `U` have absolute value one. -/
theorem entry_unit_of_formula (V_diag : ∀ x, V x x = 1) (x : β) (p p' : α) :
    U p p' * star (U p p') = 1 := by
  have h := Unitary.mul_star_self_of_mem (hH.apply_mem (φ.symm (p, x)) (φ.symm (p', x)))
  rw [formula_coord φ g U V formula, V_diag, star_mul', star_mul', star_mul', star_one] at h
  have g1 := star_mul_self_of_mul_self_eq_one (g_sq (φ.symm (p, x)))
  have g2 := star_mul_self_of_mul_self_eq_one (g_sq (φ.symm (p', x)))
  linear_combination h - (U p p' * star (U p p') * (star (g (φ.symm (p', x))) *
    g (φ.symm (p', x)))) * g1 - U p p' * star (U p p') * g2

include hH formula g_sq in
/-- If a Hadamard matrix `H` reads `g y g y' U(p, p') V(x, x')` in coordinates
`φ : ι ≃ α × β`, with `g² = 1` and unit diagonals, then `U` is a Hadamard
matrix. -/
theorem isHadamard_of_formula (U_diag : ∀ p, U p p = 1) (V_diag : ∀ x, V x x = 1)
    (x₀ : β) : U.IsHadamard := by
  have formula' : ∀ y y', H y y' = g y * g y' * V ((φ.trans (Equiv.prodComm α β)) y).1
      ((φ.trans (Equiv.prodComm α β)) y').1 * U ((φ.trans (Equiv.prodComm α β)) y).2
      ((φ.trans (Equiv.prodComm α β)) y').2 := by
    intro y y'
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [formula y y']
    ring
  have Uu := entry_unit_of_formula hH φ g U V formula g_sq V_diag x₀
  have orth : ∀ {p q : α}, p ≠ q → ∑ p', U p p' * star (U q p') = 0 := by
    intro p q hpq
    have Vu := entry_unit_of_formula hH (φ.trans (Equiv.prodComm α β)) g V U formula' g_sq
      U_diag p
    have yz : φ.symm (p, x₀) ≠ φ.symm (q, x₀) := by
      intro h
      exact hpq (congrArg Prod.fst (φ.symm.injective h))
    have hHpq := congrFun (congrFun hH.mul_conjTranspose (φ.symm (p, x₀))) (φ.symm (q, x₀))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      yz, ite_false, smul_zero] at hHpq
    rw [← φ.symm.sum_comp, Fintype.sum_prod_type] at hHpq
    set c := g (φ.symm (p, x₀)) * star (g (φ.symm (q, x₀))) with hc
    have term (p' : α) (x' : β) :
        H (φ.symm (p, x₀)) (φ.symm (p', x')) * star (H (φ.symm (q, x₀)) (φ.symm (p', x'))) =
          c * (U p p' * star (U q p')) := by
      rw [formula_coord φ g U V formula, formula_coord φ g U V formula, star_mul', star_mul',
        star_mul']
      have gw := star_mul_self_of_mul_self_eq_one (g_sq (φ.symm (p', x')))
      have vv := Vu x₀ x'
      rw [hc]
      linear_combination (g (φ.symm (p, x₀)) * star (g (φ.symm (q, x₀))) * U p p' *
        star (U q p')) * (V x₀ x' * star (V x₀ x')) * gw +
        (g (φ.symm (p, x₀)) * star (g (φ.symm (q, x₀))) * U p p' * star (U q p')) * vv
    simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hHpq
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hHpq
    have cβ : (Fintype.card β : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩).ne'
    have cne : c ≠ 0 := by
      intro h0
      have g1 := star_mul_self_of_mul_self_eq_one (g_sq (φ.symm (p, x₀)))
      have g2 := star_mul_self_of_mul_self_eq_one (g_sq (φ.symm (q, x₀)))
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h, mul_zero] at g1; exact zero_ne_one g1
      · rw [star_eq_zero] at h; rw [h, mul_zero] at g2; exact zero_ne_one g2
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hHpq).resolve_left cβ)).resolve_left cne)
  have entry (p p' : α) : U p p' ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    exact ⟨by rw [mul_comm]; exact Uu p p', Uu p p'⟩
  have hmul : U * Uᴴ = (Fintype.card α : ℂ) • (1 : Matrix α α ℂ) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [Uu, ite_true]
      simp
    · rw [orth hpq]
      simp [hpq]
  rcases isEmpty_or_nonempty α with h | h
  · refine ⟨entry, hmul, ?_⟩
    ext p
    exact h.elim p
  · exact IsHadamard.of_mul_conjTranspose entry hmul
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

include formula g_sq in
theorem symm_of_formula (symm : ∀ y y', H y y' = H y' y) (V_diag : ∀ x, V x x = 1) (x : β)
    (p p' : α) : U p p' = U p' p := by
  have h1 := formula_coord φ g U V formula p p' x x
  have h2 := formula_coord φ g U V formula p' p x x
  rw [symm, h2, V_diag] at h1
  have u : g (φ.symm (p, x)) * g (φ.symm (p', x)) ≠ 0 := by
    intro h0
    have := g_sq (φ.symm (p, x))
    have := g_sq (φ.symm (p', x))
    rcases mul_eq_zero.mp h0 with h | h <;> simp_all
  apply mul_left_cancel₀ u
  linear_combination -h1

end Factor

section Split

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The split, first assertion** (Lemma 33.6), for every symmetric Hadamard
matrix `H` with unit diagonal: the coordinates `y ↦ ([y]_X, [y]_{ann X})` are a
bijection, and `H(y, y') = γ(y) γ(y') U₁([y]_X, [y']_X) U₂([y]_{ann X}, [y']_{ann X})`
with signs `γ = ±1` and symmetric Hadamard matrices `U₁`, `U₂` with unit
diagonal of the orders `e = |ann X|` and `f = |X|`, whose entries are roots of
unity when those of `H` are. -/
theorem split_of_partition {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (symm : ∀ a b, H a b = H b a)
    (diag : ∀ a, H a a = 1) {F : Setoid ι} {f e : ℕ}
    (wF : ClassAverageWidth F f) (wD : ClassAverageWidth (hadamardColumnDual H hH F) e)
    (size : f * e = Fintype.card ι)
    (dd : hadamardColumnDual H hH (hadamardColumnDual H hH F) = F)
    (meet : F ⊓ hadamardColumnDual H hH F = ⊥) (two_f : 2 ≤ f) (two_e : 2 ≤ e) :
    Function.Bijective (fun y => (Quotient.mk F y, Quotient.mk (hadamardColumnDual H hH F) y)) ∧
    ∃ (U₁ : Matrix (Quotient F) (Quotient F) ℂ)
      (U₂ : Matrix (Quotient (hadamardColumnDual H hH F)) (Quotient (hadamardColumnDual H hH F)) ℂ)
      (γ : ι → ℂ),
      U₁.IsHadamard ∧ (∀ b b', U₁ b b' = U₁ b' b) ∧ (∀ b, U₁ b b = 1) ∧
        Fintype.card (Quotient F) = e ∧
      U₂.IsHadamard ∧ (∀ k k', U₂ k k' = U₂ k' k) ∧ (∀ k, U₂ k k = 1) ∧
        Fintype.card (Quotient (hadamardColumnDual H hH F)) = f ∧
      (∀ y, γ y = 1 ∨ γ y = -1) ∧
      (∀ y y', H y y' = γ y * γ y' * U₁ (Quotient.mk F y) (Quotient.mk F y') *
        U₂ (Quotient.mk _ y) (Quotient.mk _ y')) ∧
      (EntriesRootOfUnity H → EntriesRootOfUnity U₁ ∧ EntriesRootOfUnity U₂) := by
  set D := hadamardColumnDual H hH F with hDdef
  have cα : Fintype.card (Quotient F) = e := by
    have h1 := card_quotient_mul wF
    rw [← size, mul_comm f e] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have cβ : Fintype.card (Quotient D) = f := by
    have h1 := card_quotient_mul wD
    rw [← size] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have base : ι := by
    have : 0 < Fintype.card ι := by rw [← size]; positivity
    exact Classical.choice (Fintype.card_pos_iff.mp this)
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
    fun u v => H (φ.symm u) (φ.symm v)
  have unit : ∀ i j, H i j * star (H i j) = 1 := fun i j =>
    Unitary.mul_star_self_of_mem (hH.apply_mem i j)
  have ne : ∀ u v, A u v ≠ 0 := fun u v h => by
    have := unit (φ.symm u) (φ.symm v); simp only [A] at h; rw [h, zero_mul] at this
    exact zero_ne_one this
  have sym : ∀ u v, A u v = A v u := fun u v => symm _ _
  have one : ∀ u, A u u = 1 := fun u => diag _
  have ratio : ∀ {Y : Setoid ι} {y y' a b : ι}, (hadamardColumnDual H hH Y).r y y' →
      Y a b → H a y' / H a y = H b y' / H b y := by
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
    have hyy : (hadamardColumnDual H hH D) (φ.symm (p, x)) (φ.symm (p, x')) := by
      rw [dd]; apply Quotient.exact; rw [coordF, coordF]
    have hrows : D (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordD, coordD, hab]
    exact ratio hyy hrows
  let p₀ := (φ base).1
  let x₀ := (φ base).2
  let g : ι → ℂ := fun y => splitGauge A p₀ x₀ (φ y)
  let U₁ : Matrix (Quotient F) (Quotient F) ℂ := fun p p' => A (p, x₀) (p', x₀)
  let U₂ : Matrix (Quotient D) (Quotient D) ℂ := fun x x' => A (p₀, x) (p₀, x')
  have formula : ∀ y y', H y y' = g y * g y' * U₁ (φ y).1 (φ y').1 * U₂ (φ y).2 (φ y').2 := by
    intro y y'
    have := split_formula A ne sym one R1 R2 p₀ x₀ (φ y).1 (φ y').1 (φ y).2 (φ y').2
    simpa [A] using this
  have g_sq : ∀ y, g y * g y = 1 := fun y => splitGauge_sq A ne sym one R1 R2 p₀ x₀ (φ y)
  have d1 : ∀ p, U₁ p p = 1 := fun p => one _
  have d2 : ∀ x, U₂ x x = 1 := fun x => one _
  have formula' : ∀ y y', H y y' = g y * g y' * U₂ ((φ.trans (Equiv.prodComm _ _)) y).1
      ((φ.trans (Equiv.prodComm _ _)) y').1 * U₁ ((φ.trans (Equiv.prodComm _ _)) y).2
      ((φ.trans (Equiv.prodComm _ _)) y').2 := by
    intro y y'
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [formula y y']
    ring
  refine ⟨bij, U₁, U₂, g, isHadamard_of_formula hH φ g U₁ U₂ formula g_sq d1 d2 x₀,
    symm_of_formula φ g U₁ U₂ formula g_sq symm d2 x₀, d1, cα,
    isHadamard_of_formula hH _ g U₂ U₁ formula' g_sq d2 d1 p₀,
    symm_of_formula _ g U₂ U₁ formula' g_sq symm d1 p₀, d2, cβ, fun y => ?_, formula, ?_⟩
  · have h := g_sq y
    have : (g y - 1) * (g y + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · intro hroot
    refine ⟨fun p p' => ?_, fun x x' => ?_⟩
    · have e := formula_coord φ g U₁ U₂ formula p p' x₀ x₀
      rw [d2, mul_one] at e
      exact rootOfUnity_of_eq_signs_mul (g_sq _) (g_sq _) (hroot _ _) e
    · have e := formula_coord _ g U₂ U₁ formula' x x' p₀ p₀
      rw [d1, mul_one] at e
      exact rootOfUnity_of_eq_signs_mul (g_sq _) (g_sq _) (hroot _ _) e

end Split

/-- **Lemma 33.6** (split). The first assertion holds for every symmetric
Hadamard matrix with unit diagonal and every partition as in the lemma
(`split_of_partition`). For the second: at a level whose matrix is a factor of
the Hadamard factor, if the indicators of `X` and `ann(X)` are insertable, the
split has the coordinates of the first assertion (equality of the first
coordinate is `X`, of the second `ann(X)`), its matrices are symmetric Hadamard
matrices of orders `e` and `f`, and the indicators of equality of the first and
of the second coordinate are insertable (`SplitData.avFst`, `SplitData.avSnd`). -/
theorem lemma_33_6 :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard),
      (∀ a b, H a b = H b a) → (∀ a, H a a = 1) → ∀ {F : Setoid ι} {f e : ℕ},
      ClassAverageWidth F f → ClassAverageWidth (hadamardColumnDual H hH F) e →
      f * e = Fintype.card ι →
      hadamardColumnDual H hH (hadamardColumnDual H hH F) = F →
      F ⊓ hadamardColumnDual H hH F = ⊥ → 2 ≤ f → 2 ≤ e →
      Function.Bijective (fun y => (Quotient.mk F y, Quotient.mk (hadamardColumnDual H hH F) y)) ∧
      ∃ (U₁ : Matrix (Quotient F) (Quotient F) ℂ)
        (U₂ : Matrix (Quotient (hadamardColumnDual H hH F))
          (Quotient (hadamardColumnDual H hH F)) ℂ) (γ : ι → ℂ),
        U₁.IsHadamard ∧ (∀ b b', U₁ b b' = U₁ b' b) ∧ (∀ b, U₁ b b = 1) ∧
          Fintype.card (Quotient F) = e ∧
        U₂.IsHadamard ∧ (∀ k k', U₂ k k' = U₂ k' k) ∧ (∀ k, U₂ k k = 1) ∧
          Fintype.card (Quotient (hadamardColumnDual H hH F)) = f ∧
        (∀ y, γ y = 1 ∨ γ y = -1) ∧
        (∀ y y', H y y' = γ y * γ y' * U₁ (Quotient.mk F y) (Quotient.mk F y') *
          U₂ (Quotient.mk _ y) (Quotient.mk _ y')) ∧
        (EntriesRootOfUnity H → EntriesRootOfUnity U₁ ∧ EntriesRootOfUnity U₂)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι) {F : Setoid ι} {f e : ℕ},
      ClassAverageWidth F f → ClassAverageWidth (hadamardColumnDual Lv.H Lv.hadamard F) e →
      Lv.Av (indicator F) → Lv.Av (indicator (hadamardColumnDual Lv.H Lv.hadamard F)) →
      f * e = Fintype.card ι →
      hadamardColumnDual Lv.H Lv.hadamard (hadamardColumnDual Lv.H Lv.hadamard F) = F →
      F ⊓ hadamardColumnDual Lv.H Lv.hadamard F = ⊥ → 2 ≤ f → 2 ≤ e → ι →
      ∃ S : SplitData Lv,
        (∀ y y', (S.φ y).1 = (S.φ y').1 ↔ F.r y y') ∧
        (∀ y y', (S.φ y).2 = (S.φ y').2 ↔ (hadamardColumnDual Lv.H Lv.hadamard F).r y y') ∧
        S.U.IsHadamard ∧ (∀ p p', S.U p p' = S.U p' p) ∧
        S.V.IsHadamard ∧ (∀ x x', S.V x x' = S.V x' x) ∧
        Fintype.card S.α = e ∧ Fintype.card S.β = f ∧
        Lv.Av (indicator (Setoid.ker fun y => (S.φ y).1)) ∧
        Lv.Av (indicator (Setoid.ker fun y => (S.φ y).2))) := by
  refine ⟨fun hH symm diag => split_of_partition hH symm diag, ?_⟩
  intro ι _ _ Lv F f e wF wD avF avD size dd meet two_f two_e base
  obtain ⟨S, h1, h2, hU, sU, hV, sV, cα, cβ⟩ :=
    exists_splitData_parts Lv wF wD avF avD size dd meet two_f two_e base
  exact ⟨S, h1, h2, hU, sU, hV, sV, cα, cβ, S.avFst, S.avSnd⟩

end SymPlGH.Paper.SplitPrinted
