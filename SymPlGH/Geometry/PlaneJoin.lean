module

public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import SymPlGH.Source.GeneratedComponentEulerSurgery
public import SymPlGH.Source.Permutation.PermutationSwapOrbit
public import SymPlGH.Source.GeneratedComponentSum
public import SymPlGH.Source.FinitePairing

/-!
# The three moves of a plane map as successor swaps

For a two-permutation map `S` (`left` the vertex rotation `σ`, `right` the
fixed-point-free involutive edge pairing `α`, faces the cycles of `σ α`),
`join S p q` exchanges the successors of the darts `p` and `q`:
`σ' p = σ q`, `σ' q = σ p`. It keeps the Euler measure zero

* across two components (`join_plane_of_not_connected`): a pendant or a new
  component glued at a corner, move (M1) of Lemma 29.4;
* between two vertices of one component whose corners after `p` and `q`
  lie on one face (`join_plane_of_sameFace`): move (M2);
* at two darts of one vertex (`join_plane_of_sameVertex`): the split (M3).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Join

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem

variable {α : Type} [Fintype α] [DecidableEq α] (S : PermutationSystem α)

/-- Exchange the successors of `p` and `q`. -/
def join (p q : α) : PermutationSystem α := S.swapLeft (S.left p) (S.left q)

/-- The left permutation of a join swaps the two left images. -/
@[simp] theorem join_left (p q : α) : (join S p q).left = Equiv.swap (S.left p) (S.left q) * S.left :=
  rfl

/-- Joining keeps the right permutation. -/
@[simp] theorem join_right (p q : α) : (join S p q).right = S.right := rfl

/-- The face permutation after joining `p` and `q` is the old face permutation preceded by the swap
    of `left p` and `left q`. -/
theorem join_face (p q : α) :
    (join S p q).left * (join S p q).right = Equiv.swap (S.left p) (S.left q) * (S.left * S.right) := by
  simp [mul_assoc]

/-- The planar Euler measure is the Euler potential plus half the number of darts. -/
theorem measure_eq_potential (T : PermutationSystem α) :
    T.planarEulerMeasure = T.eulerPotential + (Fintype.card α / 2 : ℕ) := rfl

/-- If `p` and `q` are not on the same left cycle, neither are their left successors. -/
theorem not_sameCycle_succ {p q : α} (h : ¬ S.left.SameCycle p q) :
    ¬ S.left.SameCycle (S.left p) (S.left q) := fun h' =>
  h (((Equiv.Perm.SameCycle.refl _ p).apply_right).trans
    (h'.trans ((Equiv.Perm.SameCycle.refl _ q).apply_right).symm))

/-- **(M2)**: corners of one face at two vertices of one component. -/
theorem join_plane_of_sameFace (plane : S.planarEulerMeasure = 0) {p q : α}
    (hsep : ¬ S.left.SameCycle p q) (hface : (S.left * S.right).SameCycle (S.left p) (S.left q)) :
    (join S p q).planarEulerMeasure = 0 := by
  have hnext := not_sameCycle_succ S hsep
  have hne : S.left p ≠ S.left q := fun h => hnext (h ▸ Equiv.Perm.SameCycle.refl _ _)
  have hv := orbitCount_swap_mul_of_not_sameCycle hnext
  have hf := orbitCount_swap_mul_of_sameCycle hne hface
  have hold : S.Connected (S.left p) (S.left q) := S.connected_of_mul_sameCycle hface
  have hnew : (join S p q).Connected (S.left p) (S.left q) :=
    (join S p q).connected_of_left_sameCycle (sameCycle_swap_mul_of_not_sameCycle hnext)
  have hc := S.componentCount_swapLeft_eq_of_connected hold hnew
  rw [measure_eq_potential] at plane ⊢
  unfold eulerPotential at plane ⊢
  change 2 * ((join S p q).componentCount : ℤ) - (orbitCount (Equiv.swap (S.left p) (S.left q) * S.left) : ℤ) -
    (orbitCount ((join S p q).left * (join S p q).right) : ℤ) + _ = 0
  rw [join_face]
  change 2 * ((S.swapLeft (S.left p) (S.left q)).componentCount : ℤ) - _ - _ + _ = 0
  rw [hc]
  push_cast at hv hf plane ⊢
  omega

/-- **(M1)**: two corners in different components. -/
theorem join_plane_of_not_connected (plane : S.planarEulerMeasure = 0) {p q : α}
    (hsep : ¬ S.Connected (S.left p) (S.left q)) :
    (join S p q).planarEulerMeasure = 0 := by
  have hnext : ¬ S.left.SameCycle (S.left p) (S.left q) := fun h =>
    hsep (S.connected_of_left_sameCycle h)
  have hnextF : ¬ (S.left * S.right).SameCycle (S.left p) (S.left q) := fun h =>
    hsep (S.connected_of_mul_sameCycle h)
  have hv := orbitCount_swap_mul_of_not_sameCycle hnext
  have hf := orbitCount_swap_mul_of_not_sameCycle hnextF
  have hc := S.componentCount_swapLeft_add_one_of_not_connected hsep
  rw [measure_eq_potential] at plane ⊢
  unfold eulerPotential at plane ⊢
  change 2 * ((join S p q).componentCount : ℤ) - (orbitCount (Equiv.swap (S.left p) (S.left q) * S.left) : ℤ) -
    (orbitCount ((join S p q).left * (join S p q).right) : ℤ) + _ = 0
  rw [join_face]
  change 2 * ((S.swapLeft (S.left p) (S.left q)).componentCount : ℤ) - _ - _ + _ = 0
  push_cast at hv hf hc plane ⊢
  omega

/-- **(M3)**: two darts of one vertex (the vertex is split). -/
theorem join_plane_of_sameVertex (hinv : Function.Involutive S.right)
    (hfix : ∀ x, S.right x ≠ x) (plane : S.planarEulerMeasure = 0) {p q : α}
    (hsame : S.left.SameCycle p q) : (join S p q).planarEulerMeasure = 0 := by
  have hnext : S.left.SameCycle (S.left p) (S.left q) :=
    (((Equiv.Perm.SameCycle.refl _ p).apply_right).symm.trans hsame).trans
      ((Equiv.Perm.SameCycle.refl _ q).apply_right)
  have hle := S.eulerPotential_swapLeft_le_of_left_sameCycle hnext
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have hnn := (join S p q).planarEulerMeasure_nonnegative hinv hfix
  rw [measure_eq_potential] at plane hnn ⊢
  change (S.swapLeft (S.left p) (S.left q)).eulerPotential + _ = 0
  change 0 ≤ (S.swapLeft (S.left p) (S.left q)).eulerPotential + _ at hnn
  omega

/-! ### Reading the moves -/

/-- Joining `p` and `q` exchanges their left successors and keeps the others. -/
theorem join_left_apply (p q z : α) :
    (join S p q).left z = if z = p then S.left q else if z = q then S.left p else S.left z := by
  simp only [join_left, Equiv.Perm.mul_apply]
  by_cases hp : z = p
  · subst hp; simp
  · by_cases hq : z = q
    · subst hq; simp [hp]
    · simp only [hp, hq, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hp (S.left.injective h)
      · exact fun h => hq (S.left.injective h)

/-- After joining, the left successor of `p` is the old left successor of `q`. -/
theorem join_left_apply_p (p q : α) : (join S p q).left p = S.left q := by
  rw [join_left_apply]; simp

/-- After joining, the left successor of `q` is the old left successor of `p`. -/
theorem join_left_apply_q (p q : α) : (join S p q).left q = S.left p := by
  rw [join_left_apply]
  by_cases h : q = p
  · subst h; simp
  · simp [h]

/-- Joining `p` and `q` keeps the left successor of every other dart. -/
theorem join_left_apply_ne {p q z : α} (hp : z ≠ p) (hq : z ≠ q) : (join S p q).left z = S.left z := by
  rw [join_left_apply]; simp [hp, hq]

/-- An edge whose two darts are fixed by the rotation is a component by
itself. -/
theorem connected_isolated {e₁ e₂ : α} (h₁ : S.left e₁ = e₁) (h₂ : S.left e₂ = e₂)
    (r₁ : S.right e₁ = e₂) (r₂ : S.right e₂ = e₁) {u : α} (hu : S.Connected e₁ u) :
    u = e₁ ∨ u = e₂ := by
  have closed : ∀ x y, S.Step x y → ((x = e₁ ∨ x = e₂) ↔ (y = e₁ ∨ y = e₂)) := by
    intro x y hxy
    have sinv : ∀ z, S.left z = e₁ → z = e₁ := fun z hz => S.left.injective (hz.trans h₁.symm)
    have sinv₂ : ∀ z, S.left z = e₂ → z = e₂ := fun z hz => S.left.injective (hz.trans h₂.symm)
    have rinv : ∀ z, S.right z = e₁ → z = e₂ := fun z hz => S.right.injective (hz.trans r₂.symm)
    have rinv₂ : ∀ z, S.right z = e₂ → z = e₁ := fun z hz => S.right.injective (hz.trans r₁.symm)
    rcases hxy with h | h <;> change _ = y at h <;> subst h <;> constructor
    · rintro (rfl | rfl)
      · exact Or.inl h₁
      · exact Or.inr h₂
    · rintro (h | h)
      · exact Or.inl (sinv _ h)
      · exact Or.inr (sinv₂ _ h)
    · rintro (rfl | rfl)
      · exact Or.inr r₁
      · exact Or.inl r₂
    · rintro (h | h)
      · exact Or.inr (rinv _ h)
      · exact Or.inl (rinv₂ _ h)
  have key : ∀ x y, S.Connected x y → ((x = e₁ ∨ x = e₂) ↔ (y = e₁ ∨ y = e₂)) := by
    intro x y h
    induction h with
    | rel x y h => exact closed x y h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key _ _ hu).mp (Or.inl rfl)

/-- Gluing an isolated edge at a corner (the new dart `e₁` just after
`p`) keeps the measure zero. -/
theorem join_plane_isolated (plane : S.planarEulerMeasure = 0) {p e₁ e₂ : α}
    (h₁ : S.left e₁ = e₁) (h₂ : S.left e₂ = e₂) (r₁ : S.right e₁ = e₂) (r₂ : S.right e₂ = e₁)
    (hp : S.left p ≠ e₁) (hp₂ : S.left p ≠ e₂) :
    (join S p e₁).planarEulerMeasure = 0 := by
  apply join_plane_of_not_connected S plane
  intro h
  rw [h₁] at h
  rcases connected_isolated S h₁ h₂ r₁ r₂ (Relation.EqvGen.symm _ _ h) with h' | h'
  · exact hp h'
  · exact hp₂ h'

/-! ### Faces under a merge and under removing one dart -/

omit [Fintype α] in
/-- Removing the dart `a` from its cycle (`swap (φ a) a * φ` fixes `a` and
sends the predecessor of `a` to `φ a`) keeps every other cycle relation. -/
theorem sameCycle_remove [Finite α] (φ : Equiv.Perm α) (a : α) {p q : α} (hp : p ≠ a) (hq : q ≠ a)
    (h : φ.SameCycle p q) : (Equiv.swap (φ a) a * φ).SameCycle p q := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  clear h
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rcases n with _ | n
    · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hn
      rw [hn]
    · rw [pow_succ, Equiv.Perm.mul_apply] at hn
      by_cases h1 : φ p = a
      · rcases n with _ | n
        · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hn
          exact absurd (hn ▸ h1) hq
        · rw [pow_succ, Equiv.Perm.mul_apply, h1] at hn
          have step : (Equiv.swap (φ a) a * φ) p = φ a := by
            simp [Equiv.Perm.mul_apply, h1]
          have hne : φ a ≠ a := fun h => hp (φ.injective (h1.trans h.symm))
          have := ih n (by omega) hne hn
          exact (step ▸ (Equiv.Perm.SameCycle.refl _ p).apply_right).trans this
      · have step : (Equiv.swap (φ a) a * φ) p = φ p := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne _ h1]
          exact fun h => hp (φ.injective h)
        have := ih n (by omega) h1 hn
        exact (step ▸ (Equiv.Perm.SameCycle.refl _ p).apply_right).trans this

omit [Fintype α] in
/-- Exchanging the images of two points on different cycles merges the two
cycles and keeps every cycle relation. -/
theorem sameCycle_merge [Finite α] (φ : Equiv.Perm α) {u v : α} (huv : ¬ φ.SameCycle u v)
    {x y : α} (h : φ.SameCycle x y) : (Equiv.swap u v * φ).SameCycle x y := by
  set ψ := Equiv.swap u v * φ with hψ
  have hb : ψ (φ⁻¹ v) = u := by simp [hψ, Equiv.Perm.mul_apply]
  have hstart : ψ.SameCycle (φ⁻¹ v) u := hb ▸ (Equiv.Perm.SameCycle.refl ψ (φ⁻¹ v)).apply_right
  have P : ∀ k : ℕ, ψ.SameCycle ((φ⁻¹ ^ k) (φ⁻¹ v)) u := by
    intro k
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      set w := (φ⁻¹ ^ k) (φ⁻¹ v) with hw
      have hz : (φ⁻¹ ^ (k + 1)) (φ⁻¹ v) = φ⁻¹ w := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hz]
      by_cases hzb : φ⁻¹ w = φ⁻¹ v
      · rw [hzb]; exact hstart
      · have hwv : w ≠ v := fun e => hzb (by rw [e])
        have hvw : φ.SameCycle v w := Equiv.Perm.sameCycle_inv.mp
          (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl φ⁻¹ v).apply_right)
        have hwu : w ≠ u := fun e => huv (e ▸ hvw).symm
        have step : ψ (φ⁻¹ w) = w := by
          have e : φ (φ⁻¹ w) = w := by simp
          rw [hψ, Equiv.Perm.mul_apply, e, Equiv.swap_apply_of_ne_of_ne hwu hwv]
        exact (step ▸ (Equiv.Perm.SameCycle.refl ψ (φ⁻¹ w)).apply_right).trans ih
  have key : ψ.SameCycle v u := by
    obtain ⟨k, hk⟩ := ((Equiv.Perm.SameCycle.refl φ⁻¹ v).apply_right).symm.exists_nat_pow_eq
    exact hk ▸ P k
  have edge : ∀ z, ψ.SameCycle z (φ z) := by
    intro z
    have hz := (Equiv.Perm.SameCycle.refl ψ z).apply_right
    by_cases hu : φ z = u
    · rw [hψ, Equiv.Perm.mul_apply, hu, Equiv.swap_apply_left] at hz
      rw [hu]; exact hz.trans key
    · by_cases hv : φ z = v
      · rw [hψ, Equiv.Perm.mul_apply, hv, Equiv.swap_apply_right] at hz
        rw [hv]; exact hz.trans key.symm
      · rwa [hψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu hv] at hz
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (edge _)

/-! ### Isolated edges and disjoint sums -/

/-- `|ι|` isolated edges: every dart is a vertex of degree one. -/
def isoEdges (ι : Type) : PermutationSystem (ι × Bool) where
  left := 1
  right := Equiv.prodCongr (Equiv.refl ι) (Equiv.swap false true)

/-- The right permutation of the isolated edges flips the end of each dart. -/
theorem isoEdges_right_apply {ι : Type} (x : ι × Bool) : (isoEdges ι).right x = (x.1, !x.2) := by
  rcases x with ⟨i, b⟩
  cases b <;> rfl

/-- Darts of the isolated edges are in the same cycle exactly when they belong to the same edge. -/
theorem isoEdges_fst_iff {ι : Type} [Fintype ι] [DecidableEq ι] (x y : ι × Bool) :
    (isoEdges ι).right.SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, isoEdges_right_apply, ih]
  · intro h
    rcases x with ⟨i, b⟩
    rcases y with ⟨i', b'⟩
    simp only at h
    subst h
    by_cases hb : b = b'
    · subst hb; exact Equiv.Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      simp only [zpow_one, isoEdges_right_apply, Prod.mk.injEq, true_and]
      cases b <;> cases b' <;> simp_all

/-- Darts of the isolated edges are connected exactly when they belong to the same edge. -/
theorem isoEdges_connected_iff {ι : Type} [Fintype ι] [DecidableEq ι] (x y : ι × Bool) :
    (isoEdges ι).Connected x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with h | h <;> change _ = b at h <;> subst h
      · rfl
      · rw [isoEdges_right_apply]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    exact (isoEdges ι).connected_of_mul_sameCycle (by
      have : (isoEdges ι).left * (isoEdges ι).right = (isoEdges ι).right := one_mul _
      rw [this]; exact (isoEdges_fst_iff x y).mpr h)

/-- The quotient by edges has one class per edge. -/
theorem card_quotient_fst {ι : Type} [Fintype ι] (s : Setoid (ι × Bool))
    (h : ∀ x y, s x y ↔ x.1 = y.1) : Nat.card (Quotient s) = Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift Prod.fst fun x y hxy => (h x y).mp hxy) ⟨?_, ?_⟩
  · intro p q hpq
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact Quotient.sound ((h _ _).mpr hpq)
  · intro i
    exact ⟨Quotient.mk _ (i, true), rfl⟩

/-- The isolated edges have Euler measure zero. -/
theorem isoEdges_measure (ι : Type) [Fintype ι] [DecidableEq ι] :
    (isoEdges ι).planarEulerMeasure = 0 := by
  have hc : (isoEdges ι).componentCount = Fintype.card ι :=
    card_quotient_fst _ (isoEdges_connected_iff)
  have hf : orbitCount ((isoEdges ι).left * (isoEdges ι).right) = Fintype.card ι := by
    have : (isoEdges ι).left * (isoEdges ι).right = (isoEdges ι).right := one_mul _
    rw [this, ← card_orbitQuotient]
    exact card_quotient_fst _ (isoEdges_fst_iff)
  have hv : orbitCount (isoEdges ι).left = 2 * Fintype.card ι := by
    change orbitCount (1 : Equiv.Perm (ι × Bool)) = _
    rw [orbitCount_one, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hhalf : Fintype.card (ι × Bool) / 2 = Fintype.card ι := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  rw [measure_eq_potential]
  unfold eulerPotential
  rw [hc, hv, hf, hhalf]
  push_cast
  ring

/-- Disjoint sums add the measure. -/
theorem measure_sum {β : Type} [Fintype β] [DecidableEq β] (T : PermutationSystem β)
    (hS : Even (Fintype.card α)) (hT : Even (Fintype.card β)) :
    (S.sum T).planarEulerMeasure = S.planarEulerMeasure + T.planarEulerMeasure := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  have h1 : Fintype.card (α ⊕ β) / 2 = Fintype.card α / 2 + Fintype.card β / 2 := by
    rw [Fintype.card_sum]; omega
  rw [measure_eq_potential, measure_eq_potential, measure_eq_potential, eulerPotential_sum, h1]
  push_cast
  ring

/-- **Adding isolated edges** keeps a plane map plane. -/
theorem sum_isoEdges_plane (ι : Type) [Fintype ι] [DecidableEq ι] (plane : S.planarEulerMeasure = 0)
    (hinv : Function.Involutive S.right) (hfix : ∀ x, S.right x ≠ x) :
    (S.sum (isoEdges ι)).planarEulerMeasure = 0 := by
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  rw [measure_sum S _ (FinitePairing.even_card_of_involutive_fixedPointFree _ hinv hfix)
    ⟨Fintype.card ι, by rw [Fintype.card_prod, Fintype.card_bool]; ring⟩, plane,
    isoEdges_measure, add_zero]

end SymPlGH.Join
