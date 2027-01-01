module

public import SymPlGH.Hardness.Sorted.ThreadFace

/-!
# Thread: the apex over four corners of one face

Theorem 29.2 and Section 2, in the convention
`φ = σ α`. Four corners `σ x₀, …, σ x₃` in this cyclic order on one face
(`Cyc4`) carry an apex: the edges `{e_i, g_i}` are glued with `g_i` just
after `x_i`, and the apex darts are merged into one vertex with the rotation
`e₀ → e₃ → e₂ → e₁`. Every merge joins two corners of one face, so the map
stays plane.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.ThreadApex

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadFace

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The apex dart `e_i`. -/
abbrev ed (i : Fin 4) : α ⊕ (Fin 4 × Bool) := .inr (i, true)
/-- The dart `g_i` at the corner of `x_i`. -/
abbrev gd (i : Fin 4) : α ⊕ (Fin 4 × Bool) := .inr (i, false)

/-- The four pendant edges glued at the corners. -/
def pend (S : PermutationSystem α) (x : Fin 4 → α) : PermutationSystem (α ⊕ (Fin 4 × Bool)) :=
  join (join (join (join (S.sum (isoEdges (Fin 4))) (.inl (x 0)) (gd 0)) (.inl (x 1)) (gd 1))
    (.inl (x 2)) (gd 2)) (.inl (x 3)) (gd 3)

/-- **The map with the apex**: the apex darts merged in the rotation
`e₀ → e₃ → e₂ → e₁`. -/
def apexMap (S : PermutationSystem α) (x : Fin 4 → α) : PermutationSystem (α ⊕ (Fin 4 × Bool)) :=
  join (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (ed 2) (ed 1)

variable {S : PermutationSystem α} {x : Fin 4 → α}

/-- The sum system rotates old darts as before. -/
theorem sum_left_inl (z : α) : (S.sum (isoEdges (Fin 4))).left (.inl z) = .inl (S.left z) := rfl
/-- The sum system fixes the new darts under rotation. -/
theorem sum_left_inr (z : Fin 4 × Bool) : (S.sum (isoEdges (Fin 4))).left (.inr z) = .inr z := rfl
/-- The sum system pairs old darts as before. -/
theorem sum_right_inl (z : α) : (S.sum (isoEdges (Fin 4))).right (.inl z) = .inl (S.right z) := rfl
/-- The edge pairing of the apex system flips the side of a new dart. -/
theorem sum_right_inr (i : Fin 4) (b : Bool) :
    (S.sum (isoEdges (Fin 4))).right (.inr (i, b)) = .inr (i, !b) := by
  change Sum.inr ((isoEdges (Fin 4)).right (i, b)) = _
  rw [isoEdges_right_apply]

/-- The pendant system has the edge pairing of the sum system. -/
theorem pend_right : (pend S x).right = (S.sum (isoEdges (Fin 4))).right := rfl

/-- The pendant system fixes the apex edge darts under rotation. -/
theorem pend_left_e (i : Fin 4) : (pend S x).left (ed i) = ed i := by
  simp [pend, join_left_apply, -join_left, sum_left_inl, sum_left_inr]

/-- The pendant system rotates the `i`-th pendant dart to the old successor of the `i`-th corner. -/
theorem pend_left_g (hx : Function.Injective x) (i : Fin 4) :
    (pend S x).left (gd i) = .inl (S.left (x i)) := by
  have h01 := hx.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 := hx.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h03 := hx.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h12 := hx.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h13 := hx.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h23 := hx.ne (show (2 : Fin 4) ≠ 3 by decide)
  fin_cases i <;>
    simp [pend, join_left_apply, -join_left, sum_left_inl, sum_left_inr, h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]

/-- The pendant system rotates the `i`-th corner to the `i`-th pendant dart. -/
theorem pend_left_x (hx : Function.Injective x) (i : Fin 4) :
    (pend S x).left (.inl (x i)) = gd i := by
  have h01 := hx.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 := hx.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h03 := hx.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h12 := hx.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h13 := hx.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h23 := hx.ne (show (2 : Fin 4) ≠ 3 by decide)
  fin_cases i <;>
    simp [pend, join_left_apply, -join_left, sum_left_inl, sum_left_inr, h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]

/-- The pendant system keeps the rotation at old darts other than the corners. -/
theorem pend_left_inl {y : α} (hy : ∀ i, x i ≠ y) : (pend S x).left (.inl y) = .inl (S.left y) := by
  have := hy 0; have := hy 1; have := hy 2; have := hy 3
  simp [pend, join_left_apply, -join_left, sum_left_inl, sum_left_inr, Ne.symm (hy 0), Ne.symm (hy 1),
    Ne.symm (hy 2), Ne.symm (hy 3)]

/-- Adding pendants at distinct corners of a plane map keeps it plane. -/
theorem pend_plane (plane : S.planarEulerMeasure = 0) (hinv : Function.Involutive S.right)
    (hfix : ∀ z, S.right z ≠ z) (hx : Function.Injective x) : (pend S x).planarEulerMeasure = 0 := by
  have p0 := sum_isoEdges_plane S (Fin 4) plane hinv hfix
  have h01 := hx.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 := hx.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h03 := hx.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h12 := hx.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h13 := hx.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h23 := hx.ne (show (2 : Fin 4) ≠ 3 by decide)
  unfold pend
  refine join_plane_isolated _ (join_plane_isolated _ (join_plane_isolated _
    (join_plane_isolated _ p0 (e₂ := ed 0) ?_ ?_ ?_ ?_ ?_ ?_) (e₂ := ed 1) ?_ ?_ ?_ ?_ ?_ ?_)
    (e₂ := ed 2) ?_ ?_ ?_ ?_ ?_ ?_) (e₂ := ed 3) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [join_left_apply, -join_left, sum_left_inl, sum_left_inr, sum_right_inr, h01, h02, h03, h12,
      h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]

/-! ### The faces of the pendant map -/

/-- The face permutation of the pendant system agrees with the old one away from the corners. -/
theorem phiP_inl {z : α} (hz : ∀ i, x i ≠ S.right z) :
    phi (pend S x) (.inl z) = .inl (phi S z) := by
  simp only [phi, Equiv.Perm.mul_apply, pend_right, sum_right_inl]
  exact pend_left_inl hz

/-- The face permutation of the pendant system sends the partner of the `i`-th corner to the `i`-th
    pendant dart. -/
theorem phiP_ax (hinv : Function.Involutive S.right) (hx : Function.Injective x) (i : Fin 4) :
    phi (pend S x) (.inl (S.right (x i))) = gd i := by
  simp only [phi, Equiv.Perm.mul_apply, pend_right, sum_right_inl]
  rw [hinv]
  exact pend_left_x hx i

/-- The face permutation of the pendant system sends the `i`-th pendant dart to the `i`-th apex
    edge dart. -/
theorem phiP_g (i : Fin 4) : phi (pend S x) (gd i) = ed i := by
  simp only [phi, Equiv.Perm.mul_apply, pend_right, sum_right_inr, Bool.not_false]
  exact pend_left_e i

/-- The face permutation of the pendant system sends the `i`-th apex edge dart to the old successor
    of the `i`-th corner. -/
theorem phiP_e (hx : Function.Injective x) (i : Fin 4) :
    phi (pend S x) (ed i) = .inl (S.left (x i)) := by
  simp only [phi, Equiv.Perm.mul_apply, pend_right, sum_right_inr, Bool.not_true]
  exact pend_left_g hx i

/-- A chain of consecutive same-cycle steps gives a same-cycle pair. -/
theorem sameCycle_chain {γ : Type} {ψ : Equiv.Perm γ} {g : ℕ → γ} {n : ℕ}
    (h : ∀ k < n, ψ.SameCycle (g k) (g (k + 1))) : ψ.SameCycle (g 0) (g n) := by
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih => exact (ih fun k hk => h k (by omega)).trans (h n (by omega))

/-- **The apex is plane** over four corners in cyclic order on one face, with
the rotation `e₀ → e₃ → e₂ → e₁` and `g_i` just after `x_i`. -/
theorem apex_plane (plane : S.planarEulerMeasure = 0) (hinv : Function.Involutive S.right)
    (hfix : ∀ z, S.right z ≠ z) (hc : Cyc4 (phi S) fun i => S.left (x i)) :
    (apexMap S x).planarEulerMeasure = 0 := by
  obtain ⟨n₁, n₂, n₃, h1, h12, h23, e1, e2, e3, hret⟩ := hc
  simp only at e1 e2 e3 hret
  set c0 := S.left (x 0) with hc0
  -- the face path from `c₀` does not repeat up to `n₃`
  have inj : ∀ a b, a < b → b ≤ n₃ → (phi S ^ a) c0 ≠ (phi S ^ b) c0 := by
    intro a b hab hb e
    apply hret (b - a) (by omega) (by omega)
    apply (phi S ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, ← e]
  have hx : Function.Injective x := by
    intro i j hij
    by_contra hne
    have pos : ∀ k : Fin 4, ∃ n ≤ n₃, (phi S ^ n) c0 = S.left (x k) ∧
        (k = 0 → n = 0) ∧ (k = 1 → n = n₁) ∧ (k = 2 → n = n₂) ∧ (k = 3 → n = n₃) := by
      intro k; fin_cases k
      · exact ⟨0, by omega, by simp [hc0], by simp, by simp, by simp, by simp⟩
      · exact ⟨n₁, by omega, e1, by simp, by simp, by simp, by simp⟩
      · exact ⟨n₂, by omega, e2, by simp, by simp, by simp, by simp⟩
      · exact ⟨n₃, le_rfl, e3, by simp, by simp, by simp, by simp⟩
    obtain ⟨a, ha, ea, a0, a1, a2, a3⟩ := pos i
    obtain ⟨b, hb, eb, b0, b1, b2, b3⟩ := pos j
    have hab : a ≠ b := by
      intro e; subst e
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact inj a b h hb (by rw [ea, eb, hij])
    · exact inj b a h ha (by rw [ea, eb, hij])
  -- the step of the face path before `α x_k` reaches `g_k`
  have prevx : ∀ k : Fin 4, ∀ m, 1 ≤ m → (phi S ^ m) c0 = S.left (x k) →
      (phi S ^ (m - 1)) c0 = S.right (x k) := by
    intro k m hm e
    apply (phi S).injective
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, e]
    simp only [phi, Equiv.Perm.mul_apply]
    rw [hinv]
  have avoid : ∀ k (j : Fin 4) (m : ℕ), (phi S ^ m) c0 = S.left (x j) → m ≤ n₃ → k + 1 ≠ m →
      k + 1 ≤ n₃ → S.right ((phi S ^ k) c0) ≠ x j := by
    intro k j m hm hmn hkm hk e
    have : (phi S ^ (k + 1)) c0 = S.left (x j) := by
      rw [pow_succ', Equiv.Perm.mul_apply]; simp only [phi, Equiv.Perm.mul_apply, e]
    rcases Nat.lt_or_gt_of_ne hkm with h | h
    · exact inj (k + 1) m h hmn (this.trans hm.symm)
    · exact inj m (k + 1) h hk (hm.trans this.symm)
  have pP := pend_plane plane hinv hfix hx
  have yax : ∀ (y : α) (i : Fin 4), S.right y = x i → y = S.right (x i) := fun y i e => by
    rw [← e, hinv]
  have φax : ∀ i : Fin 4, phi S (S.right (x i)) = S.left (x i) := fun i => by
    simp only [phi, Equiv.Perm.mul_apply]; rw [hinv]
  -- steps of the face path in the pendant map
  have stepP : ∀ y, (phi (pend S x)).SameCycle (.inl y) (.inl (phi S y)) := by
    intro y
    by_cases hy : ∃ i, S.right y = x i
    · obtain ⟨i, hi⟩ := hy
      have hyi := yax y i hi
      subst hyi
      rw [φax]
      exact ((ThreadMap.sameCycle_of_apply (phiP_ax hinv hx i)).trans (ThreadMap.sameCycle_of_apply (phiP_g i))).trans
        (ThreadMap.sameCycle_of_apply (phiP_e hx i))
    · push Not at hy
      exact ThreadMap.sameCycle_of_apply (phiP_inl fun i e => hy i e.symm)
  have f5 : phi (join (pend S x) (ed 0) (ed 3)) = Equiv.swap (ed 0) (ed 3) * phi (pend S x) := by
    unfold phi; rw [join_face, pend_left_e, pend_left_e]
  have step5 : ∀ y, S.right y ≠ x 0 → S.right y ≠ x 3 →
      (phi (join (pend S x) (ed 0) (ed 3))).SameCycle (.inl y) (.inl (phi S y)) := by
    intro y h0 h3
    by_cases hy : ∃ i, S.right y = x i
    · obtain ⟨i, hi⟩ := hy
      have hi0 : i ≠ 0 := fun e => h0 (e ▸ hi)
      have hi3 : i ≠ 3 := fun e => h3 (e ▸ hi)
      have hyi := yax y i hi
      subst hyi
      rw [φax]
      have a1 : phi (join (pend S x) (ed 0) (ed 3)) (.inl (S.right (x i))) = gd i := by
        rw [f5, Equiv.Perm.mul_apply, phiP_ax hinv hx i]; simp [Equiv.swap_apply_def]
      have a2 : phi (join (pend S x) (ed 0) (ed 3)) (gd i) = ed i := by
        rw [f5, Equiv.Perm.mul_apply, phiP_g i]; simp [Equiv.swap_apply_def, hi0, hi3]
      have a3 : phi (join (pend S x) (ed 0) (ed 3)) (ed i) = .inl (S.left (x i)) := by
        rw [f5, Equiv.Perm.mul_apply, phiP_e hx i]; simp [Equiv.swap_apply_def]
      exact ((ThreadMap.sameCycle_of_apply a1).trans (ThreadMap.sameCycle_of_apply a2)).trans
        (ThreadMap.sameCycle_of_apply a3)
    · push Not at hy
      refine ThreadMap.sameCycle_of_apply ?_
      rw [f5, Equiv.Perm.mul_apply, phiP_inl fun i e => hy i e.symm]; simp [Equiv.swap_apply_def]
  have l5e3 : (join (pend S x) (ed 0) (ed 3)).left (ed 3) = ed 0 := by
    rw [join_left_apply_q, pend_left_e]
  have l5e2 : (join (pend S x) (ed 0) (ed 3)).left (ed 2) = ed 2 := by
    rw [join_left_apply_ne _ (by simp) (by simp), pend_left_e]
  have f6 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) =
      Equiv.swap (ed 0) (ed 2) * phi (join (pend S x) (ed 0) (ed 3)) := by
    unfold phi; rw [join_face, l5e3, l5e2]
  have step6 : ∀ y, S.right y ≠ x 0 → S.right y ≠ x 2 → S.right y ≠ x 3 →
      (phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2))).SameCycle (.inl y) (.inl (phi S y)) := by
    intro y h0 h2 h3
    by_cases hy : ∃ i, S.right y = x i
    · obtain ⟨i, hi⟩ := hy
      have hi0 : i ≠ 0 := fun e => h0 (e ▸ hi)
      have hi2 : i ≠ 2 := fun e => h2 (e ▸ hi)
      have hi3 : i ≠ 3 := fun e => h3 (e ▸ hi)
      have hyi := yax y i hi
      subst hyi
      rw [φax]
      have a1 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (.inl (S.right (x i))) =
          gd i := by
        rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_ax hinv hx i]
        simp [Equiv.swap_apply_def]
      have a2 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (gd i) = ed i := by
        rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_g i]
        simp [Equiv.swap_apply_def, hi0, hi2, hi3]
      have a3 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (ed i) =
          .inl (S.left (x i)) := by
        rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_e hx i]
        simp [Equiv.swap_apply_def]
      exact ((ThreadMap.sameCycle_of_apply a1).trans (ThreadMap.sameCycle_of_apply a2)).trans
        (ThreadMap.sameCycle_of_apply a3)
    · push Not at hy
      refine ThreadMap.sameCycle_of_apply ?_
      rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_inl fun i e => hy i e.symm]
      simp [Equiv.swap_apply_def]
  -- the three face conditions
  have pathTo : ∀ (ψ : Equiv.Perm (α ⊕ (Fin 4 × Bool))) (m : ℕ),
      (∀ k < m, ψ.SameCycle (.inl ((phi S ^ k) c0)) (.inl (phi S ((phi S ^ k) c0)))) →
      ψ.SameCycle (.inl c0) (.inl ((phi S ^ m) c0)) := by
    intro ψ m h
    have := sameCycle_chain (ψ := ψ) (g := fun k => (Sum.inl ((phi S ^ k) c0) : α ⊕ (Fin 4 × Bool)))
      (n := m) (fun k hk => by
        rw [pow_succ', Equiv.Perm.mul_apply]; exact h k hk)
    simpa using this
  have C5 : (phi (pend S x)).SameCycle (ed 0) (ed 3) := by
    have p := pathTo _ (n₃ - 1) fun k _ => stepP _
    rw [prevx 3 n₃ (by omega) e3] at p
    exact ((ThreadMap.sameCycle_of_apply (phiP_e hx 0)).trans p).trans
      ((ThreadMap.sameCycle_of_apply (phiP_ax hinv hx 3)).trans (ThreadMap.sameCycle_of_apply (phiP_g 3)))
  have C6 : (phi (join (pend S x) (ed 0) (ed 3))).SameCycle (ed 0) (ed 2) := by
    have p := pathTo _ (n₂ - 1) fun k hk => step5 _
      (avoid k 0 0 (by simp [hc0]) (by omega) (by omega) (by omega))
      (avoid k 3 n₃ e3 le_rfl (by omega) (by omega))
    rw [prevx 2 n₂ (by omega) e2] at p
    have b0 : phi (join (pend S x) (ed 0) (ed 3)) (ed 0) = .inl c0 := by
      rw [f5, Equiv.Perm.mul_apply, phiP_e hx 0]; simp [Equiv.swap_apply_def, hc0]
    have b1 : phi (join (pend S x) (ed 0) (ed 3)) (.inl (S.right (x 2))) = gd 2 := by
      rw [f5, Equiv.Perm.mul_apply, phiP_ax hinv hx 2]; simp [Equiv.swap_apply_def]
    have b2 : phi (join (pend S x) (ed 0) (ed 3)) (gd 2) = ed 2 := by
      rw [f5, Equiv.Perm.mul_apply, phiP_g 2]; simp [Equiv.swap_apply_def]
    exact ((ThreadMap.sameCycle_of_apply b0).trans p).trans ((ThreadMap.sameCycle_of_apply b1).trans (ThreadMap.sameCycle_of_apply b2))
  have C7 : (phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2))).SameCycle (ed 0) (ed 1) := by
    have p := pathTo _ (n₁ - 1) fun k hk => step6 _
      (avoid k 0 0 (by simp [hc0]) (by omega) (by omega) (by omega))
      (avoid k 2 n₂ e2 (by omega) (by omega) (by omega))
      (avoid k 3 n₃ e3 le_rfl (by omega) (by omega))
    rw [prevx 1 n₁ (by omega) e1] at p
    have b0 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (ed 0) = .inl c0 := by
      rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_e hx 0]; simp [Equiv.swap_apply_def, hc0]
    have b1 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (.inl (S.right (x 1))) = gd 1 := by
      rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_ax hinv hx 1]; simp [Equiv.swap_apply_def]
    have b2 : phi (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)) (gd 1) = ed 1 := by
      rw [f6, f5, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, phiP_g 1]; simp [Equiv.swap_apply_def]
    exact ((ThreadMap.sameCycle_of_apply b0).trans p).trans ((ThreadMap.sameCycle_of_apply b1).trans (ThreadMap.sameCycle_of_apply b2))
  -- the three merges
  have fixP : ∀ i, (pend S x).left (ed i) = ed i := pend_left_e
  have p5 : (join (pend S x) (ed 0) (ed 3)).planarEulerMeasure = 0 := by
    apply join_plane_of_sameFace _ pP
    · intro c; exact absurd (sameCycle_eq_of_fixed c (fixP 0)) (by simp)
    · rw [fixP, fixP]; exact C5
  have p6 : (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)).planarEulerMeasure = 0 := by
    apply join_plane_of_sameFace _ p5
    · intro c; exact absurd (sameCycle_eq_of_fixed c.symm l5e2) (by simp)
    · rw [l5e3, l5e2]; exact C6
  have l6e2 : (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)).left (ed 2) = ed 0 := by
    rw [join_left_apply_q, l5e3]
  have l6e1 : (join (join (pend S x) (ed 0) (ed 3)) (ed 3) (ed 2)).left (ed 1) = ed 1 := by
    rw [join_left_apply_ne _ (by simp) (by simp), join_left_apply_ne _ (by simp) (by simp), fixP]
  unfold apexMap
  apply join_plane_of_sameFace _ p6
  · intro c; exact absurd (sameCycle_eq_of_fixed c.symm l6e1) (by simp)
  · rw [l6e2, l6e1]; exact C7

/-! ### The apex vertex -/

/-- The apex map has the edge pairing of the sum system. -/
theorem apexMap_right : (apexMap S x).right = (S.sum (isoEdges (Fin 4))).right := rfl

/-- The apex map pairs the `i`-th apex edge dart with the `i`-th corner dart. -/
theorem apexMap_right_e (i : Fin 4) : (apexMap S x).right (ed i) = gd i := by
  rw [apexMap_right, sum_right_inr]; rfl

/-- The rotation of the apex: `e_{i+1} ↦ e_i`. -/
theorem apexMap_left_e (i : Fin 4) : (apexMap S x).left (ed (i + 1)) = ed i := by
  unfold apexMap
  fin_cases i <;> simp [join_left_apply, -join_left, pend_left_e]

/-- The apex map rotates the `i`-th corner to the `i`-th apex dart. -/
theorem apexMap_left_x (hx : Function.Injective x) (i : Fin 4) :
    (apexMap S x).left (.inl (x i)) = gd i := by
  unfold apexMap
  rw [join_left_apply_ne _ (by simp) (by simp), join_left_apply_ne _ (by simp) (by simp),
    join_left_apply_ne _ (by simp) (by simp)]
  exact pend_left_x hx i

/-- The apex map rotates the `i`-th apex dart to the old successor of the `i`-th corner. -/
theorem apexMap_left_g (hx : Function.Injective x) (i : Fin 4) :
    (apexMap S x).left (gd i) = .inl (S.left (x i)) := by
  unfold apexMap
  rw [join_left_apply_ne _ (by simp) (by simp), join_left_apply_ne _ (by simp) (by simp),
    join_left_apply_ne _ (by simp) (by simp)]
  exact pend_left_g hx i

/-- The apex map keeps the rotation at every dart that is not a corner. -/
theorem apexMap_left_inl {y : α} (hy : ∀ i, x i ≠ y) :
    (apexMap S x).left (.inl y) = .inl (S.left y) := by
  unfold apexMap
  rw [join_left_apply_ne _ (by simp) (by simp), join_left_apply_ne _ (by simp) (by simp),
    join_left_apply_ne _ (by simp) (by simp)]
  exact pend_left_inl hy

/-- **The apex vertex** consists of the four apex darts. -/
theorem apexMap_sameCycle_e (z : α ⊕ (Fin 4 × Bool)) :
    (apexMap S x).left.SameCycle z (ed 0) ↔ ∃ i, z = ed i := by
  have rot : ∀ i : Fin 4, (apexMap S x).left (ed i) = ed (i - 1) := by
    intro i
    have := apexMap_left_e (S := S) (x := x) (i - 1)
    rwa [sub_add_cancel] at this
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
    have key : ∀ m : ℕ, ∃ i, ((apexMap S x).left ^ m) (ed 0) = ed i := by
      intro m
      induction m with
      | zero => exact ⟨0, rfl⟩
      | succ m ih =>
        obtain ⟨i, hi⟩ := ih
        exact ⟨i - 1, by rw [pow_succ', Equiv.Perm.mul_apply, hi, rot]⟩
    obtain ⟨i, hi⟩ := key n
    exact ⟨i, hn.symm.trans hi⟩
  · rintro ⟨i, rfl⟩
    have step : ∀ j : Fin 4, (apexMap S x).left.SameCycle (ed (j + 1)) (ed j) := fun j =>
      ThreadMap.sameCycle_of_apply (apexMap_left_e j)
    fin_cases i
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact step 0
    · exact (step 1).trans (step 0)
    · exact ((step 2).trans (step 1)).trans (step 0)

end SymPlGH.Hardness.Sorted.ThreadApex
