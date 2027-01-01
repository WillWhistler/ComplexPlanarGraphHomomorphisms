module

public import SymPlGH.Hardness.Sorted.ThreadApex
/-!
# Thread: the vertices of the closed threaded map

The final tie `{ϖ_h, ϖ₂_h}` joins `ϖ_h` to the vertex of `b'` and `ϖ₂_h` to
the vertex of the last landing dart; the apex adds `g_i` to the vertex of
`x_i` and makes a new vertex of `e₀, …, e₃`. The vertices of the closed map
are the fibres of the extended labels (`finalTie_sameCycle_iff`,
`apexMap_sameCycle_iff`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadClose

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadWalk SymPlGH.Hardness.Sorted.ThreadFace SymPlGH.Hardness.Sorted.ThreadApex

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The labels after the final tie: `ϖ_h` at the vertex of `b'`, `ϖ₂_h` at the
vertex of `d`. -/
def tieVc (vc : D → ℕ) (b0 d : D) : D ⊕ (Fin 1 × Bool) → ℕ
  | .inl z => vc z
  | .inr (_, true) => vc b0
  | .inr (_, false) => vc d

/-- The final tie keeps the rotation at old darts other than its two ends. -/
theorem finalTie_left_inl {T : PermutationSystem D} {b0 d z : D} (h1 : z ≠ b0) (h2 : z ≠ d) :
    (finalTie T b0 d).left (.inl z) = .inl (T.left z) := by
  unfold finalTie
  rw [join_left_apply_ne _ (by simpa using h2) (by simp), join_left_apply_ne _ (by simpa using h1)
    (by simp)]
  rfl

/-- The final tie rotates `b₀` to its first new dart. -/
theorem finalTie_left_b0 {T : PermutationSystem D} {b0 d : D} (hbd : b0 ≠ d) :
    (finalTie T b0 d).left (.inl b0) = .inr (0, true) := by
  unfold finalTie
  rw [join_left_apply_ne _ (by simpa using hbd) (by simp), join_left_apply_p]; rfl

/-- The final tie rotates its first new dart to the old successor of `b₀`. -/
theorem finalTie_left_w {T : PermutationSystem D} {b0 d : D} :
    (finalTie T b0 d).left (.inr (0, true)) = .inl (T.left b0) := by
  unfold finalTie
  rw [join_left_apply_ne _ (by simp) (by simp), join_left_apply_q]; rfl

/-- The final tie rotates `d` to its second new dart. -/
theorem finalTie_left_d {T : PermutationSystem D} {b0 d : D} :
    (finalTie T b0 d).left (.inl d) = .inr (0, false) := by
  unfold finalTie
  rw [join_left_apply_p]
  rw [join_left_apply_ne _ (by simp) (by simp)]; rfl

/-- The final tie rotates its second new dart to the old successor of `d`. -/
theorem finalTie_left_W {T : PermutationSystem D} {b0 d : D} (hbd : b0 ≠ d) :
    (finalTie T b0 d).left (.inr (0, false)) = .inl (T.left d) := by
  unfold finalTie
  rw [join_left_apply_q, join_left_apply_ne _ (by simpa using hbd.symm) (by simp)]; rfl

/-- **The vertices after the final tie**. -/
theorem finalTie_sameCycle_iff {T : PermutationSystem D} {vc : D → ℕ}
    (hvc : ∀ a b, T.left.SameCycle a b ↔ vc a = vc b) {b0 d : D} (hbd : b0 ≠ d)
    (a b : D ⊕ (Fin 1 × Bool)) :
    (finalTie T b0 d).left.SameCycle a b ↔ tieVc vc b0 d a = tieVc vc b0 d b := by
  have vl : ∀ z, vc (T.left z) = vc z := fun z => ((hvc _ _).mp ⟨1, by simp⟩).symm
  have fwd : ∀ z, tieVc vc b0 d ((finalTie T b0 d).left z) = tieVc vc b0 d z := by
    rintro (z | ⟨i, s⟩)
    · by_cases hz : z = b0
      · subst hz; rw [finalTie_left_b0 hbd]; rfl
      by_cases hzd : z = d
      · subst hzd; rw [finalTie_left_d]; rfl
      rw [finalTie_left_inl hz hzd]; exact vl z
    · rw [Fin.fin_one_eq_zero i]
      cases s
      · rw [finalTie_left_W hbd]; exact vl d
      · rw [finalTie_left_w]; exact vl b0
  -- old steps are paths
  have step : ∀ z, (finalTie T b0 d).left.SameCycle (.inl z) (.inl (T.left z)) := by
    intro z
    by_cases hz : z = b0
    · subst hz
      exact (ThreadMap.sameCycle_of_apply (finalTie_left_b0 hbd)).trans
        (ThreadMap.sameCycle_of_apply finalTie_left_w)
    by_cases hzd : z = d
    · subst hzd
      exact (ThreadMap.sameCycle_of_apply finalTie_left_d).trans
        (ThreadMap.sameCycle_of_apply (finalTie_left_W hbd))
    exact ThreadMap.sameCycle_of_apply (finalTie_left_inl hz hzd)
  have old : ∀ a b, T.left.SameCycle a b → (finalTie T b0 d).left.SameCycle (.inl a) (.inl b) := by
    intro a b h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have := ThreadApex.sameCycle_chain (ψ := (finalTie T b0 d).left)
      (g := fun k => (Sum.inl ((T.left ^ k) a) : D ⊕ (Fin 1 × Bool))) (n := n) fun k _ => by
        rw [pow_succ', Equiv.Perm.mul_apply]; exact step _
    simpa using this
  have canon : ∀ z, ∃ y, (finalTie T b0 d).left.SameCycle z (.inl y) ∧ tieVc vc b0 d z = vc y := by
    rintro (z | ⟨i, s⟩)
    · exact ⟨z, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    · rw [Fin.fin_one_eq_zero i]
      cases s
      · exact ⟨d, (ThreadMap.sameCycle_of_apply finalTie_left_d).symm, rfl⟩
      · exact ⟨b0, (ThreadMap.sameCycle_of_apply (finalTie_left_b0 hbd)).symm, rfl⟩
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, fwd, ih]
  · intro e
    obtain ⟨y, hy, ey⟩ := canon a
    obtain ⟨y', hy', ey'⟩ := canon b
    exact hy.trans ((old y y' ((hvc _ _).mpr (ey.symm.trans (e.trans ey')))).trans hy'.symm)

/-- The labels after the apex: `g_i` at the vertex of `x_i`, the apex a new
label `N`. -/
def apexVc {α : Type} (L : α → ℕ) (x : Fin 4 → α) (N : ℕ) : α ⊕ (Fin 4 × Bool) → ℕ
  | .inl y => L y
  | .inr (i, false) => L (x i)
  | .inr (_, true) => N

/-- **The vertices after the apex**. -/
theorem apexMap_sameCycle_iff {α : Type} [Fintype α] [DecidableEq α] {S : PermutationSystem α}
    {L : α → ℕ} (hL : ∀ a b, S.left.SameCycle a b ↔ L a = L b) {N : ℕ} (hN : ∀ y, L y < N)
    {x : Fin 4 → α} (hx : Function.Injective x) (a b : α ⊕ (Fin 4 × Bool)) :
    (apexMap S x).left.SameCycle a b ↔ apexVc L x N a = apexVc L x N b := by
  have vl : ∀ z, L (S.left z) = L z := fun z => ((hL _ _).mp ⟨1, by simp⟩).symm
  have fwd : ∀ z, apexVc L x N ((apexMap S x).left z) = apexVc L x N z := by
    rintro (y | ⟨i, s⟩)
    · by_cases hy : ∃ i, x i = y
      · obtain ⟨i, rfl⟩ := hy
        rw [apexMap_left_x hx]; rfl
      · push Not at hy
        rw [apexMap_left_inl hy]; exact vl y
    · cases s
      · rw [show ((i, false) : Fin 4 × Bool) = (i, false) from rfl]
        change apexVc L x N ((apexMap S x).left (gd i)) = _
        rw [apexMap_left_g hx]; exact vl (x i)
      · change apexVc L x N ((apexMap S x).left (ed i)) = _
        have := apexMap_left_e (S := S) (x := x) (i - 1)
        rw [sub_add_cancel] at this
        rw [this]; rfl
  have step : ∀ y, (apexMap S x).left.SameCycle (.inl y) (.inl (S.left y)) := by
    intro y
    by_cases hy : ∃ i, x i = y
    · obtain ⟨i, rfl⟩ := hy
      exact (ThreadMap.sameCycle_of_apply (apexMap_left_x hx i)).trans
        (ThreadMap.sameCycle_of_apply (apexMap_left_g hx i))
    · push Not at hy
      exact ThreadMap.sameCycle_of_apply (apexMap_left_inl hy)
  have old : ∀ a b, S.left.SameCycle a b → (apexMap S x).left.SameCycle (.inl a) (.inl b) := by
    intro a b h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have := ThreadApex.sameCycle_chain (ψ := (apexMap S x).left)
      (g := fun k => (Sum.inl ((S.left ^ k) a) : α ⊕ (Fin 4 × Bool))) (n := n) fun k _ => by
        rw [pow_succ', Equiv.Perm.mul_apply]; exact step _
    simpa using this
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, fwd, ih]
  · intro e
    rcases a with y | ⟨i, s⟩ <;> rcases b with y' | ⟨i', s'⟩
    · exact old y y' ((hL _ _).mpr e)
    · cases s'
      · exact (old y (x i') ((hL _ _).mpr e)).trans
          (ThreadMap.sameCycle_of_apply (apexMap_left_x hx i'))
      · exfalso; have := hN y; simp [apexVc] at e; omega
    · cases s
      · exact (ThreadMap.sameCycle_of_apply (apexMap_left_x hx i)).symm.trans
          (old (x i) y' ((hL _ _).mpr e))
      · exfalso; have := hN y'; simp [apexVc] at e; omega
    · cases s <;> cases s'
      · exact ((ThreadMap.sameCycle_of_apply (apexMap_left_x hx i)).symm.trans
          (old (x i) (x i') ((hL _ _).mpr e))).trans
          (ThreadMap.sameCycle_of_apply (apexMap_left_x hx i'))
      · exfalso; have := hN (x i); simp [apexVc] at e; omega
      · exfalso; have := hN (x i'); simp [apexVc] at e; omega
      · exact ((apexMap_sameCycle_e (S := S) (x := x) _).mpr ⟨i, rfl⟩).trans
          ((apexMap_sameCycle_e (S := S) (x := x) _).mpr ⟨i', rfl⟩).symm

end SymPlGH.Hardness.Sorted.ThreadClose
