module

public import SymPlGH.Geometry.PlaneJoin

/-!
# Thread: one stage of the corner walk keeps the map plane

Lemmas 29.4 and 29.3, on a two-permutation map `S`
(`left` the rotation `σ`, `right` the edge pairing `α`, faces the cycles of
`σ α`). The stage at the landing dart `d` adds six edges (twelve darts,
`α ⊕ (Fin 6 × Bool)`): the column tie `{j, j'}`, the `K`-edges `{b, B}`,
`{a, A}`, the block tie `{ϖ, ϖ₂}` and the `K`-edges `{a', A'}`, `{b', B'}`.
With `t = α (σ d)` at the column `c` and `f = σ⁻¹ t`, it is the sequence of
successor swaps (`Join.join`)

1. `j` glued after `t`, `j'` folded after `j`, and the split of `c` into
   `c^L = (f, t, j)` and `c = (…, x, j', y, …)`;
2. `b` after `b₋` (the last dart of the thread row; a new row at the first
   stage), `B` after `j'`, `a` after `b`, `A` after `t`;
3. `ϖ` after `a`, `ϖ₂` after `d`;
4. `A'` after `j` (the new row `ρ'` is the end `a'`), `b'` after `a'`, `B'`
   before `j'`.

Every swap is a gluing of an isolated edge, a split, or a chord between two
corners of one face (the moves of Section 51); all faces but one are read off locally, and the one
remaining condition is the hypothesis of a stage (Lemma 29.3): the corners of `d` and
of `b₋` lie on one face (`stage_plane`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadMap

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The new darts of a stage. -/
abbrev nd (i : Fin 6) (s : Bool) : α ⊕ (Fin 6 × Bool) := .inr (i, s)

/-- The old map with the six new edges isolated. -/
def withNew (S : PermutationSystem α) : PermutationSystem (α ⊕ (Fin 6 × Bool)) :=
  S.sum (isoEdges (Fin 6))

/-- The extended system rotates old darts as before. -/
@[simp] theorem withNew_left_inl (S : PermutationSystem α) (z : α) :
    (withNew S).left (.inl z) = .inl (S.left z) := rfl
/-- The extended system fixes the new darts under rotation. -/
@[simp] theorem withNew_left_inr (S : PermutationSystem α) (z : Fin 6 × Bool) :
    (withNew S).left (.inr z) = .inr z := rfl
/-- The extended system keeps the edge pairing on old darts. -/
@[simp] theorem withNew_right_inl (S : PermutationSystem α) (z : α) :
    (withNew S).right (.inl z) = .inl (S.right z) := rfl
/-- The extended system pairs the two sides of each new dart. -/
@[simp] theorem withNew_right_inr (S : PermutationSystem α) (i : Fin 6) (s : Bool) :
    (withNew S).right (.inr (i, s)) = .inr (i, !s) := by
  change Sum.inr ((isoEdges (Fin 6)).right (i, s)) = _
  rw [isoEdges_right_apply]

/-- The column dart `t = α (σ d)` of the landing dart `d`. -/
def tOf (S : PermutationSystem α) (d : α) : α := S.right (S.left d)

/-- The dart `f = σ⁻¹ t`. -/
def fOf (S : PermutationSystem α) (d : α) : α := S.left.symm (tOf S d)

/-- The dart before `f`. -/
def xOf (S : PermutationSystem α) (d : α) : α := S.left.symm (fOf S d)

/-- The dart of the column before `f` once `j, j'` follow `t`: `x`, or `j'`
when the column has only `f, t`. -/
def xs (S : PermutationSystem α) (d : α) : α ⊕ (Fin 6 × Bool) :=
  if xOf S d = tOf S d then nd 0 false else .inl (xOf S d)

/-- The dart of the column before `j'` at the end: `x`, or `B`. -/
def xs' (S : PermutationSystem α) (d : α) : α ⊕ (Fin 6 × Bool) :=
  if xOf S d = tOf S d then nd 1 false else .inl (xOf S d)

/-! ### The twelve moves -/

section Moves

variable (S : PermutationSystem α) (d : α) (bm : Option α)

/-- `j` after `t`. -/
def st1 : PermutationSystem (α ⊕ (Fin 6 × Bool)) := join (withNew S) (.inl (tOf S d)) (nd 0 true)
/-- `j'` after `j`. -/
def st2 := join (st1 S d) (nd 0 true) (nd 0 false)
/-- The split of the column. -/
def st3 := join (st2 S d) (xs S d) (nd 0 true)
/-- `b` after `b₋`. -/
def st4 : PermutationSystem (α ⊕ (Fin 6 × Bool)) := match bm with
  | none => st3 S d
  | some b0 => join (st3 S d) (.inl b0) (nd 1 true)
/-- `B` after `j'`. -/
def st5 := join (st4 S d bm) (nd 0 false) (nd 1 false)
/-- `a` after `b`. -/
def st6 := join (st5 S d bm) (nd 1 true) (nd 2 true)
/-- `A` after `t`. -/
def st7 := join (st6 S d bm) (.inl (tOf S d)) (nd 2 false)
/-- `ϖ` after `a`. -/
def st8 := join (st7 S d bm) (nd 2 true) (nd 3 true)
/-- `ϖ₂` after `d`. -/
def st9 := join (st8 S d bm) (.inl d) (nd 3 false)
/-- `A'` after `j`. -/
def st10 := join (st9 S d bm) (nd 0 true) (nd 4 false)
/-- `b'` after `a'`. -/
def st11 := join (st10 S d bm) (nd 4 true) (nd 5 true)
/-- **The stage** (Lemma 29.3) at the landing dart `d`, with the last dart
`b₋` of the current thread row (`none` at the first stage): `B'` before `j'`. -/
def stage := join (st11 S d bm) (xs' S d) (nd 5 false)

end Moves

/-! ### Planarity of the moves -/

section Plane

variable (S : PermutationSystem α) (d : α) (bm : Option α)

/-- The rotation sends `f` to `t`. -/
theorem left_fOf : S.left (fOf S d) = tOf S d := by simp [fOf]
/-- The rotation sends `x` to `f`. -/
theorem left_xOf : S.left (xOf S d) = fOf S d := by simp [xOf]

/-- The darts `f` and `t` lie on the same vertex. -/
theorem sameCycle_fOf : S.left.SameCycle (fOf S d) (tOf S d) := by
  rw [← left_fOf S d]; exact (Equiv.Perm.SameCycle.refl _ _).apply_right
/-- The darts `x` and `t` lie on the same vertex. -/
theorem sameCycle_xOf : S.left.SameCycle (xOf S d) (tOf S d) := by
  have := (Equiv.Perm.SameCycle.refl S.left (xOf S d)).apply_right
  rw [left_xOf] at this
  exact this.trans (sameCycle_fOf S d)

/-- The edge pairing of the extended system is an involution. -/
theorem withNew_involutive (hinv : Function.Involutive S.right) :
    Function.Involutive (withNew S).right := by
  rintro (z | ⟨i, s⟩)
  · simp [hinv z]
  · simp

/-- The edge pairing of the extended system has no fixed points. -/
theorem withNew_fix (hfix : ∀ x, S.right x ≠ x) : ∀ x, (withNew S).right x ≠ x := by
  rintro (z | ⟨i, s⟩)
  · simpa using hfix z
  · simp

/-- Adding isolated new edges to a plane map keeps it plane. -/
theorem withNew_plane (plane : S.planarEulerMeasure = 0) (hinv : Function.Involutive S.right)
    (hfix : ∀ x, S.right x ≠ x) : (withNew S).planarEulerMeasure = 0 :=
  sum_isoEdges_plane S (Fin 6) plane hinv hfix

/-- The first intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right1 : (st1 S d).right = (withNew S).right := rfl
/-- The second intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right2 : (st2 S d).right = (withNew S).right := rfl
/-- The third intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right3 : (st3 S d).right = (withNew S).right := rfl
/-- The fourth intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right4 : (st4 S d bm).right = (withNew S).right := by cases bm <;> rfl
/-- The fifth intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right5 : (st5 S d bm).right = (withNew S).right := st_right4 S d bm
/-- The sixth intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right6 : (st6 S d bm).right = (withNew S).right := st_right4 S d bm
/-- The seventh intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right7 : (st7 S d bm).right = (withNew S).right := st_right4 S d bm
/-- The eighth intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right8 : (st8 S d bm).right = (withNew S).right := st_right4 S d bm
/-- The ninth intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right9 : (st9 S d bm).right = (withNew S).right := st_right4 S d bm
/-- The tenth intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right10 : (st10 S d bm).right = (withNew S).right := st_right4 S d bm
/-- The eleventh intermediate stage keeps the edge pairing of the extended system. -/
theorem st_right11 : (st11 S d bm).right = (withNew S).right := st_right4 S d bm

variable {S d}

/-- The first intermediate stage is plane. -/
theorem st1_plane (plane : (withNew S).planarEulerMeasure = 0) : (st1 S d).planarEulerMeasure = 0 :=
  join_plane_isolated _ plane (e₂ := nd 0 false) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The values of the first move. -/
theorem st1_left (z : α ⊕ (Fin 6 × Bool)) : (st1 S d).left z =
    if z = .inl (tOf S d) then nd 0 true
    else if z = nd 0 true then .inl (S.left (tOf S d)) else (withNew S).left z := by
  rw [st1, join_left_apply]; simp

/-- The second intermediate stage inserts `(0, true)` and `(0, false)` after `t` in the rotation. -/
theorem st2_left (z : α ⊕ (Fin 6 × Bool)) : (st2 S d).left z =
    if z = nd 0 true then nd 0 false
    else if z = nd 0 false then .inl (S.left (tOf S d)) else (st1 S d).left z := by
  rw [st2, join_left_apply, st1_left, st1_left]; simp

/-- The second intermediate stage is plane. -/
theorem st2_plane (plane : (withNew S).planarEulerMeasure = 0) : (st2 S d).planarEulerMeasure = 0 := by
  apply join_plane_of_sameFace _ (st1_plane plane)
  · intro h
    have hfix : (st1 S d).left (nd 0 false) = nd 0 false := by rw [st1_left]; simp
    exact absurd (sameCycle_eq_of_fixed h.symm hfix) (by simp)
  · -- `j'` is followed on its face by the corner after `j`
    have e : ((st1 S d).left * (st1 S d).right) (nd 0 false) = (st1 S d).left (nd 0 true) := by
      rw [Equiv.Perm.mul_apply, st_right1, withNew_right_inr]; rfl
    have hfix : (st1 S d).left (nd 0 false) = nd 0 false := by rw [st1_left]; simp
    rw [hfix, ← e]
    exact ((Equiv.Perm.SameCycle.refl _ _).apply_right).symm

end Plane

section Plane2

variable {S : PermutationSystem α} {d : α} {bm : Option α}

/-- The face permutation of the extended system acts on old darts as before. -/
theorem face_withNew_inl (z : α) :
    ((withNew S).left * (withNew S).right) (.inl z) = .inl ((S.left * S.right) z) := by
  simp [Equiv.Perm.mul_apply]

/-- Old darts on the same face stay on the same face of the extended system. -/
theorem sameCycle_withNew_inl {a b : α} (h : (S.left * S.right).SameCycle a b) :
    ((withNew S).left * (withNew S).right).SameCycle (.inl a) (.inl b) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, face_withNew_inl, ← Equiv.Perm.mul_apply,
      ← pow_succ']

/-- The dart before `x` is not `t`. -/
theorem xs_ne_t : xs S d ≠ .inl (tOf S d) := by
  unfold xs
  split_ifs with h
  · simp
  · simpa using h

/-- The dart before `f` reaches `f`. -/
theorem st2_left_xs : (st2 S d).left (xs S d) = .inl (fOf S d) := by
  unfold xs
  split_ifs with h
  · have : S.left (tOf S d) = fOf S d := by rw [← h, left_xOf]
    rw [st2_left]; simp [nd, this]
  · rw [st2_left, st1_left]; simp [h, left_xOf]

/-- When `f ≠ t`, the second intermediate stage still rotates `f` to `t`. -/
theorem st2_left_f (hft : fOf S d ≠ tOf S d) : (st2 S d).left (.inl (fOf S d)) = .inl (tOf S d) := by
  rw [st2_left, st1_left]; simp [hft, left_fOf]

/-- The second intermediate stage rotates `t` to `(0, true)`. -/
theorem st2_left_t : (st2 S d).left (.inl (tOf S d)) = nd 0 true := by
  rw [st2_left, st1_left]; simp

/-- Under the stage hypotheses with `f ≠ t`, the third intermediate stage is plane. -/
theorem st3_plane (plane : (withNew S).planarEulerMeasure = 0) (hinv : Function.Involutive S.right)
    (hfix : ∀ x, S.right x ≠ x) (hft : fOf S d ≠ tOf S d) : (st3 S d).planarEulerMeasure = 0 := by
  have h1 := (Equiv.Perm.SameCycle.refl (st2 S d).left (xs S d)).apply_right
  rw [st2_left_xs] at h1
  have h2 := (Equiv.Perm.SameCycle.refl (st2 S d).left (.inl (fOf S d))).apply_right
  rw [st2_left_f hft] at h2
  have h3 := (Equiv.Perm.SameCycle.refl (st2 S d).left (.inl (tOf S d))).apply_right
  rw [st2_left_t] at h3
  exact join_plane_of_sameVertex (st2 S d) (withNew_involutive S hinv) (withNew_fix S hfix)
    (st2_plane plane) ((h1.trans h2).trans h3)

/-- The third intermediate stage exchanges the rotation images of the dart before `x` and `(0,
    true)`. -/
theorem st3_left (z : α ⊕ (Fin 6 × Bool)) : (st3 S d).left z =
    if z = xs S d then nd 0 false
    else if z = nd 0 true then (st2 S d).left (xs S d) else (st2 S d).left z := by
  rw [st3, join_left_apply, st2_left]; simp

end Plane2

/-! ### The remaining moves -/

section Plane3

variable {S : PermutationSystem α} {d : α} {bm : Option α}

/-- The fourth intermediate stage exchanges the rotation images of `b₀` and `(1, true)`. -/
theorem st4_left_some (b0 : α) (z : α ⊕ (Fin 6 × Bool)) : (st4 S d (some b0)).left z =
    if z = .inl b0 then (st3 S d).left (nd 1 true)
    else if z = nd 1 true then (st3 S d).left (.inl b0) else (st3 S d).left z := by
  rw [st4, join_left_apply]

/-- The new darts are fixed until they are used. -/
theorem st3_left_new (i : Fin 6) (s : Bool) (hi : i ≠ 0) : (st3 S d).left (nd i s) = nd i s := by
  have h1 : (nd i s : α ⊕ (Fin 6 × Bool)) ≠ nd 0 true := by simp [nd, hi]
  have h2 : (nd i s : α ⊕ (Fin 6 × Bool)) ≠ nd 0 false := by simp [nd, hi]
  have h3 : (nd i s : α ⊕ (Fin 6 × Bool)) ≠ xs S d := by
    unfold xs; split_ifs <;> simp [nd, hi]
  rw [st3_left]
  simp only [h1, h3, ite_false]
  rw [st2_left]
  simp only [h1, h2, ite_false]
  rw [st1_left]
  simp only [h1, ite_false]
  simp [nd]

end Plane3

/-! ### Faces through the first four moves -/

section Faces

variable {S : PermutationSystem α} {d : α}

/-- Points not on the same cycle are distinct. -/
theorem ne_of_not_sameCycle {γ : Type} {f : Equiv.Perm γ} {a b : γ} (h : ¬ f.SameCycle a b) :
    a ≠ b := fun e => h (e ▸ Equiv.Perm.SameCycle.refl f a)

/-- A point and its image lie on the same cycle. -/
theorem sameCycle_of_apply {γ : Type} {f : Equiv.Perm γ} {z w : γ} (h : f z = w) :
    f.SameCycle z w := ⟨1, by simpa using h⟩

/-- If `e` is fixed by the rotation, no other dart rotates to `e`. -/
theorem left_ne_of_fixed {γ : Type} {T : PermutationSystem γ} {e z : γ} (he : T.left e = e)
    (hz : z ≠ e) : T.left z ≠ e := fun h => hz (T.left.injective (h.trans he.symm))

/-- No dart off an isolated edge shares a face with it. -/
theorem not_face_isolated {γ : Type} [Fintype γ] [DecidableEq γ] {T : PermutationSystem γ}
    {e₁ e₂ w : γ} (h₁ : T.left e₁ = e₁) (h₂ : T.left e₂ = e₂) (r₁ : T.right e₁ = e₂)
    (r₂ : T.right e₂ = e₁) (hw₁ : w ≠ e₁) (hw₂ : w ≠ e₂) : ¬ (T.left * T.right).SameCycle w e₁ :=
  fun h => (connected_isolated T h₁ h₂ r₁ r₂ (T.connected_of_mul_sameCycle h.symm)).elim hw₁ hw₂

/-- The third intermediate stage keeps the rotation of old darts other than `t` and `x`. -/
theorem st3_left_inl {z : α} (hzt : z ≠ tOf S d) (hzx : z ≠ xOf S d) :
    (st3 S d).left (.inl z) = .inl (S.left z) := by
  have h3 : (.inl z : α ⊕ (Fin 6 × Bool)) ≠ xs S d := by
    unfold xs; split_ifs <;> simp [hzx]
  have e : (st3 S d).left (.inl z) = (st2 S d).left (.inl z) := by rw [st3_left]; simp [h3]
  rw [e, st2_left (.inl z), st1_left (.inl z)]
  simp [hzt]

/-- The third intermediate stage rotates `t` to `(0, true)`. -/
theorem st3_left_t : (st3 S d).left (.inl (tOf S d)) = nd 0 true := by
  have h3 : (.inl (tOf S d) : α ⊕ (Fin 6 × Bool)) ≠ xs S d := fun h => xs_ne_t h.symm
  rw [st3_left]
  simp only [h3, ite_false]
  simp [st2_left_t]

/-- The third intermediate stage rotates the dart before `x` to `(0, false)`. -/
theorem st3_left_xs : (st3 S d).left (xs S d) = nd 0 false := by rw [st3_left]; simp

/-- When `x = t`, the third intermediate stage fixes `(0, false)`. -/
theorem st3_left_j'_of_eq (h : xOf S d = tOf S d) : (st3 S d).left (nd 0 false) = nd 0 false := by
  have e : xs S d = nd 0 false := by simp [xs, h]
  rw [st3_left]; simp [e]

/-- The fourth intermediate stage keeps the rotation away from `(1, true)` and `b₀`. -/
theorem st4_left_ne {bm : Option α} {z : α ⊕ (Fin 6 × Bool)} (hz : z ≠ nd 1 true)
    (hz' : ∀ b0, bm = some b0 → z ≠ .inl b0) : (st4 S d bm).left z = (st3 S d).left z := by
  cases bm with
  | none => rfl
  | some b0 => rw [st4_left_some]; simp [hz, hz' b0 rfl]

/-- The fourth intermediate stage fixes the new darts other than those of indices zero and one. -/
theorem st4_left_new {bm : Option α} (i : Fin 6) (s : Bool) (hi : i ≠ 0) (hi1 : i ≠ 1) :
    (st4 S d bm).left (nd i s) = nd i s := by
  rw [st4_left_ne (by simp [nd, hi1]) (by intro b0 _; simp [nd])]
  exact st3_left_new i s hi

/-- The fifth intermediate stage fixes the new darts other than those of indices zero and one. -/
theorem st5_left_new {bm : Option α} (i : Fin 6) (s : Bool) (hi : i ≠ 0) (hi1 : i ≠ 1) :
    (st5 S d bm).left (nd i s) = nd i s := by
  rw [st5, join_left_apply_ne _ (by simp [nd, hi]) (by simp [nd, hi1])]
  exact st4_left_new i s hi hi1

/-- Old darts on the same face stay on the same face of the first intermediate stage. -/
theorem face_st1 {x y : α} (h : (S.left * S.right).SameCycle x y) :
    ((st1 S d).left * (st1 S d).right).SameCycle (.inl x) (.inl y) := by
  rw [st1, join_face]
  refine sameCycle_merge _ ?_ (sameCycle_withNew_inl h)
  have h₁ : (withNew S).left (nd 0 true) = nd 0 true := rfl
  have h₂ : (withNew S).left (nd 0 false) = nd 0 false := rfl
  rw [h₁, withNew_left_inl]
  exact not_face_isolated (e₂ := nd 0 false) h₁ h₂ (by simp) (by simp) (by simp) (by simp)

/-- Old darts on the same face of the first stage stay on the same face of the second. -/
theorem face_st2 {x y : α} (h : ((st1 S d).left * (st1 S d).right).SameCycle (.inl x) (.inl y)) :
    ((st2 S d).left * (st2 S d).right).SameCycle (.inl x) (.inl y) := by
  have a1 : (st1 S d).left (nd 0 true) = .inl (S.left (tOf S d)) := by rw [st1_left]; simp
  have a2 : (st1 S d).left (nd 0 false) = nd 0 false := by rw [st1_left]; simp
  have a3 : ((st1 S d).left * (st1 S d).right) (nd 0 false) = .inl (S.left (tOf S d)) := by
    rw [Equiv.Perm.mul_apply, st_right1, withNew_right_inr]; exact a1
  rw [st2, join_face, a1, a2, ← a3]
  exact sameCycle_remove _ _ (by simp) (by simp) h

/-- Old darts on the same face of the second stage stay on the same face of the third. -/
theorem face_st3 {x y : α} (h : ((st2 S d).left * (st2 S d).right).SameCycle (.inl x) (.inl y)) :
    ((st3 S d).left * (st3 S d).right).SameCycle (.inl x) (.inl y) := by
  rw [st3, join_face]
  refine sameCycle_merge _ ?_ h
  have b1 : (st2 S d).left (nd 0 true) = nd 0 false := by rw [st2_left]; simp
  have fix : ((st2 S d).left * (st2 S d).right) (nd 0 false) = nd 0 false := by
    rw [Equiv.Perm.mul_apply, st_right2, withNew_right_inr]; exact b1
  rw [st2_left_xs, b1]
  intro hc
  exact absurd (sameCycle_eq_of_fixed hc.symm fix) (by simp)

/-- Old darts on the same face of the third stage stay on the same face of the fourth. -/
theorem face_st4 (b0 : α) {x y : α}
    (h : ((st3 S d).left * (st3 S d).right).SameCycle (.inl x) (.inl y)) :
    ((st4 S d (some b0)).left * (st4 S d (some b0)).right).SameCycle (.inl x) (.inl y) := by
  change ((join (st3 S d) (.inl b0) (nd 1 true)).left *
    (join (st3 S d) (.inl b0) (nd 1 true)).right).SameCycle _ _
  rw [join_face]
  refine sameCycle_merge _ ?_ h
  have fb : (st3 S d).left (nd 1 true) = nd 1 true := st3_left_new 1 true (by decide)
  have fB : (st3 S d).left (nd 1 false) = nd 1 false := st3_left_new 1 false (by decide)
  rw [fb]
  exact not_face_isolated (e₂ := nd 1 false) fb fB (by rw [st_right3]; simp)
    (by rw [st_right3]; simp) (left_ne_of_fixed fb (by simp)) (left_ne_of_fixed fB (by simp))

end Faces

/-! ### The hypotheses of a stage and the remaining moves -/

/-- The hypotheses of a stage at the landing dart `d`: a plane map with a
fixed-point-free involutive pairing, a column of at least two darts at
`t = α (σ d)`, the dart `d` off the column vertex, and for the last dart `b₋`
of the thread row a dart off the column vertex, other than `d`, whose corner
lies on the face of the corner of `d` (Lemma 29.3). -/
structure StageHyp (S : PermutationSystem α) (d : α) (bm : Option α) : Prop where
  plane : S.planarEulerMeasure = 0
  inv : Function.Involutive S.right
  fix : ∀ x, S.right x ≠ x
  ft : fOf S d ≠ tOf S d
  dt : ¬ S.left.SameCycle d (tOf S d)
  last : ∀ b0, bm = some b0 → ¬ S.left.SameCycle b0 (tOf S d) ∧ b0 ≠ d ∧
    (S.left * S.right).SameCycle (S.left d) (S.left b0)

namespace StageHyp

variable {S : PermutationSystem α} {d : α} {bm : Option α} (h : StageHyp S d bm)
include h

/-- The extended system is plane. -/
theorem plane0 : (withNew S).planarEulerMeasure = 0 := withNew_plane S h.plane h.inv h.fix

/-- The landing dart is different from `t`. -/
theorem d_ne_t : d ≠ tOf S d := ne_of_not_sameCycle h.dt

/-- The landing dart is different from `x`. -/
theorem d_ne_x : d ≠ xOf S d :=
  ne_of_not_sameCycle fun c => h.dt (c.trans (sameCycle_xOf S d))

/-- The previous tie dart is different from `t`. -/
theorem b_ne_t {b0 : α} (hb : bm = some b0) : b0 ≠ tOf S d := ne_of_not_sameCycle (h.last b0 hb).1

/-- The previous tie dart is different from `x`. -/
theorem b_ne_x {b0 : α} (hb : bm = some b0) : b0 ≠ xOf S d :=
  ne_of_not_sameCycle fun c => (h.last b0 hb).1 (c.trans (sameCycle_xOf S d))

/-- The dart `t` is different from the previous tie dart. -/
theorem t_ne_b : ∀ b0, bm = some b0 → (.inl (tOf S d) : α ⊕ (Fin 6 × Bool)) ≠ .inl b0 :=
  fun _ hb e => h.b_ne_t hb (Sum.inl_injective e).symm

/-- The landing dart is different from the previous tie dart. -/
theorem d_ne_b : ∀ b0, bm = some b0 → (.inl d : α ⊕ (Fin 6 × Bool)) ≠ .inl b0 :=
  fun b0 hb e => (h.last b0 hb).2.1 (Sum.inl_injective e).symm

end StageHyp

section Plane4

variable {S : PermutationSystem α} {d : α} {bm : Option α}

/-- Under the stage hypotheses, the fourth intermediate stage is plane. -/
theorem st4_plane (h : StageHyp S d bm) : (st4 S d bm).planarEulerMeasure = 0 := by
  have h3 := st3_plane h.plane0 h.inv h.fix h.ft
  cases bm with
  | none => exact h3
  | some _ =>
    have fb : (st3 S d).left (nd 1 true) = nd 1 true := st3_left_new 1 true (by decide)
    have fB : (st3 S d).left (nd 1 false) = nd 1 false := st3_left_new 1 false (by decide)
    exact join_plane_isolated _ h3 (e₂ := nd 1 false) fb fB (by rw [st_right3]; simp)
      (by rw [st_right3]; simp) (left_ne_of_fixed fb (by simp)) (left_ne_of_fixed fB (by simp))

/-- The fourth intermediate stage fixes the new dart `(1, false)`. -/
theorem st4_left_B : (st4 S d bm).left (nd 1 false) = nd 1 false := by
  rw [st4_left_ne (by simp [nd]) (by intro b0 _; simp [nd])]
  exact st3_left_new 1 false (by decide)

/-- Under the stage hypotheses, the fourth intermediate stage rotates `t` to `(0, true)`. -/
theorem st4_left_t (h : StageHyp S d bm) : (st4 S d bm).left (.inl (tOf S d)) = nd 0 true := by
  rw [st4_left_ne (by simp [nd]) h.t_ne_b]; exact st3_left_t

/-- Under the stage hypotheses, the fifth intermediate stage is plane. -/
theorem st5_plane (h : StageHyp S d bm) : (st5 S d bm).planarEulerMeasure = 0 := by
  have h4 := st4_plane h
  have fB : (st4 S d bm).left (nd 1 false) = nd 1 false := st4_left_B
  cases bm with
  | none =>
    have fb : (st4 S d none).left (nd 1 true) = nd 1 true := st3_left_new 1 true (by decide)
    exact join_plane_isolated _ h4 (e₂ := nd 1 true) fB fb (by rw [st_right4]; simp)
      (by rw [st_right4]; simp) (left_ne_of_fixed fB (by simp)) (left_ne_of_fixed fb (by simp))
  | some b0 =>
    obtain ⟨_, _, hH⟩ := h.last b0 rfl
    apply join_plane_of_sameFace _ h4
    · intro c
      exact absurd (sameCycle_eq_of_fixed c.symm fB) (by simp)
    · rw [fB]
      have eB : ((st4 S d (some b0)).left * (st4 S d (some b0)).right) (nd 1 false) =
          .inl (S.left b0) := by
        rw [Equiv.Perm.mul_apply, st_right4, withNew_right_inr, st4_left_some]
        simp [nd]
        exact st3_left_inl (h.b_ne_t rfl) (h.b_ne_x rfl)
      have ed : ((st4 S d (some b0)).left * (st4 S d (some b0)).right) (.inl (S.left d)) =
          nd 0 true := by
        rw [Equiv.Perm.mul_apply, st_right4, withNew_right_inl]
        exact st4_left_t h
      have ej : ((st4 S d (some b0)).left * (st4 S d (some b0)).right) (nd 0 true) =
          (st4 S d (some b0)).left (nd 0 false) := by
        rw [Equiv.Perm.mul_apply, st_right4, withNew_right_inr]; rfl
      have hH4 := face_st4 (d := d) b0 (face_st3 (face_st2 (face_st1 hH)))
      exact (((sameCycle_of_apply ej).symm.trans (sameCycle_of_apply ed).symm).trans hH4).trans
        (sameCycle_of_apply eB).symm

end Plane4

section Plane5

variable {S : PermutationSystem α} {d : α} {bm : Option α}

/-- Under the stage hypotheses, the sixth intermediate stage is plane. -/
theorem st6_plane (h : StageHyp S d bm) : (st6 S d bm).planarEulerMeasure = 0 := by
  have fa : (st5 S d bm).left (nd 2 true) = nd 2 true := st5_left_new 2 true (by decide) (by decide)
  have fA : (st5 S d bm).left (nd 2 false) = nd 2 false :=
    st5_left_new 2 false (by decide) (by decide)
  exact join_plane_isolated _ (st5_plane h) (e₂ := nd 2 false) fa fA (by rw [st_right5]; simp)
    (by rw [st_right5]; simp) (left_ne_of_fixed fa (by simp)) (left_ne_of_fixed fA (by simp))

/-- The sixth intermediate stage fixes the new dart `(2, false)`. -/
theorem st6_left_A : (st6 S d bm).left (nd 2 false) = nd 2 false := by
  rw [st6, join_left_apply_ne _ (by simp) (by simp)]
  exact st5_left_new 2 false (by decide) (by decide)

/-- Under the stage hypotheses, the sixth intermediate stage rotates `t` to `(0, true)`. -/
theorem st6_left_t (h : StageHyp S d bm) : (st6 S d bm).left (.inl (tOf S d)) = nd 0 true := by
  rw [st6, join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_ne _ (by simp) (by simp)]
  exact st4_left_t h

/-- `A` after `t`: the corners of `t` and `A` lie on the face `j → B → a → A`. -/
theorem st7_plane (h : StageHyp S d bm) : (st7 S d bm).planarEulerMeasure = 0 := by
  have fA : (st6 S d bm).left (nd 2 false) = nd 2 false := st6_left_A
  apply join_plane_of_sameFace _ (st6_plane h)
  · intro c
    exact absurd (sameCycle_eq_of_fixed c.symm fA) (by simp)
  · rw [fA, st6_left_t h]
    have e1 : ((st6 S d bm).left * (st6 S d bm).right) (nd 0 true) = nd 1 false := by
      rw [Equiv.Perm.mul_apply, st_right6, withNew_right_inr]
      show (st6 S d bm).left (nd 0 false) = _
      rw [st6, join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_p]
      exact st4_left_B
    have e2 : ((st6 S d bm).left * (st6 S d bm).right) (nd 1 false) = nd 2 true := by
      rw [Equiv.Perm.mul_apply, st_right6, withNew_right_inr]
      show (st6 S d bm).left (nd 1 true) = _
      rw [st6, join_left_apply_p]
      exact st5_left_new 2 true (by decide) (by decide)
    have e3 : ((st6 S d bm).left * (st6 S d bm).right) (nd 2 true) = nd 2 false := by
      rw [Equiv.Perm.mul_apply, st_right6, withNew_right_inr]
      exact st6_left_A
    exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).trans (sameCycle_of_apply e3)

/-- The seventh intermediate stage fixes the new darts of index at least three. -/
theorem st7_left_new (i : Fin 6) (s : Bool) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    (st7 S d bm).left (nd i s) = nd i s := by
  rw [st7, join_left_apply_ne _ (by simp) (by simp [nd, h2]), st6,
    join_left_apply_ne _ (by simp [nd, h1]) (by simp [nd, h2])]
  exact st5_left_new i s h0 h1

/-- Under the stage hypotheses, the eighth intermediate stage is plane. -/
theorem st8_plane (h : StageHyp S d bm) : (st8 S d bm).planarEulerMeasure = 0 := by
  have fw : (st7 S d bm).left (nd 3 true) = nd 3 true :=
    st7_left_new 3 true (by decide) (by decide) (by decide)
  have fW : (st7 S d bm).left (nd 3 false) = nd 3 false :=
    st7_left_new 3 false (by decide) (by decide) (by decide)
  exact join_plane_isolated _ (st7_plane h) (e₂ := nd 3 false) fw fW (by rw [st_right7]; simp)
    (by rw [st_right7]; simp) (left_ne_of_fixed fw (by simp)) (left_ne_of_fixed fW (by simp))

/-- The eighth intermediate stage fixes the new darts of index at least four. -/
theorem st8_left_new (i : Fin 6) (s : Bool) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) :
    (st8 S d bm).left (nd i s) = nd i s := by
  rw [st8, join_left_apply_ne _ (by simp [nd, h2]) (by simp [nd, h3])]
  exact st7_left_new i s h0 h1 h2

/-- The eighth intermediate stage fixes the new dart `(3, false)`. -/
theorem st8_left_W : (st8 S d bm).left (nd 3 false) = nd 3 false := by
  rw [st8, join_left_apply_ne _ (by simp) (by simp)]
  exact st7_left_new 3 false (by decide) (by decide) (by decide)

/-- Under the stage hypotheses, the eighth intermediate stage rotates `d` as before. -/
theorem st8_left_d (h : StageHyp S d bm) : (st8 S d bm).left (.inl d) = .inl (S.left d) := by
  rw [st8, join_left_apply_ne _ (by simp) (by simp), st7,
    join_left_apply_ne _ (by simpa using h.d_ne_t) (by simp), st6,
    join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_ne _ (by simp) (by simp),
    st4_left_ne (by simp) h.d_ne_b]
  exact st3_left_inl h.d_ne_t h.d_ne_x

/-- `ϖ₂` after `d`: the corners of `d` and `ϖ₂` lie on the face `σd → A → ϖ → ϖ₂`. -/
theorem st9_plane (h : StageHyp S d bm) : (st9 S d bm).planarEulerMeasure = 0 := by
  have fW : (st8 S d bm).left (nd 3 false) = nd 3 false := st8_left_W
  apply join_plane_of_sameFace _ (st8_plane h)
  · intro c
    exact absurd (sameCycle_eq_of_fixed c.symm fW) (by simp)
  · rw [fW, st8_left_d h]
    have e1 : ((st8 S d bm).left * (st8 S d bm).right) (.inl (S.left d)) = nd 2 false := by
      rw [Equiv.Perm.mul_apply, st_right8, withNew_right_inl]
      show (st8 S d bm).left (.inl (tOf S d)) = _
      rw [st8, join_left_apply_ne _ (by simp) (by simp), st7, join_left_apply_p]
      exact st6_left_A
    have e2 : ((st8 S d bm).left * (st8 S d bm).right) (nd 2 false) = nd 3 true := by
      rw [Equiv.Perm.mul_apply, st_right8, withNew_right_inr]
      show (st8 S d bm).left (nd 2 true) = _
      rw [st8, join_left_apply_p]
      exact st7_left_new 3 true (by decide) (by decide) (by decide)
    have e3 : ((st8 S d bm).left * (st8 S d bm).right) (nd 3 true) = nd 3 false := by
      rw [Equiv.Perm.mul_apply, st_right8, withNew_right_inr]
      exact st8_left_W
    exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).trans (sameCycle_of_apply e3)

/-- The ninth intermediate stage fixes the new darts of index at least four. -/
theorem st9_left_new (i : Fin 6) (s : Bool) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) :
    (st9 S d bm).left (nd i s) = nd i s := by
  rw [st9, join_left_apply_ne _ (by simp) (by simp [nd, h3])]
  exact st8_left_new i s h0 h1 h2 h3

/-- Under the stage hypotheses, the tenth intermediate stage is plane. -/
theorem st10_plane (h : StageHyp S d bm) : (st10 S d bm).planarEulerMeasure = 0 := by
  have fA : (st9 S d bm).left (nd 4 false) = nd 4 false :=
    st9_left_new 4 false (by decide) (by decide) (by decide) (by decide)
  have fa : (st9 S d bm).left (nd 4 true) = nd 4 true :=
    st9_left_new 4 true (by decide) (by decide) (by decide) (by decide)
  exact join_plane_isolated _ (st9_plane h) (e₂ := nd 4 true) fA fa (by rw [st_right9]; simp)
    (by rw [st_right9]; simp) (left_ne_of_fixed fA (by simp)) (left_ne_of_fixed fa (by simp))

/-- The tenth intermediate stage fixes the new darts of index five. -/
theorem st10_left_new (i : Fin 6) (s : Bool) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3)
    (h4 : i ≠ 4) : (st10 S d bm).left (nd i s) = nd i s := by
  rw [st10, join_left_apply_ne _ (by simp [nd, h0]) (by simp [nd, h4])]
  exact st9_left_new i s h0 h1 h2 h3

/-- Under the stage hypotheses, the eleventh intermediate stage is plane. -/
theorem st11_plane (h : StageHyp S d bm) : (st11 S d bm).planarEulerMeasure = 0 := by
  have fb : (st10 S d bm).left (nd 5 true) = nd 5 true :=
    st10_left_new 5 true (by decide) (by decide) (by decide) (by decide) (by decide)
  have fB : (st10 S d bm).left (nd 5 false) = nd 5 false :=
    st10_left_new 5 false (by decide) (by decide) (by decide) (by decide) (by decide)
  exact join_plane_isolated _ (st10_plane h) (e₂ := nd 5 false) fb fB (by rw [st_right10]; simp)
    (by rw [st_right10]; simp) (left_ne_of_fixed fb (by simp)) (left_ne_of_fixed fB (by simp))

/-- The eleventh intermediate stage fixes the new dart `(5, false)`. -/
theorem st11_left_B' : (st11 S d bm).left (nd 5 false) = nd 5 false := by
  rw [st11, join_left_apply_ne _ (by simp) (by simp)]
  exact st10_left_new 5 false (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The dart before `B'` reaches `j'`. -/
theorem st11_left_xs' (h : StageHyp S d bm) : (st11 S d bm).left (xs' S d) = nd 0 false := by
  by_cases hx : xOf S d = tOf S d
  · have e : xs' S d = nd 1 false := by simp [xs', hx]
    rw [e, st11, join_left_apply_ne _ (by simp) (by simp), st10,
      join_left_apply_ne _ (by simp) (by simp), st9, join_left_apply_ne _ (by simp) (by simp), st8,
      join_left_apply_ne _ (by simp) (by simp), st7, join_left_apply_ne _ (by simp) (by simp), st6,
      join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_q,
      st4_left_ne (by simp) (by intro b0 _; simp)]
    exact st3_left_j'_of_eq hx
  · have e : xs' S d = .inl (xOf S d) := by simp [xs', hx]
    have e' : xs S d = .inl (xOf S d) := by simp [xs, hx]
    have hdx : (.inl (xOf S d) : α ⊕ (Fin 6 × Bool)) ≠ .inl d := by simpa using h.d_ne_x.symm
    have hbx : ∀ b0, bm = some b0 → (.inl (xOf S d) : α ⊕ (Fin 6 × Bool)) ≠ .inl b0 :=
      fun b0 hb => by simpa using (h.b_ne_x hb).symm
    rw [e, st11, join_left_apply_ne _ (by simp) (by simp), st10,
      join_left_apply_ne _ (by simp) (by simp), st9, join_left_apply_ne _ hdx (by simp), st8,
      join_left_apply_ne _ (by simp) (by simp), st7, join_left_apply_ne _ (by simpa using hx) (by simp),
      st6, join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_ne _ (by simp) (by simp),
      st4_left_ne (by simp) hbx, ← e']
    exact st3_left_xs

/-- **One stage keeps the map plane** (Lemma 29.3): `B'` before
`j'`, the corners of `x` and `B'` lying on the face `j' → A' → b' → B'`. -/
theorem stage_plane (h : StageHyp S d bm) : (stage S d bm).planarEulerMeasure = 0 := by
  have fB : (st11 S d bm).left (nd 5 false) = nd 5 false := st11_left_B'
  apply join_plane_of_sameFace _ (st11_plane h)
  · intro c
    exact absurd (sameCycle_eq_of_fixed c.symm fB) (by unfold xs'; split_ifs <;> simp)
  · rw [fB, st11_left_xs' h]
    have e1 : ((st11 S d bm).left * (st11 S d bm).right) (nd 0 false) = nd 4 false := by
      rw [Equiv.Perm.mul_apply, st_right11, withNew_right_inr]
      show (st11 S d bm).left (nd 0 true) = _
      rw [st11, join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_p]
      exact st9_left_new 4 false (by decide) (by decide) (by decide) (by decide)
    have e2 : ((st11 S d bm).left * (st11 S d bm).right) (nd 4 false) = nd 5 true := by
      rw [Equiv.Perm.mul_apply, st_right11, withNew_right_inr]
      show (st11 S d bm).left (nd 4 true) = _
      rw [st11, join_left_apply_p]
      exact st10_left_new 5 true (by decide) (by decide) (by decide) (by decide) (by decide)
    have e3 : ((st11 S d bm).left * (st11 S d bm).right) (nd 5 true) = nd 5 false := by
      rw [Equiv.Perm.mul_apply, st_right11, withNew_right_inr]
      exact st11_left_B'
    exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).trans (sameCycle_of_apply e3)

end Plane5

/-! ### Hypothesis (H) for the next stage -/

section Next

variable {S : PermutationSystem α} {d : α} {bm : Option α}

/-- The third intermediate stage rotates `(0, true)` to `f`. -/
theorem st3_left_j : (st3 S d).left (nd 0 true) = .inl (fOf S d) := by
  have hj : (nd 0 true : α ⊕ (Fin 6 × Bool)) ≠ xs S d := by
    unfold xs; split_ifs <;> simp
  rw [st3_left]; simp only [hj, ite_false]; simp [st2_left_xs]

/-- `A'` is followed by `f` at `c^L`. -/
theorem st_right_stage : (stage S d bm).right = (withNew S).right := st_right4 S d bm

/-- The stage rotation sends the new dart `(4, false)` to `f`. -/
theorem stage_left_A' : (stage S d bm).left (nd 4 false) = .inl (fOf S d) := by
  have hx : (nd 4 false : α ⊕ (Fin 6 × Bool)) ≠ xs' S d := by
    unfold xs'; split_ifs <;> simp
  rw [stage, join_left_apply_ne _ hx (by simp), st11, join_left_apply_ne _ (by simp) (by simp), st10,
    join_left_apply_q, st9, join_left_apply_ne _ (by simp) (by simp), st8,
    join_left_apply_ne _ (by simp) (by simp), st7, join_left_apply_ne _ (by simp) (by simp), st6,
    join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_ne _ (by simp) (by simp),
    st4_left_ne (by simp) (by intro b0 _; simp)]
  exact st3_left_j

/-- `b'` is followed by `a'` at the new row `ρ'`. -/
theorem stage_left_b' : (stage S d bm).left (nd 5 true) = nd 4 true := by
  have hx : (nd 5 true : α ⊕ (Fin 6 × Bool)) ≠ xs' S d := by
    unfold xs'; split_ifs <;> simp
  rw [stage, join_left_apply_ne _ hx (by simp), st11, join_left_apply_q, st10,
    join_left_apply_ne _ (by simp) (by simp)]
  exact st9_left_new 4 true (by decide) (by decide) (by decide) (by decide)

/-- **(H) after a stage**: the corner of the new landing dart `α f` and the
corner of `b'` lie on one face (`a' → f → σ (α f)`). -/
theorem stage_face_next :
    ((stage S d bm).left * (stage S d bm).right).SameCycle
      ((stage S d bm).left (.inl (S.right (fOf S d)))) ((stage S d bm).left (nd 5 true)) := by
  rw [stage_left_b']
  have e1 : ((stage S d bm).left * (stage S d bm).right) (nd 4 true) = .inl (fOf S d) := by
    rw [Equiv.Perm.mul_apply, st_right_stage, withNew_right_inr]
    exact stage_left_A'
  have e2 : ((stage S d bm).left * (stage S d bm).right) (.inl (fOf S d)) =
      (stage S d bm).left (.inl (S.right (fOf S d))) := by
    rw [Equiv.Perm.mul_apply, st_right_stage, withNew_right_inl]
  exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).symm

/-- **(H) through a pass**: at a column with the single dart `t`, the
landing dart moves to `σ d` and the corner face is kept. -/
theorem pass_face (T : PermutationSystem α) (hinv : Function.Involutive T.right) {d b : α}
    (ht : T.left (tOf T d) = tOf T d)
    (hH : (T.left * T.right).SameCycle (T.left d) b) :
    (T.left * T.right).SameCycle (T.left (T.left d)) b := by
  have e1 : (T.left * T.right) (T.left d) = tOf T d := by
    rw [Equiv.Perm.mul_apply]; exact ht
  have e2 : (T.left * T.right) (tOf T d) = T.left (T.left d) := by
    rw [Equiv.Perm.mul_apply]
    exact congrArg T.left (hinv _)
  exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).symm.trans hH

end Next

/-! ### The rotation after a stage -/

section Final

variable {S : PermutationSystem α} {d : α} {bm : Option α}

/-- An old dart other than `x` is not the dart before `x` in the final step. -/
theorem inl_ne_xs' {z : α} (hzx : z ≠ xOf S d) : (.inl z : α ⊕ (Fin 6 × Bool)) ≠ xs' S d := by
  unfold xs'; split_ifs <;> simp [hzx]

/-- A new dart other than `(1, false)` is not the dart before `x` in the final step. -/
theorem nd_ne_xs' {i : Fin 6} {s : Bool} (hi : (i, s) ≠ (1, false)) :
    (nd i s : α ⊕ (Fin 6 × Bool)) ≠ xs' S d := by
  unfold xs'; split_ifs
  · intro e; exact hi (Sum.inr_injective e)
  · simp

/-- Old darts away from `t`, `x`, `b₋` and `d` keep their successor. -/
theorem stage_left_old {z : α} (hzt : z ≠ tOf S d) (hzx : z ≠ xOf S d) (hzd : z ≠ d)
    (hzb : ∀ b0, bm = some b0 → z ≠ b0) : (stage S d bm).left (.inl z) = .inl (S.left z) := by
  rw [stage, join_left_apply_ne _ (inl_ne_xs' hzx) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simpa using hzd) (by simp), st8, join_left_apply_ne _ (by simp) (by simp),
    st7, join_left_apply_ne _ (by simpa using hzt) (by simp), st6,
    join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_ne _ (by simp) (by simp),
    st4_left_ne (by simp) (fun b0 hb => by simpa using hzb b0 hb)]
  exact st3_left_inl hzt hzx

/-- The stage rotation sends `t` to the new dart `(2, false)`. -/
theorem stage_left_t (h : StageHyp S d bm) : (stage S d bm).left (.inl (tOf S d)) = nd 2 false := by
  have hx : (.inl (tOf S d) : α ⊕ (Fin 6 × Bool)) ≠ xs' S d := by
    unfold xs'; split_ifs with hx
    · simp
    · simpa [eq_comm] using hx
  rw [stage, join_left_apply_ne _ hx (by simp), st11, join_left_apply_ne _ (by simp) (by simp), st10,
    join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simpa [eq_comm] using h.d_ne_t) (by simp), st8,
    join_left_apply_ne _ (by simp) (by simp), st7, join_left_apply_p]
  exact st6_left_A

/-- When `x ≠ t`, the stage rotation sends `x` to the new dart `(5, false)`. -/
theorem stage_left_x (hx : xOf S d ≠ tOf S d) :
    (stage S d bm).left (.inl (xOf S d)) = nd 5 false := by
  have e : xs' S d = .inl (xOf S d) := by simp [xs', hx]
  rw [← e, stage, join_left_apply_p]
  exact st11_left_B'

/-- The stage rotation sends `d` to the new dart `(3, false)`. -/
theorem stage_left_d (h : StageHyp S d bm) : (stage S d bm).left (.inl d) = nd 3 false := by
  rw [stage, join_left_apply_ne _ (inl_ne_xs' h.d_ne_x) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_p]
  exact st8_left_W

/-- The stage rotation sends the new dart `(3, false)` to the old successor of `d`. -/
theorem stage_left_W (h : StageHyp S d bm) : (stage S d bm).left (nd 3 false) = .inl (S.left d) := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_q]
  exact st8_left_d h

/-- The stage rotation sends the previous tie dart to the new dart `(1, true)`. -/
theorem stage_left_b0 (h : StageHyp S d bm) {b0 : α} (hb : bm = some b0) :
    (stage S d bm).left (.inl b0) = nd 1 true := by
  rw [stage, join_left_apply_ne _ (inl_ne_xs' (h.b_ne_x hb)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simpa using (h.last b0 hb).2.1) (by simp), st8,
    join_left_apply_ne _ (by simp) (by simp), st7,
    join_left_apply_ne _ (by simpa using h.b_ne_t hb) (by simp), st6,
    join_left_apply_ne _ (by simp) (by simp), st5, join_left_apply_ne _ (by simp) (by simp)]
  subst hb
  rw [st4_left_some]
  simp only [ite_true]
  exact st3_left_new 1 true (by decide)

/-- The stage rotation sends the new dart `(4, true)` to `(5, true)`. -/
theorem stage_left_a' : (stage S d bm).left (nd 4 true) = nd 5 true := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11, join_left_apply_p]
  exact st10_left_new 5 true (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The stage rotation sends the new dart `(1, true)` to `(2, true)`. -/
theorem stage_left_b : (stage S d bm).left (nd 1 true) = nd 2 true := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simp) (by simp), st8, join_left_apply_ne _ (by simp) (by simp), st7,
    join_left_apply_ne _ (by simp) (by simp), st6, join_left_apply_p]
  exact st5_left_new 2 true (by decide) (by decide)

/-- The stage rotation sends the new dart `(2, false)` to `(0, true)`. -/
theorem stage_left_A (h : StageHyp S d bm) : (stage S d bm).left (nd 2 false) = nd 0 true := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simp) (by simp), st8, join_left_apply_ne _ (by simp) (by simp), st7,
    join_left_apply_q]
  exact st6_left_t h

/-- When `x ≠ t`, the stage rotation sends the new dart `(1, false)` to the old successor of `t`. -/
theorem stage_left_B (hx : xOf S d ≠ tOf S d) :
    (stage S d bm).left (nd 1 false) = .inl (S.left (tOf S d)) := by
  have e : xs' S d = .inl (xOf S d) := by simp [xs', hx]
  have e' : xs S d = .inl (xOf S d) := by simp [xs, hx]
  rw [stage, join_left_apply_ne _ (by rw [e]; simp) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simp) (by simp), st8, join_left_apply_ne _ (by simp) (by simp), st7,
    join_left_apply_ne _ (by simp) (by simp), st6, join_left_apply_ne _ (by simp) (by simp), st5,
    join_left_apply_q, st4_left_ne (by simp) (by intro b0 _; simp), st3_left]
  simp [e', st2_left]

/-- When `x = t`, the stage rotation sends the new dart `(1, false)` to `(5, false)`. -/
theorem stage_left_B_deg (hx : xOf S d = tOf S d) : (stage S d bm).left (nd 1 false) = nd 5 false := by
  have e : xs' S d = nd 1 false := by simp [xs', hx]
  rw [← e, stage, join_left_apply_p]
  exact st11_left_B'

/-- The stage rotation sends the new dart `(0, true)` to `(4, false)`. -/
theorem stage_left_j : (stage S d bm).left (nd 0 true) = nd 4 false := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_p]
  exact st9_left_new 4 false (by decide) (by decide) (by decide) (by decide)

/-- The stage rotation sends the new dart `(5, false)` to `(0, false)`. -/
theorem stage_left_B' (h : StageHyp S d bm) : (stage S d bm).left (nd 5 false) = nd 0 false := by
  rw [stage, join_left_apply_q]
  exact st11_left_xs' h

/-- The stage rotation sends the new dart `(0, false)` to `(1, false)`. -/
theorem stage_left_j' : (stage S d bm).left (nd 0 false) = nd 1 false := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simp) (by simp), st8, join_left_apply_ne _ (by simp) (by simp), st7,
    join_left_apply_ne _ (by simp) (by simp), st6, join_left_apply_ne _ (by simp) (by simp), st5,
    join_left_apply_p]
  exact st4_left_B

/-- The stage rotation sends the new dart `(2, true)` to `(3, true)`. -/
theorem stage_left_a : (stage S d bm).left (nd 2 true) = nd 3 true := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simp) (by simp), st8, join_left_apply_p]
  exact st7_left_new 3 true (by decide) (by decide) (by decide)

/-- `ϖ` is followed by the successor of `b` before the stage's last moves. -/
theorem stage_left_w_eq : (stage S d bm).left (nd 3 true) = (st4 S d bm).left (nd 1 true) := by
  rw [stage, join_left_apply_ne _ (nd_ne_xs' (by simp)) (by simp), st11,
    join_left_apply_ne _ (by simp) (by simp), st10, join_left_apply_ne _ (by simp) (by simp), st9,
    join_left_apply_ne _ (by simp) (by simp), st8, join_left_apply_q, st7,
    join_left_apply_ne _ (by simp) (by simp), st6, join_left_apply_q, st5,
    join_left_apply_ne _ (by simp) (by simp)]

/-- At the first stage `ϖ` is followed by `b`. -/
theorem stage_left_w_none : (stage S d none).left (nd 3 true) = nd 1 true := by
  rw [stage_left_w_eq]; exact st3_left_new 1 true (by decide)

/-- `ϖ` is followed by the old successor of `b₋`. -/
theorem stage_left_w_some (h : StageHyp S d bm) {b0 : α} (hb : bm = some b0) :
    (stage S d bm).left (nd 3 true) = .inl (S.left b0) := by
  rw [stage_left_w_eq]
  have e1 := h.b_ne_t hb
  have e2 := h.b_ne_x hb
  subst hb
  rw [st4_left_some]
  simp only [show (nd 1 true : α ⊕ (Fin 6 × Bool)) ≠ .inl b0 by simp, ite_false, ite_true]
  exact st3_left_inl e1 e2

end Final

end SymPlGH.Hardness.Sorted.ThreadMap
