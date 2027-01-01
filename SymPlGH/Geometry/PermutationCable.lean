module

public import SymPlGH.Source.GeneratedComponentEulerIsomorphism
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import SymPlGH.Source.Permutation.PermutationOrbitLabel
public import SymPlGH.Source.Permutation.PermutationOrbitRestriction

/-!
# Cabling a rotation system

Every dart of a two-permutation system is replaced by `w` consecutive darts in
its rotation, and every edge by `w` parallel edges, the copies reversed at the
far end (`cable`). The rotation cycles and the components are those of the
original system; every old face survives on the copies `0`, and every pair of
neighbouring parallel edges bounds one new face of length two. The planar
Euler measure is therefore unchanged (`cable_planarEulerMeasure`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Cable

open SymPlGH.Source SymPlGH.Source.Permutation

variable {α : Type} [Fintype α] [DecidableEq α] {w : ℕ}

/-- The rotation of the cable: the next copy, and after the last copy the
first copy of the next dart. -/
def tower (hw : 0 < w) (l : Equiv.Perm α) : Equiv.Perm (α × Fin w) where
  toFun p := if h : p.2.val + 1 < w then (p.1, ⟨p.2.val + 1, h⟩) else (l p.1, ⟨0, hw⟩)
  invFun p := if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (l.symm p.1, ⟨w - 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨x, s⟩
    by_cases h : s.val + 1 < w
    · simp [h]
    · have hs : s.val = w - 1 := by have := s.isLt; omega
      simp only [h, ↓reduceDIte, lt_self_iff_false, Equiv.symm_apply_apply]
      exact Prod.ext rfl (Fin.ext hs.symm)
  right_inv p := by
    rcases p with ⟨x, s⟩
    by_cases h : 0 < s.val
    · have h' : s.val - 1 + 1 < w := by have := s.isLt; omega
      simp only [h, ↓reduceDIte, h']
      exact Prod.ext rfl (Fin.ext (by simp; omega))
    · have hs : s.val = 0 := by omega
      have h' : ¬ (w - 1 + 1 < w) := by omega
      simp only [h, ↓reduceDIte, h', Equiv.apply_symm_apply]
      exact Prod.ext rfl (Fin.ext hs.symm)

/-- For `s + 1 < w`, the tower permutation sends `(x, s)` to `(x, s + 1)`. -/
theorem tower_apply_lt (hw : 0 < w) (l : Equiv.Perm α) (x : α) (s : ℕ) (h : s + 1 < w) :
    tower hw l (x, ⟨s, by omega⟩) = (x, ⟨s + 1, h⟩) := by
  simp [tower, h]

/-- The tower permutation sends `(x, w - 1)` to `(l x, 0)`. -/
theorem tower_apply_last (hw : 0 < w) (l : Equiv.Perm α) (x : α) :
    tower hw l (x, ⟨w - 1, by omega⟩) = (l x, ⟨0, hw⟩) := by
  have h : ¬ (w - 1 + 1 < w) := by omega
  simp [tower, h]

/-- Powers of the tower move up the floors. -/
theorem tower_pow_zero (hw : 0 < w) (l : Equiv.Perm α) (x : α) (k : ℕ) (hk : k < w) :
    (tower hw l ^ k) (x, ⟨0, hw⟩) = (x, ⟨k, hk⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), tower_apply_lt hw l x k hk]

/-- A full turn of the tower applies the base map. -/
theorem tower_pow_w (hw : 0 < w) (l : Equiv.Perm α) (x : α) :
    (tower hw l ^ w) (x, ⟨0, hw⟩) = (l x, ⟨0, hw⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  rw [pow_succ', Equiv.Perm.mul_apply, tower_pow_zero hw l x m (by omega)]
  exact tower_apply_last hw l x

/-- A function invariant under a permutation is constant on its cycles. -/
theorem sameCycle_invariant {β γ : Type} [Finite β] {σ : Equiv.Perm β} (f : β → γ)
    (hf : ∀ p, f (σ p) = f p) {a b : β} (h : σ.SameCycle a b) : f a = f b := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  subst hi
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]

/-- Every floor lies in the cycle of the ground floor. -/
theorem sameCycle_zero (hw : 0 < w) (l : Equiv.Perm α) (x : α) (s : Fin w) :
    (tower hw l).SameCycle (x, ⟨0, hw⟩) (x, s) :=
  ⟨s.val, by rw [zpow_natCast, tower_pow_zero hw l x s.val s.isLt]⟩

/-- In the cabled system, the first copy of `x` and the first copy of `l x` lie on the same cycle. -/
theorem sameCycle_next (hw : 0 < w) (l : Equiv.Perm α) (x : α) :
    (tower hw l).SameCycle (x, ⟨0, hw⟩) (l x, ⟨0, hw⟩) :=
  ⟨w, by rw [zpow_natCast, tower_pow_w]⟩

/-- Cycle relations of the base lift to the tower. -/
theorem sameCycle_lift (hw : 0 < w) (l : Equiv.Perm α) {x y : α} (h : l.SameCycle x y) :
    (tower hw l).SameCycle (x, ⟨0, hw⟩) (y, ⟨0, hw⟩) := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  subst hi
  clear h
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (sameCycle_next hw l _)

/-- **The rotation of the cable has the cycles of the original rotation.** -/
theorem orbitCount_tower (hw : 0 < w) (l : Equiv.Perm α) :
    orbitCount (tower hw l) = orbitCount l := by
  let label : α × Fin w → OrbitQuotient l := fun p => ⟦p.1⟧
  have inv : ∀ p, label (tower hw l p) = label p := by
    rintro ⟨x, s⟩
    by_cases h : s.val + 1 < w
    · simp [label, tower, h]
    · simp only [label, tower, h, ↓reduceDIte, Equiv.coe_fn_mk]
      exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
  rw [orbitCount_eq_natCard_label (tower hw l) label (fun p q => ?_) ?_, card_orbitQuotient]
  rotate_left
  · constructor
    · exact sameCycle_invariant label inv
    · intro h
      have h' : l.SameCycle p.1 q.1 := Quotient.exact h
      exact ((sameCycle_zero hw l p.1 p.2).symm.trans (sameCycle_lift hw l h')).trans
        (sameCycle_zero hw l q.1 q.2)
  · intro o
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    exact ⟨(x, ⟨0, hw⟩), rfl⟩

/-- The cable of a two-permutation system. -/
def cable (hw : 0 < w) (P : PermutationSystem α) : PermutationSystem (α × Fin w) where
  left := tower hw P.left
  right := Equiv.prodCongr P.right Fin.revPerm

/-- **Cabling preserves the generated components.** -/
theorem componentCount_cable (hw : 0 < w) (P : PermutationSystem α) :
    (cable hw P).componentCount = P.componentCount := by
  have down : ∀ {p q}, (cable hw P).Connected p q → P.Connected p.1 q.1 := by
    intro p q h
    induction h with
    | rel p q step =>
      rcases step with h | h
      · rcases p with ⟨x, s⟩
        change tower hw P.left (x, s) = q at h
        subst h
        by_cases hs : s.val + 1 < w
        · simp only [tower, hs, ↓reduceDIte, Equiv.coe_fn_mk]; exact Relation.EqvGen.refl _
        · simp only [tower, hs, ↓reduceDIte, Equiv.coe_fn_mk]
          exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · change Equiv.prodCongr P.right Fin.revPerm p = q at h
        subst h
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have toZero : ∀ p : α × Fin w, (cable hw P).Connected p (p.1, ⟨0, hw⟩) := fun p =>
    (cable hw P).connected_of_left_sameCycle (sameCycle_zero hw P.left p.1 p.2).symm
  have up : ∀ {x y}, P.Connected x y → (cable hw P).Connected (x, ⟨0, hw⟩) (y, ⟨0, hw⟩) := by
    intro x y h
    induction h with
    | rel x y step =>
      rcases step with h | h
      · change P.left x = y at h
        subst h
        exact (cable hw P).connected_of_left_sameCycle (sameCycle_next hw P.left x)
      · change P.right x = y at h
        subst h
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)) (toZero _)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  unfold PermutationSystem.componentCount
  refine Nat.card_congr
    { toFun := Quotient.map (fun p => p.1) (fun p q h => down h)
      invFun := Quotient.map (fun x => (x, ⟨0, hw⟩)) (fun x y h => up h)
      left_inv := fun o => ?_
      right_inv := fun o => ?_ }
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep o
    exact Quotient.sound (Relation.EqvGen.symm _ _ (toZero p))
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    rfl

/-- A fixed-point-free involution has half as many orbits as points. -/
theorem two_mul_orbitCount_of_fixedFree {B : Type} [Fintype B] [DecidableEq B]
    (p : Equiv.Perm B) (involutive : Function.Involutive p) (fixedFree : ∀ d, p d ≠ d) :
    2 * orbitCount p = Fintype.card B := by
  have support : p.supportFinset = Finset.univ := by
    ext d
    simp [fixedFree]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have square : p ^ 2 = 1 := by
    rw [pow_two]
    exact Equiv.ext involutive
  have allTwo := Equiv.Perm.cycleType_of_pow_prime_eq_one square
  have card : p.cycleType.sum = Fintype.card B := by
    rw [Equiv.Perm.sum_cycleType, support, Finset.card_univ]
  have count : p.cycleType.sum = 2 * p.cycleType.card := by
    conv_lhs => rw [allTwo]
    simp [Nat.mul_comm]
  have fixed : IsEmpty {d : B // p d = d} := ⟨fun d => fixedFree d.val d.property⟩
  unfold orbitCount
  rw [Fintype.card_eq_zero, add_zero]
  exact count.symm.trans card

/-- On floor `0`, the face permutation of the cable acts as the face permutation of `P` and stays
    on floor `0`. -/
theorem cable_face_zero (hw : 0 < w) (P : PermutationSystem α) (x : α) :
    ((cable hw P).left * (cable hw P).right) (x, ⟨0, hw⟩) = ((P.left * P.right) x, ⟨0, hw⟩) := by
  have : (Fin.revPerm ⟨0, hw⟩ : Fin w) = ⟨w - 1, by omega⟩ := Fin.ext (by simp [Fin.rev])
  simp only [cable, Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Prod.map, this]
  exact tower_apply_last hw P.left _

/-- On a floor `s > 0`, the face permutation of the cable sends `(x, s)` to `(P.right x, w - s)`. -/
theorem cable_face_pos (hw : 0 < w) (P : PermutationSystem α) (x : α) (s : Fin w) (hs : 0 < s.val) :
    ((cable hw P).left * (cable hw P).right) (x, s) = (P.right x, ⟨w - s.val, by omega⟩) := by
  have hr : (Fin.revPerm s : Fin w).val + 1 < w := by simp [Fin.rev]; omega
  simp only [cable, Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Prod.map, tower, hr, ↓reduceDIte,
    Equiv.coe_fn_mk]
  exact Prod.ext rfl (Fin.ext (by simp [Fin.rev]; omega))

/-- **Cabling preserves the planar Euler measure** of a system whose second
generator is a fixed-point-free involution. -/
theorem cable_planarEulerMeasure (hw : 0 < w) (P : PermutationSystem α)
    (hinv : Function.Involutive P.right) (hfree : ∀ x, P.right x ≠ x) :
    (cable hw P).planarEulerMeasure = P.planarEulerMeasure := by
  let F := (cable hw P).left * (cable hw P).right
  let pred : α × Fin w → Prop := fun p => p.2.val = 0
  have hinvariant : ∀ p, pred (F p) ↔ pred p := by
    rintro ⟨x, s⟩
    by_cases hs : s.val = 0
    · have : s = ⟨0, hw⟩ := Fin.ext hs
      subst this
      simp only [pred, F, cable_face_zero]
    · simp only [pred, F, cable_face_pos hw P x s (by omega), hs, iff_false]
      omega
  have hconstant : ∀ p q, F.SameCycle p q → (pred p ↔ pred q) := fun p q h =>
    sameCycle_invariant (fun p => decide (pred p)) (fun p => by simp only [hinvariant]) h |> fun h' => by
      simpa using h'
  have split := orbitCount_eq_restriction_add_complement F pred hinvariant hconstant
  -- the copies `0` carry the old faces
  have zeroPart : orbitCount (F.subtypePerm hinvariant) = orbitCount (P.left * P.right) := by
    refine (orbitCount_conj_equiv (β := α)
      { toFun := fun p => p.val.1
        invFun := fun x => ⟨(x, ⟨0, hw⟩), rfl⟩
        left_inv := fun p => by
          rcases p with ⟨⟨x, s⟩, hs⟩
          exact Subtype.ext (Prod.ext rfl (Fin.ext hs.symm))
        right_inv := fun x => rfl } (fun p => ?_))
    rcases p with ⟨⟨x, s⟩, hs⟩
    have : s = ⟨0, hw⟩ := Fin.ext hs
    subst this
    change (F (x, ⟨0, hw⟩)).1 = _
    simp only [F, cable_face_zero]
    rfl
  -- the other copies pair into faces of length two
  have restPart : 2 * orbitCount (F.subtypePerm (fun p => not_congr (hinvariant p)) :
      Equiv.Perm {p // ¬ pred p}) = Fintype.card α * (w - 1) := by
    rw [two_mul_orbitCount_of_fixedFree]
    · have : Fintype.card {p : α × Fin w // ¬ pred p} = Fintype.card α * (w - 1) := by
        rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
        have : Fintype.card {p : α × Fin w // pred p} = Fintype.card α :=
          Fintype.card_congr
            { toFun := fun p => p.val.1
              invFun := fun x => ⟨(x, ⟨0, hw⟩), rfl⟩
              left_inv := fun p => by
                rcases p with ⟨⟨x, s⟩, hs⟩
                exact Subtype.ext (Prod.ext rfl (Fin.ext hs.symm))
              right_inv := fun x => rfl }
        rw [this, Nat.mul_sub, mul_one]
      convert this using 2
    · rintro ⟨⟨x, s⟩, hs⟩
      apply Subtype.ext
      have hs' : 0 < s.val := Nat.pos_of_ne_zero hs
      change F (F (x, s)) = (x, s)
      rw [cable_face_pos hw P x s hs', cable_face_pos hw P _ _ (by show 0 < w - s.val; omega)]
      exact Prod.ext (hinv x) (Fin.ext (by simp; omega))
    · rintro ⟨⟨x, s⟩, hs⟩ h
      have hs' : 0 < s.val := Nat.pos_of_ne_zero hs
      have := congrArg (fun p => p.val.1) h
      change (F (x, s)).1 = x at this
      rw [cable_face_pos hw P x s hs'] at this
      exact hfree x this
  have edges : 2 * orbitCount P.right = Fintype.card α := two_mul_orbitCount_of_fixedFree _ hinv hfree
  obtain ⟨A, B, hsplit, hA, hB⟩ : ∃ A B : ℕ, orbitCount F = A + B ∧ A = orbitCount (P.left * P.right) ∧
      2 * B = Fintype.card α * (w - 1) :=
    ⟨_, _, split, by convert zeroPart, by convert restPart⟩
  have hcomp := componentCount_cable hw P
  have hrot := orbitCount_tower hw P.left
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  change 2 * ((cable hw P).componentCount : ℤ) - (orbitCount (tower hw P.left) : ℤ) - (orbitCount F : ℤ) +
      ((Fintype.card (α × Fin w) / 2 : ℕ) : ℤ) = _
  rw [hcomp, hrot, hsplit, hA, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  have e1 : Fintype.card α * (m + 1) / 2 = orbitCount P.right * (m + 1) := by
    rw [← edges, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have e2 : Fintype.card α / 2 = orbitCount P.right := by rw [← edges]; simp
  simp only [Nat.add_sub_cancel] at hB
  rw [e1, e2]
  have hB' : B = orbitCount P.right * m := by
    have : 2 * B = 2 * (orbitCount P.right * m) := by rw [hB, ← edges, mul_assoc]
    omega
  rw [hB']
  push_cast
  ring

end SymPlGH.Cable
