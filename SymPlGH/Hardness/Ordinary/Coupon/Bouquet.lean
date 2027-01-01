module

public import SymPlGH.Geometry.ContourNoncrossing
public import SymPlGH.Geometry.ContourComponents
public import SymPlGH.Source.VertexRows

/-!
# The row of a plane one-vertex map is noncrossing

Lemma 17.22. If a well-formed planar map has its darts in
one vertex row, no two of its edges alternate along the row (`bouquet_noncrossing`). This is
the contour statement `chordWordNoncrossing_contourWord` for the empty forest: the contour
walk with no tree darts is the rotation orbit, which is the row (`contourWalk_false`), and a
map whose darts form one rotation cycle has one component (`componentCount_one_of_cycle`).
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows SymPlGH.Geometry

/-- A map whose darts form one rotation cycle has one component. -/
theorem componentCount_one_of_cycle (code : MapCode) (hrot : Function.Bijective code.rotation)
    (hpair : Function.Involutive code.pairing) (a : Fin code.dartCount)
    (hcyc : ∀ d, Equiv.Perm.SameCycle (Equiv.ofBijective code.rotation hrot) a d) : code.componentCount = 1 := by
  rw [componentCount_eq_system code hrot hpair]
  unfold PermutationSystem.componentCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ a⟩⟩
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  exact Quotient.sound (PermutationSystem.connected_of_left_sameCycle _ ((hcyc x).symm.trans (hcyc y)))

/-- A well-formed map whose darts form one rotation cycle has one vertex. -/
theorem vertexCount_one_of_cycle (code : MapCode) (hwell : code.WellFormed) (a : Fin code.dartCount)
    (hcyc : ∀ d, (code.rotationPermutation hwell).SameCycle a d) : code.vertexCount = 1 := by
  rw [code.vertexCount_eq_orbitCount hwell, ← Permutation.card_orbitQuotient, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ a⟩⟩
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  exact Quotient.sound ((hcyc x).symm.trans (hcyc y))

/-- The contour walk without tree darts follows a row. -/
theorem contourWalk_false (M : MapCode) :
    ∀ (k : ℕ) (r : List (Fin M.dartCount)) (x : Fin M.dartCount) (s : List (Fin M.dartCount)),
      r = x :: s → r.Nodup → (∀ y ∈ r, M.rotation y = r.formPerm y) → k ≤ r.length →
        contourWalk M (fun _ => false) x k = r.take k
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, r, x, s, hr, hnd, hrot, hk => by
    subst hr
    rcases s with _ | ⟨y, s⟩
    · have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rfl
    · have hstep : contourStep M (fun _ => false) x = y := by
        simp only [contourStep, Bool.false_eq_true, ↓reduceIte]
        rw [hrot x (by simp), List.formPerm_apply_head _ _ _ hnd]
      have hrot' : ∀ z ∈ y :: (s ++ [x]), M.rotation z = (y :: (s ++ [x])).formPerm z := by
        intro z hz
        have e : y :: (s ++ [x]) = (x :: y :: s).rotate 1 := by simp
        rw [e, List.formPerm_rotate _ hnd]
        exact hrot z (by rw [e] at hz; exact List.mem_rotate.mp hz)
      have hnd' : (y :: (s ++ [x])).Nodup := by
        have e : y :: (s ++ [x]) = (x :: y :: s).rotate 1 := by simp
        rw [e]; exact List.nodup_rotate.mpr hnd
      rw [contourWalk, hstep, contourWalk_false M k _ y (s ++ [x]) rfl hnd' hrot' (by simp at hk ⊢; omega)]
      simp only [List.take_succ_cons, List.cons.injEq, true_and]
      rw [← List.cons_append, List.take_append_of_le_length (by simp at hk ⊢; omega)]

/-- **The row of a plane one-vertex map is noncrossing.** -/
theorem bouquet_noncrossing (M : MapCode) (plane : M.IsPlanar) (row : List (Fin M.dartCount))
    (hr : VertexRows M.rotation [row]) : ChordWordNoncrossing M.pairing row := by
  rcases row with _ | ⟨a, t⟩
  · intro x y h
    simpa using h.length_le
  have hfun : ⇑(M.rotationPermutation plane.1) = M.rotation := funext (M.rotationPermutation_apply plane.1)
  have hr' : VertexRows (M.rotationPermutation plane.1) [a :: t] := by rw [hfun]; exact hr
  have hcyc : ∀ d, (M.rotationPermutation plane.1).SameCycle a d := fun d =>
    sameCycle_of_mem_vertexRow hr' List.mem_cons_self List.mem_cons_self
      (by simpa using hr.covers d)
  have hnd : (a :: t).Nodup := by simpa using hr.nodup
  have hfol : ∀ y ∈ a :: t, M.rotation y = (a :: t).formPerm y := fun y hy =>
    (hr.follows _ List.mem_cons_self y hy).symm
  have hwalk := contourWalk_false M (a :: t).length (a :: t) a t rfl hnd hfol le_rfl
  rw [List.take_length] at hwalk
  have hpair : Function.Involutive (treeMap M fun _ => false).pairing := fun d => by
    simp [treeMap]; rfl
  have hconn : (treeMap M fun _ => false).componentCount = M.componentCount := by
    rw [componentCount_one_of_cycle M plane.1.1 plane.1.2.1 a hcyc,
      componentCount_one_of_cycle (treeMap M fun _ => false) plane.1.1 hpair a hcyc]
  have hacyc : M.vertexCount = treeDartCount M (fun _ => false) / 2 + M.componentCount := by
    rw [vertexCount_one_of_cycle M plane.1 a hcyc, componentCount_one_of_cycle M plane.1.1 plane.1.2.1 a hcyc]
    simp [treeDartCount]
  have key := chordWordNoncrossing_contourWord (M := M) (hM := plane.1) (f := fun _ => false)
    (hf := fun _ => rfl) plane hconn hacyc a (a :: t).length (by rw [hwalk]; exact hnd)
  have hword : contourWord M (fun _ => false) a (a :: t).length = a :: t := by
    rw [contourWord, hwalk]
    simp
  rwa [hword] at key

end SymPlGH.Hardness.Ordinary.Coupon
