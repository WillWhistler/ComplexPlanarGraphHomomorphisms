module

public import PlanarHom.PlanarityLRForestFaceCount
public import PlanarHom.RadialPottsBoundaryContainment
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Tactic

/-!
# Noncrossing pairs from a maximal increase in contour cycles

Two interleaving reversals on a single contour first split a cycle and
then merge the two pieces. Since any further reversal adds at most one
cycle, such a pair is impossible when the total increase attains the
number of selected occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open PlanarHom.RadialPotts.Assembly

/-- The cyclic rotation of `Fin n` sends `i` to `i + 1`, wrapping to `0`. -/
theorem finRotate_value {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left]
      have := Fin.val_lt_last h
      omega

/-- Number a single contour in the order of its actual successor. -/
theorem exists_contour_numbering {D : Type} [Finite D] (C : Equiv.Perm D)
    (a : D) (hsingle : ∀ x, C.SameCycle a x) :
    ∃ n : ℕ, ∃ r : D ≃ Fin n, ∀ x, r (C x) = finRotate n (r x) := by
  let xs := FinitePermutationReturnWords.orbitPrefix C
    (Function.minimalPeriod C a) a
  let hnodup : xs.Nodup :=
    FinitePermutationReturnWords.orbitPrefix_nodup C a (le_refl _)
  let hfull : ∀ x, x ∈ xs := fun x => mem_fullContourWord C a x hsingle
  let order := List.Nodup.getEquivOfForallMemList xs hnodup hfull
  refine ⟨xs.length, order.symm, ?_⟩
  intro x
  apply order.injective
  rw [Equiv.apply_symm_apply]
  let i := order.symm x
  have hi : xs.get i = x := order.apply_symm_apply x
  have hp : xs.formPerm = C := formPerm_fullContourWord C a hsingle
  change C x = xs.get (finRotate xs.length i)
  rw [← hi, ← hp, List.get_eq_getElem,
    List.formPerm_apply_getElem xs hnodup i.val i.isLt]
  congr 1
  change (i.val + 1) % xs.length = (finRotate xs.length i).val
  rw [finRotate_value]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have he : i.val + 1 = xs.length := by omega
    rw [he, Nat.mod_self]

private theorem stay_between_after_swap {n : ℕ} {i k x : Fin n}
    (hx : i < x ∧ x ≤ k) :
    i < swapInput (finRotate n) i k x ∧
      swapInput (finRotate n) i k x ≤ k := by
  have hik : i < k := hx.1.trans_le hx.2
  by_cases h : x = k
  · subst x
    rw [swapInput_b]
    have hi : i.val + 1 < n := by omega
    simp only [Fin.lt_def, Fin.le_def, finRotate_value, ite_eq_left hi] at *
    omega
  · have hxi : x ≠ i := ne_of_gt hx.1
    have hswap : @Equiv.swap (Fin n) (Classical.decEq _) i k x = x :=
      @Equiv.swap_apply_of_ne_of_ne (Fin n) (Classical.decEq _) i k x hxi h
    simp only [swapInput, Equiv.trans_apply, hswap]
    have hx' : x < k := lt_of_le_of_ne hx.2 h
    have hl : x.val + 1 < n := by omega
    simp only [Fin.lt_def, Fin.le_def, finRotate_value, ite_eq_left hl] at *
    omega

private theorem finRotate_count {n : ℕ} (a : Fin n) :
    count (finRotate n) = 1 := by
  let _ : NeZero n := a.neZero
  apply count_singleCycle (finRotate n) (0 : Fin n)
  intro x
  use (x.val : ℤ)
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow,
    ← finCycle_eq_finRotate_iterate (k := x)]
  simp

/-- Reversing two pairs in strict alternating order cannot give a net
increase in the number of cycles of the original contour. -/
theorem count_two_interleaved_swaps {n : ℕ} {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    count (swapInput (swapInput (finRotate n) i k) j l) ≤ 1 := by
  let P := swapInput (finRotate n) i k
  have hn : ¬ P.SameCycle j l := by
    intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hi (m : ℕ) : i < P^[m] j ∧ P^[m] j ≤ k := by
      induction m with
      | zero => exact ⟨hij, hjk.le⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact stay_between_after_swap ih
    have hb := (hi m).2
    rw [Equiv.Perm.iterate_eq_pow, hm] at hb
    exact (not_le_of_gt hkl) hb
  have hcount := count_swap_of_separate P j l hn
  have hbound := count_swap_le_add_one (finRotate n) i k
  rw [finRotate_count i] at hbound
  change count P ≤ 1 + 1 at hbound
  change count (swapInput P j l) ≤ 1
  omega

variable {E : Type}

/-- Reverse the two outgoing contour arrows at each selected occurrence. -/
abbrev flipped (C : Equiv.Perm (Dart E)) (S : Finset E) :=
  subsetBoundary C.symm S

/-- The flipped permutation applies `C` after reversing the darts of the edges in `S`. -/
theorem flipped_apply (C : Equiv.Perm (Dart E)) (S : Finset E)
    (a : Dart E) :
    flipped C S a = C (if a.1 ∈ S then reversePerm E a else a) := by
  by_cases h : a.1 ∈ S <;>
    simp [flipped, subsetBoundary, boundaryPermutation, selectedFlip, h, reversePerm]

/-- Flipping a contour twice along the same edges recovers it. -/
@[simp] theorem flipped_twice (C : Equiv.Perm (Dart E)) (S : Finset E) :
    flipped (flipped C S) S = C := by
  apply Equiv.ext
  rintro ⟨e, b⟩
  by_cases h : e ∈ S <;> cases b <;> simp [flipped_apply, h, reversePerm]

/-- Flipping a contour along a set and then along its complement gives the contour composed with
    the full reversal. -/
@[simp] theorem flipped_compl [Fintype E] (C : Equiv.Perm (Dart E))
    (S : Finset E) :
    flipped (flipped C S) Sᶜ = (reversePerm E).trans C := by
  apply Equiv.ext
  rintro ⟨e, b⟩
  by_cases h : e ∈ S <;> cases b <;> simp [flipped_apply, h, reversePerm]

private theorem flipped_insert [Fintype E] (C : Equiv.Perm (Dart E))
    (S : Finset E) (e : E) (he : e ∉ S) (b : Bool) :
    flipped C (insert e S) = swapInput (flipped C S) (e,b) (e,!b) := by
  cases b
  · exact subsetBoundary_insert C.symm S e he
  · change flipped C (insert e S) =
      (@Equiv.swap (Dart E) (Classical.decEq _) (e,true) (e,false)).trans
        (flipped C S)
    rw [@Equiv.swap_comm (Dart E) (Classical.decEq _) (e,true) (e,false)]
    exact subsetBoundary_insert C.symm S e he

/-- Adding the set `T` of occurrence reversals increases the cycle count
by at most its cardinality. An occurrence shared with `S` is kept once. -/
theorem count_flipped_union_le [Fintype E] (C : Equiv.Perm (Dart E))
    (S T : Finset E) :
    count (flipped C (S ∪ T)) ≤ count (flipped C S) + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem he]
    by_cases h : e ∈ S ∪ T
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [flipped_insert C (S ∪ T) e h false, Bool.not_false]
      have hb := count_swap_le_add_one (flipped C (S ∪ T)) (e,false) (e,true)
      omega

private theorem swapInput_conjugate {D F : Type} (P : Equiv.Perm D)
    (Q : Equiv.Perm F) (r : D ≃ F) (hr : ∀ x, r (P x) = Q (r x))
    (a b x : D) :
    r (swapInput P a b x) = swapInput Q (r a) (r b) (r x) := by
  change r (P (Equiv.swap a b x)) = Q (Equiv.swap (r a) (r b) (r x))
  rw [hr, r.injective.map_swap]

private theorem count_flipped_pair_le_of_interleaving [Fintype E]
    (C : Equiv.Perm (Dart E)) {n : ℕ} (r : Dart E ≃ Fin n)
    (hr : ∀ a, r (C a) = finRotate n (r a)) {e f : E} (hef : e ≠ f)
    (b c : Bool)
    (h₁ : r (e,b) < r (f,c))
    (h₂ : r (f,c) < r (e,!b))
    (h₃ : r (e,!b) < r (f,!c)) :
    count (flipped C {e,f}) ≤ 1 := by
  have hswap : flipped C {e,f} =
      swapInput (swapInput C (e,b) (e,!b)) (f,c) (f,!c) := by
    rw [show ({e,f} : Finset E) = insert f (insert e ∅) by ext x; simp [or_comm]]
    rw [flipped_insert C (insert e ∅) f (by simpa using hef.symm) c,
      flipped_insert C ∅ e (by simp) b]
    simp
  rw [hswap, count_of_step _ _ r (fun x =>
    swapInput_conjugate _ _ r (swapInput_conjugate C (finRotate n) r hr (e,b) (e,!b))
      (f,c) (f,!c) x)]
  exact count_two_interleaved_swaps h₁ h₂ h₃

private theorem ordered_pair_position {n : ℕ} (r : Dart E ≃ Fin n)
    (e : E) : ∃ b : Bool, r (e,b) < r (e,!b) := by
  have hne : r (e,false) ≠ r (e,true) := by
    intro h
    simpa using r.injective h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- All pairs flipped from one cyclic contour are noncrossing if the
flips achieve the largest possible cycle count, `1 + S.card`. -/
theorem portNoncrossing_of_count_flipped [Fintype E]
    (C : Equiv.Perm (Dart E)) {n : ℕ} (r : Dart E ≃ Fin n)
    (hr : ∀ a, r (C a) = finRotate n (r a)) (S : Finset E)
    (hcount : count (flipped C S) = 1 + S.card)
    (e f : E) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f) :
    PortNoncrossing (r (e,true)).val (r (e,false)).val
      (r (f,true)).val (r (f,false)).val := by
  obtain ⟨b, hb⟩ := ordered_pair_position r e
  obtain ⟨c, hc⟩ := ordered_pair_position r f
  have hlimited : count (flipped C {e,f}) ≤ 1 → False := by
    intro hlocal
    have hsubset : ({e,f} : Finset E) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he
      · exact hf
    have hsize := Finset.card_sdiff_add_card_eq_card hsubset
    have hbound := count_flipped_union_le C {e,f} (S \ {e,f})
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hsubset, hcount] at hbound
    have hcard : ({e,f} : Finset E).card = 2 := by simp [hef]
    rw [hcard] at hsize
    omega
  have hne (x y : Bool) : (r (e,x)).val ≠ (r (f,y)).val := by
    intro h
    exact hef (congrArg Prod.fst (r.injective (Fin.ext h)))
  have hsorted : PortNoncrossing (r (e,b)).val (r (e,!b)).val
      (r (f,c)).val (r (f,!c)).val := by
    have hbb : (r (e,b)).val < (r (e,!b)).val := hb
    have hcc : (r (f,c)).val < (r (f,!c)).val := hc
    have h₁ := hne b c
    have h₂ := hne b (!c)
    have h₃ := hne (!b) c
    have h₄ := hne (!b) (!c)
    have crossing :
        ((r (e,b)).val < (r (f,c)).val ∧ (r (f,c)).val < (r (e,!b)).val ∧
            (r (e,!b)).val < (r (f,!c)).val) ∨
        ((r (f,c)).val < (r (e,b)).val ∧ (r (e,b)).val < (r (f,!c)).val ∧
            (r (f,!c)).val < (r (e,!b)).val) ∨
        PortNoncrossing (r (e,b)).val (r (e,!b)).val
          (r (f,c)).val (r (f,!c)).val := by
      simp only [PortNoncrossing, min_eq_left hbb.le, max_eq_right hbb.le,
        min_eq_left hcc.le, max_eq_right hcc.le]
      omega
    rcases crossing with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | hn
    · exact (hlimited
        (count_flipped_pair_le_of_interleaving C r hr hef b c h₁ h₂ h₃)).elim
    · have hp := count_flipped_pair_le_of_interleaving C r hr hef.symm c b h₁ h₂ h₃
      exact (hlimited (by simpa only [Finset.pair_comm] using hp)).elim
    · exact hn
  cases b <;> cases c
  · exact hsorted.swap_left.swap_right
  · exact hsorted.swap_left
  · exact hsorted.swap_right
  · exact hsorted

end SymPlGH.Bridge.RotationContour
