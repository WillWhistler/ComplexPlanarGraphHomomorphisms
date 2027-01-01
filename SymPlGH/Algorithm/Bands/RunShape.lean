module

public import SymPlGH.Algorithm.Bands.RunsForms

/-!
# The shape of a run step

Section 14 (the interval calculation). A step of the marked reduction and a
run step on a well-formed system keep the number of bands, make no band longer and leave a sub-permutation of the
source line (`StepShape`, `mstep_shape`, `rstep_shape`); with the image line a permutation of the source line, the
system never grows.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **The shape of a step**: the same number of bands, no band longer, the source line a sub-permutation. -/
structure StepShape (S S' : System Bool) : Prop where
  len_eq : S'.bands.length = S.bands.length
  lenOf_le : ∀ i, S'.lenOf i ≤ S.lenOf i
  sub : S'.src.Subperm S.src

/-- Inserting `a` after an element of `l` is a permutation of `a :: l`. -/
theorem insertAfter_perm {b : ℕ} {l : List ℕ} (hb : b ∈ l) (a : ℕ) : (insertAfter b a l).Perm (a :: l) := by
  rw [insertAfter_eq_take, ite_eq_left hb]
  have := List.perm_middle (a := a) (l₁ := l.take (l.idxOf b + 1)) (l₂ := l.drop (l.idxOf b + 1))
  rwa [List.take_append_drop] at this

/-- Inserting `a` before an element of `l` is a permutation of `a :: l`. -/
theorem insertBefore_perm {b : ℕ} {l : List ℕ} (hb : b ∈ l) (a : ℕ) : (insertBefore b a l).Perm (a :: l) := by
  rw [insertBefore_eq_take, ite_eq_left hb]
  have := List.perm_middle (a := a) (l₁ := l.take (l.idxOf b)) (l₂ := l.drop (l.idxOf b))
  rwa [List.take_append_drop] at this

/-- Each step of the Boolean band algorithm has the expected shape. -/
theorem mstep_shape {S S' : System Bool} {x : MRecord} (hS : S.WF) (h : mstep S = some (S', x)) : StepShape S S' := by
  unfold mstep at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
    have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
    have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
    have hsrc := eq_dropLast_append ha
    by_cases hab : a = b
    · rw [ite_eq_left hab, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, fun _ => le_rfl, (List.dropLast_sublist _).subperm⟩
    rw [ite_eq_right hab] at h
    by_cases h1 : S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨by simp [System.bands], fun i => ?_, List.Subperm.refl _⟩
      rw [System.lenOf_set _ _ _ _ _ (by simpa using hbl), System.lenOf_set _ _ _ _ _ hal]
      by_cases hi : i = b
      · rw [ite_eq_left hi]; subst hi; exact le_rfl
      · rw [ite_eq_right hi]
        by_cases hi' : i = a
        · rw [ite_eq_left hi']; subst hi'; exact Nat.sub_le _ _
        · rw [ite_eq_right hi']; exact le_rfl
    rw [ite_eq_right h1] at h
    by_cases h2 : S.lenOf a < S.lenOf b
    · rw [ite_eq_left h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hbD : b ∈ S.src.dropLast := by
        have : b ∈ S.src.dropLast ++ [a] := by rw [← hsrc]; exact hbS
        rcases List.mem_append.mp this with h' | h'
        · exact h'
        · exact absurd (List.mem_singleton.mp h').symm hab
      refine ⟨by simp [System.bands], fun i => ?_, ?_⟩
      · rw [System.lenOf_set _ _ _ _ _ (by simpa using hal), System.lenOf_set _ _ _ _ _ hbl]
        by_cases hi : i = a
        · rw [ite_eq_left hi]; subst hi; exact le_rfl
        · rw [ite_eq_right hi]
          by_cases hi' : i = b
          · rw [ite_eq_left hi']; subst hi'; exact Nat.sub_le _ _
          · rw [ite_eq_right hi']; exact le_rfl
      · have hp : (S.src.dropLast ++ [a]).Perm (a :: S.src.dropLast) := List.perm_append_singleton _ _
        show (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast).Subperm S.src
        conv_rhs => rw [hsrc]
        split_ifs
        · exact ((insertBefore_perm hbD a).trans hp.symm).subperm
        · exact ((insertAfter_perm hbD a).trans hp.symm).subperm
    · rw [ite_eq_right h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨by simp [System.bands], fun i => ?_, (List.dropLast_sublist _).subperm⟩
      rw [System.lenOf_set _ _ _ _ _ hbl]
      split_ifs with hi
      · subst hi; simp only; omega
      · exact le_rfl
  · exact absurd h (by simp)

/-- The run facts of a step with unchanged band count give the expected step shape. -/
theorem runFacts_shape {S S' : System Bool} {W : ℕ} (hF : RunFacts S S' W) (hlen : S'.bands.length = S.bands.length) :
    StepShape S S' := by
  refine ⟨hlen, fun i => ?_, hF.perm.subperm⟩
  by_cases hi : i = W
  · subst hi
    have := hF.shrink
    omega
  · rw [hF.len i hi]

/-- **A run step on a well-formed system keeps its shape.** -/
theorem rstep_shape {S S' : System Bool} {R : List MRecord} (hS : S.WF) (h : rstep S = some (S', R)) :
    StepShape S S' := by
  have hne : S.src ≠ [] := fun he => by rw [rstep_of_nil he] at h; exact absurd h (by simp)
  obtain ⟨a, b, ha, hb⟩ := lasts_of_ne hS hne
  unfold rstep at h
  rw [ha, hb] at h
  simp only at h
  by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
  · rw [ite_eq_left h1, Option.some.injEq] at h
    by_cases hra : S.revOf a = true
    · rw [ite_eq_left hra] at h
      have hF := srcRunNeg_facts hS ha hb h1.1 h1.2
      rw [h] at hF
      refine runFacts_shape hF ?_
      have e : (srcRunNeg S a).1 = S' := by rw [h]
      rw [← e]
      exact length_turnSysN
    · rw [ite_eq_right hra] at h
      have hF := srcRunPos_facts hS ha hb h1.1 h1.2
      rw [h] at hF
      refine runFacts_shape hF ?_
      have e : (srcRunPos S a).1 = S' := by rw [h]
      rw [← e]
      exact length_turnSys
  · rw [ite_eq_right h1] at h
    by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
    · rw [ite_eq_left h2, Option.some.injEq] at h
      by_cases hrb : S.revOf b = true
      · rw [ite_eq_left hrb] at h
        have hF := imgRunNeg_facts hS ha hb h2.1 h2.2
        rw [h] at hF
        refine runFacts_shape hF ?_
        have e : (imgRunNeg S b).1 = S' := by rw [h]
        rw [← e]
        exact length_turnSysNI
      · rw [ite_eq_right hrb] at h
        have hF := imgRunPos_facts hS ha hb h2.1 h2.2
        rw [h] at hF
        refine runFacts_shape hF ?_
        have e : (imgRunPos S b).1 = S' := by rw [h]
        rw [← e]
        exact length_turnSysI
    · rw [ite_eq_right h2] at h
      obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact mstep_shape hS hy

end SymPlGH.Algorithm.Bands
