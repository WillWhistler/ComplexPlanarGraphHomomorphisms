module

public import SymPlGH.Evaluation.Odd.Record.PlacementRanks

/-!
# The canonical placement routes by a bijection

See Section 15.

The canonical placement (`canonicalPlacement`) sends position `i` of `U` to the `r`-th occurrence of its
class in the class list of the exponent word, `r` the (swapped) rank of `i` in its class. When the class
counts agree, this list of source positions has no repetition (`canonicalOrd_nodup`), which is the
hypothesis of the routing lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace VerificationData

variable {C : Type} [DecidableEq C]

/-- The position of the `r`-th occurrence of `c` lies in the list, when `c` occurs more than `r` times. -/
theorem nthIndexOf_lt : ∀ (col : List C) (c : C) (r : ℕ), r < col.count c → nthIndexOf col c r < col.length
  | [], _, _, h => by simp at h
  | x :: xs, c, r, h => by
    by_cases hx : x = c
    · subst hx
      simp only [nthIndexOf, ite_true]
      split_ifs with hr
      · simp
      · have : r - 1 < xs.count x := by simp at h; omega
        have := nthIndexOf_lt xs x (r - 1) this
        simp; omega
    · simp only [nthIndexOf, hx, ite_false]
      have : r < xs.count c := by simpa [List.count_cons, hx] using h
      have := nthIndexOf_lt xs c r this
      simp; omega

/-- The entry at the position of the `r`-th occurrence of `c` is `c`. -/
theorem getElem_nthIndexOf : ∀ (col : List C) (c : C) (r : ℕ) (h : r < col.count c),
    col[nthIndexOf col c r]'(nthIndexOf_lt col c r h) = c
  | [], _, _, h => by simp at h
  | x :: xs, c, r, h => by
    by_cases hx : x = c
    · subst hx
      by_cases hr : r = 0
      · subst hr; simp [nthIndexOf]
      · have h' : r - 1 < xs.count x := by simp at h; omega
        have ih := getElem_nthIndexOf xs x (r - 1) h'
        simp only [nthIndexOf, ite_true, hr, ite_false]
        simpa using ih
    · have h' : r < xs.count c := by simpa [List.count_cons, hx] using h
      have ih := getElem_nthIndexOf xs c r h'
      simp only [nthIndexOf, hx, ite_false]
      simpa using ih

/-- The rank within a class is strictly monotone. -/
theorem classRank_strictMono {n : ℕ} (cls : Fin n → C) {i i' : Fin n} (hc : cls i = cls i') (hlt : i < i') :
    classRank cls i < classRank cls i' := by
  unfold classRank
  rw [length_filter_finRange (fun j => j < i ∧ cls j = cls i),
    length_filter_finRange (fun j => j < i' ∧ cls j = cls i')]
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans hlt, hj.2.trans hc⟩
  · have := h (show i ∈ Finset.univ.filter fun j => j < i' ∧ cls j = cls i' by simp [hlt, hc])
    simp at this

/-- The rank within a class is injective. -/
theorem classRank_inj {n : ℕ} (cls : Fin n → C) {i i' : Fin n} (hc : cls i = cls i')
    (h : classRank cls i = classRank cls i') : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (classRank_strictMono cls hc hlt).ne
  · exact heq
  · exact absurd h (classRank_strictMono cls hc.symm hgt).ne'

/-- The swapped rank within a class is injective. -/
theorem swappedRank_inj {n : ℕ} (cls : Fin n → C) (b : C → Bool) {i i' : Fin n} (hc : cls i = cls i')
    (h : swappedRank cls b i = swappedRank cls b i') : i = i' := by
  apply classRank_inj cls hc
  unfold swappedRank at h
  simp only [hc] at h
  split_ifs at h <;> omega

/-- **The canonical placement routes by a bijection**: when the class counts agree, its list of source
positions has no repetition. -/
theorem canonicalOrd_nodup {n : ℕ} (cls : Fin n → C) (b : C → Bool) (col : List C)
    (hcount : ∀ c, col.count c = classCount cls c) :
    (List.ofFn fun i => nthIndexOf col (cls i) (swappedRank cls b i)).Nodup := by
  rw [List.nodup_ofFn]
  intro i i' h
  beta_reduce at h
  have hr : ∀ k, swappedRank cls b k < col.count (cls k) := fun k => by
    rw [hcount]; exact swappedRank_lt cls b k
  by_cases hc : cls i = cls i'
  · apply swappedRank_inj cls b hc
    rw [hc] at h
    exact nthIndexOf_inj (hc ▸ hr i) (hr i') h
  · exfalso
    apply hc
    have e1 := getElem_nthIndexOf col (cls i) _ (hr i)
    have e2 := getElem_nthIndexOf col (cls i') _ (hr i')
    rw [← e1, ← e2]
    simp only [h]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
