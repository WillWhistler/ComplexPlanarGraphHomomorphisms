module

public import SymPlGH.Evaluation.Odd.Record.PlacementRanks

/-!
# The stable placements of a class map

Lemma 15.24 (the stable placement of the exponent products and its transposition variants). The
stable placements and the coset
statement of `PlacementRanks` for a class map `u : Fin n → C` of positions in place of the letters of a
word (`classEven_cosetF`): for a list `E` with the class counts of `u`, every class-preserving bijection
onto `E` is a stable placement with variants after a permutation even on every class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace VerificationData

open Equiv

section Placement

variable {C : Type} [DecidableEq C] {n : ℕ} (u : Fin n → C) (E : List C)

/-- The position in `E` of the stable placement with variants `b` of a position of `U`. -/
def placeFunF (b : C → Bool) (i : Fin n) : ℕ :=
  nthIndexOf E (u i) (swappedRank u b i)

variable {u E} (hcount : ∀ c, E.count c = classCount u c)
include hcount

/-- The stable placement of `i` is a position of `E` holding `u i`, preceded by exactly its swapped
rank of occurrences of `u i`. -/
theorem placeFun_specF (b : C → Bool) (i : Fin n) :
    ∃ h : placeFunF u E b i < E.length, E[placeFunF u E b i] = u i ∧
      (E.take (placeFunF u E b i)).count (u i) = swappedRank u b i :=
  nthIndexOf_spec E (u i) _ (by rw [hcount]; exact swappedRank_lt u b i)

/-- The stable placement is injective. -/
theorem placeFun_injectiveF (b : C → Bool) {i j : Fin n}
    (h : placeFunF u E b i = placeFunF u E b j) : i = j := by
  obtain ⟨hi, hi1, hi2⟩ := placeFun_specF hcount b i
  obtain ⟨hj, hj1, hj2⟩ := placeFun_specF hcount b j
  have hc : u i = u j := by
    rw [← hi1, ← hj1]
    simp only [h]
  have hr : swappedRank u b i = swappedRank u b j := by
    rw [← hi2, ← hj2, h, hc]
  rw [swappedRank_eq, swappedRank_eq, hc] at hr
  have := congrArg (swapR (b (u j) = true ∧ 2 ≤ classCount u (u j))) hr
  rw [swapR_swapR, swapR_swapR] at this
  exact classRank_injective u hc this

/-- **The stable placement with variants `b`** as a bijection of positions. -/
def placeEquivF (hlen : n = E.length) (b : C → Bool) : Fin n ≃ Fin E.length :=
  Equiv.ofBijective (fun i => ⟨placeFunF u E b i, (placeFun_specF hcount b i).1⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => placeFun_injectiveF hcount b (congrArg Fin.val h), by simp [hlen]⟩)

/-- The value of the placement equivalence at `i` is the stable placement of `i`. -/
theorem placeEquiv_valF (hlen : n = E.length) (b : C → Bool) (i : Fin n) :
    (placeEquivF hcount hlen b i).val = placeFunF u E b i := rfl

/-- The placement equivalence sends `i` to a position holding `u i`. -/
theorem get_placeEquivF (hlen : n = E.length) (b : C → Bool) (i : Fin n) :
    E.get (placeEquivF hcount hlen b i) = u i := by
  obtain ⟨_, h1, _⟩ := placeFun_specF hcount b i
  simpa [placeEquiv_valF] using h1

/-- The permutation relating the stable placement with variants `b` to the plain one. -/
def swapPermF (hlen : n = E.length) (b : C → Bool) : Perm (Fin n) :=
  (placeEquivF hcount hlen b).trans (placeEquivF hcount hlen fun _ => false).symm

/-- The placement with no swaps of the swap permutation of `i` is the placement of `i`. -/
theorem placeEquiv_swapPermF (hlen : n = E.length) (b : C → Bool) (i : Fin n) :
    placeEquivF hcount hlen (fun _ => false) (swapPermF hcount hlen b i) = placeEquivF hcount hlen b i := by
  simp [swapPermF]

/-- The swap permutation preserves the letters. -/
theorem get_swapPermF (hlen : n = E.length) (b : C → Bool) (i : Fin n) :
    u (swapPermF hcount hlen b i) = u i := by
  rw [← get_placeEquivF hcount hlen (fun _ => false), placeEquiv_swapPermF, get_placeEquivF]

/-- The class rank of the swap permutation of `i` is the swapped rank of `i`. -/
theorem classRank_swapPermF (hlen : n = E.length) (b : C → Bool) (i : Fin n) :
    classRank u (swapPermF hcount hlen b i) = swappedRank u b i := by
  have h := congrArg Fin.val (placeEquiv_swapPermF hcount hlen b i)
  simp only [placeEquiv_valF, placeFunF] at h
  rw [get_swapPermF hcount] at h
  have hlt1 : swappedRank u (fun _ => false) (swapPermF hcount hlen b i) < E.count (u i) := by
    rw [hcount, ← get_swapPermF hcount hlen b i]; exact swappedRank_lt u _ _
  have hlt2 : swappedRank u b i < E.count (u i) := by
    rw [hcount]; exact swappedRank_lt u b i
  have h1 := nthIndexOf_inj hlt1 hlt2 h
  rw [← h1]
  rfl

/-- **The transposition variants on a class**: a transposition on the classes with `b c` and at least
two positions, the identity on the others. -/
theorem sign_swapPermF (hlen : n = E.length) (b : C → Bool) (c : C) :
    Perm.sign ((swapPermF hcount hlen b).subtypePerm (p := fun i => u i = c)
      (fun i => by rw [get_swapPermF hcount])) =
      if b c ∧ 2 ≤ classCount u c then -1 else 1 := by
  classical
  by_cases hs : b c ∧ 2 ≤ classCount u c
  · rw [ite_eq_left_iff.mpr (fun h => absurd hs h)]
    have hk : 2 ≤ classCount u c := hs.2
    have h01 : (⟨0, by omega⟩ : Fin (classCount u c)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have key : (swapPermF hcount hlen b).subtypePerm (p := fun i => u i = c)
        (fun i => by rw [get_swapPermF hcount]) =
          (rankEquiv u c).symm.permCongr (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
      refine Equiv.ext fun x => ?_
      obtain ⟨i, hi⟩ := x
      have hs' : b (u i) = true ∧ 2 ≤ classCount u (u i) := by rw [hi]; exact hs
      have hr : ((rankEquiv u c) ⟨i, hi⟩).val = classRank u i := rankEquiv_apply _ _ _
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Perm.subtypePerm_apply, eq_comm,
        Equiv.symm_apply_eq]
      apply Fin.ext
      rw [rankEquiv_apply, classRank_swapPermF, swappedRank_eq, swapR,
        ite_eq_left_iff.mpr (fun h => absurd hs' h), Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff]
    rw [key, Perm.sign_permCongr, Perm.sign_swap h01]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]
    have key : (swapPermF hcount hlen b).subtypePerm (p := fun i => u i = c)
        (fun i => by rw [get_swapPermF hcount]) = 1 := by
      refine Equiv.ext fun x => ?_
      obtain ⟨i, hi⟩ := x
      rw [Perm.subtypePerm_apply, Perm.one_apply]
      apply Subtype.ext
      apply classRank_injective u (get_swapPermF hcount hlen b i)
      rw [classRank_swapPermF, swappedRank_eq, swapR,
        ite_eq_right_iff.mpr (fun h => absurd (by rw [hi] at h; exact h) hs)]
    rw [key, map_one]

/-- **Cosets of the class-even permutations**: every letter-preserving bijection onto `E` is a stable
placement with variants after a permutation even on every class. -/
theorem classEven_cosetF (hlen : n = E.length) (π : Fin n ≃ Fin E.length)
    (hπ : ∀ i, E.get (π i) = u i) :
    ∃ b : C → Bool, ClassEven u (π.trans (placeEquivF hcount hlen b).symm) := by
  classical
  have hget : ∀ (b : C → Bool) i, u ((π.trans (placeEquivF hcount hlen b).symm) i) = u i := by
    intro b i
    rw [← get_placeEquivF hcount hlen b, ← hπ i]
    congr 1
    simp
  let κ₀ : Perm (Fin n) := π.trans (placeEquivF hcount hlen fun _ => false).symm
  let sg : C → ℤˣ := fun c => Perm.sign (κ₀.subtypePerm (p := fun i => u i = c)
    (fun i => by rw [hget]))
  refine ⟨fun c => decide (sg c = -1), hget _, fun c => ?_⟩
  set b : C → Bool := fun c => decide (sg c = -1) with hbdef
  have hκ : π.trans (placeEquivF hcount hlen b).symm = (swapPermF hcount hlen b)⁻¹ * κ₀ := by
    ext i
    simp [κ₀, swapPermF, Perm.inv_def]
  have hsplit : Perm.subtypePerm (π.trans (placeEquivF hcount hlen b).symm : Perm (Fin n))
      (p := fun i => u i = c)
      (fun i => by rw [hget]) =
      ((swapPermF hcount hlen b).subtypePerm (p := fun i => u i = c)
        (fun i => by rw [get_swapPermF hcount]))⁻¹ * κ₀.subtypePerm (p := fun i => u i = c)
          (fun i => by rw [hget]) := by
    refine Equiv.ext fun x => Subtype.ext ?_
    obtain ⟨i, hi⟩ := x
    simp only [Perm.subtypePerm_apply, Perm.mul_apply]
    rw [hκ, Perm.mul_apply]
    rfl
  rw [hsplit, map_mul, map_inv, sign_swapPermF]
  change (if b c = true ∧ 2 ≤ classCount u c then -1 else 1)⁻¹ * sg c = 1
  by_cases hb : sg c = -1
  · have h2 : 2 ≤ classCount u c := by
      by_contra hlt
      have hsub : Subsingleton {i // u i = c} := by
        rw [← Fintype.card_le_one_iff_subsingleton, card_class]
        omega
      have h1 : κ₀.subtypePerm (p := fun i => u i = c) (fun i => by rw [hget]) = 1 :=
        Subsingleton.elim _ _
      have hb' : sg c = 1 := by
        change Perm.sign (κ₀.subtypePerm (p := fun i => u i = c) (fun i => by rw [hget])) = 1
        rw [h1, map_one]
      rw [hb'] at hb
      exact absurd hb (by decide)
    have hbc : b c = true := by simp [hbdef, hb]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hbc, h2⟩ h), hb]
    decide
  · have hbc : b c = false := by simp [hbdef, hb]
    rw [ite_eq_right_iff.mpr (fun h => absurd h.1 (by simp [hbc]))]
    rcases Int.units_eq_one_or (sg c) with h | h
    · rw [h]
      decide
    · exact absurd h hb

end Placement

end VerificationData

end SymPlGH.Evaluation.Odd.Record
