module

public import SymPlGH.Evaluation.Ordinary.Record.StrandCap

/-!
# The value of a strand program by its arc states

See Lemma 17.27.

`ArcState.advance` is one step of the evaluation: it updates the arc state by the move, choosing
between a crossing of two arcs or of the two ends of one arc, and between a cap closing a curve
or joining two arcs. The well-formedness and homogeneity of arc states are preserved by valid
moves. Running a closed program from the empty state through `advance` gives an arc state without
slots, whose value is its scalar factor times the sign of its constant: this is the value of the
program (`value_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- A matrix is homogeneous of shift `s`. -/
def HomogMat (A : Matrix (Fin d) (Fin d) K) (s : ZMod 2) : Prop :=
  ∀ x y, A y x ≠ 0 → par y = par x + s

namespace ArcState

variable {par} (σ : ArcState K d)

/-- Swapping two adjacent positions stays within the width. -/
theorem swap_lt_len {i n a : ℕ} (hi : i + 1 < n) (ha : a < n) : Equiv.swap i (i + 1) a < n := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> omega

/-- Crossing two non-partner legs preserves well-formedness. -/
theorem crossNe_wf (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) : (σ.crossNe i).WF := by
  set τ := Equiv.swap i (i + 1)
  have hτ : ∀ a, τ (τ a) = a := fun a => Equiv.swap_apply_self _ _ _
  have hlt : ∀ a < σ.len, τ a < σ.len := fun a ha => swap_lt_len hi ha
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj k hk h => ?_,
    fun j hj => ?_⟩
  · exact hlt _ (hwf.partner_lt _ (hlt j hj))
  · intro h
    apply hwf.partner_ne _ (hlt j hj)
    change τ (σ.partner (τ j)) = j at h
    calc σ.partner (τ j) = τ (τ (σ.partner (τ j))) := (hτ _).symm
      _ = τ j := by rw [h]
  · change τ (σ.partner (τ (τ (σ.partner (τ j))))) = j
    rw [hτ, hwf.partner_partner _ (hlt j hj), hτ]
  · change σ.ids (τ (τ (σ.partner (τ j)))) = σ.ids (τ j)
    rw [hτ, hwf.ids_partner _ (hlt j hj)]
  · change σ.ids (τ k) = σ.ids (τ j) at h
    rcases hwf.ids_eq _ (hlt j hj) _ (hlt k hk) h with h' | h'
    · left; rw [← hτ k, h', hτ]
    · right; change k = τ (σ.partner (τ j)); rw [← h', hτ]
  · exact hwf.ids_lt _ (hlt j hj)

/-- Crossing two non-partner legs preserves homogeneity. -/
theorem crossNe_homog (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len) : (σ.crossNe i).Homog par :=
  fun _ hj x y h => hh _ (swap_lt_len hi hj) x y h

/-- Crossing two partner legs preserves well-formedness. -/
theorem crossSame_wf (hwf : σ.WF) (i : ℕ) : (σ.crossSame i).WF :=
  ⟨hwf.partner_lt, hwf.partner_ne, hwf.partner_partner, hwf.ids_partner, hwf.ids_eq, hwf.ids_lt⟩

/-- A matrix move preserves well-formedness. -/
theorem matState_wf (hwf : σ.WF) (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) :
    (σ.matState i A sA).WF :=
  ⟨hwf.partner_lt, hwf.partner_ne, hwf.partner_partner, hwf.ids_partner, hwf.ids_eq, hwf.ids_lt⟩

/-- A homogeneous matrix move preserves homogeneity. -/
theorem matState_homog (hh : σ.Homog par) {i : ℕ} (hi : i < σ.len) (A : Matrix (Fin d) (Fin d) K)
    (sA : ZMod 2) (hA : HomogMat par A sA) : (σ.matState i A sA).Homog par := by
  intro j hj x y h
  simp only [matState] at h ⊢
  by_cases hid : σ.ids j = σ.ids i
  · rw [hid] at h ⊢
    rw [Function.update_self] at h ⊢
    have hP := hh i hi
    split_ifs at h with hc
    · rw [Matrix.mul_apply] at h
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 : σ.mat (σ.ids i) y z ≠ 0 := left_ne_zero_of_mul hz
      have h2 : A x z ≠ 0 := by
        have := right_ne_zero_of_mul hz; rwa [Matrix.transpose_apply] at this
      rw [hP z y h1, hA z x h2]
      have key : ∀ a b c : ZMod 2, a + b = a + c + (b + c) := by decide
      exact key _ _ _
    · rw [Matrix.mul_apply] at h
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 : A y z ≠ 0 := left_ne_zero_of_mul hz
      have h2 : σ.mat (σ.ids i) z x ≠ 0 := right_ne_zero_of_mul hz
      rw [hA z y h1, hP x z h2]
      have key : ∀ a b c : ZMod 2, a + b + c = a + (b + c) := by decide
      rw [key]
  · rw [Function.update_of_ne hid] at h ⊢
    exact hh j hj x y h

/-- Every position after inserting two legs at `i` is `i`, `i + 1`, or a skipped old position. -/
theorem pos_cases {i n j : ℕ} (hi : i ≤ n) (hj : j < n + 2) :
    j = i ∨ j = i + 1 ∨ ∃ k < n, j = ins2 i k := by
  by_cases h1 : j < i
  · exact Or.inr (Or.inr ⟨j, by omega, by simp [ins2, h1]⟩)
  · by_cases h2 : j = i
    · exact Or.inl h2
    · by_cases h3 : j = i + 1
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr ⟨j - 2, by omega, by simp only [ins2]; split_ifs <;> omega⟩)

/-- Skipping two positions is injective. -/
theorem ins2_injective (i : ℕ) : Function.Injective (ins2 i) := fun a b h => by
  have := congrArg (del2 i) h; rwa [del2_ins2, del2_ins2] at this

/-- A cup preserves well-formedness. -/
theorem cupState_wf (hwf : σ.WF) {i : ℕ} (hi : i ≤ σ.len) (A : Matrix (Fin d) (Fin d) K)
    (sA : ZMod 2) : (σ.cupState i A sA).WF := by
  obtain ⟨hl1, hl2, -⟩ := σ.cupState_at_left i A sA
  obtain ⟨hr1, hr2, -⟩ := σ.cupState_at_right i A sA
  have hlen : (σ.cupState i A sA).len = σ.len + 2 := rfl
  have hP := σ.cupState_partner_ins2 i
  have hI := σ.cupState_ids_ins2 i
  have hfr : (σ.cupState i A sA).fresh = σ.fresh + 1 := rfl
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj k hk h => ?_,
    fun j hj => ?_⟩
  all_goals rw [hlen] at *
  · rcases pos_cases hi hj with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hl2]; omega
    · rw [hr2]; omega
    · rw [hP k A sA]; exact ins2_lt_len (hwf.partner_lt k hk)
  · rcases pos_cases hi hj with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hl2]; omega
    · rw [hr2]; omega
    · rw [hP k A sA]; exact fun h => hwf.partner_ne k hk (ins2_injective i h)
  · rcases pos_cases hi hj with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hl2, hr2]
    · rw [hr2, hl2]
    · rw [hP k A sA, hP _ A sA, hwf.partner_partner k hk]
  · rcases pos_cases hi hj with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hl2, hr1, hl1]
    · rw [hr2, hl1, hr1]
    · rw [hP k A sA, hI _ A sA, hI k A sA, hwf.ids_partner k hk]
  · rcases pos_cases hi hj with rfl | rfl | ⟨j', hj', rfl⟩ <;>
      rcases pos_cases hi hk with rfl | rfl | ⟨k', hk', rfl⟩
    · left; rfl
    · right; rw [hl2]
    · rw [hI k' A sA, hl1] at h; exact absurd h (ne_of_lt (hwf.ids_lt k' hk'))
    · right; rw [hr2]
    · left; rfl
    · rw [hI k' A sA, hr1] at h; exact absurd h (ne_of_lt (hwf.ids_lt k' hk'))
    · rw [hI j' A sA, hl1] at h; exact absurd h.symm (ne_of_lt (hwf.ids_lt j' hj'))
    · rw [hI j' A sA, hr1] at h; exact absurd h.symm (ne_of_lt (hwf.ids_lt j' hj'))
    · rw [hI j' A sA, hI k' A sA] at h
      rcases hwf.ids_eq j' hj' k' hk' h with h' | h'
      · left; rw [h']
      · right; rw [hP j' A sA, h']
  · rw [hfr]
    rcases pos_cases hi hj with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hl1]; omega
    · rw [hr1]; omega
    · rw [hI k A sA]; have := hwf.ids_lt k hk; omega

/-- A homogeneous cup preserves homogeneity. -/
theorem cupState_homog (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i ≤ σ.len)
    (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) (hA : HomogMat par A sA) :
    (σ.cupState i A sA).Homog par := by
  intro j hj x y h
  change j < σ.len + 2 at hj
  rcases pos_cases hi hj with rfl | rfl | ⟨k, hk, rfl⟩
  · obtain ⟨hl1, -, -⟩ := σ.cupState_at_left j A sA
    rw [hl1] at h ⊢
    simp only [cupState, Function.update_self] at h ⊢
    exact hA x y h
  · obtain ⟨hr1, -, -⟩ := σ.cupState_at_right i A sA
    rw [hr1] at h ⊢
    simp only [cupState, Function.update_self] at h ⊢
    exact hA x y h
  · rw [σ.cupState_ids_ins2 i k A sA] at h ⊢
    have hne : σ.ids k ≠ σ.fresh := ne_of_lt (hwf.ids_lt k hk)
    simp only [cupState, Function.update_of_ne hne] at h ⊢
    exact hh k hk x y h

/-- Deleting two positions from a valid other position stays within the reduced width. -/
theorem del2_lt {i n q : ℕ} (hi : i ≤ n) (hq : q < n + 2) (h1 : q ≠ i) (h2 : q ≠ i + 1) :
    del2 i q < n := by
  simp only [del2]; split_ifs <;> omega

/-- Closing a cap on partner legs preserves well-formedness. -/
theorem capClose_wf (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i = i + 1)
    (A : Matrix (Fin d) (Fin d) K) : (σ.capClose par i A).WF := by
  have hlen : (σ.capClose par i A).len = σ.len - 2 := rfl
  have hlt : ∀ k < σ.len - 2, ins2 i k < σ.len := fun k hk => by
    have := ins2_lt_len (i := i) hk; omega
  have hq : ∀ k < σ.len - 2, ins2 i (del2 i (σ.partner (ins2 i k))) = σ.partner (ins2 i k) :=
    fun k hk => ins2_del2 (σ.partner_ins2_ne hwf hi hp hk).1 (σ.partner_ins2_ne hwf hi hp hk).2
  have hqlt : ∀ k < σ.len - 2, del2 i (σ.partner (ins2 i k)) < σ.len - 2 := fun k hk =>
    del2_lt (show i ≤ σ.len - 2 by omega) (by have := hwf.partner_lt _ (hlt k hk); omega)
      (σ.partner_ins2_ne hwf hi hp hk).1 (σ.partner_ins2_ne hwf hi hp hk).2
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj k hk h => ?_,
    fun j hj => ?_⟩
  all_goals rw [hlen] at *
  · exact hqlt j hj
  · intro h
    apply hwf.partner_ne _ (hlt j hj)
    change del2 i (σ.partner (ins2 i j)) = j at h
    rw [← hq j hj, h]
  · change del2 i (σ.partner (ins2 i (del2 i (σ.partner (ins2 i j))))) = j
    rw [hq j hj, hwf.partner_partner _ (hlt j hj), del2_ins2]
  · change σ.ids (ins2 i (del2 i (σ.partner (ins2 i j)))) = σ.ids (ins2 i j)
    rw [hq j hj, hwf.ids_partner _ (hlt j hj)]
  · change σ.ids (ins2 i k) = σ.ids (ins2 i j) at h
    rcases hwf.ids_eq _ (hlt j hj) _ (hlt k hk) h with h' | h'
    · left; exact ins2_injective i h'
    · right; change k = del2 i (σ.partner (ins2 i j)); rw [← h', del2_ins2]
  · exact hwf.ids_lt _ (hlt j hj)

/-- Closing a cap preserves homogeneity. -/
theorem capClose_homog (hh : σ.Homog par) {i : ℕ} (A : Matrix (Fin d) (Fin d) K) :
    (σ.capClose par i A).Homog par := by
  intro j hj x y h
  change j < σ.len - 2 at hj
  exact hh (ins2 i j) (by have := ins2_lt_len (i := i) hj; omega) x y h

/-- The facts on a slot of the shorter state other than the ends of the joined arc. -/
theorem merge_other (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) {k : ℕ}
    (hk : k < σ.len - 2) (hka : k ≠ del2 i (σ.partner i)) (hkb : k ≠ del2 i (σ.partner (i + 1))) :
    σ.ids (ins2 i k) ≠ σ.ids i ∧ σ.ids (ins2 i k) ≠ σ.ids (i + 1) ∧
      ins2 i (del2 i (σ.partner (ins2 i k))) = σ.partner (ins2 i k) ∧
      del2 i (σ.partner (ins2 i k)) < σ.len - 2 ∧
      del2 i (σ.partner (ins2 i k)) ≠ del2 i (σ.partner i) ∧
      del2 i (σ.partner (ins2 i k)) ≠ del2 i (σ.partner (i + 1)) := by
  have F := σ.merge_facts hwf hi hp
  obtain ⟨ha, hb, -, -, -⟩ := σ.merge_pos hwf hi hp
  have hlt : ins2 i k < σ.len := by have := ins2_lt_len (i := i) hk; omega
  have hxa : ins2 i k ≠ σ.partner i := fun h => hka (by rw [← del2_ins2 i k, h])
  have hxb : ins2 i k ≠ σ.partner (i + 1) := fun h => hkb (by rw [← del2_ins2 i k, h])
  obtain ⟨hP, hQ, hq1, hq2⟩ := F.other _ hlt (ins2_ne_left i k) (ins2_ne_right i k) hxa hxb
  have hq := ins2_del2 hq1 hq2
  have hpp := hwf.partner_partner _ hlt
  refine ⟨hP, hQ, hq, del2_lt (show i ≤ σ.len - 2 by omega)
    (by have := hwf.partner_lt _ hlt; omega) hq1 hq2, fun h => ?_, fun h => ?_⟩
  · have h' : σ.partner (ins2 i k) = σ.partner i := by rw [← hq, h, ha]
    have := congrArg σ.partner h'
    rw [hpp, hwf.partner_partner i (by omega)] at this
    exact ins2_ne_left i k this
  · have h' : σ.partner (ins2 i k) = σ.partner (i + 1) := by rw [← hq, h, hb]
    have := congrArg σ.partner h'
    rw [hpp, hwf.partner_partner (i + 1) hi] at this
    exact ins2_ne_right i k this

/-- Merging by a cap preserves well-formedness. -/
theorem capMerge_wf (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) : (σ.capMerge i A sA).WF := by
  have F := σ.merge_facts hwf hi hp
  obtain ⟨ha, hb, hA', hB', hab⟩ := σ.merge_pos hwf hi hp
  have hlen : (σ.capMerge i A sA).len = σ.len - 2 := rfl
  have hpa : (σ.capMerge i A sA).partner (del2 i (σ.partner i)) = del2 i (σ.partner (i + 1)) := by
    simp only [capMerge, ↓reduceIte]
  have hpb : (σ.capMerge i A sA).partner (del2 i (σ.partner (i + 1))) = del2 i (σ.partner i) := by
    simp only [capMerge, Ne.symm hab, ↓reduceIte]
  have hpo : ∀ k, k ≠ del2 i (σ.partner i) → k ≠ del2 i (σ.partner (i + 1)) →
      (σ.capMerge i A sA).partner k = del2 i (σ.partner (ins2 i k)) := fun k h1 h2 => by
    simp only [capMerge, h1, h2, ↓reduceIte]
  have hia : (σ.capMerge i A sA).ids (del2 i (σ.partner i)) = σ.ids i := by
    simp only [capMerge]; rw [Function.update_of_ne hab, ha]; exact F.ids_a
  have hib : (σ.capMerge i A sA).ids (del2 i (σ.partner (i + 1))) = σ.ids i := by
    simp only [capMerge, Function.update_self]
  have hio : ∀ k, k ≠ del2 i (σ.partner (i + 1)) → (σ.capMerge i A sA).ids k = σ.ids (ins2 i k) :=
    fun k h => by simp only [capMerge, Function.update_of_ne h]
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj k hk h => ?_,
    fun j hj => ?_⟩
  all_goals rw [hlen] at *
  · by_cases h1 : j = del2 i (σ.partner i)
    · rw [h1, hpa]; exact hB'
    · by_cases h2 : j = del2 i (σ.partner (i + 1))
      · rw [h2, hpb]; exact hA'
      · rw [hpo j h1 h2]; exact (σ.merge_other hwf hi hp hj h1 h2).2.2.2.1
  · by_cases h1 : j = del2 i (σ.partner i)
    · rw [h1, hpa]; exact Ne.symm hab
    · by_cases h2 : j = del2 i (σ.partner (i + 1))
      · rw [h2, hpb]; exact hab
      · rw [hpo j h1 h2]
        intro h
        have hq := (σ.merge_other hwf hi hp hj h1 h2).2.2.1
        rw [h] at hq
        have hlt : ins2 i j < σ.len := by have := ins2_lt_len (i := i) hj; omega
        exact hwf.partner_ne _ hlt hq.symm
  · by_cases h1 : j = del2 i (σ.partner i)
    · rw [h1, hpa, hpb]
    · by_cases h2 : j = del2 i (σ.partner (i + 1))
      · rw [h2, hpb, hpa]
      · obtain ⟨-, -, hq, -, hq3, hq4⟩ := σ.merge_other hwf hi hp hj h1 h2
        have hlt : ins2 i j < σ.len := by have := ins2_lt_len (i := i) hj; omega
        rw [hpo j h1 h2, hpo _ hq3 hq4, hq, hwf.partner_partner _ hlt, del2_ins2]
  · by_cases h1 : j = del2 i (σ.partner i)
    · rw [h1, hpa, hib, hia]
    · by_cases h2 : j = del2 i (σ.partner (i + 1))
      · rw [h2, hpb, hia, hib]
      · obtain ⟨-, -, hq, -, -, hq4⟩ := σ.merge_other hwf hi hp hj h1 h2
        have hlt : ins2 i j < σ.len := by have := ins2_lt_len (i := i) hj; omega
        rw [hpo j h1 h2, hio _ hq4, hq, hwf.ids_partner _ hlt, hio j h2]
  · by_cases hj1 : j = del2 i (σ.partner i)
    · subst hj1
      rw [hia] at h
      by_cases hk1 : k = del2 i (σ.partner i)
      · left; exact hk1
      · by_cases hk2 : k = del2 i (σ.partner (i + 1))
        · right; rw [hpa]; exact hk2
        · rw [hio k hk2] at h
          exact absurd h (σ.merge_other hwf hi hp hk hk1 hk2).1
    · by_cases hj2 : j = del2 i (σ.partner (i + 1))
      · subst hj2
        rw [hib] at h
        by_cases hk1 : k = del2 i (σ.partner i)
        · right; rw [hpb]; exact hk1
        · by_cases hk2 : k = del2 i (σ.partner (i + 1))
          · left; exact hk2
          · rw [hio k hk2] at h
            exact absurd h (σ.merge_other hwf hi hp hk hk1 hk2).1
      · have hO := σ.merge_other hwf hi hp hj hj1 hj2
        rw [hio j hj2] at h
        by_cases hk1 : k = del2 i (σ.partner i)
        · rw [hk1, hia] at h; exact absurd h.symm hO.1
        · by_cases hk2 : k = del2 i (σ.partner (i + 1))
          · rw [hk2, hib] at h; exact absurd h.symm hO.1
          · rw [hio k hk2] at h
            have hlj : ins2 i j < σ.len := by have := ins2_lt_len (i := i) hj; omega
            have hlk : ins2 i k < σ.len := by have := ins2_lt_len (i := i) hk; omega
            rcases hwf.ids_eq _ hlj _ hlk h with h' | h'
            · left; exact ins2_injective i h'
            · right; rw [hpo j hj1 hj2, ← h', del2_ins2]
  · by_cases h2 : j = del2 i (σ.partner (i + 1))
    · rw [h2, hib]; exact hwf.ids_lt i (by omega)
    · rw [hio j h2]; exact hwf.ids_lt _ (by have := ins2_lt_len (i := i) hj; omega)

/-- A homogeneous cap merge preserves homogeneity. -/
theorem capMerge_homog (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len)
    (hp : σ.partner i ≠ i + 1) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) (hA : HomogMat par A sA) :
    (σ.capMerge i A sA).Homog par := by
  have hC : ∀ v u, (σ.matQ i * A * σ.matP i) v u ≠ 0 →
      par v = par u + (σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1))) := by
    intro v u h
    rw [Matrix.mul_apply] at h
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hx
    have h2 := right_ne_zero_of_mul hx
    rw [Matrix.mul_apply] at h1
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [σ.matQ_par hwf hh hi hp v y (left_ne_zero_of_mul hy), hA x y (right_ne_zero_of_mul hy),
      σ.matP_par hwf hh hi hp x u h2]
    ring
  intro j hj x y h
  change j < σ.len - 2 at hj
  by_cases hid : (σ.capMerge i A sA).ids j = σ.ids i
  · rw [hid] at h ⊢
    simp only [capMerge, Function.update_self] at h ⊢
    split_ifs at h
    · exact hC y x h
    · rw [Matrix.transpose_apply] at h
      rw [hC x y h]
      have key : ∀ a b : ZMod 2, a = a + b + b := by decide
      exact key _ _
  · have hb : j ≠ del2 i (σ.partner (i + 1)) := fun h' => hid (by simp [capMerge, h'])
    have hio : (σ.capMerge i A sA).ids j = σ.ids (ins2 i j) := by
      simp only [capMerge, Function.update_of_ne hb]
    rw [hio] at h hid ⊢
    simp only [capMerge, Function.update_of_ne hid] at h ⊢
    exact hh _ (by have := ins2_lt_len (i := i) hj; omega) x y h

variable (par) in
/-- **One step of the evaluation**: the arc state after a move with the shift of its kernel. -/
def advance : Move K d × ZMod 2 → ArcState K d
  | (.cross i, _) => if σ.partner i = i + 1 then σ.crossSame i else σ.crossNe i
  | (.mat i A, s) => σ.matState i A s
  | (.cup i A, s) => σ.cupState i A s
  | (.cap i A, s) => if σ.partner i = i + 1 then σ.capClose par i A else σ.capMerge i A s

variable (par) in
/-- A move is valid at an arc state: its slots exist and its kernel is homogeneous of the given
shift. -/
def ValidMove : Move K d × ZMod 2 → Prop
  | (.cross i, _) => i + 1 < σ.len
  | (.mat i A, s) => i < σ.len ∧ HomogMat par A s
  | (.cup i A, s) => i ≤ σ.len ∧ HomogMat par A s
  | (.cap i A, s) => i + 1 < σ.len ∧ HomogMat par A s

/-- **One step of the evaluation is correct** and keeps the invariants. -/
theorem step_advance (hwf : σ.WF) (hh : σ.Homog par) (m : Move K d × ZMod 2)
    (hv : σ.ValidMove par m) :
    step par m.1 (σ.eval (par := par)) = (σ.advance par m).eval (par := par) ∧
      (σ.advance par m).WF ∧ (σ.advance par m).Homog par := by
  obtain ⟨mv, s⟩ := m
  cases mv with
  | cross i =>
    change i + 1 < σ.len at hv
    by_cases hp : σ.partner i = i + 1
    · simp only [advance, hp, ↓reduceIte]
      exact ⟨σ.step_cross_same hwf hh hv hp, σ.crossSame_wf hwf i, σ.crossSame_homog hh i⟩
    · simp only [advance, hp, ↓reduceIte]
      exact ⟨σ.step_cross_ne hwf hv hp, σ.crossNe_wf hwf hv, σ.crossNe_homog hh hv⟩
  | mat i A =>
    obtain ⟨hi, hA⟩ := hv
    exact ⟨σ.step_mat hwf hi A s hA, σ.matState_wf hwf i A s, σ.matState_homog hh hi A s hA⟩
  | cup i A =>
    obtain ⟨hi, hA⟩ := hv
    exact ⟨σ.step_cup hwf hi A s hA, σ.cupState_wf hwf hi A s, σ.cupState_homog hwf hh hi A s hA⟩
  | cap i A =>
    obtain ⟨hi, hA⟩ := hv
    by_cases hp : σ.partner i = i + 1
    · simp only [advance, hp, ↓reduceIte]
      exact ⟨σ.step_cap_close hwf hh hi hp A, σ.capClose_wf hwf hi hp A, σ.capClose_homog hh A⟩
    · simp only [advance, hp, ↓reduceIte]
      exact ⟨σ.step_cap_merge hwf hh hi hp A s hA, σ.capMerge_wf hwf hi hp A s,
        σ.capMerge_homog hwf hh hi hp A s hA⟩

end ArcState

variable {par}

/-- A program is valid from an arc state: every move is valid at the state it meets. -/
def ValidProg : ArcState K d → List (Move K d × ZMod 2) → Prop
  | _, [] => True
  | σ, m :: ms => σ.ValidMove par m ∧ ValidProg (σ.advance par m) ms

/-- **Running a valid program follows the arc states.** -/
theorem run_eval : ∀ (σ : ArcState K d) (ms : List (Move K d × ZMod 2)), σ.WF → σ.Homog par →
    ValidProg (par := par) σ ms →
      run par (ms.map Prod.fst) (σ.eval (par := par)) =
        (ms.foldl (fun τ m => τ.advance par m) σ).eval (par := par)
  | _, [], _, _, _ => rfl
  | σ, m :: ms, hwf, hh, ⟨hv, hrest⟩ => by
    obtain ⟨hstep, hwf', hh'⟩ := σ.step_advance hwf hh m hv
    change run par (ms.map Prod.fst) (step par m.1 (σ.eval (par := par))) = _
    rw [hstep]
    exact run_eval _ ms hwf' hh' hrest

/-- The arc state of the empty word. -/
def ArcState.empty : ArcState K d where
  len := 0
  ids _ := 0
  partner j := j
  lin _ := 0
  mat _ := 0
  shift _ := 0
  factor := 1
  const := 0
  fresh := 0

/-- The empty arc state is well formed. -/
theorem ArcState.empty_wf : (ArcState.empty : ArcState K d).WF :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The empty arc state is homogeneous. -/
theorem ArcState.empty_homog : (ArcState.empty : ArcState K d).Homog par :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- The empty arc state evaluates to the start state. -/
theorem ArcState.empty_eval : (ArcState.empty : ArcState K d).eval (par := par) = start := by
  funext w
  simp only [ArcState.eval, start, ArcState.empty, ArcState.arcProd, ArcState.linSum, ArcState.pairSum,
    Finset.range_zero, Finset.prod_empty, Finset.sum_empty, add_zero, mul_one, List.length_eq_zero_iff]
  split_ifs <;> simp [bitSign_zero]

/-- **The value of a valid closed strand program** (Lemma 17.27, matrix summands): the scalar factor of the
final arc state times the sign of its constant. -/
theorem value_eq (ms : List (Move K d × ZMod 2))
    (hv : ValidProg (par := par) ArcState.empty ms)
    (hclosed : (ms.foldl (fun τ m => τ.advance par m) ArcState.empty).len = 0) :
    value par (ms.map Prod.fst) =
      (ms.foldl (fun τ m => τ.advance par m) ArcState.empty).factor *
        bitSign (ms.foldl (fun τ m => τ.advance par m) ArcState.empty).const := by
  rw [value, ← ArcState.empty_eval, run_eval _ ms ArcState.empty_wf ArcState.empty_homog hv]
  simp only [ArcState.eval, List.length_nil, hclosed, ↓reduceIte, ArcState.arcProd, ArcState.linSum,
    ArcState.pairSum, Finset.range_zero, Finset.prod_empty, Finset.sum_empty, add_zero, mul_one]



end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
