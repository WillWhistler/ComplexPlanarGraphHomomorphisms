module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotGens

/-!
# The order of a block: pairs first, then the rest

See Section 15.

For a block word `w` with a partner function on its unlabelled slots, the positions of the factor
word are ordered: the two slot positions of each pair (`pairPos`), then the remaining positions in
labelled slots of the sites in their order and then the remaining positions (`restPos`); `blockOrder`
is a permutation of the positions (`blockOrder_perm`).
A pair projection conjugated by the unitary `T` of the block satisfies the hypotheses of the pair
splitting (`pairHyp_of_conj`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

/-! ### Lists of pairs -/

section Pairs

variable {α : Type} (a b : α → ℕ)

set_option backward.proofsInPublic true in
/-- Listing two values for each element doubles the length. -/
theorem length_flatMap_pair : ∀ l : List α, (l.flatMap fun x => [a x, b x]).length = 2 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_pair l]; simp; ring

set_option backward.proofsInPublic true in
/-- The pair listing has `a x` at even and `b x` at odd positions. -/
theorem getElem?_flatMap_pair : ∀ (l : List α) (m : ℕ),
    (l.flatMap fun x => [a x, b x])[2 * m]? = (l[m]?).map a ∧
      (l.flatMap fun x => [a x, b x])[2 * m + 1]? = (l[m]?).map b
  | [], m => by simp
  | x :: l, 0 => by simp
  | x :: l, m + 1 => by
    rw [List.flatMap_cons, show 2 * (m + 1) = 2 * m + 2 by ring,
      show 2 * m + 2 + 1 = 2 * m + 1 + 2 by ring]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact getElem?_flatMap_pair l m

set_option backward.proofsInPublic true in
/-- Membership in the pair listing. -/
theorem mem_flatMap_pair (l : List α) (q : ℕ) :
    q ∈ (l.flatMap fun x => [a x, b x]) ↔ ∃ x ∈ l, q = a x ∨ q = b x := by
  simp [List.mem_flatMap]

end Pairs

/-! ### Pair hypotheses through a conjugation -/

set_option backward.proofsInPublic true in
/-- The pair hypothesis transfers along a unitary conjugation. -/
theorem pairHyp_of_conj {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (T : Matrix m n ℂ) (h1 : Tᴴ * T = 1) (h2 : T * Tᴴ = 1) (Γn : Matrix n n ℂ) (Γm : Matrix m m ℂ)
    (hΓ : T * Γn * Tᴴ = Γm) (ψ : n → ℂ) (P : Matrix n n ℂ) (A : Set (Matrix n n ℂ))
    (G : Set (Matrix m m ℂ)) (hmem : P ∈ Algebra.adjoin ℂ A) (hidem : P * P = P)
    (heven : P * Γn = Γn * P) (hmin : ∀ x ∈ Algebra.adjoin ℂ A, ∃ c : ℂ, P * x * P = c • P)
    (hfix : P *ᵥ ψ = ψ) (hAG : ∀ x ∈ A, T * x * Tᴴ ∈ Algebra.adjoin ℂ G)
    (hGA : ∀ g ∈ G, ∃ x ∈ A, T * x * Tᴴ = g) :
    T * P * Tᴴ ∈ Algebra.adjoin ℂ G ∧ (T * P * Tᴴ) * (T * P * Tᴴ) = T * P * Tᴴ ∧
      (T * P * Tᴴ) * Γm = Γm * (T * P * Tᴴ) ∧
      (∀ x ∈ Algebra.adjoin ℂ G, ∃ c : ℂ, (T * P * Tᴴ) * x * (T * P * Tᴴ) = c • (T * P * Tᴴ)) ∧
      (T * P * Tᴴ) *ᵥ (T *ᵥ ψ) = T *ᵥ ψ := by
  let Φ := conjMatAlg T h1 h2
  have hΦ : ∀ x, Φ x = T * x * Tᴴ := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Algebra.adjoin ℂ A ≤ (Algebra.adjoin ℂ G).comap Φ := by
      apply Algebra.adjoin_le
      intro x hx
      exact hAG x hx
    exact this hmem
  · rw [← hΦ, ← map_mul, hidem]
  · rw [← hΓ, ← hΦ, ← hΦ, ← map_mul, ← map_mul, heven]
  · intro x hx
    have hle : Algebra.adjoin ℂ G ≤ (Algebra.adjoin ℂ A).map Φ := by
      apply Algebra.adjoin_le
      intro g hg
      obtain ⟨y, hy, rfl⟩ := hGA g hg
      exact Subalgebra.mem_map.mpr ⟨y, Algebra.subset_adjoin hy, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp (hle hx)
    obtain ⟨c, hc⟩ := hmin y hy
    refine ⟨c, ?_⟩
    rw [← hΦ, ← map_mul, ← map_mul, hc, map_smul]
  · rw [mulVec_mulVec, show T * P * Tᴴ * T = T * P * (Tᴴ * T) by simp only [Matrix.mul_assoc], h1,
      Matrix.mul_one, ← mulVec_mulVec, hfix]

/-! ### The positions of a block -/

set_option backward.proofsInPublic true in
/-- Division with remainder by `W` is unique. -/
theorem div_mod_unique {W p j p' j' : ℕ} (hj : j < W) (hj' : j' < W) (h : p * W + j = p' * W + j') :
    p = p' ∧ j = j' := by
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) hj
  have e1 := congrArg (· / W) h
  have e2 := congrArg (· % W) h
  rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, zero_add, add_comm,
    Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj', zero_add] at e1
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hj'] at e2
  exact ⟨e1, e2⟩

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)
  (w : List (Fin S.types))

set_option backward.proofsInPublic true in
/-- The position of a slot in the factor word. -/
def bpos (s : Slot F w) : ℕ := s.1.val * Z.width + (Z.slot w[s.1] s.2).val

set_option backward.proofsInPublic true in
/-- The position of the labelled slot of a site in the factor word. -/
def rpos' (q : Fin w.length) : ℕ := q.val * Z.width + Z.rslot.val

set_option backward.proofsInPublic true in
/-- The block position of a slot lies in the factor word. -/
theorem bpos_lt (s : Slot F w) : bpos Z w s < (fw Z w).length := by
  rw [length_fw]; unfold bpos; nlinarith [s.1.isLt, (Z.slot w[s.1] s.2).isLt]

set_option backward.proofsInPublic true in
/-- The rest position of each letter lies in the factor word. -/
theorem rpos_lt (q : Fin w.length) : rpos' Z w q < (fw Z w).length := by
  rw [length_fw]; unfold rpos'; nlinarith [q.isLt, Z.rslot.isLt]

set_option backward.proofsInPublic true in
/-- The block positions of unlabelled slots are injective. -/
theorem bpos_injective {s s' : Slot F w} (hs : Unlab (F w[s.1]) s.2) (hs' : Unlab (F w[s'.1]) s'.2)
    (h : bpos Z w s = bpos Z w s') : s = s' := by
  obtain ⟨p, i⟩ := s
  obtain ⟨p', i'⟩ := s'
  obtain ⟨hp, hj⟩ := div_mod_unique (Z.slot w[p] i).isLt (Z.slot w[p'] i').isLt h
  have hpp : p = p' := Fin.ext hp
  subst hpp
  have := Z.slot_inj w[p] i i' hs hs' (Fin.ext hj)
  subst this
  rfl

set_option backward.proofsInPublic true in
/-- The position of an unlabelled slot differs from every rest position. -/
theorem bpos_ne_rpos {s : Slot F w} (hs : Unlab (F w[s.1]) s.2) (q : Fin w.length) :
    bpos Z w s ≠ rpos' Z w q := by
  intro h
  obtain ⟨-, hj⟩ := div_mod_unique (Z.slot w[s.1] s.2).isLt Z.rslot.isLt h
  exact Z.slot_ne w[s.1] s.2 hs (Fin.ext hj)

variable (partner : Slot F w → Slot F w)

set_option backward.proofsInPublic true in
open Classical in
/-- The first slots of the pairs. -/
def firsts : List (Slot F w) :=
  (Finset.univ.filter fun s : Slot F w => Unlab (F w[s.1]) s.2 ∧ bpos Z w s < bpos Z w (partner s)).toList

set_option backward.proofsInPublic true in
/-- The positions of the pairs. -/
def pairPos : List ℕ := (firsts Z w partner).flatMap fun s => [bpos Z w s, bpos Z w (partner s)]

set_option backward.proofsInPublic true in
/-- The labelled slots of the sites, in the order of the sites. -/
def rsPos : List ℕ := (List.finRange w.length).map (rpos' Z w)

set_option backward.proofsInPublic true in
open Classical in
/-- The padding positions, in increasing order. -/
def padPos : List ℕ :=
  (List.range (fw Z w).length).filter fun q => q ∉ pairPos Z w partner ∧ q ∉ rsPos Z w

set_option backward.proofsInPublic true in
/-- The remaining positions: the labelled slots, then the padding. -/
def restPos : List ℕ := rsPos Z w ++ padPos Z w partner

set_option backward.proofsInPublic true in
/-- **The order of the block**: the pairs, then the rest. -/
def blockOrder : List ℕ := pairPos Z w partner ++ restPos Z w partner

set_option backward.proofsInPublic true in
/-- A slot is a first slot exactly when it is unlabelled and precedes its partner. -/
theorem mem_firsts {s : Slot F w} :
    s ∈ firsts Z w partner ↔ Unlab (F w[s.1]) s.2 ∧ bpos Z w s < bpos Z w (partner s) := by
  classical
  simp [firsts]

variable {partner}
variable (hpart : PartnerInvolution partner)
include hpart

set_option backward.proofsInPublic true in
/-- The pair positions are the block positions of the unlabelled slots. -/
theorem mem_pairPos {q : ℕ} :
    q ∈ pairPos Z w partner ↔ ∃ s : Slot F w, Unlab (F w[s.1]) s.2 ∧ q = bpos Z w s := by
  rw [pairPos, mem_flatMap_pair]
  constructor
  · rintro ⟨s, hs, h | h⟩
    · exact ⟨s, ((mem_firsts Z w partner).mp hs).1, h⟩
    · exact ⟨partner s, (hpart s ((mem_firsts Z w partner).mp hs).1).1, h⟩
  · rintro ⟨s, hs, rfl⟩
    have hne : bpos Z w s ≠ bpos Z w (partner s) := fun h =>
      (hpart s hs).2.1 (bpos_injective Z w hs (hpart s hs).1 h).symm
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨s, (mem_firsts Z w partner).mpr ⟨hs, h⟩, Or.inl rfl⟩
    · refine ⟨partner s, (mem_firsts Z w partner).mpr ⟨(hpart s hs).1, ?_⟩, Or.inr ?_⟩
      · rw [(hpart s hs).2.2]; exact h
      · rw [(hpart s hs).2.2]

set_option backward.proofsInPublic true in
/-- The pair positions are distinct. -/
theorem pairPos_nodup : (pairPos Z w partner).Nodup := by
  classical
  unfold pairPos
  rw [List.nodup_flatMap]
  refine ⟨fun s hs => ?_, ?_⟩
  · have hs' := ((mem_firsts Z w partner).mp hs)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    exact fun h => (hpart s hs'.1).2.1 (bpos_injective Z w hs'.1 (hpart s hs'.1).1 h).symm
  · apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro s hs s' hs' hne
    have h1 := (mem_firsts Z w partner).mp hs
    have h2 := (mem_firsts Z w partner).mp hs'
    have inj := fun {x y : Slot F w} (hx : Unlab (F w[x.1]) x.2) (hy : Unlab (F w[y.1]) y.2) =>
      bpos_injective Z w (s := x) (s' := y) hx hy
    show List.Disjoint _ _
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hne (inj h1.1 h2.1 h)
    · have e := inj h1.1 (hpart s' h2.1).1 h
      have hps : partner s = s' := by rw [e, (hpart s' h2.1).2.2]
      have a1 := h1.2
      have a2 := h2.2
      rw [hps] at a1
      rw [← e] at a2
      omega
    · have e := inj (hpart s h1.1).1 h2.1 h
      have hps : partner s' = s := by rw [← e, (hpart s h1.1).2.2]
      have a1 := h1.2
      have a2 := h2.2
      rw [e] at a1
      rw [hps] at a2
      omega
    · have e := inj (hpart s h1.1).1 (hpart s' h2.1).1 h
      exact hne (by rw [← (hpart s h1.1).2.2, e, (hpart s' h2.1).2.2])

set_option backward.proofsInPublic true in
omit hpart in
/-- The rest positions of distinct letters are distinct. -/
theorem rpos_injective {q q' : Fin w.length} (h : rpos' Z w q = rpos' Z w q') : q = q' :=
  Fin.ext (div_mod_unique Z.rslot.isLt Z.rslot.isLt h).1

set_option backward.proofsInPublic true in
omit hpart in
/-- The rest positions are distinct. -/
theorem rsPos_nodup : (rsPos Z w).Nodup :=
  (List.nodup_finRange _).map fun _ _ h => rpos_injective Z w h

set_option backward.proofsInPublic true in
/-- The block order is a permutation of the positions of the factor word. -/
theorem blockOrder_perm : (blockOrder Z w partner).Perm (List.range (fw Z w).length) := by
  classical
  have hpr : ∀ q ∈ pairPos Z w partner, q ∉ rsPos Z w := by
    intro q hq hq'
    obtain ⟨s, hs, rfl⟩ := (mem_pairPos Z w hpart).mp hq
    obtain ⟨r, -, hr⟩ := List.mem_map.mp hq'
    exact bpos_ne_rpos Z w hs r hr.symm
  rw [List.perm_ext_iff_of_nodup]
  · intro q
    rw [blockOrder, restPos, List.mem_append, List.mem_append, List.mem_range, padPos, List.mem_filter,
      List.mem_range]
    constructor
    · rintro (h | h | ⟨h, -⟩)
      · obtain ⟨s, -, rfl⟩ := (mem_pairPos Z w hpart).mp h
        exact bpos_lt Z w s
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp h
        exact rpos_lt Z w r
      · exact h
    · intro h
      by_cases hq : q ∈ pairPos Z w partner
      · exact Or.inl hq
      · by_cases hq' : q ∈ rsPos Z w
        · exact Or.inr (Or.inl hq')
        · exact Or.inr (Or.inr ⟨h, by simp [hq, hq']⟩)
  · rw [blockOrder, restPos, List.nodup_append, List.nodup_append]
    refine ⟨pairPos_nodup Z w hpart, ⟨rsPos_nodup Z w, (List.nodup_range).filter _, ?_⟩, ?_⟩
    · intro a ha b hb hab
      subst hab
      rw [padPos, List.mem_filter] at hb
      simp only [decide_eq_true_eq] at hb
      exact hb.2.2 ha
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp hb with hb | hb
      · exact hpr a ha hb
      · rw [padPos, List.mem_filter] at hb
        simp only [decide_eq_true_eq] at hb
        exact hb.2.1 ha
  · exact List.nodup_range

set_option backward.proofsInPublic true in
omit hpart in
/-- There are twice as many pair positions as first slots. -/
theorem length_pairPos : (pairPos Z w partner).length = 2 * (firsts Z w partner).length :=
  length_flatMap_pair _ _ _

set_option backward.proofsInPublic true in
omit hpart in
/-- The block order lists each first slot followed by its partner. -/
theorem blockOrder_pair (m : ℕ) (hm : m < (firsts Z w partner).length) :
    (blockOrder Z w partner)[2 * m]? = some (bpos Z w (firsts Z w partner)[m]) ∧
      (blockOrder Z w partner)[2 * m + 1]? = some (bpos Z w (partner (firsts Z w partner)[m])) := by
  obtain ⟨h1, h2⟩ := getElem?_flatMap_pair (fun s => bpos Z w s) (fun s => bpos Z w (partner s))
    (firsts Z w partner) m
  have hl : 2 * m + 1 < (pairPos Z w partner).length := by rw [length_pairPos Z w]; omega
  rw [blockOrder, List.getElem?_append_left (by omega), List.getElem?_append_left hl]
  rw [List.getElem?_eq_getElem hm] at h1 h2
  exact ⟨h1, h2⟩

set_option backward.proofsInPublic true in
omit hpart in
/-- The rest positions contain the rest slot of every site. -/
theorem rpos_mem_rest (q : Fin w.length) : rpos' Z w q ∈ restPos Z w partner :=
  List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)

set_option backward.proofsInPublic true in
omit hpart in
/-- The rest slot of site `q` is the `q`-th rest position. -/
theorem restPos_idxOf (q : Fin w.length) : (restPos Z w partner).idxOf (rpos' Z w q) = q := by
  rw [restPos, List.idxOf_append_of_mem
    (show rpos' Z w q ∈ rsPos Z w from List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)]
  have hnd := rsPos_nodup Z w
  have hl : (q : ℕ) < (rsPos Z w).length := by simp [rsPos]
  have : (rsPos Z w)[(q : ℕ)] = rpos' Z w q := by simp [rsPos]
  rw [← this, hnd.idxOf_getElem]

set_option backward.proofsInPublic true in
/-- The index of the rest slot of `q` in the block order is twice the number of pairs plus its
    index among the rest positions. -/
theorem idxOf_rpos (q : Fin w.length) :
    (blockOrder Z w partner).idxOf (rpos' Z w q) =
      2 * (firsts Z w partner).length + (restPos Z w partner).idxOf (rpos' Z w q) := by
  have hn : rpos' Z w q ∉ pairPos Z w partner := by
    intro h
    obtain ⟨s, hs, e⟩ := (mem_pairPos Z w hpart).mp h
    exact bpos_ne_rpos Z w hs q e.symm
  rw [blockOrder, List.idxOf_append_of_notMem hn, length_pairPos Z w]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
