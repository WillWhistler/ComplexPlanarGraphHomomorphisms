module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairOrient
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalk

/-!
# The matching of a list of pair blocks

See Lemma 10.8.

A block list covering a word with blocks of two positions is a perfect matching of the positions:
`blockOf bl p` is the block containing `p` and `partner bl p` the other position of that block.
On the positions of the word, `partner` is a fixed-point-free involution (`partnerPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The block containing a position. -/
def blockOf {m : ℕ} (bl : List (Block m)) (p : ℕ) : Option (Block m) := bl.find? fun β => decide (p ∈ β.2)

/-- The other position of the block containing `p` (or `p` itself). -/
def partner {m : ℕ} (bl : List (Block m)) (p : ℕ) : ℕ :=
  match blockOf bl p with
  | some β => if β.2.getD 0 0 = p then β.2.getD 1 0 else β.2.getD 0 0
  | none => p

/-- Blocks with pairwise disjoint positions. -/
theorem blockOf_eq {m : ℕ} {bl : List (Block m)} (nd : (positions bl).Nodup) {β : Block m} (hβ : β ∈ bl)
    {p : ℕ} (hp : p ∈ β.2) : blockOf bl p = some β := by
  unfold blockOf
  obtain ⟨γ, hγ⟩ : ∃ γ, bl.find? (fun β => decide (p ∈ β.2)) = some γ := by
    rcases h : bl.find? (fun β => decide (p ∈ β.2)) with _ | γ
    · rw [List.find?_eq_none] at h
      exact absurd (by simpa using hp) (h β hβ)
    · exact ⟨γ, h⟩
  rw [hγ]
  have hγmem := List.mem_of_find?_eq_some hγ
  have hpγ : p ∈ γ.2 := by simpa using List.find?_some hγ
  congr 1
  by_contra hne
  unfold positions at nd
  obtain ⟨-, pw⟩ := List.nodup_flatMap.mp nd
  have hd : List.Disjoint γ.2 β.2 ∨ List.Disjoint β.2 γ.2 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hγmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hβ
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    have pw' := List.pairwise_iff_getElem.mp pw
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact Or.inl (pw' i j hi hj h)
    · exact Or.inr (pw' j i hj hi h)
  rcases hd with hd | hd
  · exact hd hpγ hp
  · exact hd hp hpγ

/-- The two positions of a pair block are partners. -/
theorem partner_of_mem {m : ℕ} {bl : List (Block m)} (nd : (positions bl).Nodup) {β : Block m}
    (hβ : β ∈ bl) {a b : ℕ} (hab : β.2 = [a, b]) : partner bl a = b ∧ partner bl b = a := by
  have hne : a ≠ b := by
    have := (List.nodup_flatMap.mp nd).1 β hβ
    rw [hab] at this
    simpa using this
  constructor
  · unfold partner
    rw [blockOf_eq nd hβ (by rw [hab]; simp)]
    simp [hab]
  · unfold partner
    rw [blockOf_eq nd hβ (by rw [hab]; simp)]
    simp [hab, hne]

/-- Each position of a list of pair blocks lies in one of the pairs. -/
theorem exists_pair_block {m : ℕ} {bl : List (Block m)} (two : ∀ β ∈ bl, β.2.length = 2) {p : ℕ}
    (hp : p ∈ positions bl) : ∃ β ∈ bl, ∃ a b, β.2 = [a, b] ∧ (p = a ∨ p = b) := by
  obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp hp
  have h2 := two β hβ
  match h : β.2, h2 with
  | [a, b], _ =>
    rw [h] at hpβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpβ
    exact ⟨β, hβ, a, b, h, hpβ⟩

/-- The partner of a position of a pair cover is a position of the cover, different from it, and
its partner is the position again. -/
theorem partner_props {m : ℕ} {bl : List (Block m)} (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) {p : ℕ} (hp : p ∈ positions bl) :
    partner bl p ∈ positions bl ∧ partner bl p ≠ p ∧ partner bl (partner bl p) = p := by
  obtain ⟨β, hβ, a, b, hab, hpab⟩ := exists_pair_block two hp
  obtain ⟨h1, h2⟩ := partner_of_mem nd hβ hab
  have hne : a ≠ b := by
    have := (List.nodup_flatMap.mp nd).1 β hβ
    rw [hab] at this
    simpa using this
  have ha : a ∈ positions bl := List.mem_flatMap.mpr ⟨β, hβ, by rw [hab]; simp⟩
  have hb : b ∈ positions bl := List.mem_flatMap.mpr ⟨β, hβ, by rw [hab]; simp⟩
  rcases hpab with rfl | rfl
  · exact ⟨h1 ▸ hb, h1 ▸ Ne.symm hne, by rw [h1, h2]⟩
  · exact ⟨h2 ▸ ha, h2 ▸ hne, by rw [h2, h1]⟩

/-- **The matching of a pair cover** as a permutation of the positions. -/
def partnerPerm {m N : ℕ} (bl : List (Block m)) (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) (cov : ∀ p, p ∈ positions bl ↔ p < N) : Equiv.Perm (Fin N) :=
  Function.Involutive.toPerm
    (fun p => ⟨partner bl p, (cov _).mp (partner_props nd two ((cov p).mpr p.isLt)).1⟩)
    (fun p => Fin.ext (partner_props nd two ((cov p).mpr p.isLt)).2.2)

/-- The partner permutation sends a position to its partner. -/
theorem partnerPerm_apply {m N : ℕ} (bl : List (Block m)) (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) (cov : ∀ p, p ∈ positions bl ↔ p < N) (p : Fin N) :
    (partnerPerm bl nd two cov p).val = partner bl p := rfl

/-- The partner permutation is an involution. -/
theorem partnerPerm_sq {m N : ℕ} (bl : List (Block m)) (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) (cov : ∀ p, p ∈ positions bl ↔ p < N) :
    partnerPerm bl nd two cov * partnerPerm bl nd two cov = 1 := by
  ext p
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, partnerPerm_apply]
  exact (partner_props nd two ((cov p).mpr p.isLt)).2.2

/-- The partner permutation has no fixed points. -/
theorem partnerPerm_ne {m N : ℕ} (bl : List (Block m)) (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) (cov : ∀ p, p ∈ positions bl ↔ p < N) (p : Fin N) :
    partnerPerm bl nd two cov p ≠ p := by
  intro h
  have := congrArg Fin.val h
  rw [partnerPerm_apply] at this
  exact (partner_props nd two ((cov p).mpr p.isLt)).2.1 this

end SymPlGH.Evaluation.Odd.Overlap
