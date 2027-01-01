module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesCleanClose

/-!
# Strip pairs and removed crossings in atoms (proof of Lemma 14.23)

The cup of two sides `A`, `B` of equal length joins the `i`-th name of `B` to the `i`-th name of `A` from the end: it
is the product over these atoms of the indicators of equal colours (`sideCup_eq_atoms`). So the cups of a list of strip
pairs depend only on its atoms (`pairCups_eq_atoms`), and two lists of pairs with the same sides and the same atoms,
up to order, give the same order-free sums (`sumVars_pairs_eq`). The closings of the removed crossings are compared
with strip pairs this way (`sumVars_close_atoms`). Pairs of a family with distinct sides are fixed, up to their atoms,
by the names on their sides (`atomsOf_perm_of_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The atoms of a pair of sides**: the `i`-th name of the second side with the `i`-th name of the first from the
end. -/
def pairAtoms (p : List ℕ × List ℕ) : List (ℕ × ℕ) := p.2.zip p.1.reverse

/-- The atoms of a list of pairs of sides. -/
def atomsOf (ps : List (List ℕ × List ℕ)) : List (ℕ × ℕ) := ps.flatMap pairAtoms

/-- The indicator that an atom has equal colours. -/
def atomInd (ℓ : ℕ → ℕ) (a : ℕ × ℕ) : ℂ := if ℓ a.1 = ℓ a.2 then 1 else 0

theorem list_eq_iff_zip {α : Type} : ∀ {u v : List α}, u.length = v.length →
    (u = v ↔ ∀ a ∈ u.zip v, a.1 = a.2)
  | [], [], _ => by simp
  | x :: u, y :: v, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons.injEq, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, list_eq_iff_zip h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem prod_ind_eq (l : List (ℕ × ℕ)) (ℓ : ℕ → ℕ) :
    (l.map (atomInd ℓ)).prod = if ∀ a ∈ l, ℓ a.1 = ℓ a.2 then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h₁ : ℓ a.1 = ℓ a.2
    · by_cases h₂ : ∀ b ∈ l, ℓ b.1 = ℓ b.2
      · have hp : ∀ b ∈ a :: l, ℓ b.1 = ℓ b.2 := fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact h₁
          · exact h₂ b hb
        rw [if_pos h₂, if_pos hp]
        simp [atomInd, h₁]
      · have hn : ¬ ∀ b ∈ a :: l, ℓ b.1 = ℓ b.2 := fun H => h₂ fun b hb => H b (List.mem_cons_of_mem _ hb)
        rw [if_neg h₂, if_neg hn]
        simp
    · have hn : ¬ ∀ b ∈ a :: l, ℓ b.1 = ℓ b.2 := fun H => h₁ (H a List.mem_cons_self)
      rw [if_neg hn]
      simp [atomInd, h₁]

/-- **The cup of two sides of equal length is the product over its atoms.** -/
theorem sideCup_eq_atoms (A B : List ℕ) (h : A.length = B.length) (ℓ : ℕ → ℕ) :
    sideCup A B ℓ = ((pairAtoms (A, B)).map (atomInd ℓ)).prod := by
  have hl : (B.map ℓ).length = ((A.map ℓ).reverse).length := by simp [h]
  have key : (B.map ℓ = (A.map ℓ).reverse) ↔ ∀ a ∈ pairAtoms (A, B), ℓ a.1 = ℓ a.2 := by
    rw [list_eq_iff_zip hl, ← List.map_reverse, List.zip_map, List.forall_mem_map]
    simp [pairAtoms]
  rw [prod_ind_eq]
  unfold sideCup
  by_cases hk : B.map ℓ = (A.map ℓ).reverse
  · rw [if_pos hk, if_pos (key.mp hk)]
  · rw [if_neg hk, if_neg (mt key.mpr hk)]

/-- **The cups of pairs of sides of equal lengths are the product over their atoms.** -/
theorem pairCups_eq_atoms (ps : List (List ℕ × List ℕ)) (h : ∀ p ∈ ps, p.1.length = p.2.length) (ℓ : ℕ → ℕ) :
    pairCups ps ℓ = ((atomsOf ps).map (atomInd ℓ)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairCups, List.map_cons, List.prod_cons, atomsOf, List.flatMap_cons, List.map_append,
      List.prod_append] at ih ⊢
    rw [sideCup_eq_atoms p.1 p.2 (h p List.mem_cons_self), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- **Two lists of pairs with the same sides and atoms give the same order-free sums.** -/
theorem sumVars_pairs_eq (rg : ℕ → ℕ) {ps qs : List (List ℕ × List ℕ)} (hsides : (pairSides ps).Perm (pairSides qs))
    (hnd : (pairSides ps).Nodup) (hatoms : (atomsOf ps).Perm (atomsOf qs))
    (hp : ∀ p ∈ ps, p.1.length = p.2.length) (hq : ∀ q ∈ qs, q.1.length = q.2.length)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    sumVars rg (pairSides ps) (fun ℓ' => pairCups ps ℓ' * F ℓ') ℓ =
      sumVars rg (pairSides qs) (fun ℓ' => pairCups qs ℓ' * F ℓ') ℓ := by
  rw [sumVars_perm rg hsides hnd]
  refine sumVars_congr _ _ _ _ _ fun ℓ' => ?_
  rw [pairCups_eq_atoms ps hp, pairCups_eq_atoms qs hq, (hatoms.map (atomInd ℓ')).prod_eq]

/-- **The closings against strip pairs with the same sides and atoms**: the sum of the closings of the removed
crossings is the sum over the sides of strip pairs against their cups, when the sides agree up to order and the atoms
agree up to order. -/
theorem sumVars_close_atoms (rg : ℕ → ℕ) (ws : WordProgram) (nm : Naming) (l : List (ℕ × ℕ × Bool))
    {ps : List (List ℕ × List ℕ)} (hsides : (closeNames ws nm l).Perm (pairSides ps))
    (hnd : (closeNames ws nm l).Nodup) (hatoms : (atomsOf (closePairs ws nm l)).Perm (atomsOf ps))
    (hl : ∀ q ∈ closePairs ws nm l, q.1.length = q.2.length) (hp : ∀ p ∈ ps, p.1.length = p.2.length)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    sumVars rg (closeNames ws nm l) (fun ℓ' => closeCups ws nm l ℓ' * F ℓ') ℓ =
      sumVars rg (pairSides ps) (fun ℓ' => pairCups ps ℓ' * F ℓ') ℓ := by
  simp only [closeCups_eq, closeNames_eq] at hsides hnd ⊢
  exact sumVars_pairs_eq rg hsides hnd hatoms hl hp F ℓ

/-! ## Pairs drawn from a family with distinct sides -/

/-- A pair with a side that has a name. -/
def pairNe (p : List ℕ × List ℕ) : Bool := !(p.1 ++ p.2).isEmpty

theorem pairAtoms_of_not_ne {p : List ℕ × List ℕ} (h : pairNe p = false) : pairAtoms p = [] := by
  unfold pairNe at h
  simp only [Bool.not_eq_false', List.isEmpty_iff, List.append_eq_nil_iff] at h
  simp [pairAtoms, h.1, h.2]

theorem atomsOf_filter_ne : ∀ ps : List (List ℕ × List ℕ), atomsOf (ps.filter pairNe) = atomsOf ps
  | [] => rfl
  | p :: ps => by
    by_cases h : pairNe p = true
    · simp only [List.filter_cons, h, if_true, atomsOf, List.flatMap_cons] at *
      rw [← atomsOf, ← atomsOf, atomsOf_filter_ne ps]
    · simp only [Bool.not_eq_true] at h
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false, atomsOf, List.flatMap_cons,
        pairAtoms_of_not_ne h, List.nil_append]
      rw [← atomsOf, ← atomsOf, atomsOf_filter_ne ps]

theorem mem_pairSides {ps : List (List ℕ × List ℕ)} {n : ℕ} :
    n ∈ pairSides ps ↔ ∃ p ∈ ps, n ∈ p.1 ++ p.2 := by
  simp [pairSides, List.mem_flatMap]

/-- Two pairs of a family with distinct sides that share a name are equal. -/
theorem eq_of_mem_pairSides : ∀ {F : List (List ℕ × List ℕ)}, (pairSides F).Nodup →
    ∀ {p q : List ℕ × List ℕ} {n : ℕ}, p ∈ F → q ∈ F → n ∈ p.1 ++ p.2 → n ∈ q.1 ++ q.2 → p = q
  | [], _, _, _, _, hp, _, _, _ => absurd hp List.not_mem_nil
  | f :: F, hF, p, q, n, hp, hq, hnp, hnq => by
    have hF' : (f.1 ++ f.2 ++ pairSides F).Nodup := by simpa [pairSides] using hF
    have hd := List.disjoint_of_nodup_append hF'
    have hF₀ : (pairSides F).Nodup := hF'.of_append_right
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (mem_pairSides.mpr ⟨q, hq', hnq⟩) (hd hnp)
    · exact absurd (mem_pairSides.mpr ⟨p, hp', hnp⟩) (hd hnq)
    · exact eq_of_mem_pairSides hF₀ hp' hq' hnp hnq

theorem nodup_filter_ne : ∀ {ps : List (List ℕ × List ℕ)}, (pairSides ps).Nodup → (ps.filter pairNe).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    have h' : (p.1 ++ p.2 ++ pairSides ps).Nodup := by simpa [pairSides] using h
    have hd := List.disjoint_of_nodup_append h'
    have ih := nodup_filter_ne h'.of_append_right
    by_cases hp : pairNe p = true
    · rw [List.filter_cons_of_pos hp]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      have hm' := (List.mem_filter.mp hm).1
      unfold pairNe at hp
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hp
      obtain ⟨n, hn⟩ := hp
      exact hd hn (mem_pairSides.mpr ⟨p, hm', hn⟩)
    · rw [List.filter_cons_of_neg hp]
      exact ih

/-- **Pairs of a family with distinct sides are fixed by their sides**: two lists of pairs of the family with
distinct sides and the same names on their sides have the same atoms up to order. -/
theorem atomsOf_perm_of_cover {F ps qs : List (List ℕ × List ℕ)} (hF : (pairSides F).Nodup)
    (hps : ∀ p ∈ ps, p ∈ F) (hqs : ∀ q ∈ qs, q ∈ F) (hnp : (pairSides ps).Nodup) (hnq : (pairSides qs).Nodup)
    (hs : ∀ n, n ∈ pairSides ps ↔ n ∈ pairSides qs) : (atomsOf ps).Perm (atomsOf qs) := by
  have key : ∀ {ps qs : List (List ℕ × List ℕ)}, (∀ p ∈ ps, p ∈ F) → (∀ q ∈ qs, q ∈ F) →
      (∀ n, n ∈ pairSides ps → n ∈ pairSides qs) → ∀ p ∈ ps.filter pairNe, p ∈ qs.filter pairNe := by
    intro ps qs hps hqs hs p hp
    obtain ⟨hp, hne⟩ := List.mem_filter.mp hp
    have hne' := hne
    unfold pairNe at hne'
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hne'
    obtain ⟨n, hn⟩ := hne'
    obtain ⟨q, hq, hnq⟩ := mem_pairSides.mp (hs n (mem_pairSides.mpr ⟨p, hp, hn⟩))
    have e : p = q := eq_of_mem_pairSides hF (hps p hp) (hqs q hq) hn hnq
    subst e
    exact List.mem_filter.mpr ⟨hq, hne⟩
  rw [← atomsOf_filter_ne ps, ← atomsOf_filter_ne qs]
  have hperm : (ps.filter pairNe).Perm (qs.filter pairNe) :=
    (List.perm_ext_iff_of_nodup (nodup_filter_ne hnp) (nodup_filter_ne hnq)).mpr fun p =>
      ⟨key hps hqs (fun n => (hs n).mp) p, key hqs hps (fun n => (hs n).mpr) p⟩
  exact hperm.flatMap_right _

/-! ## The atoms of a stack of strips -/

theorem length_stackA_stackB : ∀ P : StripStack, (∀ x ∈ P, x.2.1.length = x.2.2.length) →
    (stackA P).length = (stackB P).length
  | [], _ => rfl
  | (W, a, b) :: P, h => by
    have h₁ := h _ List.mem_cons_self
    have h₂ := length_stackA_stackB P fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [stackA, stackB, List.length_append] at h₁ ⊢
    omega

/-- **The one strip that a stack is has the atoms of its strips.** -/
theorem pairAtoms_stack : ∀ P : StripStack, (∀ x ∈ P, x.2.1.length = x.2.2.length) →
    (pairAtoms (stackA P, stackB P)).Perm (atomsOf (P.map fun x => x.2))
  | [], _ => by simp [pairAtoms, atomsOf, stackA, stackB]
  | (W, a, b) :: P, h => by
    have h₁ := h _ List.mem_cons_self
    have hP : ∀ x ∈ P, x.2.1.length = x.2.2.length := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hl := length_stackA_stackB P hP
    have ih := pairAtoms_stack P hP
    simp only [pairAtoms, stackA, stackB, List.reverse_append] at ih ⊢
    rw [List.zip_append (by simp [hl])]
    rw [List.map_cons, atomsOf, List.flatMap_cons, ← atomsOf]
    exact List.perm_append_comm.trans (List.Perm.append_left (pairAtoms (a, b)) ih)

end SymPlGH.Paper.Section14Record
