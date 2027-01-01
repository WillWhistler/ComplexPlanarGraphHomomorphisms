module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeBase

/-! # Counting bends and wraps when cups are inserted -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A κ : Type} {K : Kinds W A}

section

attribute [local simp] strCount Disc.family Body.family Disc.str List.countP_cons
  List.countP_map List.countP_append Function.comp_def

mutual
/-- Inserting a cup adds exactly one string to the family, even when a bend becomes a wrap. -/
theorem Disc.strCount_insertCup : ∀ (d : Disc W A) (n : ℕ) (X : List W),
    strCount (d.insertCup K n X).family = strCount d.family + 1
  | .local p lam b, n, X => by
      have h := Body.strCount_insertCup b n X
      cases lam <;> rw [Disc.insertCup] <;> split_ifs <;>
        simp at h ⊢ <;> omega
  | .wrap p Y chi d, n, X => by
      have h := Disc.strCount_insertCup d (n - Y.length) X
      rw [Disc.insertCup]
      split_ifs <;> simp at h ⊢
      omega
  | .bend Y, n, X => by
      rw [Disc.insertCup]
      split_ifs <;> simp
  | .pairing d L Y R pp, n, X => by
      have h := Disc.strCount_insertCup d n X
      have g := Disc.strCount_insertCup d (n + 2 * Y.length) X
      rw [Disc.insertCup]
      split_ifs <;> simp at h g ⊢ <;> omega
  | .bendFront p d Y, n, X => by
      have h := Disc.strCount_insertCup d n X
      rw [Disc.insertCup]
      split_ifs <;> simp at h ⊢
      omega

theorem Body.strCount_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W),
    strCount (b.insertCup K n X).family = strCount b.family + 1
  | .nil, _, _ => by
      simp [Body.insertCup]
  | .disc d r, n, X => by
      have h := Disc.strCount_insertCup d n X
      have g := Body.strCount_insertCup r (n - (d.front K).length) X
      rw [Body.insertCup]
      split_ifs <;> simp at h g ⊢ <;> omega
  | .leg w r, n, X => by
      have h := Body.strCount_insertCup r (n - w.length) X
      rw [Body.insertCup]
      split_ifs <;> simp at h ⊢
      omega
end
end

theorem famSized_insertCup {d : Disc W A} {n : ℕ} {X : List W} {k : κ} {es : List (List Step × List W × κ)}
    (h : FamSized d.family es) : FamSized (d.insertCup K n X).family (insE K d n X k es) := by
  unfold FamSized at h ⊢
  rw [Disc.strCount_insertCup, h, insE, List.length_cons, List.length_map]

theorem famSized_insertCups : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) (kf : ℕ → κ)
    (es : List (List Step × List W × κ)), FamSized d.family es →
      FamSized (d.insertCups K n Xs).family (insCupsE K d n Xs kf es)
  | _, _, [], _, _, h => h
  | _, _, _ :: Xs, _, _, h => famSized_insertCups _ _ Xs _ _ (famSized_insertCup h)


end SymPlGH.Paper.Section14Composite
