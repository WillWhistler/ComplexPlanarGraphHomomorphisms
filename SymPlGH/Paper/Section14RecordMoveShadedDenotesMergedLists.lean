module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedAgree
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedLegs

/-!
# Lists of darts and entries of the merged face (proof of Lemma 14.23)

The legs of a reading are the legs of its entries, the later darts first (`itemLegs_chain_sb`). When a filtered
reading is the reading of the blocks with their second parts filtered, every block is filtered alike
(`blocks_filter_sb`). The darts of two runs listed one after the other, each with the dart before it, are the first
dart with the last dart of the second run, the darts of the first run with the darts before them, the first dart of
the second run with the last dart of the first run, and the darts of the second run with the darts before them
(`zip_rotate_two_sb`); one run closed by a dart likewise (`zip_rotate_one_sb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Decision.Even.Open hiding stackOn StripStack

section Lists

theorem itemLegs_chain_sb {E : Type} (dc : Deco E) :
    ∀ (p : E) (L : List E), itemLegs (dc.chain p L) =
      ((SymPlGH.Decision.Even.Open.pairsOf p L).reverse).flatMap fun pr => itemLegs (dc.entry pr.1 pr.2)
  | _, [] => rfl
  | p, w :: L => by
    rw [Deco.chain_cons, itemLegs_append, itemLegs_chain_sb dc w L]
    rw [show SymPlGH.Decision.Even.Open.pairsOf p (w :: L) = (w, p) :: SymPlGH.Decision.Even.Open.pairsOf w L
      from rfl, List.reverse_cons, List.flatMap_append]
    simp

theorem blocks_filter_sb (p q : ℕ → Bool) :
    ∀ (bs : List (List ℕ × List ℕ)), (bs.flatMap fun b => b.1 ++ b.2).Nodup →
      (bs.flatMap fun b => b.1 ++ b.2.filter q) = (bs.flatMap fun b => b.1 ++ b.2).filter p →
      ∀ b ∈ bs, b.1 ++ b.2.filter q = (b.1 ++ b.2).filter p := by
  intro bs hnd heq b hb
  set X := bs.flatMap fun b => b.1 ++ b.2 with hX
  set Y := bs.flatMap fun b => b.1 ++ b.2.filter q with hY
  have hmemY : ∀ n, n ∈ X → (n ∈ Y ↔ p n = true) := by
    intro n hn
    rw [heq, List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
  have hbX : ∀ n, n ∈ b.1 ++ b.2 → n ∈ X := fun n hn => List.mem_flatMap.mpr ⟨b, hb, hn⟩
  -- a leg of the second part of `b` appears in no other part
  have huniq : ∀ n, n ∈ b.2 → ∀ b' ∈ bs, n ∈ b'.1 ++ b'.2 → b' = b ∧ n ∉ b'.1 := by
    intro n hn b' hb' hn'
    have hbb : b' = b := flatMap_unique_sb hnd hb' hb hn' (List.mem_append_right _ hn)
    subst hbb
    refine ⟨rfl, fun h₁ => ?_⟩
    have hnd' : (b'.1 ++ b'.2).Nodup := (List.nodup_flatMap.mp hnd).1 b' hb
    exact List.disjoint_of_nodup_append hnd' h₁ hn
  have h₁ : ∀ n ∈ b.1, p n = true := fun n hn =>
    (hmemY n (hbX n (List.mem_append_left _ hn))).mp (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ hn⟩)
  have h₂ : ∀ n ∈ b.2, p n = q n := by
    intro n hn
    have hx := hbX n (List.mem_append_right _ hn)
    cases hqn : q n
    · -- `n` is dropped from `b`, hence from `Y`
      have hnY : n ∉ Y := by
        intro hy
        obtain ⟨b', hb', hn'⟩ := List.mem_flatMap.mp hy
        rcases List.mem_append.mp hn' with h | h
        · exact (huniq n hn b' hb' (List.mem_append_left _ h)).2 h
        · have := (huniq n hn b' hb' (List.mem_append_right _ (List.mem_filter.mp h).1)).1
          subst this
          rw [(List.mem_filter.mp h).2] at hqn
          cases hqn
      cases hp : p n
      · rfl
      · exact absurd ((hmemY n hx).mpr hp) hnY
    · exact (hmemY n hx).mp (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ (List.mem_filter.mpr ⟨hn, hqn⟩)⟩)
  rw [List.filter_append, List.filter_eq_self.mpr h₁]
  congr 1
  exact (List.filter_congr fun n hn => h₂ n hn).symm

theorem dropLast_cons_sb {α : Type} (a : α) (A : List α) :
    (a :: A).dropLast.length = A.length := by simp

theorem cons_eq_dropLast_sb {α : Type} (a : α) (A : List α) :
    a :: A = (a :: A).dropLast ++ [(a :: A).getLast (List.cons_ne_nil a A)] :=
  (List.dropLast_append_getLast (List.cons_ne_nil a A)).symm

theorem getLast?_cons_sb {α : Type} (a : α) (A : List α) :
    (a :: A).getLast? = some ((a :: A).getLast (List.cons_ne_nil a A)) :=
  List.getLast?_eq_some_getLast (List.cons_ne_nil a A)

/-- **Two runs listed one after the other, each dart with the dart before it.** -/
theorem zip_rotate_two_sb {α : Type} (a : α) (A : List α) (b : α) (B : List α) :
    ((a :: A) ++ (b :: B)).zip (((a :: A) ++ (b :: B)).rotate (((a :: A) ++ (b :: B)).length - 1)) =
      (a, (b :: B).getLast (List.cons_ne_nil b B)) ::
        (A.zip (a :: A).dropLast ++ (b, (a :: A).getLast (List.cons_ne_nil a A)) :: B.zip (b :: B).dropLast) := by
  have hl : ((a :: A) ++ (b :: B)).getLast? = some ((b :: B).getLast (List.cons_ne_nil b B)) := by
    rw [List.getLast?_append, getLast?_cons_sb]; rfl
  rw [rotate_length_sub_one _ _ hl, List.dropLast_append_of_ne_nil (List.cons_ne_nil b B)]
  conv_lhs => rw [show (a :: A) ++ (b :: B) = a :: (A ++ b :: B) from rfl]
  rw [List.zip_cons_cons]
  congr 1
  conv_lhs => rw [show (a :: A) ++ (b :: B).dropLast = (a :: A).dropLast ++
    ((a :: A).getLast (List.cons_ne_nil a A) :: (b :: B).dropLast) by
      conv_lhs => rw [cons_eq_dropLast_sb a A]
      simp]
  rw [List.zip_append (by simp), List.zip_cons_cons]

/-- **One run closed by a dart, each dart with the dart before it.** -/
theorem zip_rotate_one_sb {α : Type} (a : α) (A : List α) (q : α) :
    ((a :: A) ++ [q]).zip (((a :: A) ++ [q]).rotate (((a :: A) ++ [q]).length - 1)) =
      (a, q) :: (A.zip (a :: A).dropLast ++ [(q, (a :: A).getLast (List.cons_ne_nil a A))]) := by
  have hl : ((a :: A) ++ [q]).getLast? = some q := List.getLast?_concat
  rw [rotate_length_sub_one _ _ hl, List.dropLast_concat]
  conv_lhs => rw [show (a :: A) ++ [q] = a :: (A ++ [q]) from rfl]
  rw [List.zip_cons_cons]
  congr 1
  conv_lhs => rw [cons_eq_dropLast_sb a A]
  rw [List.zip_append (by simp)]
  rfl

/-- The darts with the darts before them, carried along an injective map. -/
theorem zip_rotate_map_sb {α β : Type} (f : α → β) (L : List α) (n : ℕ) :
    (L.zip (L.rotate n)).map (Prod.map f f) = (L.map f).zip ((L.map f).rotate n) := by
  rw [← List.map_rotate, List.zip_map]

end Lists

end SymPlGH.Paper.Section14Record
