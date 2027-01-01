module

public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic

/-! Positions retained by the pruned family occur in preorder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

variable {W A : Type}

private theorem rowOrder_pref (p : List Step) {xs : List (Disc W A × List Step)}
    (h : xs.Pairwise (fun a b => ¬ b.2 <+: a.2)) :
    (xs.map fun a => (a.1, p ++ a.2)).Pairwise (fun a b => ¬ b.2 <+: a.2) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ h
  intro a b hab hp
  obtain ⟨r, hr⟩ := hp
  change (p ++ b.2) ++ r = p ++ a.2 at hr
  rw [List.append_assoc] at hr
  exact hab ⟨r, List.append_cancel_left hr⟩

private theorem rowOrder_root (d : Disc W A) (s : Step) (p : List Step)
    {xs : List (Disc W A × List Step)} (h : xs.Pairwise (fun a b => ¬ b.2 <+: a.2)) :
    ((d, []) :: xs.map fun a => (a.1, (s :: p) ++ a.2)).Pairwise (fun a b => ¬ b.2 <+: a.2) := by
  refine List.Pairwise.cons ?_ (rowOrder_pref _ h)
  intro a ha hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r, hr⟩ := hp
  cases hr

variable (leaf : Disc W A → Bool)

mutual
/-- An earlier retained position cannot extend a later one, including when a
pairing skips the position of its immediate child. -/
theorem discPrunedFamily_order : ∀ d : Disc W A,
    (discPrunedFamily leaf d).Pairwise (fun a b => ¬ b.2 <+: a.2)
  | .local p none b => by
    rw [discPrunedFamily]
    refine List.Pairwise.cons ?_ (bodyPrunedFamily_order b)
    intro a ha hp
    obtain ⟨r, hr⟩ := hp
    exact nil_not_mem_bodyPruned leaf b (List.mem_map.mpr ⟨a, ha, (List.append_eq_nil_iff.mp hr).1⟩)
  | .local p (some t) b => by
    rw [discPrunedFamily]
    exact rowOrder_root _ Step.compR [] (bodyPrunedFamily_order b)
  | .wrap p X chi d => by
    rw [discPrunedFamily]
    exact rowOrder_root _ Step.compR [Step.compR, Step.tens_r, Step.tens_l] (discPrunedFamily_order d)
  | .bend X => by simp [discPrunedFamily]
  | .pairing d L Y R a => by
    rw [discPrunedFamily]
    split_ifs
    · exact rowOrder_root _ Step.compL [] ((discPrunedFamily_order d).sublist (List.tail_sublist _))
    · exact rowOrder_root _ Step.compL [] (discPrunedFamily_order d)
  | .bendFront p d X => by
    rw [discPrunedFamily]
    exact rowOrder_root _ Step.compR [Step.tens_l] (discPrunedFamily_order d)

/-- The paths in the two parts of a juxtaposition begin with different steps. -/
theorem bodyPrunedFamily_order : ∀ b : Body W A,
    (bodyPrunedFamily leaf b).Pairwise (fun a b => ¬ b.2 <+: a.2)
  | .nil => by simp [bodyPrunedFamily]
  | .disc d r => by
    rw [bodyPrunedFamily, List.pairwise_append]
    refine ⟨rowOrder_pref [Step.tens_l] (discPrunedFamily_order d),
      rowOrder_pref [Step.tens_r] (bodyPrunedFamily_order r), ?_⟩
    intro a ha b hb hp
    obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨u, hu⟩ := hp
    cases hu
  | .leg w r => by
    rw [bodyPrunedFamily]
    exact rowOrder_pref [Step.tens_r] (bodyPrunedFamily_order r)
end


end SymPlGH.Paper.Section14Record
