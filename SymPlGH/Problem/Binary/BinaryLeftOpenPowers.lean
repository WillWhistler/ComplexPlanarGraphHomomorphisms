module

public import SymPlGH.Problem.Binary.BinaryLeftOpenValue

/-!
# Actual parallel powers in the unmarked residue language

Every positive pointwise power of a left binary is realized by the
parallel join of copies of its graph. Besides the two shared ports,
each copy has its own vertices and occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom

namespace LeftOpenGraph

private theorem exists_positive_power {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
    {l r : ℕ} (P : Presentation l r)
    (G : LeftOpenGraph L R E) (leftOrder rightOrder : ℕ)
    (drawing : TwoTerminal.StripDrawing G.twoTerminal) (neutral : G.Neutral leftOrder rightOrder)
    (k : ℕ) :
    ∃ (L' R' E' : Type) (_ : Fintype L') (_ : Fintype R') (_ : Fintype E')
      (H : LeftOpenGraph L' R' E'),
      Nonempty (TwoTerminal.StripDrawing H.twoTerminal) ∧ H.Neutral leftOrder rightOrder ∧
      ∀ colour, H.value P colour = G.value P colour ^ (k + 1) := by
  induction k with
  | zero =>
    exact ⟨L, R, E, inferInstance, inferInstance, inferInstance, G, ⟨drawing⟩, neutral,
      fun colour => (pow_one (G.value P colour)).symm⟩
  | succ k ih =>
    obtain ⟨L', R', E', _, _, _, H, ⟨other⟩, legal, value⟩ := ih
    refine ⟨L' ⊕ L, R' ⊕ R, E' ⊕ E, inferInstance, inferInstance, inferInstance, H.parallel G,
      H.parallel_exists_strip G other drawing, H.neutral_parallel G leftOrder rightOrder legal neutral, ?_⟩
    intro colour
    rw [H.value_parallel G P colour, value, pow_succ (G.value P colour) (k + 1)]

end LeftOpenGraph

namespace ResidueBoundaryGadget

variable {l r : ℕ} {P : Presentation l r} {palette : ResiduePalette P}

private theorem exists_left_colours {L R : Type} (c : Fin 2 → L ⊕ R)
    (typed : ∀ j, shoreSide (c j) = false) :
    ∃ a : Fin 2 → L, ∀ j, c j = Sum.inl (a j) := by
  have left (j : Fin 2) : ∃ a : L, c j = Sum.inl a := by
    cases h : c j with
    | inl v => exact ⟨v, rfl⟩
    | inr v =>
      have bad := typed j
      rw [h] at bad
      cases bad
  exact ⟨fun j => Classical.choose (left j), fun j => Classical.choose_spec (left j)⟩

/-- The original empty interior word stays legal when any positive
number of copies of an unmarked binary share their two left ports. -/
theorem exists_tensor_power_of_unmarked_left
    (G : ResidueBoundaryGadget palette (fun _ : Fin 2 => false))
    (leftEmpty : ∀ v, G.input.leftMarks v = []) (rightEmpty : ∀ v, G.input.rightMarks v = [])
    (k : ℕ) : ∃ H : ResidueBoundaryGadget palette (fun _ : Fin 2 => false),
      ∀ c, H.tensor c = G.tensor c ^ (k + 1) := by
  classical
  obtain ⟨port, atLeft⟩ := exists_left_colours G.ports G.typed
  let embedding : Fin 2 ↪ Fin G.input.graph.val.leftVertices :=
    ⟨port, fun i j eq => G.ports.injective ((atLeft i).trans ((congrArg Sum.inl eq).trans (atLeft j).symm))⟩
  let L := {v : Fin G.input.graph.val.leftVertices // v ∉ Set.range embedding}
  let split : Fin 2 ⊕ L ≃ Fin G.input.graph.val.leftVertices :=
    ((Equiv.ofInjective embedding embedding.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (fun v => v ∈ Set.range embedding))
  let left := split.symm
  have portsEq (i : Fin 2) : G.ports i = Sum.inl (left.symm (.inl i)) := atLeft i
  have order : G.input.graph.HasOrderedBoundary (LeftOpenGraph.codePorts G.input.graph.val left) := by
    have same : LeftOpenGraph.codePorts G.input.graph.val left = G.ports :=
      Function.Embedding.ext (fun i => (portsEq i).symm)
    rw [same]
    exact G.ordered
  let graph := G.input.graph
  let shape := LeftOpenGraph.ofCode graph.val (Classical.choose graph.property) left
  obtain ⟨drawing⟩ := LeftOpenGraph.ofCode_exists_strip graph left order
  have neutral : shape.Neutral palette.leftOrder palette.rightOrder := by
    apply LeftOpenGraph.ofCode_neutral
    · intro v
      have off : Sum.inl (left.symm (.inr v)) ∉ Set.range G.ports := by
        rintro ⟨i, hi⟩
        rw [portsEq] at hi
        exact Sum.inl_ne_inr (split.injective (Sum.inl.inj hi))
      have law := G.legal.1 _ off
      simp only [leftEmpty, List.map_nil, List.sum_nil, Nat.zero_mod] at law
      exact Nat.dvd_of_mod_eq_zero law.symm
    · intro v
      have off : Sum.inr v ∉ Set.range G.ports := by
        rintro ⟨i, hi⟩
        rw [portsEq] at hi
        exact Sum.inl_ne_inr hi
      have law := G.legal.2 _ off
      simp only [rightEmpty, List.map_nil, List.sum_nil, Nat.zero_mod] at law
      exact Nat.dvd_of_mod_eq_zero law.symm
  obtain ⟨L', R', E', _, _, _, physical, ⟨out⟩, legal, value⟩ :=
    shape.exists_positive_power P palette.leftOrder palette.rightOrder drawing neutral k
  let H := physical.residueGadget palette out legal
  refine ⟨H, ?_⟩
  intro c
  by_cases typed : ∀ i, shoreSide (c i) = false
  · obtain ⟨a, read⟩ := exists_left_colours c typed
    have read_eq : c = fun i => Sum.inl (a i) := funext read
    rw [read_eq, physical.residueGadget_tensor palette out legal a, value,
      ← LeftOpenGraph.tensor_eq_value_ofCode G left portsEq leftEmpty rightEmpty a]
  · simp [ResidueBoundaryGadget.tensor, typed]

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
