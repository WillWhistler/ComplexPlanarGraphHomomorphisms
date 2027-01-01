module

public import SymPlGH.Even.Direct.Cut.CutGraphInputsRead

/-!
# The oracle values and the inputs of a starting node read the values

See Lemma 14.34.

An oracle value of the starting node of a vertex, read at the frames of the node placed after the frame base of the
vertex, selects the letters its word node origin reads (`turns_nodeAt`); an input of a transport selects the source
letters of the transport (`inputs_nodeAt`): the values are read key by key, and the keys of the word nodes of a recipe
are distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- Every member of the left list of a pointwise relation is related to a member of the right list. -/
theorem exists_of_forall₂ {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, Rel a b
  | [], [], .nil, _, h => absurd h List.not_mem_nil
  | _ :: _, b :: _, .cons hab t, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨b, List.mem_cons_self, hab⟩
      · obtain ⟨b', hb', hr⟩ := exists_of_forall₂ t a h
        exact ⟨b', List.mem_cons_of_mem _ hb', hr⟩

section Node

variable {L : ExactFieldPresentation} {R : RecordDatum L} (Dd : ReplayDeco) (p : MacroState)
  {G : Type} [Group G] (leaf : ℕ → G)
  (w : CEnd → CutValG G) (leaf' fr' : ℕ → G)

/-- **An oracle value reads the items of its key**, the keys distinct. -/
theorem read_of_forall₂ {A : List (ℕ × DecoSel R AccTerm)} {B : List (ℕ × List (ReadItem R))}
    (h : List.Forall₂ (TurnRead Dd p leaf w leaf' fr') A B) (hnd : (A.map Prod.fst).Nodup) :
    ∀ t ∈ A, ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv (t.2.map (AccTerm.eval leaf' fr')) =
      ((B.lookup t.1).getD []).flatMap (readSlot leaf w) := by
  intro t ht dv
  obtain ⟨b, hb, hk, hD⟩ := exists_of_forall₂ h t ht
  have hkeys : A.map Prod.fst = B.map Prod.fst := map_eq_of_forall₂ _ _ (fun _ _ hab => hab.1) h
  have hndB : (B.map Prod.fst).Nodup := hkeys ▸ hnd
  have hb' : (t.1, b.2) ∈ B := by rw [hk]; exact hb
  rw [lookup_of_mem_nodup hndB hb', Option.getD_some]
  exact hD dv

end Node

section Fields

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (w : CEnd → CutValG G)

/-- **The oracle values of a starting node read the items of their word node origins** at the frames of the node. -/
theorem turns_nodeAt {i : ℕ} (Z : ℕ → G)
    (hA : ∀ t ∈ decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p i), ∀ dv : ℕ → G,
      DecoSel.slots (Dd.prog p) dv
        (t.2.map (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
          (fun f => Z (f + frameBase NT Dd p i)))) =
        (originRead X NT Dd hpos transportLabel coreOf rail p (.word i t.1)).flatMap (readSlot leaf w)) :
    List.Forall₂ (fun (tW : ℕ × DecoSel R AccTerm) (tK : ℕ × KeyOrigin) => tW.1 = tK.1 ∧
        ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv
          (tW.2.map (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z)) =
          (originRead X NT Dd hpos transportLabel coreOf rail p
            (tK.2.shift (varOffset X NT T Dd hpos transportLabel coreOf rail p i))).flatMap (readSlot leaf w))
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.1.2.2.1
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2.2.2.1 := by
  simp only [nodeAt, wNodeOf, kNodeOf]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun t ht => ⟨rfl, fun dv => ?_⟩
  rw [decoSel_map_map]
  have e : (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z ∘
      AccTerm.shiftFrame (frameBase NT Dd p i)) =
      AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
        (fun f => Z (f + frameBase NT Dd p i)) := by
    funext c
    exact AccTerm.eval_shiftFrame _ _ _ c
  rw [e, hA t ht dv]
  rfl

/-- **The inputs of a starting node select the source letters of their transports** at the frames of the node. -/
theorem inputs_nodeAt {i : ℕ} (Z : ℕ → G)
    (hA : ∀ t ∈ decoInputsOf NT Dd transportLabel p (vertexAt p i), ∀ dv : ℕ → G,
      DecoSel.slots (Dd.prog p) dv
        (t.2.map (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
          (fun f => Z (f + frameBase NT Dd p i)))) =
        (inputItems NT Dd transportLabel p i t.1).flatMap (readSlot leaf w)) :
    ∀ tI ∈ (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.1.2.2.1,
      ∀ tK ∈ (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2.2.2.1, tI.1 = tK.1 → ∀ u k,
        tK.2 = .word u k → inputOrigin NT Dd transportLabel p (.word u k) = true → ∀ dv : ℕ → G,
          DecoSel.slots (Dd.prog p) dv
            (tI.2.map (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z)) =
            (inputItems NT Dd transportLabel p u k).flatMap (readSlot leaf w) := by
  intro tI htI tK htK hkey u k hw _ dv
  simp only [nodeAt, wNodeOf, kNodeOf, List.mem_map] at htI htK
  obtain ⟨t0, ht0, rfl⟩ := htI
  obtain ⟨t1, -, rfl⟩ := htK
  simp only [KeyOrigin.word.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  simp only at hkey
  rw [decoSel_map_map]
  have e : (AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z ∘
      AccTerm.shiftFrame (frameBase NT Dd p i)) =
      AccTerm.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
        (fun f => Z (f + frameBase NT Dd p i)) := by
    funext c
    exact AccTerm.eval_shiftFrame _ _ _ c
  rw [e, hA t0 ht0 dv, hkey]

end Fields

end CutGraph

end SymPlGH.Record.Direct
