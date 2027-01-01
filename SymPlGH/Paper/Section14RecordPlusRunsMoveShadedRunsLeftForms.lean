module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip

/-!
# The readings while the cups of the trees of the left side are placed (Lemma 14.40)

While the cups of the strings of the trees of the left side are placed one tree after the other, each crossing is
first read with its sides the other way round: the first face reads the side `false` of each new crossing
(`farCup`), the second face the side `true` (`nearCup`), and the crossings have the passage (`crossCup`). Exchanging
the sides of the new keys gives the readings and the trees of the record before the juxtaposition
(`farCup_flip`, `nearCup_flip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The far sides of the new crossings, read the other way round. -/
def farCup : List (Bool × RTree) → List ℕ → List (Option ℕ) → List RItem
  | [], _, _ => []
  | f :: fs, keys, nodes =>
    if f.1 then farCup fs keys nodes
    else match nodes.headD none with
      | some p => farCup fs keys.tail nodes.tail ++ [⟨keys.headD 0, some false, p⟩]
      | none => farCup fs keys.tail nodes.tail

/-- The near sides of the new crossings, read the other way round, and the items of the shaded trees, re-labelled. -/
def nearCup (rl : RItem → RItem) : List (Bool × RTree) → List ℕ → List (Option ℕ) → List RItem
  | [], _, _ => []
  | f :: fs, keys, nodes =>
    if f.1 then f.2.ritems.map rl ++ nearCup rl fs keys nodes
    else match nodes.headD none with
      | some p => ⟨keys.headD 0, some true, p⟩ :: nearCup rl fs keys.tail nodes.tail
      | none => nearCup rl fs keys.tail nodes.tail

/-- The new crossings with the passage. -/
def crossCup : List (Bool × RTree) → List ℕ → List (Option ℕ) → List (ℕ × RTree)
  | [], _, _ => []
  | f :: fs, keys, nodes =>
    if f.1 then crossCup fs keys nodes
    else match nodes.headD none with
      | some p => (0, .crossing (keys.headD 0) p false (.equality .nil)) :: crossCup fs keys.tail nodes.tail
      | none => crossCup fs keys.tail nodes.tail

/-- The keys taken by the trees of the left side. -/
def leftTaken : List (Bool × RTree) → List ℕ → List ℕ
  | [], _ => []
  | f :: fs, keys => if f.1 then leftTaken fs keys else keys.headD 0 :: leftTaken fs keys.tail

theorem flipItem_of_mem {S : List ℕ} {κ p : ℕ} {b : Bool} (h : κ ∈ S) :
    flipItem S ⟨κ, some b, p⟩ = ⟨κ, some (!b), p⟩ := by
  simp [flipItem, h]

theorem flipItem_of_not_mem {S : List ℕ} {it : RItem} (h : it.key ∉ S) : flipItem S it = it := by
  simp [flipItem, h]

/-- **The far sides, exchanged**, are those of the record before the juxtaposition. -/
theorem farCup_flip {S : List ℕ} : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ κ ∈ leftTaken fs keys, κ ∈ S) →
    (farCup fs keys nodes).map (flipItem S) = sbStretchFar fs keys nodes
  | [], _, _, _ => rfl
  | f :: fs, keys, nodes, hS => by
    unfold farCup sbStretchFar
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte]
      exact farCup_flip fs keys nodes (by simpa [leftTaken, hf] using hS)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hS' : ∀ κ ∈ leftTaken fs keys.tail, κ ∈ S := fun κ hκ => hS κ (by simp [leftTaken, hf, hκ])
      have hk : keys.headD 0 ∈ S := hS _ (by simp [leftTaken, hf])
      cases nodes.headD none with
      | none => exact farCup_flip fs keys.tail nodes.tail hS'
      | some p =>
        rw [List.map_append, farCup_flip fs keys.tail nodes.tail hS', List.map_cons, List.map_nil,
          flipItem_of_mem hk]
        rfl

/-- **The near sides, exchanged**, with the items of the shaded trees, are those of the record before the
juxtaposition, re-labelled. -/
theorem nearCup_flip {S : List ℕ} (rl : RItem → RItem) (hrl : ∀ κ ∈ S, ∀ b p, rl ⟨κ, some b, p⟩ = ⟨κ, some b, p⟩) :
    ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ κ ∈ leftTaken fs keys, κ ∈ S) → (∀ f ∈ fs, f.1 = true → ∀ it ∈ f.2.ritems, (rl it).key ∉ S) →
    (nearCup rl fs keys nodes).map (flipItem S) = (sbStretchNear fs keys nodes).map rl
  | [], _, _, _, _ => rfl
  | f :: fs, keys, nodes, hS, hsh => by
    unfold nearCup sbStretchNear
    have hsh' : ∀ g ∈ fs, g.1 = true → ∀ it ∈ g.2.ritems, (rl it).key ∉ S :=
      fun g hg => hsh g (List.mem_cons_of_mem _ hg)
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte, List.map_append, List.map_map]
      rw [nearCup_flip rl hrl fs keys nodes (by simpa [leftTaken, hf] using hS) hsh']
      congr 1
      refine List.map_congr_left fun it hit => ?_
      exact flipItem_of_not_mem (hsh f List.mem_cons_self hf it hit)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hS' : ∀ κ ∈ leftTaken fs keys.tail, κ ∈ S := fun κ hκ => hS κ (by simp [leftTaken, hf, hκ])
      have hk : keys.headD 0 ∈ S := hS _ (by simp [leftTaken, hf])
      cases nodes.headD none with
      | none => exact nearCup_flip rl hrl fs keys.tail nodes.tail hS' hsh'
      | some p =>
        rw [List.map_cons, List.map_cons, nearCup_flip rl hrl fs keys.tail nodes.tail hS' hsh',
          flipItem_of_mem hk, hrl _ hk]
        rfl

end SymPlGH.Paper.Section14Record
