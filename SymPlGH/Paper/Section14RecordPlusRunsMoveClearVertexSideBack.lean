module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexHub

/-!
# The letters of the items of the cleared tree, back on the old diagram (Theorem 14.10, Lemma 14.23)

Every item of the chains of the clearing has exactly one token in the contour of the cleared tree
(`Record.cvChunk`, `cvChunk_eq`). The letter `k` of the side of such an item goes back to the old letter of its atoms
at `k` (`backL`), renamed back to the tree of the vertex (`oldPos`): `Record.cvBackSide`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The key and the side of the item of a token. -/
def tokKs (tk : CTok × List PAtom) : Option (ℕ × Option Bool) :=
  match tk.1 with
  | .item it => some it.ks
  | _ => none

theorem find?_of_nodup {α β : Type} [DecidableEq β] (g : α → Option β) :
    ∀ (l : List α), (l.filterMap g).Nodup → ∀ (v : β) (a : α), a ∈ l → g a = some v →
      l.find? (fun y => decide (g y = some v)) = some a
  | [], _, _, _, ha, _ => absurd ha (by simp)
  | y :: l, hnd, v, a, ha, hg => by
    by_cases hy : g y = some v
    · rw [List.find?_cons_of_pos (by simpa using hy)]
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rw [List.filterMap_cons, hy] at hnd
        exfalso
        exact (List.nodup_cons.mp hnd).1 (List.mem_filterMap.mpr ⟨a, ha', hg⟩)
    · rw [List.find?_cons_of_neg (by simpa using hy)]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd hg hy
      · rw [List.filterMap_cons] at hnd
        split at hnd
        · exact find?_of_nodup g l hnd v a ha' hg
        · exact find?_of_nodup g l (List.nodup_cons.mp hnd).2 v a ha' hg

/-- **The atoms of the item with the key `κ` and the side `s` of the chains of the clearing.** -/
def Record.cvChunk (r : Record) (x κ : ℕ) (s : Option Bool) : Option (List PAtom) :=
  ((r.hubTok x).find? fun tk => decide (tokKs tk = some (κ, s))).map Prod.snd

/-- The side of the side code of a letter of the diagram. -/
def codeSide : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

/-- **An old letter on the diagram before the clearing**: the item renamed back to the tree of the vertex, its side
code, and the letter. -/
def oldPos (b : ℕ) (a : RItem × Bool × ℕ) : WPos := .side (a.1.unren b).key (a.1.unren b).sideCode a.2.2

/-- **The letter `k` of the side `c` of the item with key `κ`, back on the diagram before the clearing**: through the
atoms of its item when it is an item of the chains of the clearing, itself otherwise. -/
def Record.cvBackSide {Pd : PlusData} (Cat : PlusCatalogue Pd) (r : Record) (x : ℕ) (ws : WordProgram)
    (κ c k : ℕ) : WPos :=
  match r.cvChunk x κ (codeSide c) with
  | some A => match backL Cat ws A k with
    | some a => oldPos r.freshKey a
    | none => .side κ c k
  | none => .side κ c k

section Hub

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

theorem hubTok_ks : ((r.hubTok x).filterMap tokKs) = (ch.flatMap RTree.ritems).map RItem.ks := by
  have e₁ : (r.hubTok x).filterMap tokKs = ((r.hubTok x).map Prod.fst).filterMap
      (fun t => match t with | .item it => some it.ks | _ => none) := by
    rw [List.filterMap_map]; rfl
  rw [e₁, hubTok_fst hs hS hd, ← secItems_chainToks ch gp]
  unfold secItems
  induction chainToks ch gp with
  | nil => rfl
  | cons t T ih => cases t <;> simp [ih]

theorem hubTok_ks_nodup : ((r.hubTok x).filterMap tokKs).Nodup := by
  rw [hubTok_ks hs hS hd]
  exact flatMap_ritems_ks_nodup ch (chains_keys hs hS hd).1

/-- **The atoms of an item of the chains**: the item's own token. -/
theorem cvChunk_eq {it : RItem} {A : List PAtom} (h : (.item it, A) ∈ r.hubTok x) :
    r.cvChunk x it.key it.side = some A := by
  unfold Record.cvChunk
  rw [find?_of_nodup tokKs _ (hubTok_ks_nodup hs hS hd) (it.key, it.side) _ h rfl]
  rfl

end Hub

end SymPlGH.Paper.Section14Record
