module

public import SymPlGH.Algorithm.Bands.FirstOccSum
public import SymPlGH.Even.Direct.DecoProgramDepth

/-!
# Word programs over identifiers as decorated word programs

See Lemma 14.34. A word program over identifiers is a decorated word program
(`SymPlGH.Algorithm.Bands.WProg.toDeco`): the identifier `c` is the letter with the entrance label `(c, 0)`, a reversal
the dual and an application a decoration. The labels of the expansion are the identifiers (`word_toDeco`), the lengths
agree (`len_toDeco`), and the prefixes, suffixes and subwords of the two programs correspond node for node
(`piece_toDeco`, `slice_toDeco`). Hence the depth of a node (`depthW`), the depth bound of a program (`DepthW`) and the
bounds of a cut (`length_slice_le`, `depthW_slice`) carry over.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH.Record.Direct

/-- **A node over identifiers as a decorated node**: the identifier `c` is the letter with the entrance label `(c, 0)`,
a reversal the dual, an application the decoration. -/
def WNode.toDeco : WNode → DecoNode
  | .nil => .empty
  | .unit c => .letter ((0, false), (c, 0))
  | .cat a b => .cat a b
  | .rev a => .dual a
  | .app f a => .deco f a

namespace WProg

/-- **A word program over identifiers as a decorated word program.** -/
def toDeco (wp : WProg) : DecoProgram := wp.map WNode.toDeco

/-- The decorated form of a word program has its length. -/
@[simp] theorem length_toDeco (wp : WProg) : (toDeco wp).length = wp.length := List.length_map _

/-- The node of the decorated form is the decorated node. -/
theorem node_toDeco (wp : WProg) (i : ℕ) : DecoProgram.node (toDeco wp) i = (node wp i).toDeco := by
  unfold DecoProgram.node node toDeco
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases wp[i]? <;> rfl

/-- Pushing a decorated node is pushing the node and taking the decorated form. -/
theorem push_toDeco (wp : WProg) (n : WNode) :
    DecoProgram.push (toDeco wp) n.toDeco = (toDeco (push wp n).1, (push wp n).2) := by
  simp [DecoProgram.push, push, toDeco]

/-- **The labels of the expansion are the identifiers.** -/
theorem word_toDeco (wp : WProg) (i : ℕ) :
    (DecoProgram.word (toDeco wp) i).map (fun t => t.2.1) = (ids wp i).map (fun c => (c, 0)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have hw : ∀ j, ((if j < i then DecoProgram.word (toDeco wp) j else []).map fun t => t.2.1) =
      (if j < i then ids wp j else []).map (fun c => (c, 0)) := by
    intro j
    by_cases hj : j < i
    · simp only [hj, ↓reduceIte]; exact ih j hj
    · simp only [hj, ↓reduceIte, List.map_nil]
  rw [DecoProgram.word_eq_node, node_toDeco]
  unfold ids
  rw [word_eq_node]
  cases node wp i with
  | nil => rfl
  | unit c => rfl
  | cat a b =>
      simp only [WNode.toDeco, DecoNode.read, WNode.read, List.map_append]
      rw [hw a, hw b]
      rfl
  | rev a =>
      simp only [WNode.toDeco, DecoNode.read, WNode.read, List.map_map]
      have hd : (fun t : DecoLetter => t.2.1) ∘ DecoLetter.dual = fun t => t.2.1 := by funext t; rfl
      rw [hd, List.map_reverse, hw a, List.map_reverse]
      rfl
  | app f a =>
      simp only [WNode.toDeco, DecoNode.read, WNode.read, List.map_map]
      have hd : (fun t : DecoLetter => t.2.1) ∘ DecoLetter.decorate f = fun t => t.2.1 := by funext t; rfl
      rw [hd, hw a]
      rfl

/-- **The lengths of the two programs agree.** -/
theorem len_toDeco (wp : WProg) (i : ℕ) : DecoProgram.len (toDeco wp) i = wlen wp i := by
  unfold DecoProgram.len
  rw [← List.length_map (f := fun t => t.2.1), word_toDeco, List.length_map]
  exact length_word _ _ wp i

/-- **The prefixes and suffixes of the two programs correspond node for node.** -/
theorem piece_toDeco (wp : WProg) : ∀ (i k : ℕ) (front : Bool),
    DecoProgram.piece (toDeco wp) i k front = (toDeco (piece wp i k front).1, (piece wp i k front).2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  rw [DecoProgram.piece, piece]
  simp only [len_toDeco, node_toDeco]
  cases hn : node wp i with
  | nil => simp only [WNode.toDeco]; split_ifs <;> first | rfl | exact push_toDeco wp .nil
  | unit c => simp only [WNode.toDeco]; split_ifs <;> first | rfl | exact push_toDeco wp .nil
  | cat l r =>
      simp only [WNode.toDeco]
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          split_ifs
          all_goals first
            | rfl
            | exact push_toDeco wp .nil
            | exact ih l hl _ _
            | exact ih r hr _ _
            | (rw [ih r hr]; exact push_toDeco _ (.cat l _))
            | (rw [ih l hl]; exact push_toDeco _ (.cat _ r))
        · simp only [hl, hr, ↓reduceDIte]
          split_ifs <;> first | rfl | exact push_toDeco wp .nil | exact ih l hl _ _
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          split_ifs <;> first | rfl | exact push_toDeco wp .nil | exact ih r hr _ _
        · simp only [hl, hr, ↓reduceDIte]
          split_ifs <;> first | rfl | exact push_toDeco wp .nil
  | rev j =>
      simp only [WNode.toDeco]
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        split_ifs <;> first | rfl | exact push_toDeco wp .nil | (rw [ih j hj]; exact push_toDeco _ (.rev _))
      · simp only [hj, ↓reduceDIte]
        split_ifs <;> first | rfl | exact push_toDeco wp .nil
  | app f j =>
      simp only [WNode.toDeco]
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        split_ifs <;> first | rfl | exact push_toDeco wp .nil | (rw [ih j hj]; exact push_toDeco _ (.app f _))
      · simp only [hj, ↓reduceDIte]
        split_ifs <;> first | rfl | exact push_toDeco wp .nil

/-- **The subwords of the two programs correspond node for node.** -/
theorem slice_toDeco (wp : WProg) (i s l : ℕ) :
    DecoProgram.piece (DecoProgram.piece (toDeco wp) i s false).1 (DecoProgram.piece (toDeco wp) i s false).2 l true =
      (toDeco (slice wp i s l).1, (slice wp i s l).2) := by
  rw [piece_toDeco, piece_toDeco]
  rfl

/-! ## Depths -/

/-- **The depth of a node**: that of the decorated program. -/
def depthW (wp : WProg) (i : ℕ) : ℕ := DecoProgram.depth (toDeco wp) i

/-- **The depths of a program are at most `D`.** -/
def DepthW (wp : WProg) (D : ℕ) : Prop := DecoProgram.DepthLE (toDeco wp) D

/-- A depth bound holds for every larger bound. -/
theorem DepthW.mono {wp : WProg} {D D' : ℕ} (h : DepthW wp D) (hD : D ≤ D') : DepthW wp D' :=
  DecoProgram.DepthLE.mono h hD

/-- A pushed node within the bound keeps the bound. -/
theorem DepthW.push {wp : WProg} {D : ℕ} (h : DepthW wp D) (n : WNode) (hn : depthW (push wp n).1 wp.length ≤ D) :
    DepthW (push wp n).1 D := by
  have := DecoProgram.depthLE_push_of h n.toDeco (by
    rw [push_toDeco]
    simpa [depthW] using hn)
  rw [push_toDeco] at this
  exact this

end WProg

end SymPlGH.Algorithm.Bands
