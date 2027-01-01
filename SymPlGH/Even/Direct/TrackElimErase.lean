module

public import SymPlGH.Even.Direct.Cut.CutGraphRun
public import SymPlGH.Even.Direct.TrackElimTables

/-!
# The tracking elimination does not read the carried positions

Lemma 14.34 (the instrumented elimination). The tracked rotations, tensor
products, caps and fusions move the expressions, the prefixes, the keys and the variable offsets of the nodes without
reading their carried positions, and a cap reads a carried position only to carry it on (`readEntryKt`). So the
tracking elimination of the nodes with their carried positions erased is the tracking elimination with its carried
positions erased (`eliminateKt_eraseCarried`, `closeNodesKt_eraseCarried`); in particular its keys are those of the
elimination of the nodes without carried positions (`keys_closeNodesKt_eliminateKt`). On tables the runs of the
ports enter only the read entries of the caps, so without carried positions the elimination reads only the address of
the empty word, the addresses of the ribbons and the number of steps (`keys_closeNodesKtT_eliminateKtT`): the keys of
the elimination on the tables of a state are those of the elimination without carried positions on any tables with
these three fields.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (p : MacroState) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **A tracked node without its carried positions.** -/
def eraseCarried (x : NodeKt R) : NodeKt R := (x.1, x.2.1, x.2.2.1, [], x.2.2.2.2)

/-- Erasing carried entries commutes with iterated rotation. -/
theorem rotKKt_eraseCarried : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R),
    mapSnd eraseCarried (rotKKt e0 addr k x) = rotKKt e0 addr k (mapSnd eraseCarried x)
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKKt, rotKKt_eraseCarried k]
      rfl

/-- Erasing carried entries commutes with the tensor. -/
theorem eraseCarried_tensorKt (x y : NodeKt R) :
    eraseCarried (tensorKt x y) = tensorKt (eraseCarried x) (eraseCarried y) := by
  simp [eraseCarried, tensorKt]

/-- Iterated rotation of an erased pair is the erased rotation. -/
theorem rotKKt_pair_eraseCarried (k : ℕ) (a : List (ℕ × Bool)) (c : NodeKt R) :
    rotKKt e0 addr k (a, eraseCarried c) = ((rotKKt e0 addr k (a, c)).1, eraseCarried (rotKKt e0 addr k (a, c)).2) :=
  (rotKKt_eraseCarried e0 addr k (a, c)).symm

/-- Erasing carried entries commutes with closing. -/
theorem closeNodesKt_eraseCarried : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    eraseCarried (closeNodesKt e0 nodes) = closeNodesKt e0 (nodes.map (mapSnd eraseCarried))
  | [] => rfl
  | x :: rest => by
      rw [closeNodesKt, eraseCarried_tensorKt, closeNodesKt_eraseCarried rest]
      rfl

/-! ## On tables -/

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A cap on tables of a node without carried positions has no read entry. -/
theorem readEntryKtT_eraseCarried (tt : TrackTables) (p' : ℕ × Bool) (x : NodeKt R) (i : ℕ) :
    readEntryKtT tt p' (eraseCarried x) i = none := by
  unfold readEntryKtT eraseCarried
  dsimp only
  split_ifs <;> simp

variable {tt tt' : TrackTables} (he : tt'.e0 = tt.e0) (ha : tt'.addr = tt.addr)

include he ha in
/-- Erasing carried entries commutes with capping at the tables. -/
theorem eraseCarried_capNodeKtT (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) :
    eraseCarried (capNodeKtT tt p' row x) = capNodeKtT tt' p' row (eraseCarried x) := by
  have h : (tt'.runReads (p'.1, !p'.2)).filterMap (readEntryKtT tt' p' (eraseCarried x)) = [] :=
    List.filterMap_eq_nil_iff.mpr fun i _ => readEntryKtT_eraseCarried tt' p' x i
  have hA : tt'.addrOf = tt.addrOf := by
    unfold TrackTables.addrOf
    rw [ha]
  unfold capNodeKtT
  rw [h, he, hA]
  rfl

include he ha in
/-- Erasing carried entries commutes with fusion at the tables. -/
theorem fuseNodesKtT_eraseCarried (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) :
    mapSnd eraseCarried (fuseNodesKtT tt e b x y) =
      fuseNodesKtT tt' e b (mapSnd eraseCarried x) (mapSnd eraseCarried y) := by
  have hA : tt'.addrOf = tt.addrOf := by
    unfold TrackTables.addrOf
    rw [ha]
  simp only [fuseNodesKtT, mapSnd, he, hA]
  rw [rotKKt_pair_eraseCarried, rotKKt_pair_eraseCarried, ← eraseCarried_tensorKt, rotKKt_pair_eraseCarried,
    ← eraseCarried_capNodeKtT he ha]

include he ha in
/-- Erasing carried entries commutes with capping a loop at the tables. -/
theorem capLoopKtT_eraseCarried (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) :
    mapSnd eraseCarried (capLoopKtT tt e b x) = capLoopKtT tt' e b (mapSnd eraseCarried x) := by
  have hA : tt'.addrOf = tt.addrOf := by
    unfold TrackTables.addrOf
    rw [ha]
  simp only [capLoopKtT, mapSnd, he, hA]
  rw [rotKKt_pair_eraseCarried, ← eraseCarried_capNodeKtT he ha]

include he ha in
/-- Erasing carried entries commutes with an elimination step at the tables. -/
theorem elimStepKtT_eraseCarried (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (elimStepKtT tt nodes).map (mapSnd eraseCarried) = elimStepKtT tt' (nodes.map (mapSnd eraseCarried)) := by
  unfold elimStepKtT
  rw [fuseSplit_mapSnd, capSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · rfl
    · simp only [Option.map_some, Option.map_none, List.map_cons]
      rw [capLoopKtT_eraseCarried he ha]
  · simp only [Option.map_some, List.map_cons]
    rw [fuseNodesKtT_eraseCarried he ha]

include he ha in
/-- Erasing carried entries commutes with the elimination at the tables. -/
theorem eliminateKtTN_eraseCarried : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)),
    (eliminateKtTN tt k nodes).map (mapSnd eraseCarried) = eliminateKtTN tt' k (nodes.map (mapSnd eraseCarried))
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [eliminateKtTN, eliminateKtTN, eliminateKtTN_eraseCarried k, elimStepKtT_eraseCarried he ha]

end Tables

end CutGraph

end SymPlGH.Record.Direct
