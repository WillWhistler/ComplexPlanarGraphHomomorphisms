module

public import SymPlGH.Paper.Section14RecordProgramOpsListFold
public import SymPlGH.Paper.Section14RecordMoveM2Word

/-!
# The keys, items, pieces and corner names of a tree by machines (proof of Lemma 14.23)

The keys (`RTree.keys`), the items (`RTree.ritems`), the pieces of the contour (`RTree.pieces`) and the names of
the corner leaves (`RTree.cornerNames`) of a tree are lists read off it (`ListRules`); their machines are `keysProgram`,
`ritemsP`, `piecesP` and `cornerNamesP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run notP notP_run)

/-- The bits of a number at most `M`. -/
theorem nb_le_size {x M : ℕ} (h : x ≤ M) : NB.size x ≤ Nat.size M := by
  rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size h

section Fields

/-- The key of a crossing. -/
abbrev cKey : Program (ℕ × ℕ × Bool) ℕ (prodBitEncoding NB (prodBitEncoding NB BB)) NB := projectFirst NB _
/-- The node of a crossing. -/
abbrev cNode : Program (ℕ × ℕ × Bool) ℕ (prodBitEncoding NB (prodBitEncoding NB BB)) NB :=
  (projectFirst NB BB).comp (projectSecond NB _)
/-- The passage of a crossing. -/
abbrev cInv : Program (ℕ × ℕ × Bool) Bool (prodBitEncoding NB (prodBitEncoding NB BB)) BB :=
  (projectSecond NB BB).comp (projectSecond NB _)
/-- The key of a readout leaf. -/
abbrev rKey : Program (ℕ × ℕ × ℕ × ℕ) ℕ (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) NB :=
  projectFirst NB _
/-- The node of a readout leaf. -/
abbrev rNode : Program (ℕ × ℕ × ℕ × ℕ) ℕ (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond NB _))

end Fields

/-! ## Keys -/

/-- The rules of the keys of a tree. -/
def keysRules : ListRules ℕ NB where
  pre := singleProgram cKey
  suf := constant _ _ []
  readout := singleProgram rKey
  corner := constant _ _ []
  cX := 1
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f h1 _ x hx => by simp at hx; subst hx; have := nb_le_size h1; omega
  suf_size := fun M f _ _ x hx => by simp at hx
  readout_size := fun M f h1 _ _ _ x hx => by simp at hx; subst hx; have := nb_le_size h1; omega
  corner_size := fun M c _ x hx => by simp at hx

mutual
theorem keysRules_tree : ∀ t : RTree, keysRules.ltree t = t.keys
  | .equality cs => by rw [ListRules.ltree, keysRules_forest cs]; rfl
  | .crossing key p inv c => by rw [ListRules.ltree, keysRules_tree c]; simp [RTree.keys, keysRules]
  | .readout key k p d => by simp [ListRules.ltree, RTree.keys, keysRules]
  | .corner c => by simp [ListRules.ltree, RTree.keys, keysRules]

theorem keysRules_forest : ∀ cs : RForest, keysRules.lforest cs = cs.keys
  | .nil => rfl
  | .cons t rest => by rw [ListRules.lforest, keysRules_tree t, keysRules_forest rest]; rfl
end

/-- **The machine of the keys of a tree.** -/
def keysProgram : Program RTree (List ℕ) rtreeBits LNB := keysRules.ltreeP

theorem keysProgram_run (t : RTree) : keysProgram.run t = t.keys := by rw [keysProgram, ListRules.ltreeP_run, keysRules_tree]

/-! ## Items -/

/-- An item from programs of its parts. -/
def ritemQ {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB) (s : Option Bool) (p : Program I ℕ eI NB) :
    Program I RItem eI ritemBits := ritemP k (constant _ _ s) p

theorem ritem_size_le (key node M : ℕ) (s : Option Bool) (h1 : key ≤ M) (h2 : node ≤ M) :
    ritemBits.size ⟨key, s, node⟩ ≤ 8 * (Nat.size M + 1) := by
  have e : ritemBits.size ⟨key, s, node⟩ =
      (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)).size (key, s, node) := rfl
  rw [e, prodBitEncoding_size, prodBitEncoding_size]
  have a := nb_le_size h1
  have b := nb_le_size h2
  have c : (optionBitEncoding BB).size s ≤ 2 := by
    cases s <;> simp [boolBitEncoding_size]
  simp only at a b c ⊢
  omega

/-- The rules of the items of a tree. -/
def ritemsRules : ListRules RItem ritemBits where
  pre := singleProgram (ritemQ cKey (some false) cNode)
  suf := singleProgram (ritemQ cKey (some true) cNode)
  readout := singleProgram (ritemQ rKey none rNode)
  corner := constant _ _ []
  cX := 8
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f h1 h2 x hx => by simp [ritemQ] at hx; subst hx; exact ritem_size_le _ _ M _ h1 h2
  suf_size := fun M f h1 h2 x hx => by simp [ritemQ] at hx; subst hx; exact ritem_size_le _ _ M _ h1 h2
  readout_size := fun M f h1 _ h3 _ x hx => by simp [ritemQ] at hx; subst hx; exact ritem_size_le _ _ M _ h1 h3
  corner_size := fun M c _ x hx => by simp at hx

mutual
theorem ritemsRules_tree : ∀ t : RTree, ritemsRules.ltree t = t.ritems
  | .equality cs => by rw [ListRules.ltree, ritemsRules_forest cs]; rfl
  | .crossing key p inv c => by rw [ListRules.ltree, ritemsRules_tree c]; simp [RTree.ritems, ritemsRules, ritemQ]
  | .readout key k p d => by simp [ListRules.ltree, RTree.ritems, ritemsRules, ritemQ]
  | .corner c => by simp [ListRules.ltree, RTree.ritems, ritemsRules]

theorem ritemsRules_forest : ∀ cs : RForest, ritemsRules.lforest cs = cs.ritems
  | .nil => rfl
  | .cons t rest => by rw [ListRules.lforest, ritemsRules_tree t, ritemsRules_forest rest]; rfl
end

/-- **The machine of the items of a tree.** -/
def ritemsP : Program RTree (List RItem) rtreeBits (listBitEncoding ritemBits) := ritemsRules.ltreeP

theorem ritemsP_run (t : RTree) : ritemsP.run t = t.ritems := by
  rw [ritemsP, ListRules.ltreeP_run, ritemsRules_tree]

/-! ## Pieces -/

/-- The bits of a piece. -/
theorem piece_size_le (p M : ℕ) (b : Bool) (h : p ≤ M) :
    (prodBitEncoding NB BB).size (p, b) ≤ 3 * (Nat.size M + 1) := by
  rw [prodBitEncoding_size, boolBitEncoding_size]; have := nb_le_size h; simp only at this ⊢; omega

/-- The rules of the pieces of a tree. -/
def piecesRules : ListRules (ℕ × Bool) (prodBitEncoding NB BB) where
  pre := singleProgram (cNode.fanout (notP cInv))
  suf := singleProgram (cNode.fanout cInv)
  readout := singleProgram (rNode.fanout (constant _ BB false))
  corner := constant _ _ []
  cX := 3
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f _ h2 x hx => by simp at hx; subst hx; exact piece_size_le _ M _ h2
  suf_size := fun M f _ h2 x hx => by simp at hx; subst hx; exact piece_size_le _ M _ h2
  readout_size := fun M f _ _ h3 _ x hx => by simp at hx; subst hx; exact piece_size_le _ M _ h3
  corner_size := fun M c _ x hx => by simp at hx

mutual
theorem piecesRules_tree : ∀ t : RTree, piecesRules.ltree t = t.pieces
  | .equality cs => by rw [ListRules.ltree, piecesRules_forest cs]; rfl
  | .crossing key p inv c => by rw [ListRules.ltree, piecesRules_tree c]; simp [RTree.pieces, piecesRules]
  | .readout key k p d => by simp [ListRules.ltree, RTree.pieces, piecesRules]
  | .corner c => by simp [ListRules.ltree, RTree.pieces, piecesRules]

theorem piecesRules_forest : ∀ cs : RForest, piecesRules.lforest cs = cs.pieces
  | .nil => rfl
  | .cons t rest => by rw [ListRules.lforest, piecesRules_tree t, piecesRules_forest rest]; rfl
end

/-- **The machine of the pieces of a tree.** -/
def piecesP : Program RTree (List (ℕ × Bool)) rtreeBits (listBitEncoding (prodBitEncoding NB BB)) :=
  piecesRules.ltreeP

theorem piecesP_run (t : RTree) : piecesP.run t = t.pieces := by
  rw [piecesP, ListRules.ltreeP_run, piecesRules_tree]

/-! ## Corner names -/

/-- The rules of the names of the corner leaves of a tree. -/
def cornerNamesRules : ListRules ℕ NB where
  pre := constant _ _ []
  suf := constant _ _ []
  readout := constant _ _ []
  corner := singleProgram (Program.identity NB)
  cX := 1
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f _ _ x hx => by simp at hx
  suf_size := fun M f _ _ x hx => by simp at hx
  readout_size := fun M f _ _ _ _ x hx => by simp at hx
  corner_size := fun M c h x hx => by simp at hx; subst hx; have := nb_le_size h; omega

mutual
theorem cornerNamesRules_tree : ∀ t : RTree, cornerNamesRules.ltree t = t.cornerNames
  | .equality cs => by rw [ListRules.ltree, cornerNamesRules_forest cs]; rfl
  | .crossing key p inv c => by rw [ListRules.ltree, cornerNamesRules_tree c]; simp [RTree.cornerNames, cornerNamesRules]
  | .readout key k p d => by simp [ListRules.ltree, RTree.cornerNames, cornerNamesRules]
  | .corner c => by simp [ListRules.ltree, RTree.cornerNames, cornerNamesRules]

theorem cornerNamesRules_forest : ∀ cs : RForest, cornerNamesRules.lforest cs = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by rw [ListRules.lforest, cornerNamesRules_tree t, cornerNamesRules_forest rest]; rfl
end

/-- **The machine of the names of the corner leaves of a tree.** -/
def cornerNamesP : Program RTree (List ℕ) rtreeBits LNB := cornerNamesRules.ltreeP

theorem cornerNamesP_run (t : RTree) : cornerNamesP.run t = t.cornerNames := by
  rw [cornerNamesP, ListRules.ltreeP_run, cornerNamesRules_tree]

end SymPlGH.Paper.Section14Record
