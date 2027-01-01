module

public import SymPlGH.Paper.Section14PlusDetachedTree
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The variables of the disc of a detached tree (proof of Lemma 14.36, with Lemma 14.43)

The disc of a subtree of a detached tree has as many variables as its keys, and its counter of local tensors is that of
its keys (`detTree_keys`): the wraps by the strings crossing the branch have no variables (`plusVarCount_crossWraps`),
a listed readout has those of its local tensor, and an equality tensor of three legs adds those of its local tensor to
those of its further subtrees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)

/-- The variables of the term of a disc. -/
abbrev discVars (D : Disc Letter (Section14Composite.Piece P)) : ℕ :=
  plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) D))

theorem discVars_crossWrap (ps : List (ℕ × Bool)) (D : Disc Letter (Section14Composite.Piece P)) :
    discVars Cat ws (crossWrap Cat ws s ps D) = discVars Cat ws D := by
  simp [discVars, crossWrap, Disc.term, flatten, plusVarCount, chiTerm, Section14Composite.crossPiece, crossDualPiece, crossDualExpr,
    plusKinds, plusVarCount_idPorts, plusVarCount_cupPorts, plusVarCount_crossRight, plusVarCount_crossLeft]

theorem discVars_crossWraps (rs : List (ℕ × Bool)) (D : Disc Letter (Section14Composite.Piece P)) :
    discVars Cat ws (crossWraps Cat ws s rs D) = discVars Cat ws D := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [crossWraps, List.foldr_cons] at ih ⊢
    rw [discVars_crossWrap, ih]

theorem discVars_detRead (k : ℕ) : ∀ (dd p j : ℕ) (G : List ℕ) (D : Disc Letter (Section14Composite.Piece P)),
    detRead Cat ws leg i s k dd p j G = some D →
      discVars Cat ws D = (occKeys leg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))).length
  | 0, p, j, G, D, h => by
      simp only [detRead, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      have := plusVarCount_occAt Cat ws he
      simp [discVars, readDisc0, Disc.term, Body.term, flatten, plusVarCount, readCapPiece,
        Section14Composite.readPiece, plusVarCount_idPorts, plusVarCount_crossLeft, this]
  | dd + 1, p, j, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      rw [discVars_crossWraps]
      exact discVars_detRead k dd _ j _ D' hD'

mutual
/-- **The disc of a subtree has as many variables as its keys**, and the counter of its keys. -/
theorem detTree_keys : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Section14Composite.Piece P)) (j' : ℕ),
    detTree Cat ws leg i s t j G = some (D, j') →
      discVars Cat ws D = (treeKeys Cat leg i s t j).1.length ∧ j' = (treeKeys Cat leg i s t j).2
  | .equality cs, j, G, D, j', h => by
      rw [detTree] at h
      rw [treeKeys]
      exact detForest_keys cs j G D j' h
  | .crossing _ p inv c, j, G, D, j', h => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨dc, hdc, rfl, rfl⟩ := h
      rw [treeKeys, discVars_crossWraps]
      exact detTree_keys c j _ dc.1 dc.2 hdc
  | .readout _ k p dd, j, G, D, j', h => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨D', hD', rfl, rfl⟩ := h
      rw [treeKeys]
      exact ⟨discVars_detRead Cat ws leg i s k dd p j G D' hD', rfl⟩
  | .corner _, _, _, _, _, h => by simp [detTree] at h

/-- The same for the further subtrees of an equality tensor. -/
theorem detForest_keys : ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Section14Composite.Piece P))
    (j' : ℕ), detForest Cat ws leg i s cs j G = some (D, j') →
      discVars Cat ws D = (forestKeys Cat leg i s cs j).1.length ∧ j' = (forestKeys Cat leg i s cs j).2
  | .nil, _, _, _, _, h => by simp [detForest] at h
  | .cons t .nil, j, G, D, j', h => by
      rw [detForest] at h
      rw [forestKeys]
      exact detTree_keys t j G D j' h
  | .cons t (.cons t' rest), j, G, D, j', h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl, rfl⟩ := h
      obtain ⟨ht1, ht2⟩ := detTree_keys t (j + 1) _ tj.1 tj.2 htj
      obtain ⟨hr1, hr2⟩ := detForest_keys (.cons t' rest) tj.2 G rj.1 rj.2 hrj
      rw [ht2] at hr1 hr2
      have hd := plusVarCount_occAt Cat ws hdup
      have hk : forestKeys Cat leg i s (.cons t (.cons t' rest)) j =
          (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false] ++
            (forestKeys Cat leg i s (.cons t' rest) (treeKeys Cat leg i s t (j + 1)).2).1 ++
              (treeKeys Cat leg i s t (j + 1)).1,
            (forestKeys Cat leg i s (.cons t' rest) (treeKeys Cat leg i s t (j + 1)).2).2) := rfl
      rw [hk]
      refine ⟨?_, hr2⟩
      simp only [discVars, eqDisc, Disc.term, Body.term, flatten, plusVarCount, dupCupPiece, plusVarCount_idPorts,
        List.length_append] at hr1 ht1 ⊢
      rw [hd, hr1, ht1]
      omega
end

end SymPlGH.Paper.Section14Record
