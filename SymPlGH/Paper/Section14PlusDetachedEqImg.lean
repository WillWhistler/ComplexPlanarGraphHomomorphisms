module

public import SymPlGH.Paper.Section14PlusDetachedLetterImg

/-!
# The letters of a subtree of a detached tree under a path, and the counters (Section 14.10, Lemma 14.47)

The letters of the expansion of a subtree at the disc of the subtree (`detTreeImg`) are read at the path `pre` of the
disc of the subtree: under a longer path `pre ++ pre'` they are those under `pre'` with `pre` put in front
(`detTreeImg_pre`). The counter of the local tensors after a subtree is the same for its expansion and its disc
(`treeMap_detTree_snd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A letter of the term of the disc with the path `pre` put in front. -/
def dimgPre (pre : List Step) (d : DImg) : DImg := (pre ++ d.1, d.2)

theorem crossBlockImg_pre (s : Bool) (rs : List (ℕ × Bool)) (pre pre' : List Step) (after : Bool) (u : ℕ) :
    crossBlockImg Cat ws s rs (pre ++ pre') after u = (crossBlockImg Cat ws s rs pre' after u).map (dimgPre pre) := by
  unfold crossBlockImg
  split_ifs <;> simp [dimgPre, List.append_assoc]

theorem detCrossImg_pre (s : Bool) (Y : ℕ × Bool) (rs : List (ℕ × Bool)) (pre pre' : List Step) (o nc : ℕ)
    (inner inner' : ℕ × ℕ → Option DImg) (hin : ∀ x, inner x = (inner' x).map (dimgPre pre)) (x : ℕ × ℕ) :
    detCrossImg Cat ws s Y rs (pre ++ pre') o nc inner x =
      (detCrossImg Cat ws s Y rs pre' o nc inner' x).map (dimgPre pre) := by
  unfold detCrossImg
  simp only [crossBlockImg_pre]
  split_ifs <;> simp [hin]

variable (tl leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem detReadImg_pre (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j o : ℕ) (G : List ℕ) (pre pre' : List Step) (x : ℕ × ℕ),
      detReadImg Cat ws tl i s k d p j o G (pre ++ pre') x =
        (detReadImg Cat ws tl i s k d p j o G pre' x).map (dimgPre pre)
  | 0, p, j, o, G, pre, pre', x => by
      unfold detReadImg
      split
      · split_ifs <;> simp [dimgPre, List.append_assoc]
      · rfl
  | d + 1, p, j, o, G, pre, pre', x => by
      unfold detReadImg
      split
      · dsimp only
        rw [List.append_assoc]
        exact detCrossImg_pre Cat ws s _ _ pre pre' o _ _ _
          (fun x => detReadImg_pre i s k d _ j (o + 16) _ pre _ x) x
      · rfl

mutual
theorem detTreeImg_pre (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j o : ℕ) (G : List ℕ) (pre pre' : List Step) (x : ℕ × ℕ),
      detTreeImg Cat ws tl i s t j o G (pre ++ pre') x = (detTreeImg Cat ws tl i s t j o G pre' x).map (dimgPre pre)
  | .equality cs, j, o, G, pre, pre', x => by
      simp only [detTreeImg]
      exact detForestImg_pre i s cs j o G pre pre' x
  | .crossing _ p inv c, j, o, G, pre, pre', x => by
      simp only [detTreeImg]
      rw [List.append_assoc]
      exact detCrossImg_pre Cat ws s _ _ pre pre' o _ _ _
        (fun x => detTreeImg_pre i s c j (o + 16) _ pre _ x) x
  | .readout _ k p d, j, o, G, pre, pre', x => by
      simp only [detTreeImg]
      exact detReadImg_pre Cat ws tl i s k d p j o G pre pre' x
  | .corner _, _, _, _, _, _, _ => by simp [detTreeImg]

theorem detForestImg_pre (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j o : ℕ) (G : List ℕ) (pre pre' : List Step) (x : ℕ × ℕ),
      detForestImg Cat ws tl i s cs j o G (pre ++ pre') x =
        (detForestImg Cat ws tl i s cs j o G pre' x).map (dimgPre pre)
  | .nil, _, _, _, _, _, _ => by simp [detForestImg]
  | .cons t .nil, j, o, G, pre, pre', x => by
      simp only [detForestImg]
      exact detTreeImg_pre i s t j o G pre pre' x
  | .cons t (.cons t' rest), j, o, G, pre, pre', x => by
      simp only [detForestImg]
      split_ifs
      · simp [dimgPre, List.append_assoc]
      · rw [List.append_assoc]; exact detForestImg_pre i s (.cons t' rest) _ _ G pre _ x
      · rw [List.append_assoc]; exact detTreeImg_pre i s t _ _ _ pre _ x
end

mutual
/-- **The counter after a subtree is the same for its expansion and its disc.** -/
theorem treeMap_detTree_snd (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) {a : CExpr P.R.signature} {b : Disc Letter (Piece P)} {n m : ℕ},
      Cat.treeMap ws tl i s t j = some (a, n) → detTree Cat ws leg i s t j G = some (b, m) → n = m
  | .equality cs, j, G, _, _, _, _, h1, h2 => by
      simp only [PlusCatalogue.treeMap, detTree] at h1 h2
      exact forestMap_detForest_snd i s cs j G h1 h2
  | .crossing _ p inv c, j, G, _, _, _, _, h1, h2 => by
      simp only [PlusCatalogue.treeMap, detTree, Option.map_eq_some_iff] at h1 h2
      obtain ⟨cj, h1, hc⟩ := h1
      obtain ⟨dc, h2, hd⟩ := h2
      cases hc; cases hd
      exact treeMap_detTree_snd i s c j _ h1 h2
  | .readout _ k p d, j, G, _, _, _, _, h1, h2 => by
      simp only [PlusCatalogue.treeMap, detTree, Option.map_eq_some_iff] at h1 h2
      obtain ⟨e, -, he⟩ := h1
      obtain ⟨D, -, hD⟩ := h2
      cases he; cases hD
      rfl
  | .corner _, _, _, _, _, _, _, h1, _ => by simp [PlusCatalogue.treeMap] at h1

theorem forestMap_detForest_snd (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) {a : CExpr P.R.signature} {b : Disc Letter (Piece P)} {n m : ℕ},
      Cat.forestMap ws tl i s cs j = some (a, n) → detForest Cat ws leg i s cs j G = some (b, m) → n = m
  | .nil, _, _, _, _, _, _, h1, _ => by simp [PlusCatalogue.forestMap] at h1
  | .cons t .nil, j, G, _, _, _, _, h1, h2 => by
      simp only [PlusCatalogue.forestMap, detForest] at h1 h2
      exact treeMap_detTree_snd i s t j G h1 h2
  | .cons t (.cons t' rest), j, G, _, _, _, _, h1, h2 => by
      simp only [PlusCatalogue.forestMap, detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1 h2
      obtain ⟨_, -, tj, htj, rj, hrj, hE⟩ := h1
      obtain ⟨_, -, dt, hdt, dr, hdr, hD⟩ := h2
      cases hE; cases hD
      have h := treeMap_detTree_snd i s t (j + 1) _ htj hdt
      rw [h] at hrj
      exact forestMap_detForest_snd i s (.cons t' rest) dt.2 G hrj hdr
end

end SymPlGH.Paper.Section14Composite
