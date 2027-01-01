module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsDet
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapSides

/-!
# The occurrences of the box at paired places of its target are chained (Lemma 14.40, (R3); Lemma 14.22)

The joins of the box of a closed tree applied to its base vector, regrouped along the contour and with its cups, carry
the occurrences on every set of letters outside the runs with ends (`goodOn_boxApply`, `goodOn_boxCups`), when the
ports of the items of the tree and of the regrouping carry the occurrences both ways. In the box, which is a tangle,
two occurrences standing at places of its target that it pairs, letter by letter, are then chained
(`pair_box_blocks`): the occurrence at the partner place is the one of the leaf there, as two occurrences of a leaf
with one port at the same first letter are one (`block_eq_of_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **Two occurrences at a leaf with one port at the same first letter are one.** -/
theorem block_eq_of_letter {c d : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} {w : ℕ × Bool}
    (hQ : 0 < Cat.qLen ws Q) (hd : (B.leaf, d) ∈ leavesFrom c o) (hp : leafPorts (Cat.plusProgram ws) d = [(0, w)])
    (hB : OccAtO Cat ws c o Q B) (hB' : OccAtO Cat ws c o Q B')
    (h : blockLetter (Cat.plusProgram ws) Q B 0 = blockLetter (Cat.plusProgram ws) Q B' 0) : B = B' := by
  have hl : B'.leaf = B.leaf := by have := congrArg Prod.fst h; simpa [blockLetter] using this.symm
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := hB
  obtain ⟨e', he', h1', bp', hbp', h2', hk'⟩ := hB'
  have ee : e = (B.leaf, d) := leaf_unique_of he hd h1
  have ee' : e' = (B.leaf, d) := leaf_unique_of he' hd (by rw [h1', hl])
  subst ee ee'
  rw [hp, List.mem_singleton] at hbp hbp'
  subst hbp hbp'
  simp only at h2 h2' hk hk'
  have hpos : Cat.occPos ws Q (B.off, B.rev) 0 = Cat.occPos ws Q (B'.off, B'.rev) 0 := by
    have := congrArg Prod.snd h
    simp only [blockLetter, ← h2, ← h2', Nat.zero_add] at this
    simpa [PlusCatalogue.occPos] using this
  have hkd := portOccs_eq_of_occPos (ws := Cat.plusProgram ws) hQ hk hk' (by
    simpa [PlusCatalogue.occPos, PlusCatalogue.qLen, occPos] using hpos)
  obtain ⟨b1, b2, b3, b4⟩ := B
  obtain ⟨b1', b2', b3', b4'⟩ := B'
  simp only [Prod.mk.injEq] at hkd
  simp only at hl h2 h2'
  rw [hl, ← h2, ← h2', hkd.1, hkd.2]

/-- **The occurrence of a target read by runs of leaves at a place is determined by its first letter there.** -/
theorem tgt_block_unique {e : CExpr P.R.signature} {W : List (ℕ × Bool)} (h : TgtRunsAt Cat ws e W) {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) {B B' : OccBlock} (hB : OccAtO Cat ws e 0 Q B) (hB' : OccAtO Cat ws e 0 Q B') {j : ℕ}
    (hx : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q B 0))
    (hx' : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q B' 0)) : B = B' := by
  obtain ⟨Rs, ht, -, hl⟩ := h
  rw [ht] at hx hx'
  obtain ⟨i, R, hR, m, hm, -⟩ := getElem?_flatMap_some (Cat.runLetters ws) Rs j _ hx
  obtain ⟨d, hd, hp⟩ := hl R (List.mem_of_getElem? hR)
  have hleaf : B.leaf = R.1 := by rw [← runLetters_fst R hm]; rfl
  rw [← hleaf] at hd
  rw [hx] at hx'
  exact block_eq_of_letter hQ hd hp hB hB' (Option.some.inj hx')

/-! ## The joins of the box -/

theorem EndFree.cupChainE {S : ℕ × ℕ → Prop} {l : List (ℕ × ℕ)} {a b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l a b) (h : EndFree Cat ws b.1 0 S) : EndFree Cat ws a.1 0 S := by
  induction hc with
  | nil => exact h
  | cons _ _ ih => exact (ih h).comp_left

/-- **The joins of a chain of placed cups carry the occurrences on `S`**, when those of the start do and its target is
read by runs of leaves. -/
theorem goodOn_cupChainE {Q : ℕ} {S : ℕ × ℕ → Prop} {l : List (ℕ × ℕ)} {a b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l a b) (hG : GoodOn Cat ws a.1 0 Q S) (hR : TgtRunsAt Cat ws a.1 (Cat.ports ws a.2)) :
    GoodOn Cat ws b.1 0 Q S := by
  induction hc with
  | nil => exact hG
  | @cons x t c₁ c₂ k q l b hs _ ih =>
    have ht : t = c₁ ++ c₂ := splitItems_append (ws := ws) k t c₁ c₂ hs
    set A := Cat.ports ws c₁
    set B := Cat.ports ws c₂
    set y : ℕ × Bool := (Cat.flatAddr ws q, false)
    have hports : Cat.ports ws t = A ++ B := by rw [ht]; simp [A, B, PlusCatalogue.ports]
    have e : Cat.ports ws (c₁ ++ [Item.node q false, Item.node q true] ++ c₂) = A ++ y :: dualP y :: B := by
      simp [A, B, y, PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
    refine ih ?_ (by show TgtRunsAt Cat ws _ _; rw [e]; exact tgtRunsAt_cupStep (Cat := Cat) (ws := ws) x A y B)
    obtain ⟨Rs, htg, hp, hl⟩ := hR
    rw [hports] at hp
    have hA : SideTied Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q (tgtL (Cat.plusProgram ws) x 0) (A ++ B) := by
      have h := sideTied_runLeafs (Cat := Cat) (ws := ws) (c := x) (o := 0) (Q := Q) Rs hl
      rw [← htg, hp] at h
      exact h.comp_left' fun z hz => (tgtL_lt Cat ws x hz).2
    have hB : SideTied Cat ws (.comp x (Cat.cupStepM ws A y B)) 0 Q
        (srcLs (Cat.plusProgram ws) (Cat.cupStepM ws A y B) (0 + leafCount x)) (A ++ B) := by
      have h := sideTied_runLeafs (Cat := Cat) (ws := ws) (c := .comp x (Cat.cupStepM ws A y B)) (o := 0) (Q := Q)
        (idRuns A (leafCount x) ++ idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1)) (fun R hR' => by
          rcases List.mem_append.mp hR' with h | h
          · exact RunLeaf.comp_right (RunLeaf.tensor_left (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ h))
          · exact RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_right (by
              rw [Nat.zero_add]; simpa [leafCount, Nat.add_assoc] using runLeaf_idRuns Cat ws _ _ h))))
      rw [List.map_append, idRuns_ports, idRuns_ports] at h
      rw [Nat.zero_add, srcLs_cupStep_runs]; exact h
    have hGc : GoodE Cat ws (Cat.cupStepM ws A y B) (0 + leafCount x) Q :=
      (goodE_idPorts' A _ Q).tensor ((goodE_cup y _ Q).tensor (goodE_idPorts' B _ Q))
    exact GoodOn.comp hG (GoodOn.of_goodE hGc)
      (IfaceS.of_ifaceOn (ifaceOn_tied (compPairs_head x _ 0) rfl hA hB (PortMap.refl Q _) (PortMap.refl Q _)))

end SymPlGH.Paper.Section14Record
