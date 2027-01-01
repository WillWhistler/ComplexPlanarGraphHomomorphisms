module

public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordMoveShadedString
public import SymPlGH.Paper.Section14RecordMoveWBReroot

/-!
# A closed tree of the run is covered by the catalogue (Lemma 14.22, Lemma 14.40)

The box of a closed tree expands, in `D⁺`, to the tree itself: its equality tensors, its crossings and its listed
readouts with their absorbed crossings (`PlusCatalogue.TreeCovered`). A readout leaf whose node is split by its
absorbed crossings (`ReadoutShape`) and whose tree reads the string of its node (`RTree.ReadoutWords`) is covered when
the string of its listed readout is the dual of the readout wire of the catalogue (`readoutCovered_of_shape`): the
strings of the crossings cancel, level by level, down to the string of the listed readout. A tree in normal form
without corner leaves, with covered readout leaves and the equality tensors of its side in the catalogue, is covered
(`treeCovered_of_normal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The string of a readout leaf -/

/-- The string of the tree of a readout leaf does not depend on the names of its letters. -/
theorem readoutC_word_shift (K : StrandKit) (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (st len st' len' : ℕ),
      (readoutC nm key k Xs st len).word K = (readoutC nm key k Xs st' len').word K
  | [], _, _, _, _ => rfl
  | X :: Xs, st, len, st', len' => by
    simp only [readoutC, CTree.word]
    rw [readoutC_word_shift K nm key k Xs _ _ (st' + X.length) (len' - 2 * X.length)]

theorem peel_succ_split (ws : WordProgram) {p d x z : ℕ} (h : readoutSplit ws p = some (x, z)) :
    (peel ws p (d + 1)).1 = ws.word x :: (peel ws z d).1 := by
  unfold readoutSplit at h
  split at h
  · rename_i l y hp
    split at h
    · rename_i w z' hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [peel.eq_2]
      simp only [nodeAt, hp, hl]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **A readout leaf on a split node, reading the string of its node, is covered**, when the listed readout is in the
catalogue with the dual of its readout wire as its string. -/
theorem readoutCovered_of_shape {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Kst : StrandKit)
    (nm : Naming) (key : ℕ) (s : Bool) (k : ℕ) (hsome : (Cat.readout s k).isSome)
    (hdec : Kst.decWord k = [((Cat.readoutWire s k).1, !(Cat.readoutWire s k).2)]) :
    ∀ (d p : ℕ), ReadoutShape ws d p →
      (readoutC nm key k (peel ws p d).1 0 (ws.word p).length).word Kst = ws.word p →
      Cat.ReadoutCovered ws s k d p
  | 0, p, _, hw => by
    rw [PlusCatalogue.readoutCovered_zero]
    refine ⟨hsome, ?_⟩
    rw [← hw]
    simp only [peel, readoutC, CTree.word]
    exact hdec
  | d + 1, p, ⟨x, z, hs, hx, hz, hwp, hr⟩, hw => by
    rw [PlusCatalogue.readoutCovered_succ]
    refine ⟨x, z, hs, hx, hwp, readoutCovered_of_shape Cat ws Kst nm key s k hsome hdec d z hr ?_⟩
    rw [peel_succ_split ws hs] at hw
    simp only [readoutC, CTree.word] at hw
    rw [readoutC_word_shift Kst nm key k _ _ _ 0 (ws.word z).length] at hw
    rw [hwp, List.append_assoc] at hw
    have h₁ := List.append_cancel_left hw
    exact List.append_cancel_right h₁

/-! ## Trees in normal form -/

section Normal

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) (hdup : (Cat.eqDup s).isSome)
include hdup

mutual
/-- **A tree in normal form without corner leaves is covered**, when its readout leaves are covered and the catalogue
has the equality tensor of three legs of its side. -/
theorem treeCovered_of_normal : ∀ t : RTree, t.Normal → t.cornerNames = [] → t.NodesBelow ws.length →
    (∀ o ∈ t.readoutLeaves, Cat.ReadoutCovered ws s o.2.1 o.2.2.2 o.2.2.1) → Cat.TreeCovered ws s t
  | .equality cs, hN, hc, hb, hr => by
    simp only [PlusCatalogue.TreeCovered]
    exact forestCovered_of_normal cs (by have := hN.1; omega) hN.2.2 hc hb hr
  | .crossing _ p _ c, hN, hc, hb, hr => by
    simp only [PlusCatalogue.TreeCovered]
    exact ⟨hb.1, treeCovered_of_normal c hN.2 hc hb.2 hr⟩
  | .readout key k p d, _, _, hb, hr => by
    simp only [PlusCatalogue.TreeCovered]
    exact ⟨hb, hr (key, k, p, d) (by simp [RTree.readoutLeaves])⟩
  | .corner _, _, hc, _, _ => by simp [RTree.cornerNames] at hc

/-- A nonempty forest of trees in normal form without corner leaves is covered. -/
theorem forestCovered_of_normal : ∀ cs : RForest, 1 ≤ cs.length → cs.Normal → cs.cornerNames = [] →
    cs.NodesBelow ws.length → (∀ o ∈ cs.readoutLeaves, Cat.ReadoutCovered ws s o.2.1 o.2.2.2 o.2.2.1) →
    Cat.ForestCovered ws s cs
  | .nil, hl, _, _, _, _ => by simp [RForest.length] at hl
  | .cons t .nil, _, hN, hc, hb, hr => by
    simp only [PlusCatalogue.ForestCovered]
    simp only [RForest.cornerNames, List.append_nil] at hc
    exact treeCovered_of_normal t hN.1 hc hb.1 fun o ho => hr o (by simp [RForest.readoutLeaves, ho])
  | .cons t (.cons t' rest), _, hN, hc, hb, hr => by
    simp only [PlusCatalogue.ForestCovered]
    simp only [RForest.cornerNames, List.append_eq_nil_iff] at hc
    refine ⟨hdup, treeCovered_of_normal t hN.1 hc.1 hb.1 fun o ho => hr o (by simp [RForest.readoutLeaves, ho]),
      forestCovered_of_normal (.cons t' rest) (by simp [RForest.length]) hN.2
        (by simp only [RForest.cornerNames, List.append_eq_nil_iff]; exact hc.2) hb.2 fun o ho => hr o ?_⟩
    simp only [RForest.readoutLeaves, List.mem_append] at ho ⊢
    exact Or.inr ho
end

end Normal

/-! ## The box of a closed tree -/

/-- **The catalogue covers the boxes of the closed trees**: a bank wire of a side lies on that side and has its
inclusion, the equality tensors of one, two and three legs of each side are listed, and every listed readout of a side
is in the catalogue, with the dual of its readout wire as its string. -/
structure PlusCatalogue.BoxCovered {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (Kt : OpenKit)
    (decs : Bool → List ℕ) : Prop where
  side : ∀ s N, K.bank s (K.wire N) → Cat.side (K.wire N) = s ∧ (Cat.inclusion s (K.wire N)).isSome
  eqOne : ∀ s, (Cat.eqOne s).isSome
  eqTwo : ∀ s, (Cat.eqTwo s).isSome
  eqDup : ∀ s, (Cat.eqDup s).isSome
  readout : ∀ s k, k ∈ decs s → (Cat.readout s k).isSome ∧
    (Kt.strand s).decWord k = [((Cat.readoutWire s k).1, !(Cat.readoutWire s k).2)]

/-- **The box of a closed tree is covered**: a tree in normal form without corner leaves on the program, with split
readout leaves reading the strings of their nodes and listed readouts of its side, boxed on a bank wire of that side. -/
theorem nodeCovered_detached {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit}
    {decs : Bool → List ℕ} (hBC : Cat.BoxCovered K Kt decs) {ws : WordProgram} {t : RTree} {N : ℕ} {s : Bool}
    (nm : Naming) (hN : K.bank s (K.wire N)) (hsrc : (K.detached t ws N).src = [K.wire N]) (hn : t.Normal)
    (hc : t.cornerNames = []) (hb : t.NodesBelow ws.length) (hR : t.ReadoutsSplit ws)
    (hW : ∀ o ∈ t.readoutLeaves,
      (readoutC nm o.1 o.2.1 (peel ws o.2.2.1 o.2.2.2).1 0 (ws.word o.2.2.1).length).word (Kt.strand s) =
        ws.word o.2.2.1)
    (hD : ∀ o ∈ t.readoutLeaves, o.2.1 ∈ decs s) :
    Cat.NodeCovered ws K (.detached t N) := by
  obtain ⟨hside, hinc⟩ := hBC.side s N hN
  refine ⟨K.wire N, hsrc, by rw [hside]; exact hinc, by rw [hside]; exact hBC.eqOne s,
    by rw [hside]; exact hBC.eqTwo s, ?_⟩
  rw [hside]
  refine treeCovered_of_normal Cat ws s (hBC.eqDup s) t hn hc hb fun o ho => ?_
  obtain ⟨hsome, hdec⟩ := hBC.readout s o.2.1 (hD o ho)
  exact readoutCovered_of_shape Cat ws (Kt.strand s) nm o.1 s o.2.1 hsome hdec o.2.2.2 o.2.2.1 (hR o ho).2 (hW o ho)

end SymPlGH.Paper.Section14Record
