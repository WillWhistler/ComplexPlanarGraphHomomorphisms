module

public import SymPlGH.Paper.Section14PlusDetachedSimCI
public import SymPlGH.Paper.Section14PlusDetachedForestKeys
public import SymPlGH.Paper.Section14PlusDetachedEquality
public import SymPlGH.Paper.Section14PlusTextKeysNodup
public import SymPlGH.Paper.Section14RecordPlusCloseNodes
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFlow
public import SymPlGH.Paper.Section14PlusLightNodeSimLaws
public import SymPlGH.Paper.Section14PlusLightNodeSimCases

/-!
# The step at a detached tree of a record (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

At a detached tree of a record under the hypotheses of the value of the expansion (`ValueHyps`): the program refers
backwards, the tree refers to nodes of the program, its readouts spell their nodes on the side of its wire, the ports
of the items of its subtrees are ports of nodes (`hport_of_oldWords`), the equality tensor of two legs carries the
identity on its colour legs in the discs (`discLeg_two`), and the discs of the subtrees have as many variables as their
keys (`detTree_keys`). With the cases of the induction over the tree and the values of the parts, the step of the
induction holds there in the form of the root induction (`detachedStep_of_valueHyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

mutual
/-- **The items of a subtree are nodes of the program** where the subtree refers to nodes below it. -/
theorem items_nodes_below (bnd : ℕ) : ∀ (t : RTree) (l : List Item), t.items = some l → t.NodesBelow bnd →
    ∀ it ∈ l, ∃ p x, it = Item.node p x ∧ p < bnd
  | .equality cs, l, hl, hb => forest_items_nodes_below bnd cs l hl hb
  | .crossing _ p inv c, l, hl, hb => by
      intro it hit
      simp only [RTree.items, Option.map_eq_some_iff] at hl
      obtain ⟨lc, hlc, rfl⟩ := hl
      obtain ⟨hp, hbc⟩ := hb
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_singleton, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | hit | rfl
        · exact ⟨p, true, rfl, hp⟩
        · exact items_nodes_below bnd c lc hlc hbc it hit
        · exact ⟨p, false, rfl, hp⟩
      · simp only [↓reduceIte, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
          List.not_mem_nil, or_false] at hit
        rcases hit with rfl | hit | rfl
        · exact ⟨p, false, rfl, hp⟩
        · exact items_nodes_below bnd c lc hlc hbc it hit
        · exact ⟨p, true, rfl, hp⟩
  | .readout _ k p dd, l, hl, hb => by
      intro it hit
      simp only [RTree.items, Option.some.injEq] at hl
      subst hl
      simp only [List.mem_singleton] at hit
      exact ⟨p, false, hit, hb⟩
  | .corner _, l, hl, _ => by simp [RTree.items] at hl

theorem forest_items_nodes_below (bnd : ℕ) : ∀ (cs : RForest) (l : List Item), cs.items = some l →
    cs.NodesBelow bnd → ∀ it ∈ l, ∃ p x, it = Item.node p x ∧ p < bnd
  | .nil, l, hl, _ => by
      intro it hit
      simp only [RForest.items, Option.some.injEq] at hl
      subst hl
      simp at hit
  | .cons t rest, l, hl, hb => by
      intro it hit
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
      obtain ⟨lt, hlt, lr, hlr, rfl⟩ := hl
      rcases List.mem_append.mp hit with h | h
      · exact items_nodes_below bnd t lt hlt hb.1 it h
      · exact forest_items_nodes_below bnd rest lr hlr hb.2 it h
end

/-- **The ports of the dual items of a subtree are ports of nodes** where the words of the program are old. -/
theorem hport_of_oldWords (ws : WordProgram) (hold : Cat.OldWords ws) :
    ∀ (c : RTree) (lc : List Item), c.items = some lc → c.NodesBelow ws.length →
      ∀ q ∈ Cat.ports ws (dualItems lc), Cat.PortOK ws q := by
  intro c lc hlc hb q hq
  simp only [PlusCatalogue.ports, List.mem_flatMap, dualItems, List.mem_map, List.mem_reverse] at hq
  obtain ⟨it', ⟨it, hit, rfl⟩, hq⟩ := hq
  obtain ⟨p, x, rfl, hp⟩ := items_nodes_below ws.length c lc hlc hb it hit
  simp only [Item.dual, PlusCatalogue.itemPorts, List.mem_singleton] at hq
  subst hq
  exact PlusCatalogue.portOK_flatAddr hold p hp _

/-- A colour letter is a colour. -/
theorem isColour_colourLetterDet (s c : Bool) : Cat.isColour (Cat.colourLetter s c) = true := by
  cases s <;> cases c <;> simp [PlusCatalogue.isColour, PlusCatalogue.colourLetter]

/-- **The equality tensor of two legs of a detached tree carries the identity on its legs in the discs.** -/
theorem discLeg_two {i : ℕ} {t : RTree} {w : ℕ} {m : Letter} (hi : r.exprs[i]? = some (.detached t w))
    (hm : (K.detached t r.program w).src = [m]) (o : ℕ) (a : Letter) :
    Record.discLeg Cat K r i (RTree.localWords Cat (Cat.side m) t 2).2 o a =
      .identity (Cat.leafAddr r.program a, false) := by
  have hge : 2 ≤ (RTree.localWords Cat (Cat.side m) t 2).2 := (localWords_spec (Cat := Cat) (Cat.side m) t 2).1
  have hgetD : r.exprs.getD i (.cup 0) = .detached t w := by
    rw [List.getD_eq_getElem?_getD, hi]; rfl
  have hw : Record.legWords Cat K r i (RTree.localWords Cat (Cat.side m) t 2).2 =
      some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], []) := by
    unfold Record.legWords
    rw [hgetD]
    simp only [hm]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  have hfwd : Record.fwdOut Cat K r i (RTree.localWords Cat (Cat.side m) t 2).2 o = false := by
    unfold Record.fwdOut
    rw [hw]
    simp only [fwdOutLeg, List.length_cons, List.length_nil]
    by_cases h : 2 ≤ o
    · simp [h, show ¬ o < 2 by omega]
    · simp [h]
  have hst : Record.discStarts Cat K r i (RTree.localWords Cat (Cat.side m) t 2).2 o = false := by
    unfold Record.discStarts
    rw [hgetD]
    simp only [Record.runStarts, Record.legAux, Record.legLetter, hw, Option.bind_some, List.append_nil]
    rcases o with _ | _ | o
    · simp [isColour_colourLetterDet]
    · simp [isColour_colourLetterDet]
    · simp
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [hfwd, hst]
  rfl

mutual
/-- The counter of the keys of a subtree is that of its local tensors. -/
theorem treeKeys_snd_localWords (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), (treeKeys Cat leg i s t j).2 = (RTree.localWords Cat s t j).2
  | .equality cs, j => by rw [treeKeys, RTree.localWords]; exact forestKeys_snd_localWords leg i s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys, RTree.localWords]; exact treeKeys_snd_localWords leg i s c j
  | .readout _ k _ d, j => by rw [treeKeys, RTree.localWords]
  | .corner _, j => by rw [treeKeys, RTree.localWords]

theorem forestKeys_snd_localWords (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), (forestKeys Cat leg i s cs j).2 = (RForest.localWords Cat s cs j).2
  | .nil, j => by rw [forestKeys, RForest.localWords]
  | .cons t .nil, j => by rw [forestKeys, RForest.localWords]; exact treeKeys_snd_localWords leg i s t j
  | .cons t (.cons t' rest), j => by
      simp only [forestKeys, RForest.localWords]
      rw [forestKeys_snd_localWords leg i s (.cons t' rest), treeKeys_snd_localWords leg i s t]
end

variable {Cat K r}

/-- **The step at a detached tree of a record** (Lemma 14.36, with Lemma 14.43, 'Trees'): under the hypotheses of the
value of the expansion, with old words, from the facts of the data at the detached trees, the core of the case of a
crossing, the free parts of the bent maps of the readouts, the case of several further subtrees, the values of the
parts, and a set of valuations imposing nothing on the keys of the detached trees. -/
theorem detachedStep_of_valueHyps {Dt : PTData P.R.signature d} {X : CompressedExpansion P.R.signature}
    (A : Set (PlusVarKey → Option (Fin d))) (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hold : Cat.OldWords r.program)
    (hDH : ∀ s, DetHyps Cat r.program Dt X s)
    (hcore : ∀ s, CrossCore Cat r.program Dt X s)
    (hports : ∀ s (P' : ℕ) (xz : ℕ × ℕ), readoutSplit r.program P' = some xz →
      Cat.flatW (r.program.word P') = WordNode.dualWord (Cat.flatW (r.program.word xz.1)) ++
        (Cat.flatW (r.program.word xz.2) ++ Cat.flatW (r.program.word xz.1)) →
      BentFreeCongr Cat r.program Dt X s
        [(Cat.flatAddr r.program xz.1, true), (Cat.flatAddr r.program xz.2, true), (Cat.flatAddr r.program xz.1, false)]
        [(Cat.flatAddr r.program P', true)])
    (hforest : ∀ i s, ForestConsCase Cat r.program (Record.discLeg Cat K r) Dt X i s)
    (hV : ∀ i t w m' k l, r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m'] →
      Cat.eqTwo (Cat.side m') = some k → t.items = some l →
      DetValues Cat r.program Dt X (Cat.side m')
        (detTwo Cat r.program (Record.discLeg Cat K r) i (treeKeys Cat (Record.discLeg Cat K r) i (Cat.side m') t 2).2
          (Cat.side m') k) (Cat.ports r.program (dualItems l)))
    (hA : ∀ i t w, r.exprs[i]? = some (.detached t w) → ∀ (penv : ℕ → NodeParts P) (envKP : ℕ → KeyParts)
      (α : PlusVarKey → Option (Fin d)), ∃ α' ∈ A,
        ∀ key ∈ (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K legs rotD penv envKP i (.detached t w)).disc,
          α' key = α key) :
    ∀ i t w, r.exprs[i]? = some (.detached t w) →
      NodeSimStepCI' Cat K r.program Dt X A legT (Record.discLeg Cat K r) legs G cands rotT rotD i (.detached t w) := by
  intro i t w hi
  have hmem := List.mem_of_getElem? hi
  have hnb : t.NodesBelow r.program.length := H.below _ hmem
  have hsrc := (H.laws.detached r.program t w).1
  have hport := hport_of_oldWords Cat r.program hold
  refine nodeSimStepCI'_detached Cat r.program Dt X K legs G cands rotT rotD i legT (Record.discLeg Cat K r) t w hDH
    (fun s => treeSim_of_cases Cat r.program (Record.discLeg Cat K r) Dt X i s
      (readoutCase_of Cat r.program (Record.discLeg Cat K r) Dt X i s H.back (hcore s) hport (hports s))
      (crossingCase_of_core Cat r.program (Record.discLeg Cat K r) Dt X i s (hcore s) hport)
      (equalityCase Cat r.program (Record.discLeg Cat K r) Dt X i s) (hforest i s) t 2)
    hnb (fun m' hm' => ?_) (fun m' hm' o a => ?_) (fun m' k l hm' hk hl => hV i t w m' k l hi hm' hk hl)
    (fun s G' Δ j' hd => (detTree_keys Cat r.program (Record.discLeg Cat K r) i s t 2 G' Δ j' hd).1) (hA i t w hi)
  · rw [hsrc] at hm'
    simp only [List.cons.injEq, and_true] at hm'
    subst hm'
    exact H.spells _ hmem t w rfl
  · rw [treeKeys_snd_localWords]
    exact discLeg_two Cat K r hi hm' o a

/-! ## The keys of a detached tree in a box of valuations -/

theorem legKeysAt_not_rotTransDet (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) :
    ∀ (offset : ℕ) (w : Word), ∀ k ∈ legKeysAt leg i j offset w, ¬ k.IsRotTrans
  | _, [] => by simp [legKeysAt]
  | offset, a :: rest => by
      intro k hk
      simp only [legKeysAt, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨t, -, rfl⟩ | hk
      · simp [PlusVarKey.IsRotTrans]
      · exact legKeysAt_not_rotTransDet leg i j (offset + 1) rest k hk

mutual
theorem treeKeys_not_rotTrans (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), ∀ k ∈ (treeKeys Cat leg i s t j).1, ¬ k.IsRotTrans
  | .equality cs, j => by rw [treeKeys]; exact forestKeys_not_rotTrans leg i s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys]; exact treeKeys_not_rotTrans leg i s c j
  | .readout _ k' _ d, j => by rw [treeKeys]; exact occKeys_not_rotTrans leg i j _ _
  | .corner _, j => by simp [treeKeys]

theorem forestKeys_not_rotTrans (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), ∀ k ∈ (forestKeys Cat leg i s cs j).1, ¬ k.IsRotTrans
  | .nil, j => by simp [forestKeys]
  | .cons t .nil, j => by rw [forestKeys]; exact treeKeys_not_rotTrans leg i s t j
  | .cons t (.cons t' rest), j => by
      intro k hk
      simp only [forestKeys, List.mem_append] at hk
      rcases hk with (hk | hk) | hk
      · exact occKeys_not_rotTrans leg i j _ _ k hk
      · exact forestKeys_not_rotTrans leg i s (.cons t' rest) _ k hk
      · exact treeKeys_not_rotTrans leg i s t _ k hk
end

/-- **The keys of the disc of a detached tree are free in a box of valuations free off the maps of rotated forms and
their transports.** -/
theorem keysFree_detached {d : ℕ} {B : PlusVarKey → Set (Option (Fin d))} (hne : ∀ k, (B k).Nonempty)
    (hB : ∀ k, ¬ k.IsRotTrans → B k = Set.univ) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item))
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (penv : ℕ → NodeParts P) (envKP : ℕ → KeyParts)
    (i : ℕ) (t : RTree) (w : ℕ) :
    KeysFree (KeyBox B) (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).disc := by
  refine keysFree_keyBox_of_rotTrans hne hB fun k hk => ?_
  simp only [nodeDiscKeys] at hk
  split at hk
  · rename_i m hm
    simp only [KeyParts.ofDisc, detTopKeys, List.mem_append] at hk
    rcases hk with ((hk | hk) | hk) | hk
    · exact occKeys_not_rotTrans leg i 0 _ _ k hk
    · exact occKeys_not_rotTrans leg i 1 _ _ k hk
    · exact occKeys_not_rotTrans leg i _ _ _ k hk
    · exact treeKeys_not_rotTrans leg i _ t 2 k hk
  · simp at hk

end SymPlGH.Paper.Section14Record
