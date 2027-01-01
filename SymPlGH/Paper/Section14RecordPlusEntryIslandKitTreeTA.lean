module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree

/-!
# The tree induction of the island comparison with agreements of turn tuples (Lemma 14.37, Section 14.10)

Along the recursion of the tree of a detached tree in `D⁺` and the enlarged recursion of its tree of the strand, an
**agreement of the turn tuples** is built by the same recursion on the tree (`treeTAG`): at a crossing node a strip
step `fS` applied to the agreement of its subtree, at an equality tensor a forest step `fF` applied to the agreements
of its further legs (`forestTAG`), at a readout leaf a strip step at every absorbed crossing (`readoutTAG`) around the
always true agreement of the listed readout. A relation of two expressions and an agreement closed under these steps
holds between the tree, its enlarged tree and the agreement of the tree (`rel_treeMapT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Agreements

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word) {d : ℕ}
  (fS : ℕ → Bool → ℕ → CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (Fin d) → List (Fin d) → Prop)
  (fF : CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop)) →
    List (Fin d) → List (Fin d) → Prop)

/-- The tree of a detached tree at the counter `j`, the identity of the port `(0, false)` when there is none. -/
def treeMapE (t : RTree) (j : ℕ) : CExpr Q.R.signature :=
  ((Cat.treeMap ws leg i s t j).map Prod.fst).getD (.identity (0, false))

/-- The enlarged recursion of a tree of the strand at the written words from `kk` on, the identity of the port
`(0, false)` when there is none. -/
def islandBodyE (g : GPTree) (kk : ℕ) : CExpr Q.R.signature :=
  (islandBody I (g.toG word lab Zw) kk).getD (.identity (0, false))

/-- The chain of strips of `dd` absorbed crossings on the node `p` around the listed readout `k`. -/
def islandReadoutChain (k p dd : ℕ) : GPTree :=
  (absorbedNodes ws p dd).foldr (fun x acc => GPTree.strip (Cat.nodePort ws x true) acc) (.dec k)

/-- **The agreement of a readout leaf**: the strip step at every absorbed crossing, outermost first, around the
always true agreement of the listed readout. -/
def readoutTAG (k : ℕ) : ℕ → ℕ → ℕ → ℕ → List (Fin d) → List (Fin d) → Prop
  | 0, _, _, _ => fun _ _ => True
  | dd + 1, p, j, kk =>
      match readoutSplit ws p with
      | some xz => fS xz.1 true kk ((Cat.readoutMap ws leg i s k dd xz.2 j).getD (.identity (0, false)))
          (islandBodyE I word lab Zw (islandReadoutChain Cat ws k xz.2 dd) (kk + 3)) (readoutTAG k dd xz.2 j (kk + 3))
      | none => fun _ _ => True

mutual
/-- **The agreement of the turn tuples of a tree** of a detached tree and of its enlarged tree, by the recursion on the
tree: the forest step at an equality tensor, the strip step at a crossing, the agreement of a readout leaf. -/
def treeTAG : RTree → ℕ → ℕ → List (Fin d) → List (Fin d) → Prop
  | .equality cs, j, kk => fF (forestTAG cs j kk).1.1 (forestTAG cs j kk).1.2.1 (forestTAG cs j kk).1.2.2
      (forestTAG cs j kk).2
  | .crossing _ p inv c, j, kk => fS p (!inv) kk (treeMapE Cat ws leg i s c j)
      (islandBodyE I word lab Zw (Cat.detachedP ws c) (kk + 3)) (treeTAG c j (kk + 3))
  | .readout _ k p dd, j, kk => readoutTAG Cat ws leg i s I word lab Zw fS k dd p j kk
  | .corner _, _, _ => fun _ _ => True

/-- **The trees of a forest with their agreements**: the first tree, and the further trees in the order of the
accumulated forest. -/
def forestTAG : RForest → ℕ → ℕ →
    (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop)) ×
      List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop))
  | .nil, _, _ => ((.identity (0, false), .identity (0, false), fun _ _ => True), [])
  | .cons t .nil, j, kk => ((treeMapE Cat ws leg i s t j, islandBodyE I word lab Zw (Cat.detachedP ws t) kk,
      treeTAG t j kk), [])
  | .cons t (.cons t₁ rest), j, kk =>
      ((treeMapE Cat ws leg i s t (j + 1),
        islandBodyE I word lab Zw (Cat.detachedP ws t) (kk + (Cat.detachedPF ws (.cons t₁ rest) .unit).islandWords),
        treeTAG t (j + 1) (kk + (Cat.detachedPF ws (.cons t₁ rest) .unit).islandWords)),
        (forestTAG (.cons t₁ rest) (((Cat.treeMap ws leg i s t (j + 1)).map Prod.snd).getD 0) kk).1 ::
          (forestTAG (.cons t₁ rest) (((Cat.treeMap ws leg i s t (j + 1)).map Prod.snd).getD 0) kk).2)
end

end Agreements

section Induction

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word)
  (leafP : Letter → ℕ × Bool) (W : ℕ → Word) {ws₂ : WordProgram} {d : ℕ}
  (fS : ℕ → Bool → ℕ → CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (Fin d) → List (Fin d) → Prop)
  (fF : CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop)) →
    List (Fin d) → List (Fin d) → Prop)

set_option maxHeartbeats 2000000 in
/-- **A relation with agreements closed under the steps of the tree holds between the tree of a detached tree, the
enlarged recursion of its tree of the strand and the agreement of the tree**: when the equality tensor of
three legs is one expression `dupC` at every counter, forests of related trees are related under the forest step,
every crossing node is related to the enlarged strip on its word under the strip step, and every listed readout leaf
to its enlarged leaf under the always true agreement. -/
theorem rel_treeMapT
    (Rel : CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) → Prop)
    (hb : Backward ws) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
      Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hforest : ∀ (F₁ e₁ : CExpr Q.R.signature) (TA₁ : List (Fin d) → List (Fin d) → Prop)
      (L : List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop))),
      Rel F₁ e₁ TA₁ → (∀ q ∈ L, Rel q.1 q.2.1 q.2.2) →
      Rel (pubForest dupC F₁ (L.map Prod.fst)) (privAcc (.table I.labDp I.leg I.leg2) e₁ (L.map fun q => q.2.1))
        (fF F₁ e₁ TA₁ L))
    (hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr Q.R.signature)
      (TA : List (Fin d) → List (Fin d) → Prop), p < ws.length →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.strip (Cat.nodePort ws p b) c) → Rel cj e TA →
      Rel (Cat.crossNodeC ws s (Cat.flatAddr ws p, b) (Cat.flatAddr ws p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort ws p b)) kk e) (fS p b kk cj e TA))
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k 0 p j = some F →
      Cat.ReadoutCovered ws s k 0 p → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ Rel F e (fun _ _ => True)) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧
        Rel F e (treeTAG Cat ws leg i s I word lab Zw fS fF t j kk) := by
  -- the readout leaves with their absorbed crossings
  have hread : ∀ (k dd p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k dd p j = some F →
      Cat.ReadoutCovered ws s k dd p →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (islandReadoutChain Cat ws k p dd) →
      ∃ e, islandBody I ((islandReadoutChain Cat ws k p dd).toG word lab Zw) kk = some e ∧
        Rel F e (readoutTAG Cat ws leg i s I word lab Zw fS k dd p j kk) := by
    intro k dd
    induction dd with
    | zero =>
        intro p j kk F hm hF hcov hpl
        exact hleaf k p j kk F hm hF hcov hpl
    | succ dd ih =>
        intro p j kk F hm hF hcov hpl
        obtain ⟨x, z, hsp, hx, -, hz⟩ := (Cat.readoutCovered_succ ws s k dd p).mp hcov
        have hch : islandReadoutChain Cat ws k p (dd + 1) = .strip (Cat.nodePort ws x true) (islandReadoutChain Cat ws k z dd) := by
          simp only [islandReadoutChain]
          rw [absorbedNodes_succ_of_split ws hsp, List.foldr_cons]
        rw [hch] at hpl ⊢
        rw [readoutMap_succ Cat ws leg i s k dd p j hsp] at hF
        obtain ⟨inner, hin, rfl⟩ := Option.map_eq_some_iff.mp hF
        obtain ⟨e, he, hT⟩ := ih z j (kk + 3) inner hm hin hz (islandPlaced_strip hpl).1
        refine ⟨stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort ws x true)) kk e, ?_, ?_⟩
        · rw [GPTree.toG, islandBody_strip, he]
          rfl
        · have hrt : readoutTAG Cat ws leg i s I word lab Zw fS k (dd + 1) p j kk =
              fS x true kk inner e (readoutTAG Cat ws leg i s I word lab Zw fS k dd z j (kk + 3)) := by
            simp only [readoutTAG, hsp, hin, islandBodyE, he, Option.getD_some]
          rw [hrt]
          exact hstrip x true _ kk inner e _ hx hpl hT
  intro t
  refine RTree.rec
    (motive_1 := fun t => ∀ (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ),
      Cat.treeMap ws leg i s t j = some (F, j') → (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧
        Rel F e (treeTAG Cat ws leg i s I word lab Zw fS fF t j kk))
    (motive_2 := fun cs => ∀ (j : ℕ) (F : CExpr Q.R.signature) (j' : ℕ) (acc : GPTree) (kk : ℕ),
      Cat.forestMap ws leg i s cs j = some (F, j') → (RForest.localWords Cat s cs j).1 ⊆ Lw →
      Cat.ForestCovered ws s cs →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedPF ws cs acc) →
      F = pubForest dupC (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.1
          ((forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2.map Prod.fst) ∧
        Rel (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.1
          (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.1
          (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.2 ∧
        (∀ q ∈ (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2, Rel q.1 q.2.1 q.2.2) ∧
        islandBody I ((Cat.detachedPF ws cs acc).toG word lab Zw) kk =
          ((forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.1 ::
            (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2.map fun q => q.2.1).foldl
            (accStep (.table I.labDp I.leg I.leg2))
            (islandBody I (acc.toG word lab Zw) (kk + (Cat.detachedPF ws cs .unit).islandWords)))
    ?equality ?crossing ?readout ?corner ?nil ?cons t
  case equality =>
    intro cs ih j kk F j' hF hsub hcov hpl
    rw [PlusCatalogue.treeMap] at hF
    rw [RTree.localWords] at hsub
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP] at hpl ⊢
    obtain ⟨rfl, h₁, hL, hbody⟩ := ih j F j' .unit kk hF hsub hcov hpl
    refine ⟨privAcc (.table I.labDp I.leg I.leg2) (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.1
      ((forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2.map fun q => q.2.1), ?_, ?_⟩
    · rw [hbody]
      simp only [GPTree.toG, islandBody, List.foldl_cons, accStep]
      exact foldl_accStep_some _ _ _
    · rw [treeTAG]
      exact hforest _ _ _ _ h₁ hL
  case crossing =>
    intro key p inv c ih j kk F j' hF hsub hcov hpl
    rw [RTree.localWords] at hsub
    rw [treeMap_crossing] at hF
    obtain ⟨cj, hcj, hcF⟩ := Option.map_eq_some_iff.mp hF
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP] at hpl ⊢
    obtain ⟨e, he, hT⟩ := ih j (kk + 3) cj.1 cj.2 hcj hsub hcov.2 (islandPlaced_strip hpl).1
    refine ⟨stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort ws p (!inv))) kk e, ?_, ?_⟩
    · rw [GPTree.toG, islandBody_strip, he]
      rfl
    · have htt : treeTAG Cat ws leg i s I word lab Zw fS fF (.crossing key p inv c) j kk =
          fS p (!inv) kk cj.1 e (treeTAG Cat ws leg i s I word lab Zw fS fF c j (kk + 3)) := by
        simp only [treeTAG, treeMapE, hcj, islandBodyE, he, Option.map_some, Option.getD_some]
      rw [htt]
      exact hstrip p (!inv) _ kk cj.1 e _ hcov.1 hpl hT
  case readout =>
    intro key k p dd j kk F j' hF hsub hcov hpl
    rw [RTree.localWords] at hsub
    rw [PlusCatalogue.treeMap] at hF
    obtain ⟨e₀, he₀, hcF⟩ := Option.map_eq_some_iff.mp hF
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP, PlusCatalogue.readoutP, absorbedNodes_min ws hb] at hpl ⊢
    rw [treeTAG]
    exact hread k dd p j kk e₀ (hsub (List.mem_singleton_self _)) he₀ hcov.2 hpl
  case corner =>
    intro _ j kk F j' _ _ hcov
    rw [PlusCatalogue.TreeCovered] at hcov
    exact hcov.elim
  case nil =>
    intro j F j' acc kk _ _ hcov
    rw [PlusCatalogue.ForestCovered] at hcov
    exact hcov.elim
  case cons =>
    intro t₀ rest iht ihr j F j' acc kk hF hsub hcov hpl
    cases rest with
    | nil =>
        rw [PlusCatalogue.forestMap] at hF
        rw [RForest.localWords] at hsub
        rw [PlusCatalogue.ForestCovered] at hcov
        simp only [PlusCatalogue.detachedPF] at hpl ⊢
        obtain ⟨e, he, hT⟩ := iht j kk F j' hF hsub hcov (islandPlaced_prod hpl).1
        have hfo : forestTAG Cat ws leg i s I word lab Zw fS fF (.cons t₀ .nil) j kk =
            ((F, e, treeTAG Cat ws leg i s I word lab Zw fS fF t₀ j kk), []) := by
          simp only [forestTAG, treeMapE, hF, islandBodyE, he, Option.map_some, Option.getD_some]
        rw [hfo]
        refine ⟨rfl, hT, fun q hq => by simp at hq, ?_⟩
        rw [GPTree.toG, islandBody_prod_of_left I he]
        simp only [List.map_nil, List.foldl_cons, List.foldl_nil, GPTree.islandWords, Nat.add_zero,
          GPTree.islandWords_toG]
    | cons t₁ rest' =>
        simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hF
        obtain ⟨dc, hdc, tj, htj, rj, hrj, hFeq⟩ := hF
        have hsub' := hsub
        rw [RForest.localWords] at hsub'
        obtain rfl := hdup j dc (hsub' List.mem_cons_self) hdc
        have hend := treeMap_snd_eq_localWords Cat ws leg i s t₀ (j + 1) tj.1 tj.2 htj
        simp only [Prod.mk.injEq] at hFeq
        obtain ⟨rfl, -⟩ := hFeq
        obtain ⟨-, hct, hcr⟩ : (Cat.eqDup s).isSome ∧ Cat.TreeCovered ws s t₀ ∧
            Cat.ForestCovered ws s (.cons t₁ rest') := by
          rw [PlusCatalogue.ForestCovered] at hcov <;> first | exact hcov | (intro h; cases h)
        rw [PlusCatalogue.detachedPF] at hpl
        obtain ⟨hFr, hT₁', hL', hbody⟩ := ihr tj.2 rj.1 rj.2 (.prod (Cat.detachedP ws t₀) acc) kk
          hrj (fun x hx => hsub' (List.mem_cons_of_mem _ (List.mem_append_right _ (hend ▸ hx)))) hcr hpl
        have hpa := islandPlaced_detachedPF_acc Cat ws hpl
        obtain ⟨et, het, hTt⟩ := iht (j + 1) _ tj.1 tj.2 htj
          (fun x hx => hsub' (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hct (islandPlaced_prod hpa).1
        have hfo : forestTAG Cat ws leg i s I word lab Zw fS fF (.cons t₀ (.cons t₁ rest')) j kk =
            ((tj.1, et, treeTAG Cat ws leg i s I word lab Zw fS fF t₀ (j + 1)
                (kk + (Cat.detachedPF ws (.cons t₁ rest') .unit).islandWords)),
              (forestTAG Cat ws leg i s I word lab Zw fS fF (.cons t₁ rest') tj.2 kk).1 ::
                (forestTAG Cat ws leg i s I word lab Zw fS fF (.cons t₁ rest') tj.2 kk).2) := by
          rw [forestTAG]
          simp only [treeMapE, htj, islandBodyE, het, Option.map_some, Option.getD_some]
        rw [hfo]
        refine ⟨by rw [hFr]; rfl, hTt, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hT₁'
          · exact hL' q hq
        · have e1 : Cat.detachedPF ws (.cons t₀ (.cons t₁ rest')) acc =
              Cat.detachedPF ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) acc) := by
            rw [PlusCatalogue.detachedPF]
          have e2 : Cat.detachedPF ws (.cons t₀ (.cons t₁ rest')) .unit =
              Cat.detachedPF ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) .unit) := by
            rw [PlusCatalogue.detachedPF]
          have hw := islandWords_detachedPF Cat ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) .unit)
          have hoff : kk + (Cat.detachedPF ws (.cons t₁ rest') .unit).islandWords +
              ((Cat.detachedP ws t₀).toG word lab Zw).islandWords =
              kk + (Cat.detachedPF ws (.cons t₁ rest') (.prod (Cat.detachedP ws t₀) .unit)).islandWords := by
            rw [hw, GPTree.islandWords_toG]
            simp only [GPTree.islandWords]
            omega
          rw [e1, e2, hbody, GPTree.toG, islandBody_prod_of_left I het, hoff]
          simp only [List.map_cons, List.foldl_cons]

end Induction

end SymPlGH.Paper.Section14Record
