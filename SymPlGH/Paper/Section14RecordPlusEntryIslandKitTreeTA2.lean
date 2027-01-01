module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTreeTA

/-!
# The tree induction of the island comparison with two agreements of turn tuples (Lemma 14.37, Section 14.10)

Two agreements of the turn tuples built along the tree of a detached tree with two pairs of steps (`treeTAG`) are
carried through the tree induction together (`rel_treeMapT2`): a relation of two expressions and two agreements
closed under the forest steps, the strip steps and the listed readouts holds between the tree, its enlarged tree and
its two agreements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Induction

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word)
  (leafP : Letter → ℕ × Bool) (W : ℕ → Word) {ws₂ : WordProgram} {d : ℕ}
  (fS : ℕ → Bool → ℕ → CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (Fin d) → List (Fin d) → Prop)
  (fF : CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop)) →
    List (Fin d) → List (Fin d) → Prop)
  (fS₂ : ℕ → Bool → ℕ → CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (Fin d) → List (Fin d) → Prop)
  (fF₂ : CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop)) →
    List (Fin d) → List (Fin d) → Prop)

set_option maxHeartbeats 4000000 in
/-- **A relation with two agreements closed under the steps of the tree holds between the tree of a detached tree, the
enlarged recursion of its tree of the strand and the two agreements of the tree** built along the tree with the two
pairs of steps. -/
theorem rel_treeMapT2
    (Rel : CExpr Q.R.signature → CExpr Q.R.signature → (List (Fin d) → List (Fin d) → Prop) →
      (List (Fin d) → List (Fin d) → Prop) → Prop)
    (hb : Backward ws) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
      Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hforest : ∀ (F₁ e₁ : CExpr Q.R.signature) (TA₁ TB₁ : List (Fin d) → List (Fin d) → Prop)
      (L L₂ : List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop))),
      (L₂.map fun q => (q.1, q.2.1)) = (L.map fun q => (q.1, q.2.1)) →
      List.Forall₂ (fun q q₂ => Rel q.1 q.2.1 q.2.2 q₂.2.2) L L₂ → Rel F₁ e₁ TA₁ TB₁ →
      Rel (pubForest dupC F₁ (L.map Prod.fst)) (privAcc (.table I.labDp I.leg I.leg2) e₁ (L.map fun q => q.2.1))
        (fF F₁ e₁ TA₁ L) (fF₂ F₁ e₁ TB₁ L₂))
    (hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr Q.R.signature)
      (TA TB : List (Fin d) → List (Fin d) → Prop), p < ws.length →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.strip (Cat.nodePort ws p b) c) → Rel cj e TA TB →
      Rel (Cat.crossNodeC ws s (Cat.flatAddr ws p, b) (Cat.flatAddr ws p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort ws p b)) kk e) (fS p b kk cj e TA)
        (fS₂ p b kk cj e TB))
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k 0 p j = some F →
      Cat.ReadoutCovered ws s k 0 p → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ Rel F e (fun _ _ => True) (fun _ _ => True)) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧
        Rel F e (treeTAG Cat ws leg i s I word lab Zw fS fF t j kk) (treeTAG Cat ws leg i s I word lab Zw fS₂ fF₂ t j kk) := by
  -- the readout leaves with their absorbed crossings
  have hread : ∀ (k dd p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k dd p j = some F →
      Cat.ReadoutCovered ws s k dd p →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (islandReadoutChain Cat ws k p dd) →
      ∃ e, islandBody I ((islandReadoutChain Cat ws k p dd).toG word lab Zw) kk = some e ∧
        Rel F e (readoutTAG Cat ws leg i s I word lab Zw fS k dd p j kk)
          (readoutTAG Cat ws leg i s I word lab Zw fS₂ k dd p j kk) := by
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
          have hrt₂ : readoutTAG Cat ws leg i s I word lab Zw fS₂ k (dd + 1) p j kk =
              fS₂ x true kk inner e (readoutTAG Cat ws leg i s I word lab Zw fS₂ k dd z j (kk + 3)) := by
            simp only [readoutTAG, hsp, hin, islandBodyE, he, Option.getD_some]
          rw [hrt, hrt₂]
          exact hstrip x true _ kk inner e _ _ hx hpl hT
  intro t
  refine RTree.rec
    (motive_1 := fun t => ∀ (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ),
      Cat.treeMap ws leg i s t j = some (F, j') → (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧
        Rel F e (treeTAG Cat ws leg i s I word lab Zw fS fF t j kk) (treeTAG Cat ws leg i s I word lab Zw fS₂ fF₂ t j kk))
    (motive_2 := fun cs => ∀ (j : ℕ) (F : CExpr Q.R.signature) (j' : ℕ) (acc : GPTree) (kk : ℕ),
      Cat.forestMap ws leg i s cs j = some (F, j') → (RForest.localWords Cat s cs j).1 ⊆ Lw →
      Cat.ForestCovered ws s cs →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedPF ws cs acc) →
      F = pubForest dupC (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.1
          ((forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2.map Prod.fst) ∧
        (forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ cs j kk).1.1 = (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.1 ∧ (forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ cs j kk).1.2.1 = (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.1 ∧
        ((forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ cs j kk).2.map fun q => (q.1, q.2.1)) = ((forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2.map fun q => (q.1, q.2.1)) ∧
        Rel (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.1 (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.1 (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.2 (forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ cs j kk).1.2.2 ∧
        List.Forall₂ (fun q q₂ => Rel q.1 q.2.1 q.2.2 q₂.2.2) (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2 (forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ cs j kk).2 ∧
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
    obtain ⟨rfl, hB1, hB2, hBm, h₁, hL, hbody⟩ := ih j F j' .unit kk hF hsub hcov hpl
    refine ⟨privAcc (.table I.labDp I.leg I.leg2) (forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).1.2.1
      ((forestTAG Cat ws leg i s I word lab Zw fS fF cs j kk).2.map fun q => q.2.1), ?_, ?_⟩
    · rw [hbody]
      simp only [GPTree.toG, islandBody, List.foldl_cons, accStep]
      exact foldl_accStep_some _ _ _
    · rw [treeTAG, treeTAG, hB1, hB2]
      exact hforest _ _ _ _ _ _ hBm hL h₁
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
      have htt₂ : treeTAG Cat ws leg i s I word lab Zw fS₂ fF₂ (.crossing key p inv c) j kk =
          fS₂ p (!inv) kk cj.1 e (treeTAG Cat ws leg i s I word lab Zw fS₂ fF₂ c j (kk + 3)) := by
        simp only [treeTAG, treeMapE, hcj, islandBodyE, he, Option.map_some, Option.getD_some]
      rw [htt, htt₂]
      exact hstrip p (!inv) _ kk cj.1 e _ _ hcov.1 hpl hT
  case readout =>
    intro key k p dd j kk F j' hF hsub hcov hpl
    rw [RTree.localWords] at hsub
    rw [PlusCatalogue.treeMap] at hF
    obtain ⟨e₀, he₀, hcF⟩ := Option.map_eq_some_iff.mp hF
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    rw [PlusCatalogue.TreeCovered] at hcov
    rw [PlusCatalogue.detachedP, PlusCatalogue.readoutP, absorbedNodes_min ws hb] at hpl ⊢
    rw [treeTAG, treeTAG]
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
        have hfo₂ : forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ (.cons t₀ .nil) j kk =
            ((F, e, treeTAG Cat ws leg i s I word lab Zw fS₂ fF₂ t₀ j kk), []) := by
          simp only [forestTAG, treeMapE, hF, islandBodyE, he, Option.map_some, Option.getD_some]
        rw [hfo, hfo₂]
        refine ⟨rfl, rfl, rfl, rfl, hT, List.Forall₂.nil, ?_⟩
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
        obtain ⟨hFr, hB1', hB2', hBm', hT₁', hL', hbody⟩ := ihr tj.2 rj.1 rj.2 (.prod (Cat.detachedP ws t₀) acc) kk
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
        have hfo₂ : forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ (.cons t₀ (.cons t₁ rest')) j kk =
            ((tj.1, et, treeTAG Cat ws leg i s I word lab Zw fS₂ fF₂ t₀ (j + 1)
                (kk + (Cat.detachedPF ws (.cons t₁ rest') .unit).islandWords)),
              (forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ (.cons t₁ rest') tj.2 kk).1 ::
                (forestTAG Cat ws leg i s I word lab Zw fS₂ fF₂ (.cons t₁ rest') tj.2 kk).2) := by
          rw [forestTAG]
          simp only [treeMapE, htj, islandBodyE, het, Option.map_some, Option.getD_some]
        rw [hfo, hfo₂]
        refine ⟨by rw [hFr]; rfl, rfl, rfl, ?_, hTt, List.Forall₂.cons hT₁' hL', ?_⟩
        · simp only [List.map_cons, hB1', hB2', hBm']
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
