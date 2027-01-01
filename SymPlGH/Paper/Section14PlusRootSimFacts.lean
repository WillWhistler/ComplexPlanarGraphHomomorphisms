module

public import SymPlGH.Paper.Section14PlusRootSimAt
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts
public import SymPlGH.Paper.Section14CompositeNodesValue
public import SymPlGH.Paper.Section14DiscBitsStep
public import SymPlGH.Paper.Section14DiscBitsInduct
public import SymPlGH.Paper.Section14RecordPlusRunsR1

/-!
# The facts of the earlier discs along a record (proof of Lemma 14.36, with Lemma 14.43)

Under the hypotheses of the value of the discs (`ValueHyps`), where the wires of the seams exist, the family of discs
with seams has the facts that the step of the induction reads at the earlier nodes:

* `discInv_discAt'`: the disc of every node is valid (`discAt'_valid`), its parts are typed (from
  `discAt'_partsDen`, `piecesTyped_of_partsDen`), its front is the letters of the target items of the node, and a
  cup can be placed at every gap of those items
  (from the disc without seams, `parts_ok`, as the seams do not move the places of the cups);
* `piecesTyped_port'`: the local tensor in the port of every node has typed parts (the seams leave the ports alone,
  `nodes_val`);
* `runLeg_eq_discLeg_of_ne`: off the maps of rotated forms the legs of the expansion are the legs of the discs;
* `rootSim_of_valueHyps`: the root clause of the simulation from the steps at the nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Facts

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}

/-- **Parts that denote their values are typed** in the expansion of the datum. -/
theorem piecesTyped_of_partsDen {ws : WordProgram} {t : Term Letter (Section14Composite.Piece P)}
    (h : PartsDen Cat ws t) : PiecesTyped Cat ws P.X t := by
  refine ⟨fun a ha => ⟨(h.1 a ha).2.1, (h.1 a ha).2.2, fun u v e ps he => ?_⟩, h.2⟩
  obtain ⟨e', ps', he', -⟩ := (h.1 a ha).1
  obtain ⟨hs, ht⟩ := pieceVal_spec (pw := Cat.plusProgram ws) a
  rw [he] at he'
  have h1 := congrArg (fun x => (Prod.fst x).1) (Option.some.inj he')
  have h2 := congrArg (fun x => (Prod.fst x).2.1) (Option.some.inj he')
  simp only at h1 h2
  rw [h1, h2, hs, ht]
  exact ⟨rfl, rfl⟩

/-- **Off the maps of rotated forms the legs of the expansion are the legs of the discs.** -/
theorem runLeg_eq_discLeg_of_ne {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e) (hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k)
    (j o : ℕ) (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
      Record.discLeg Cat K r i j o a := by
  have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  have hs : Record.discStarts Cat K r i j o = Record.runStarts Cat K r i j o := by
    unfold Record.discStarts
    rw [hget]
    cases e with
    | rotMap tR tL j' k => exact absurd rfl (hne tR tL j' k)
    | _ => rfl
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [hs]

theorem partsFromWith_length (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
      Option (Disc Letter (Section14Composite.Piece P))) :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode),
      (partsFromWith Cat ws leg K legs G rmd i acc es).length = acc.length + es.length
  | _, _, [] => by simp [partsFromWith]
  | i, acc, e :: rest => by
      rw [partsFromWith, partsFromWith_length ws leg legs G rmd (i + 1) _ rest]
      simp; omega

theorem forall₂_getD_of_rel {α β : Type} {R : α → β → Prop} {x : α} {y : β} (hxy : R x y) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ j, R (l.getD j x) (l'.getD j y)
  | _, _, .nil, _ => hxy
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ hr, j + 1 => forall₂_getD_of_rel hxy hr j

/-- **The family with seams has the parts of the family without seams, the seams aside.** -/
theorem nodeRel_partsEnv' (hS : SeamWiresExist Cat r.program cands) (j : ℕ) :
    NodeRel Cat r.program (Record.discLeg Cat K r) (Record.partsEnv' Cat K cands r j)
      (Record.partsAt Cat (Record.discLeg Cat K r) K r j) := by
  have hF := partsFromWith_rel (Cat := Cat) (ws := r.program) (leg := Record.discLeg Cat K r) K (r.exprLegs K)
    (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K))
    (fun dJ' dJ h i tR tL j k => rotMapDisc'_rel Cat r.program (Record.discLeg Cat K r) cands hS K (r.exprLegs K) h i
      tR tL j k) 0 r.exprs List.Forall₂.nil
  exact forall₂_getD_of_rel ⟨Option.Rel.none, Option.Rel.none, rfl⟩ hF j

variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

/-- **The disc of every node of the family with seams has the facts of the earlier discs** (`DiscInv`). -/
theorem discInv_discAt' (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) (j : ℕ)
    (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r j = some Δ) :
    DiscInv Cat r.program P.X (r.exprLegs K) j Δ := by
  have hj : j < r.exprs.length := by
    by_contra hj
    unfold Record.discAt' at hΔ
    rw [List.getD_eq_default _ _ (by rw [partsFromWith_length]; simp; omega)] at hΔ
    cases hΔ
  refine ⟨discAt'_valid H hnc hS hj hΔ, piecesTyped_of_partsDen (discAt'_partsDen H hnc hrot hS hj hΔ),
    fun T hT => ?_⟩
  obtain ⟨⟨S, T'⟩, hL, rfl⟩ := Option.map_eq_some_iff.mp hT
  obtain ⟨Δ₀, hΔ₀, hr⟩ := discAt'_exists hS hΔ
  have hok := (parts_ok H hnc j hj S T' hL).1 Δ₀ hΔ₀
  refine ⟨(SeamRel.front hr).trans hok.2.2.1, fun c₁ c₂ hc => ?_⟩
  exact (SeamRel.placeable_iff hr _).mpr (hok.2.2.2 c₁ c₂ hc)

/-- **The local tensor in the port of every node of the family with seams has typed parts.** -/
theorem piecesTyped_port' (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) (j : ℕ)
    (t : Term Letter (Section14Composite.Piece P)) (ht : (Record.partsEnv' Cat K cands r j).port = some t) :
    PiecesTyped Cat r.program P.X t := by
  have hj : j < r.exprs.length := by
    by_contra hj
    unfold Record.partsEnv' at ht
    rw [List.getD_eq_default _ _ (by rw [partsFromWith_length]; simp; omega)] at ht
    cases ht
  rw [(nodeRel_partsEnv' hS j).2.2] at ht
  exact piecesTyped_of_partsDen ((nodes_val H hnc hrot j hj).2.2 t ht).1

/-- **The root node of a record has an expansion where the family with seams has a disc at it**, with any legs: the
disc of the root marks the wires as the expansion with markers does, which is then defined, and whether an expansion
is defined does not depend on the legs. -/
theorem plusFrom_root_ne_none (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K)
    {Δ' : Disc Letter (Section14Composite.Piece P)}
    (hΔ' : Record.discAt' Cat (Record.discLeg Cat K r) cands K r r.rootNode = some Δ')
    (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) :
    (Cat.plusFrom r.program legT K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none ≠ none := by
  have hi : r.rootNode < r.exprs.length := by
    by_contra hj
    unfold Record.discAt' at hΔ'
    rw [List.getD_eq_default _ _ (by rw [partsFromWith_length]; simp; omega)] at hΔ'
    cases hΔ'
  obtain ⟨Δ, hΔ, -⟩ := discAt'_exists hS hΔ'
  have hb := partsAt_bitsIncl Cat (Record.discLeg Cat K r) K r
    (fun i hi => nodeBitsIncl_step H hnc hrot hl hold hcov i hi) r.rootNode hi
  obtain ⟨x, hx, -⟩ := hb.1 Δ hΔ
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := Cat.legTag r.program) (leg₂ := legT) K
    (r.exprLegs K) r.exprs 0 List.Forall₂.nil) r.rootNode
  unfold Record.plusAt at hx
  rw [hx] at hrel
  intro h
  rw [h] at hrel
  cases hrel

end Facts

/-! ## Two facts on the words of the ports -/

section Words

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The flattened port of a node of the program carries its spelled string.** -/
theorem portWordAt_flatAddr_false {p : ℕ} (hp : p < ws.length) :
    portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false) = Cat.flatW (ws.word p) := by
  simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW]

theorem pws_dualPorts_itemPorts (it : Item) :
    Cat.pws ws (dualPorts (Cat.itemPorts ws it)) = Cat.pws ws (Cat.itemPorts ws it.dual) := by
  cases it with
  | node i b =>
      cases b <;> simp [PlusCatalogue.itemPorts, Item.dual, dualPorts, PlusCatalogue.pws]
  | wire a =>
      have hw : ∀ w : Word, (∀ l ∈ w, l ∈ Cat.letters) →
          (w.map fun l => (Cat.leafAddr ws l, false)).flatMap (portWordAt (Cat.plusProgram ws)) = w := by
        intro w hw
        induction w with
        | nil => rfl
        | cons l w ih =>
            simp only [List.map_cons, List.flatMap_cons]
            rw [ih fun x hx => hw x (by simp [hx])]
            simp [portWordAt, Cat.word_leafAddr ws l (hw l (by simp))]
      have hd : ∀ w : Word, (∀ l ∈ w, l ∈ Cat.letters) →
          (w.reverse.map fun l => (Cat.leafAddr ws l, true)).flatMap (portWordAt (Cat.plusProgram ws)) =
            WordNode.dualWord w := by
        intro w hw
        induction w with
        | nil => rfl
        | cons l w ih =>
            simp only [List.reverse_cons, List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
              List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [ih fun x hx => hw x (by simp [hx])]
            simp [portWordAt, Cat.word_leafAddr ws l (hw l (by simp)), WordNode.dualWord]
      simp only [PlusCatalogue.itemPorts, Item.dual, dualPorts, PlusCatalogue.pws, List.map_reverse, List.map_map]
      rw [hw _ (Cat.wl_listed _), Cat.wl_dual]
      have := hd (Cat.wl a) (Cat.wl_listed _)
      simpa [Function.comp_def] using this

/-- **The dual ports of a list of items carry the letters of the dual items.** -/
theorem pws_dualPorts_ports : ∀ l : List Item,
    Cat.pws ws (dualPorts (Cat.ports ws l)) = discLetters Cat ws (dualItems l)
  | [] => rfl
  | it :: l => by
      have ih := pws_dualPorts_ports l
      have h1 := pws_dualPorts_itemPorts Cat ws it
      simp only [discLetters, PlusCatalogue.ports, dualItems, PlusCatalogue.pws, dualPorts, List.flatMap_cons,
        List.reverse_append, List.map_append, List.flatMap_append, List.reverse_cons, List.map_cons, List.map_nil,
        List.flatMap_nil, List.append_nil] at ih h1 ⊢
      rw [ih, h1]

end Words

section Concrete

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations
  SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 1000000 in
/-- **The root clause of the simulation at the expansion of a record, from the steps at its nodes** (Lemma 14.36, with
Lemma 14.43): under the hypotheses of the value of the discs, where the wires of the seams exist, with the step of the
induction at every node and the keys of the maps of rotated forms, the closed text of
the expansion and the closed text of the disc of the root node of the family with seams agree at the lift `1` at every
valuation of `A`, read through their keys; the root node has an expansion since the disc of the root marks the wires.
-/
theorem rootSim_of_valueHyps (cands : Bool → List Letter)
    (A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))))
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record}
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands r.rootNode)
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m
      (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) r)
    (hnc : NoColourLegs (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (hrot : RotLaws (concreteCat X) dimE (recordKit X Cp.tagPeriod))
    (hS : SeamWiresExist (concreteCat X) r.program cands)
    (hstep : ∀ i e, r.exprs[i]? = some e →
      NodeSimStepCI' (concreteCat X) (recordKit X Cp.tagPeriod) r.program (plusPTData X (routeTyping X) (concExtra X))
        (plusX X (routeTyping X) (concExtra X)) A
        ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (r.exprLegs (recordKit X Cp.tagPeriod))
        (Record.gapPlan (concreteCat X) (recordKit X Cp.tagPeriod) r) cands rotT rotD i e)
    (hrotT : RotTextKeysOK (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (recordKit X Cp.tagPeriod) rotT
      (r.exprLegs (recordKit X Cp.tagPeriod)))
    (hrotD : RotDiscLeavesOK' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD)
    (hl : (concreteCat X).WordsListed r.program) (hold : (concreteCat X).OldWords r.program)
    (hcov : r.Covered (concreteCat X) (recordKit X Cp.tagPeriod)) :
    RootSim A (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD r.rootNode) t.E tD.E t.ps tD.ps :=
  rootSim_of_nodeSteps cands A rotT rotD t tD hroot hstep (fun _ _ he hne j o a => runLeg_eq_discLeg_of_ne he hne j o a)
    (discInv_discAt' H hnc hrot hS) (piecesTyped_port' H hnc hrot hS) hrotT hrotD
    (plusFrom_root_ne_none H hnc hrot hS hl hold hcov hroot _)

end Concrete

end SymPlGH.Paper.Section14Record
