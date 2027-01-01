module

public import SymPlGH.Paper.Section14PlusRotOneCodes
public import SymPlGH.Paper.Section14PlusRootInputKeyCov
public import SymPlGH.Paper.Section14PlusRunRecordFacts
public import SymPlGH.Paper.Section14PlusRotRunShapes
public import SymPlGH.Paper.Section14PlusRotStartRoot

/-!
# The blocks of the code of `1` at the variables of the disc of the root with no key of the expansion
(proof of Lemma 14.36)

At a variable of the closed text of the disc of the root of the family with the seams keyed as a local tensor of a map
of a rotated form (`.rot i j none`), the kind of its label is a slot permutation, so the code of the list `1` has a
block there (`rotFill_plusFillTuple`). So where every variable of the disc with no key of the expansion is keyed so,
the code of `1` has a block at each of them.

* `kindBlocks_one_of_unkeyed`: **the code of `1` has a block at every variable of the disc with no key of the
  expansion**, where each such variable is keyed so;
* `keyVarMap_none_rotNone`: at the closed record of an outcome of the run, every variable of the disc of the root with
  the seams with no key of the expansion is keyed as a local tensor of a map of a rotated form: its key is a key
  `.rot i j o` or a key of the expansion (`discKeys'_rotOrIn`), the expansion lists its variables by its keys, and no
  key of the disc is `.rot i j (some o)` (`discKeys'_noSome`);
* `kindBlocks_one_root`: the code of `1` has a block at every variable of the disc of the root with no key of the
  expansion, at the closed record of an outcome of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

set_option maxHeartbeats 2000000 in
/-- **The code of `1` has a block at every variable of the disc with no key of the expansion**, where each such
variable is keyed as a local tensor of a map of a rotated form. -/
theorem kindBlocks_one_of_unkeyed (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (z₀ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
    (hcov : ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
      ∃ i j, 𝐤𝐃[v.val]? = some (.rot i j none)) :
    ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
      ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
        (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
          1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)).isSome := by
  intro v hv
  obtain ⟨i, j, hij⟩ := hcov v hv
  rw [rotFill_plusFillTuple cands root tD hroot (Z := Unit)
    (fun _ _ => some (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)) (fun _ => z₀)
    (fun _ _ _ _ _ => rfl) () v i j hij]
  rfl

/-- The kit of the record. -/
local notation "𝐊" => recordKit X Cp.tagPeriod

/-- The keys of the disc of the node `root` of the family with the seams of `D⁺`. -/
local notation "𝐤𝐃ₛ" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

set_option maxHeartbeats 4000000 in
/-- **Every variable of the disc of the root with the seams with no key of the expansion is keyed as a local tensor of
a map of a rotated form**, at the closed record of an outcome of the run, read with the legs of the discs. -/
theorem keyVarMap_none_rotNone {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) :
    ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = none →
      ∃ i j, 𝐤𝐃ₛ[v.val]? = some (.rot i j none) := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hne : ∀ p < r.program.length, r.program.word p ≠ [] := hinv.wordsNonempty
  have hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt →
      (concreteCat X).ports r.program cJ.1 ≠ [] :=
    fun _ _ _ _ _ _ _ _ _ _ hn => rotNodeAt_ports_ne_nil (concreteCat X) 𝐊 hF.value.rots hne hn
  have hcov := discKeys'_rotOrIn hF.value.laws.fold.trW_nil hF.value.laws.fold.trW_append
    (fun i tR tL j k => rotSide_wire (concreteCat X) 𝐊 hF.value.rots hne (fun W w => recordTransport_inv_shape X W w))
    (plusSeamCands X) root
  have hT : 𝐤𝐓 = (textKeysFrom (concreteCat X) r.program ((concreteCat X).stdLegS r.program
      (Record.fwdOut (concreteCat X) 𝐊 r) (Record.runStarts (concreteCat X) 𝐊 r)) 𝐊
      (rotTextKeys (concreteCat X) r.program (r.exprLegs 𝐊)) 0 [] r.exprs).getD root [] := by
    unfold Record.textKeys; rw [hF.rootEq]
  rw [← hT] at hcov
  have hD := discDLeaf_root' (Cat := concreteCat X) (K := 𝐊) (r := r) (plusSeamCands X) root tD.Δ hroot
  have hpsD0 : tD.ps.length =
      (plusVarLeaves (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) _
  have hpsD : tD.ps.length = 𝐤𝐃ₛ.length := hpsD0.trans hD.length_eq.symm
  have hroot' : tD.IsRoot' (plusSeamCands X) r.rootNode := hF.rootEq ▸ hroot
  have hne' := plusFrom_root_ne_none hF.value hF.noColour hF.rotLaws hF.seams hF.wordsListed hF.oldWords hF.covered
    hroot' ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) 𝐊 r) (Record.runStarts (concreteCat X) 𝐊 r))
  intro v hv
  obtain ⟨key, hk⟩ : ∃ key, 𝐤𝐃ₛ[v.val]? = some key :=
    ⟨_, List.getElem?_eq_getElem (hpsD ▸ v.2)⟩
  cases hox : (PlusCatalogue.plusFrom (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) 𝐊 r) (Record.runStarts (concreteCat X) 𝐊 r))
      𝐊 (r.exprLegs 𝐊) 0 [] r.exprs).getD r.rootNode none with
  | none => exact absurd hox hne'
  | some x₀ =>
      have hc : runText X Cp r = x₀ := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ 𝐊
          (r.exprLegs 𝐊) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hTr := textTrans_root (Cat := concreteCat X) (K := 𝐊) (r := r) _ hox
      have hpsT : t.ps.length = 𝐤𝐓.length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc, plusVarCount_eq_length
          (S := (plusRD X (routeTyping X) (concExtra X)).signature) x₀]
        exact hTr.length_eq.symm
      have hnot : key ∉ 𝐤𝐓 := by
        intro hm
        unfold keyVarMap at hv
        rw [hk] at hv
        simp only at hv
        split at hv
        · cases hv
        · rename_i hn
          exact hn (hpsT ▸ List.idxOf_lt_length_of_mem hm)
      rcases hcov key (List.mem_of_getElem? hk) with ⟨i, j, o, rfl⟩ | hm
      · cases o with
        | none => exact ⟨i, j, hk⟩
        | some o =>
            exact absurd rfl (discKeys'_noSome (plusSeamCands X) root hports _ (List.mem_of_getElem? hk) i j o)
      · exact absurd hm hnot

set_option maxHeartbeats 2000000 in
/-- **The code of `1` has a block at every variable of the disc of the root with the seams with no key of the
expansion**, at the closed record of an outcome of the run, read with the legs of the discs. -/
theorem kindBlocks_one_root {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (z₀ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) :
    ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = none →
      ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
        (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
          1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)).isSome :=
  kindBlocks_one_of_unkeyed (plusSeamCands X) root t tD hroot z₀ (keyVarMap_none_rotNone H h t tD hroot)

end SymPlGH.Paper.Section14Record
