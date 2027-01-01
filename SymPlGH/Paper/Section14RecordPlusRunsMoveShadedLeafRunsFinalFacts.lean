module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWUnrotFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxExports
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordProgramRouteTest
public import SymPlGH.Paper.Section14RecordPlusValueLaws

/-!
# The runs of the shaded doubled leaf: the facts of the record after the box in the final digon (proof of
Lemma 14.23, Lemma 14.40)

At a record of the run where the shaded doubled leaf applies in the final digon, the record after the box has the
facts that the first retirement reads (`SLBoxedFacts`): it extends the content of `W` after the retirement of the
closed tree of the leaf and has the program and the expressions of the record after the move, so its words are listed
and old and it is typed, covered and backward; the rotated content and the regrouped box are nodes of their
expressions, the fresh crossings lie on the program of the block and are ports of the expressions, and the items read
after the box lie on the program of the rotated content and read the letters before the block
(`slBoxed_progFacts`). The keys of the fresh crossings are distinct and lie above the keys of the record before the box,
so they are fresh and the items that `W` and the box face read have distinct keys and sides; the crossings keep their
nodes and meet no readout leaf (`Record.slBoxRec_crossFacts`). The face `W` and the box face have their tracks and the
record keeps the cover of its faces (`slBoxRec_faceFacts_final`). So the facts hold (`slBoxedFactsFinal_holds`), in
particular at the matrix of the datum (`concrete_slBoxedFactsFinal`). From them the record before the last retirement
keeps the cover of its faces (`slHubDone_cover_of`, `slHubCoverFinal_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

/-- **The facts of the record after the box in the final digon, from the tracks of its two faces and the cover of its
faces.** -/
theorem slBoxedFacts_of_faceFacts (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {x : Input D} {r r' : Record} {d N : ℕ} (hH : Holds D K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (htW : ∃ tB, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 0
      (slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) tB)
    (htD : ∃ tD, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 1
      (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD)
    (hcover : FaceCover Cat K (r.slBoxRec ops scale r' d N)) :
    SLBoxedFacts Cat K ops scale r r' d N := by
  obtain ⟨hext, hWL', hOW', hT, hC, hB, hn₂, hnD, hnVp, hzn, hi₀, hroots⟩ :=
    slBoxed_progFacts ops test scale hWL hOW hH ha hop hH' hcov' hfin hside hN
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h := slShape_of_denotes hde hu hI ha
  have hWE := slWEnds_of_denotes hde hu hI ha
  obtain ⟨hWF, -, -, -⟩ := slPreBox_facts_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH ha hPG hFCG hop hH' hcov'
  -- the crossings of the record before the box
  have hPk := Record.slPreBox_keys_nodup ops r' hI h (d := d)
  have hcuP : ∀ κ p p', (κ, p) ∈ Record.crossingItems (r.slPreBox ops r' d) →
      (κ, p') ∈ Record.crossingItems (r.slPreBox ops r' d) → p = p' := fun κ p p' h₁ h₂ =>
    crossing_node_unique hPk h₁ h₂
  have hdisjP : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (r.slPreBox ops r' d) →
      (κ, p', d') ∈ Record.readoutItems (r.slPreBox ops r' d) → False := fun κ p p' d' h₁ h₂ =>
    cross_read_disjoint hPk h₁ h₂
  have hNV : ∀ x ∈ r.slBoxPs ops scale r' d N, x.2 < r'.program.length := by
    intro x hx
    have h₁ := Record.slBoxPs_lt_NV ops scale hI d N r' x hx
    obtain ⟨m, hm⟩ := Record.slNV_prog ops scale test hop hN
    rw [hm, List.length_append]
    exact lt_of_lt_of_le h₁ (by show (r.slNV ops scale d N).2.length ≤ _; omega)
  obtain ⟨hcu, hcrl, hdisj⟩ := Record.slBoxRec_crossFacts ops scale r r' d N hcuP hWF.crossLt hdisjP hNV
  exact
    { ext := hext
      wordsListed := hWL'
      oldWords := hOW'
      typed := hT
      covered := hC
      backward := hB
      n₂ := hn₂
      nD := hnD
      nVp := hnVp
      zn := hzn
      zk := Record.slBox_zk ops scale r r' d N hWE.W_lt
      i₀ := hi₀
      trackW := htW
      trackD := htD
      cu := hcu
      crl := hcrl
      disj := hdisj
      keys := Record.slBoxPs_keys_nodup ops scale r r' d N
      nd := Record.slBox_nd ops scale r r' d N hWE.W_lt hWF.keyed
      cover := hcover
      fresh := Record.slBoxTrees₀_fresh ops scale r r' d N
      roots := hroots }

/-- **The facts of the record after the box in the final digon** (see the head of the file). -/
theorem slBoxedFactsFinal_holds : SLBoxedFactsFinal D Cat K Kt letters decs PM ops test scale := by
  intro hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH ha hPG _hRS hFCG hop hH' hcov' hfin hside hN
  obtain ⟨htW, htD, hcover⟩ := slBoxRec_faceFacts_final D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF
    hWL hOW laws hBF x r r' d N hH ha hPG hFCG hop hH' hcov' hfin hside hN
  exact slBoxedFacts_of_faceFacts hCat hNew hK htr hF hWL hOW hH ha hPG hFCG hop hH' hcov' hfin hside hN htW htD hcover

/-- **The record before the last retirement of the final digon keeps the cover of its faces.** -/
theorem slHubCoverFinal_holds : SLHubCoverFinal D Cat K Kt letters decs PM ops test scale := by
  intro hCat hNew hK htr hF hWL hOW laws PL hrot M hbl hBF x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨htW, htD, hcover⟩ := slBoxRec_faceFacts_final D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF
    hWL hOW laws hBF x r r' d N hH ha hPG hFCG hop hH' hcov' hfin hside hN
  exact slHubDone_cover_of hCat hNew hK hF hWL hOW laws PL hrot M hbl hBF hH ha hop hH' hcov' hfin hside hN hN'
    (slBoxedFacts_of_faceFacts hCat hNew hK htr hF hWL hOW hH ha hPG hFCG hop hH' hcov' hfin hside hN htW htD hcover)

end Holds

open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period') (W : RouteWireSystem X)

/-- **The facts of the record after the box in the final digon at the matrix of the datum.** -/
theorem concrete_slBoxedFactsFinal :
    SLBoxedFactsFinal D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar :=
  slBoxedFactsFinal_holds

end Route

end SymPlGH.Paper.Section14Record
