module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxExports
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxTreeFacts

/-!
# The runs of the shaded doubled leaf: the facts of the record after the box away from the final digon (proof of
Lemma 14.23, Lemma 14.40)

At a record of the run where the shaded doubled leaf applies away from the final digon, the record after the box has
the facts that the merge of `W` with the box reads (`SLBoxedMergeFacts`), given the tracks of its two faces and the
cover of its faces (the statement `SLBoxedTracksNonfinal`): it has the program and the expressions of the record after
the move; the content of `W`, the regrouped box and the fresh crossings lie on their programs; the items of `W` and
of the box face are those of the record before the box, whose items are keyed, and the keys of the trees are distinct;
the fresh keys are fresh; and the facts of the closings and of the nodes written after the content before the closings
hold (`slBoxedMergeFacts_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The tracks of the two faces of the record after the box and the cover of its faces**, away from the final
digon: `W` reads the far sides of the fresh crossings and then `S_h M'`, the box face reads `C_r` and the near sides
backwards, each with a list of target items, and the record keeps the cover of its faces. -/
def SLBoxedTracksNonfinal : Prop :=
  Cat.FlatRename → Cat.FlatNew → K.DetachedLocal → Cat.TransColour → Cat.FlatCat → (∀ ws, Cat.WordsListed ws) →
  (∀ ws, Cat.OldWords ws) → KitLaws Kt letters decs → DetachedBoxForm K Kt letters decs test scale →
    ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r →
    Applies r .shadedLeaf d → PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = false → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      (∃ tB, Record.FaceTrack K (r.slBoxRec ops scale r' d N) (Section14Record.faceOf r (r.graph.L d))
        (slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) tB) ∧
      (∃ tD, Record.FaceTrack K (r.slBoxRec ops scale r' d N) r.faces.length
        (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD) ∧
      FaceCover Cat K (r.slBoxRec ops scale r' d N)

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The facts of the record after the box away from the final digon** (see the head of the file). -/
theorem slBoxedMergeFacts_holds (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hTr : SLBoxedTracksNonfinal D Cat K Kt letters decs PM ops test scale) :
    SLBoxedMergeFactsNonfinal D Cat K Kt letters decs PM ops test scale := by
  intro hCat hNew hK htr hF hWL hOW x r r' d N hH ha hPG hRS hFCG hop hH' hcov' hfin hN
  obtain ⟨htW, htD, hcover⟩ := hTr hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH ha hPG hRS hFCG hop hH' hcov' hfin hN
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h := slShape_of_denotes hde hu hI ha
  have hFS := slFaceShape_of_denotes hde hu hI ha hfin
  have hWE := slWEnds_of_denotes hde hu hI ha
  have hW := hFS.W_lt
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  obtain ⟨hWF, -, -, -⟩ := slPreBox_facts_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH ha hPG hFCG hop hH' hcov'
  obtain ⟨hT, hC, hB, hWL', hOW'⟩ := Record.slBoxRec_RFacts ops scale r r' d N hI'.typed hcov' hI'.backward
    (hWL _) (hOW _)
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
  obtain ⟨hab, hpf⟩ := Record.slBoxMerge_absent ops scale test hCat hNew hK hI hWE hop hN hI'.exprBackward hC
  exact
    { wordsListed := hWL'
      oldWords := hOW'
      typed := hT
      covered := hC
      backward := hB
      n₂ := Record.slRf₂_node_lt ops hI hWE
      nD := slRetBox_node_lt ops scale _ _ _ _ _ _ _ _
      nVp := Record.slBoxPs_lt_NV ops scale hI d N r'
      zn := Record.slBox_zn ops hI d
      zk := Record.slBox_zk ops scale r r' d N hW
      i₀ := Record.slBox_i₀_all ops hI d hRL hFF
      trackW := htW
      trackD := htD
      cu := hcu
      crl := hcrl
      disj := hdisj
      preKeyed := hWF.keyed
      cover := hcover
      fresh := Record.slBoxTrees₀_fresh ops scale r r' d N
      roots := Record.slBoxMerge_roots ops scale test hop hfin hN
      closes := Record.slBoxMerge_closes ops test scale hH ha hfin hop
      stubRoots := Record.slBoxMerge_stubRoots ops scale test hop hfin hN
      absent := hab
      portsFree := hpf }

end SymPlGH.Paper.Section14Record
