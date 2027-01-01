module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupLow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedStage

/-!
# The runs of the shaded doubled leaf: the box regrouped along its output list keeps the runs, at a record of the run
(Lemma 14.39(d))

The statement `SLRegroupStage` holds (`slRegroupStage_holds`) given the facts of the box at the record with the cups of
`W` absorbed: the record is well typed and the content of the box face
has its expansion (`SLUncuppedTyped`, `SLUncuppedBoxExp`), the targets of the contents are as long as the readings
(`SLUncuppedTgtLen`), a key is absent (`SLUncuppedFreshKey`), and the ports of the target of the box carry the
occurrences of its content (`SLCoarsePorts`). The other facts are those of `Record.slUncupped_regroup_run`, the
content of the box being a node of its expressions (`Record.slCoarse_node_lt`) and the regrouped box extending the
record (`Record.slBoxR_ext_uncupped`). For an empty output list the box is not regrouped, and the two records are
the same (`Record.slRegrouped_eq_of_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem Record.sameDiagram_refl_rg {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {r : Record} :
    Record.SameDiagram Cat K r r :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ h => h⟩

/-- **For an empty output list the box is not regrouped.** -/
theorem Record.slRegrouped_eq_of_nil {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)
    (hcs : r.slOutList d = []) :
    r.slRegrouped ops scale R d N = r.slUncupped ops scale R d N := by
  have hb : (r.slBoxR ops scale d N).2.node = (r.slCoarse ops scale d N).2.node := by
    rw [Record.slBoxR_eq]
    show (slRegroup (r.slOutList d) (r.slCoarse ops scale d N)).2.node = _
    unfold slRegroup
    rw [if_pos hcs]
  unfold Record.slRegrouped
  rw [hb]
  rfl

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- The premises of `SLRegroupStage` at the record `r` of the run, the record `r'` after the move, the dart `d` and the
wire `N`. -/
def SLRegroupAt (x : Input D) (r r' : Record) (d N : ℕ) : Prop :=
  Holds D K Kt letters decs PM x r ∧ Applies r .shadedLeaf d ∧
    (r.graph.slFinal d = true → r.graph.slSide d = true) ∧
    PlusInv Cat K (r.slGrow d) ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape ∧ FaceCover Cat K (r.slGrow d) ∧
    shadedLeafOpAt ops test scale r d = some r' ∧ Holds D K Kt letters decs PM x r' ∧ Record.Covered Cat K r' ∧
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N ∧
    (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d)

/-- **The record with the cups absorbed is well typed.** -/
def SLUncuppedTyped : Prop :=
  ∀ x r r' d N, SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    (r.slUncupped ops scale r' d N).WellTyped K

/-- **The content of the box face has its expansion** in the record with the cups absorbed. -/
def SLUncuppedBoxExp : Prop :=
  ∀ x r r' d N, SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    ∃ (X : CExpr Pd.R.signature) (tX : List Item),
      Record.ExpAt Cat K (r.slUncupped ops scale r' d N) (r.slCoarse ops scale d N).2.node X tX

/-- **The targets of the contents are as long as the readings**, before and after the regrouping. -/
def SLUncuppedTgtLen : Prop :=
  ∀ x r r' d N, SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    (∀ f < (r.slUncupped ops scale r' d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale r' d N).program)
        (Record.tagF Cat K (r.slUncupped ops scale r' d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale r' d N) f).length) ∧
    (runTgt (Cat.plusProgram (r.slUncupped ops scale r' d N).program)
      (Record.tagF Cat K (r.slRegrouped ops scale r' d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slRegrouped ops scale r' d N) r.faces.length).length

/-- **A key absent from the record with the cups absorbed.** -/
def SLUncuppedFreshKey : Prop :=
  ∀ x r r' d N, SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    ∃ K₀ : ℕ, (∀ p, (K₀, p) ∉ Record.crossingItems (r.slUncupped ops scale r' d N)) ∧
      (∀ p d', (K₀, p, d') ∉ Record.readoutItems (r.slUncupped ops scale r' d N)) ∧
      ∀ f < (r.slUncupped ops scale r' d N).faces.length,
        ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale r' d N) f, t.1 ≠ K₀

/-- **The ports of the target of the box carry the occurrences of its content**: the box reads its target port by
port, and every occurrence of an old node in the content is chained to one at the target. -/
def SLCoarsePorts : Prop :=
  ∀ x r r' d N, SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N →
    ∃ (S : Record) (wp : ℕ → ℕ × Bool) (W : List (ℕ × Bool)), S.program = r'.program ∧
      Record.BoxPorts Cat S (r.slTu₀ d) wp (r.sbParts d).sLL.2.length ∧
      boxPortList (r.slTu₀ d) wp = W ∧
      ∀ q, q < (r.sbParts d).sLL.2.length →
        FreshRepX Cat r'.program (Record.tagF Cat K (r.slUncupped ops scale r' d N) r.faces.length) W
          (Cat.flatAddr r'.program q)

/-- **The box regrouped along its output list keeps the runs, at a record of the run** (see the head of the file). -/
theorem slRegroupStage_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hTy : SLUncuppedTyped D Cat K Kt letters decs PM ops test scale)
    (hExp : SLUncuppedBoxExp D Cat K Kt letters decs PM ops test scale)
    (hLen : SLUncuppedTgtLen D Cat K Kt letters decs PM ops test scale)
    (hKey : SLUncuppedFreshKey D Cat K Kt letters decs PM ops test scale)
    (hPorts : SLCoarsePorts D Cat K Kt letters decs PM ops test scale) :
    SLRegroupStage D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN htgt
  by_cases hcs : r.slOutList d = []
  · rw [Record.slRegrouped_eq_of_nil ops scale r r' d N hcs]
    exact Record.RunLink.same Record.sameDiagram_refl_rg
  have hat : SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N :=
    ⟨hH, hA, hfs, hPG, hRS, hNS, hFCG, hop, hH', hcov', hN, htgt⟩
  obtain ⟨X, tX, hX⟩ := hExp x r r' d N hat
  obtain ⟨tl, tl'⟩ := hLen x r r' d N hat
  obtain ⟨K₀, hK₀c, hK₀r, hK₀s⟩ := hKey x r r' d N hat
  obtain ⟨S, wp, W, hSp, hP, hW, hFr⟩ := hPorts x r r' d N hat
  exact Record.slUncupped_regroup_run_low D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp
    x r r' d N hH hA hfs hPG hRS hFCG hop hH' hcov' hN htgt hcs
    (Record.slCoarse_node_lt ops scale r d N)
    (Record.slBoxR_ext_uncupped ops scale (Record.slBoxR_ext_out ops scale test hop hN))
    (hTy x r r' d N hat) hX tl tl' hK₀c hK₀r hK₀s hSp hP hW hFr

end Holds

end SymPlGH.Paper.Section14Record
