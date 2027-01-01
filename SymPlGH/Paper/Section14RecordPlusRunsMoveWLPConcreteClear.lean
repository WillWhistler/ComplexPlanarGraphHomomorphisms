module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexRunsFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexContentSteps
public import SymPlGH.Paper.Section14RecordMoveClearVertexSpotOfState
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusDatumFacts

/-!
# The clearing before the unshaded doubled leaf keeps the invariant of the expansion and the cover of the faces
(Theorem 14.10, Lemma 14.11, Lemma 14.23)

The clearing before the unshaded doubled leaf at the dart `d` is the clearing of the vertex `P_x` at
`R (L d)` (`wlpClear`), a place of the clearing of the record (`wlpClear_clearSpot`). For a catalogue whose words
are listed and old and whose transports keep the colour letters:

* `plusInv_clearVertex_of`: the clearing of a vertex keeps the invariant of the expansion, from the invariant and the
  cover of the faces before it;
* `wlpClearPlusF_of`, `wlpClearCover_of`: the clearing before the unshaded doubled leaf keeps the invariant of the
  expansion and the cover of the faces;
* `concrete_wlpClearPlusF`, `concrete_wlpClearCover`: both at the matrix of the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Spot

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The clearing before the unshaded doubled leaf is at a place of the clearing**: at the dart `d` of the lift of
a state the record describes, the vertex `P_x` at `R (L d)`. -/
theorem wlpClear_clearSpot {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {c d : Dt} (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hR : RunInv K r) (hI : StageInv K letters r) (h : WLPAt (st.liftAt c) d) :
    ClearSpot r (r.graph.R (r.graph.L (e d).val)) := by
  have eL : ∀ y, r.graph.L (e y).val = (e (st.S.left y)).val := fun y => (hD.2.1.1 y).symm
  have eR : ∀ y, r.graph.R (e y).val = (e (st.S.right y)).val := fun y => (hD.2.1.2.1 y).symm
  have hxe : (e (st.S.right (st.S.left d))).val = r.graph.R (r.graph.L (e d).val) := by rw [eL, eR]
  obtain ⟨vh, hvh, hxh, -, -, -⟩ := hub_lookup hD hu (st.S.right (st.S.left d))
  have hs := clearSpot_of_denotesE hu hD hI hvh hxh h.black_r₂
    (fun hi => hR.normal.1 _ (List.getElem_mem hi))
  rw [hxe] at hs
  exact hs

end Spot

section Clear

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The clearing of a vertex keeps the invariant of the expansion** (Theorem 14.10, Lemma 14.23), from the
invariant and the cover of the faces before it, for a catalogue whose words are listed and old and whose transports
keep the colour letters. -/
theorem plusInv_clearVertex_of (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hK : K.DetachedLocal) {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hS' : StageInv K letters (r.clearVertex x))
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) : PlusInv Cat K (r.clearVertex x) := by
  cases hdat : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hdat]
    rw [e]; exact hP
  | some v =>
    obtain ⟨ρ, ch, gp, ws⟩ := v
    have hfc := (clearGrown_plusCover Cat K hCat hNew hK hS x ⟨hP, hFC⟩).2
    exact plusInv_clearVertex Cat K hCat hNew hF hK hs hS hfs (hWL _) (hOW _) hP hFC hdat hS'
      (cvBlockFields_of hCat hNew hK hF hs hS hS' hfs hP.covered (hWL _) (hOW _) hfc hdat)
      (formsRun_clearVertex htr hCat hNew hK hs hS hS' (hWL _) (hOW _) hP)

variable (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The clearing before the unshaded doubled leaf keeps the invariant of the expansion** (Lemma 14.11 with
Lemma 14.23), from the invariant and the cover of the faces before it. -/
theorem wlpClearPlusF_of (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    WLPClearPlusF Cat Kt K letters decs PM := by
  intro hF hCat hNew hK Dt _ _ st r nm e ds c d laws hD hu hR hon hfs hp spot hoi h nm' e' hD' he' hS' hfs' hg hsh
    hP hFC
  have hI := hR.stageInv (letters := letters) hon
  exact plusInv_clearVertex_of Cat K htr hWL hOW hCat hNew hF hK (wlpClear_clearSpot hD hu hR hI h) hI hfs hS' hP hFC

/-- **The clearing before the unshaded doubled leaf keeps the cover of the faces** (Lemma 14.11 with Lemma 14.23). -/
theorem wlpClearCover_of (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    WLPClearCover Cat Kt K letters decs PM := by
  intro hF hCat hNew hK Dt _ _ st r nm e ds c d laws hD hu hR hon hfs hp spot hoi h nm' e' hD' he' hS' hfs' hg hsh
    hP hFC _
  have hI := hR.stageInv (letters := letters) hon
  exact faceCover_clearVertex hF hCat hNew hK (wlpClear_clearSpot hD hu hR hI h) hI hS' hfs (hWL _) (hOW _)
    (hWL _) (hOW _) hP hFC

end Clear

section Route

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The clearing before the unshaded doubled leaf keeps the invariant of the expansion at the matrix of the
datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpClearPlusF :
    WLPClearPlusF (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) :=
  wlpClearPlusF_of (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))

/-- **The clearing before the unshaded doubled leaf keeps the cover of the faces at the matrix of the datum**
(Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpClearCover :
    WLPClearCover (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) :=
  wlpClearCover_of (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
