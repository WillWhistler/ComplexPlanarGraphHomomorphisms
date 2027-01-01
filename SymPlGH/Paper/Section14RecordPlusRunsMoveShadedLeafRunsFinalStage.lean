module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAssembly

/-!
# The runs of the shaded doubled leaf in the final digon, assembled (Lemma 14.9(b), proof of Lemma 14.23)

In the final digon the record has four darts and one face (`sl_final_shape`). From the record before the box the
box of the closed tree of the leaf leads to the record after the box (`SLBoxStage`); with the facts of the two faces of
the record after the box (`SLBoxedFacts`) the first retirement leads to the record after it (`Record.slFin₁`,
`Record.slFinal_firstMerge`); and the box and the retirement of the closed tree of the hub lead from there to the
record after the move (the statement `SLHubStage`). So the final digon keeps the runs of the diagram
(`slBoxFinalStage_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Shape

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A record without vertex trees that describes a state has no dart.** -/
theorem count_zero_of_denotes {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {nm : Naming}
    {st : OState Dt} (hd : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hv : r.vertexTrees = []) :
    r.graph.count = 0 := by
  obtain ⟨-, ⟨e, -, -, -, -, -, ⟨vs, hvs, hF⟩, -⟩, -⟩ := hd
  rw [hv] at hF
  have h0 : vs = [] := List.forall₂_nil_right_iff.mp hF
  subst h0
  have hverts : st.verts = [] := (List.Perm.nil_eq hvs).symm
  by_contra hne
  have z := e.symm ⟨0, Nat.pos_of_ne_zero hne⟩
  have hc := hu.records.vertCover z
  rw [hverts] at hc
  simp at hc

/-- **The record of the final digon has four darts and the one face `W`.** -/
theorem sl_final_shape (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {x : Input D} {r r' : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hfin : r.graph.slFinal d = true) :
    r.faces.length = 1 ∧ Section14Record.faceOf r (r.graph.L d) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
  obtain ⟨-, hg, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  have hvt : r'.vertexTrees = [] := by
    rcases hcase with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
    · exact hv
    · rw [hfin] at hf'; cases hf'
  have h0 := count_zero_of_denotes hden' hu' hvt
  have h4 := slCode_count hde ha
  rw [← hg, h0] at h4
  exact sl_final_faces hde hu ha hfin (by omega)

end Shape

section Facts

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "BOX" => slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
  (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
set_option hygiene false in
local notation "NV" => slRetNV ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
  (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale r' d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale r' d N

/-- **The facts of the two faces of the record after the box** that the first retirement of the final digon reads:
the record extends the retirement and is typed and covered, `W` reads the far sides of the fresh crossings and then
`S_h M'`, the box face reads `C_r` and the near sides backwards, the fresh crossings are fresh and reached from the
expressions, and the record keeps the cover of its faces. -/
structure SLBoxedFacts (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record) (d N : ℕ) :
    Prop where
  ext : (r.slRf₃ ops scale d N).1.Extends (SB)
  wordsListed : Cat.WordsListed (SB).program
  oldWords : Cat.OldWords (SB).program
  typed : (SB).WellTyped K
  covered : (SB).Covered Cat K
  backward : Backward (SB).program
  n₂ : (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length
  nD : (BOX).2.node < (BOX).1.exprs.length
  nVp : ∀ x ∈ PS, x.2 < (NV).2.length
  zn : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.node < (r.slRf₂ ops d).1.program.length
  zk : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.key ∉ (PS).map Prod.fst
  i₀ : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
    slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d)
  trackW : ∃ tB, Record.FaceTrack K (SB) 0 (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) tB
  trackD : ∃ tD, Record.FaceTrack K (SB) 1 (r.slBoxCr d ++ (slNearIts (PS)).reverse) tD
  cu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (SB) → (κ, p') ∈ Record.crossingItems (SB) → p = p'
  crl : ∀ κ p, (κ, p) ∈ Record.crossingItems (SB) → p < (SB).program.length
  disj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (SB) → (κ, p', d') ∈ Record.readoutItems (SB) → False
  keys : ((PS).map Prod.fst).Nodup
  nd : (((slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) ++ (r.slBoxCr d ++ (slNearIts (PS)).reverse)).map
    RItem.vacPair).Nodup
  cover : FaceCover Cat K (SB)
  fresh : ∀ κ ∈ (PS).map Prod.fst, κ ∉ (((r.slBoxTrees₀ d).map Prod.snd ++
    (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys)
  roots : ∀ x ∈ PS, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ x.2

variable {Cat K}

/-- **The first retirement of the final digon**, from the facts of the record after the box. -/
theorem SLBoxedFacts.firstMerge {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} {r r' : Record}
    {d N : ℕ} (H : SLBoxedFacts Cat K ops scale r r' d N) (hflen : r.faces.length = 1)
    (hW0 : Section14Record.faceOf r (r.graph.L d) = 0) (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hr : PlusRunInvW Cat K (SB)) : PlusRunInvW Cat K (r.slFin₁ ops scale r' d N) := by
  obtain ⟨tB, htB⟩ := H.trackW
  obtain ⟨tD, htD⟩ := H.trackD
  exact Record.slFinal_firstMerge ops scale hflen hW0 htr H.ext H.wordsListed H.oldWords H.typed H.covered hF
    H.backward H.n₂ H.nD H.nVp H.zn H.zk H.i₀ htB htD H.cu H.crl H.disj H.keys H.nd H.cover H.fresh H.roots hr

end Facts

section Stages

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the record after the box in the final digon**, at the records of the run where the move applies. -/
def SLBoxedFactsFinal : Prop :=
  Cat.FlatRename → Cat.FlatNew → K.DetachedLocal → Cat.TransColour → Cat.FlatCat → (∀ ws, Cat.WordsListed ws) →
  (∀ ws, Cat.OldWords ws) → KitLaws Kt letters decs → DetachedBoxForm K Kt letters decs test scale →
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      SLBoxedFacts Cat K ops scale r r' d N

/-- **The box and the retirement of the closed tree of the hub**, in the final digon: from the runs of the diagram at
the record after the first retirement to those at the record after the move. -/
def SLHubStage : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    PlusRunInvW Cat K (r.slFin₁ ops scale r' d N) → PlusRunInvW Cat K r'

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The final digon keeps the runs of the diagram** (see the head of the file). -/
theorem slBoxFinalStage_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedFactsFinal D Cat K Kt letters decs PM ops test scale)
    (hHub : SLHubStage D Cat K Kt letters decs PM ops test scale) :
    SLBoxFinalStage D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hpre
  obtain ⟨⟨N, hN⟩, -⟩ := shadedLeafOp_some ops test scale hop
  have hbox := hBox x r r' d N hH ha (fun _ => hside) hPG hR hNS hFCG hop hH' hcov' hN hpre
  obtain ⟨hflen, hW0⟩ := sl_final_shape ops test scale hH ha hop hH' hfin
  have h₁ := (hFacts hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH ha hPG hR hFCG hop hH' hcov' hfin hside hN).firstMerge
    hflen hW0 htr hF hbox
  exact hHub x r r' d N hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN h₁

end Stages

end SymPlGH.Paper.Section14Record
