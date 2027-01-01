module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBClear
public import SymPlGH.Paper.Section14RecordNodesWBMove

/-!
# The records inside the clearing of the unshaded bigon (Lemma 14.39 (b))

The clearing of the unshaded bigon (`Record.wbClearRec`) passes through four records: the vertex of `d` cleared
(`Record.wbClearC₁`), the vertex of `φ d` cleared (`Record.wbClearC₂`), the first deleted corner passed
(`Record.wbClearC₃`) and the second one passed (`Record.wbClearC₄`); the crossing on the stem of `φ d` read by the
passage gives the cleared record. Each of the four keeps the invariants between the stages and the runs of the diagram,
is reached from the record before the move by a row of steps of the wiring record, and has its program written before
that of the cleared record (`wbClearStages_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The clearing at `i`, after the vertex of `i`. -/
def wbClearC₁ (r : Record) (i : ℕ) : Record := r.clearVertex i

/-- The clearing at `i`, after the vertices of `i` and `F i`. -/
def wbClearC₂ (r : Record) (i : ℕ) : Record := (r.clearVertex i).clearVertex (r.graph.F i)

/-- The clearing at `i`, after the first deleted corner is passed. -/
def wbClearC₃ (r : Record) (i : ℕ) : Record :=
  (r.wbClearC₂ i).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i

/-- The clearing at `i`, after the second deleted corner is passed. -/
def wbClearC₄ (r : Record) (i : ℕ) : Record :=
  (r.wbClearC₃ ops i).wbPassLast ops (r.graph.Linv (r.graph.Linv i)) i

/-- **The records inside the clearing** of the unshaded bigon at `i`. -/
def wbClearStages (r : Record) (i : ℕ) : List Record :=
  [r.wbClearC₁ i, r.wbClearC₂ i, r.wbClearC₃ ops i, r.wbClearC₄ ops i]

theorem wbClearRec_eq_flip (r : Record) (i : ℕ) : r.wbClearRec ops i = (r.wbClearC₄ ops i).flipStem (r.graph.F i) :=
  rfl

end Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Passes

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The two passes, one at a time**: after the first pass the record keeps the invariants between the stages, the
invariant of the expansion and the cover of its faces, and the occurrences of the old nodes; so does the second pass
from it. -/
theorem wbPasses_stages (hrot : ops.rotInv = true) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hK : K.DetachedLocal)
    (laws : KitLaws Kt letters decs) {X : OState Dt} {d : Dt} (hX : OpenInv Kt letters decs PM X) (h : WBAt X d)
    {ds₀ : List Dt} (hp : X.pieces = [.face ds₀])
    (G₅ : ∀ x ∈ (X.wbStage₅ d).blacks.flatten, ((X.wbStage₅ d).fringes x).any fringeHasGhost = false)
    (G₆ : ∀ x ∈ (X.wbStage₆ Kt d).blacks.flatten, ((X.wbStage₆ Kt d).fringes x).any fringeHasGhost = false)
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e ((X.wbStage₅ d).canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hP : r.StretchPieces)
    (hFC : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides) (hPl : PlusInv Cat K r ∧ FaceCover Cat K r) :
    StageInv K letters (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val) ∧
      (PlusInv Cat K (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val) ∧
        FaceCover Cat K (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val)) ∧
      Record.OccsKept Cat K r (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val) ∧
      Record.OccsKept Cat K (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val)
        ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
          ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val) := by
  obtain ⟨hst₅, -, dat₁, hst₆, -, dat₂⟩ := WBAt.wbClear_passData laws hX h
  have hdim : K.A.dim = Kt.dim := hD.1
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hφd : φd = X.S.left (X.S.right d) := rfl
  set k₁ := X.S.left⁻¹ (X.S.right d) with hk₁
  set k₂ := X.S.left⁻¹ (X.S.left⁻¹ d) with hk₂
  have ek₁ : r.graph.Linv (r.graph.R (e d).val) = (e k₁).val := by rw [← hR, vac_Linv_e hL]
  have ek₂ : r.graph.Linv (r.graph.Linv (e d).val) = (e k₂).val := by rw [vac_Linv_e hL, vac_Linv_e hL]
  have Lk₁ : X.S.left k₁ = X.S.right d := WBAt.left_left_inv X _
  have LLk₁ : X.S.left (X.S.left k₁) = φd := by rw [Lk₁, hφd]
  have Lk₂ : X.S.left k₂ = X.S.left⁻¹ d := WBAt.left_left_inv X _
  have LLk₂ : X.S.left (X.S.left k₂) = d := by rw [Lk₂, WBAt.left_left_inv]
  have hRR : ∀ x, X.S.right (X.S.right x) = x := fun x => X.C.pairInvolutive x
  have hne : φd ≠ d := h.phi_ne
  have hns : ¬ X.S.left.SameCycle d φd := h.not_sameVertex
  -- the darts of the two passes
  have hA₁ : r.passA (e k₁).val = (e d).val := by
    unfold Record.passA; rw [← hL, ← hR, Lk₁, hRR]
  have hB₁ : r.passB (e k₁).val = (e φd).val := by
    unfold Record.passB; rw [← hL, ← hL, LLk₁]
  have hk₁d : k₁ ≠ d := by
    intro hk; apply hns
    have := sameCycle_left_left X.S d
    rwa [← hk, LLk₁, hk] at this
  have hk₁φ : k₁ ≠ φd := by
    intro hk; apply h.left_left_phi_ne
    rw [← hφ, ← hk]; exact LLk₁.trans hk.symm
  have hk₂d : k₂ ≠ d := by
    intro hk; apply h.left_left_ne
    rw [← hk]; exact LLk₂.trans hk.symm
  have hk₂φ : k₂ ≠ φd := by
    intro hk; apply hns
    have := sameCycle_left_left X.S φd
    rw [← hk, LLk₂] at this
    rw [hk] at this
    exact this.symm
  have hev : ∀ {x y : Dt}, x ≠ y → (e x).val ≠ (e y).val := fun hxy h => hxy (e.injective (Fin.ext h))
  -- the disk of the record after the clearings
  obtain ⟨w₅, hw₅, hdw₅⟩ := WBAt.disk_mem hst₅.inv (st := X.wbStage₅ d) ⟨h.move, h.white, h.shoreL⟩
  have hds₅ := WBAt.disk_ds hst₅.inv (st := X.wbStage₅ d) ⟨h.move, h.white, h.shoreL⟩ hw₅ hdw₅
  obtain ⟨w, hw, hwd⟩ : ∃ w ∈ ((X.wbStage₅ d).canon Kt).whites, w.ds = w₅.ds := by
    have := List.mem_map_of_mem (f := (·.ds)) hw₅
    rw [← canon_whites_ds_wb] at this
    obtain ⟨w, hw, hwd⟩ := List.mem_map.mp this
    exact ⟨w, hw, hwd⟩
  obtain ⟨hfi, hdisk⟩ := disk_face hD hS hw hne.symm (by rw [hwd]; exact hds₅)
  -- the first pass
  have hp₅ : (X.wbStage₅ d).pieces = [.face ds₀] := hp
  have hbk₁ : (X.wbStage₅ d).S.left ((X.wbStage₅ d).S.left k₁) ≠ k₁ := by
    show X.S.left (X.S.left k₁) ≠ k₁
    rw [LLk₁]; exact hk₁φ.symm
  have hdisk₁ : (r.faceGet (r.diskIdx (e d).val)).1 = [r.passA (e k₁).val, r.passB (e k₁).val] ∨
      (r.faceGet (r.diskIdx (e d).val)).1 = [r.passB (e k₁).val, r.passA (e k₁).val] := by
    rw [hA₁, hB₁]; exact hdisk
  have hkf₁ : (e k₁).val ∉ (r.faceGet (r.diskIdx (e d).val)).1 := by
    rcases hdisk with h' | h' <;> rw [h'] <;> simp [hev hk₁d, hev hk₁φ]
  obtain ⟨nm₃, e₃, he₃, hD₃, hS₃, hF₃, hP₃, hg₃, hd₃, hl₃, hz₃, hc₃⟩ := wbPassFirst_next ops hrot hdim PL M hbank hD hS
    hF hP hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ hbk₁ (e d).val hfi hdisk₁ hkf₁
  have hQ₃ := plusInvCover_wbPassFirst ops hrot hdim PL M hbank hFC htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hF hP
    hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ (e d).val hfi hdisk₁ hkf₁ hts hrs hPl
  have hO₃ := wbPassFirst_occsKept ops hrot hdim PL M hbank hFC htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hF hP
    hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ (e d).val hfi hdisk₁ hkf₁ hts hrs hPl
  have hts₃ : ExprsTgtShape (r.wbPassFirst ops (e k₁).val (e d).val).exprs := by
    refine TgtGrow.shape ?_ hts
    unfold Record.wbPassFirst; split
    · exact TgtGrow.refl _
    · exact passAuto_tgtGrow ops r _ _
  have hrs₃ : (r.wbPassFirst ops (e k₁).val (e d).val).RotSides := (Record.wbPassFirst_rotGrow ops hrot r _ _).2 hrs
  rw [ek₁, ek₂]
  -- the second pass
  have hD₃' : DenotesE Kt K (r.wbPassFirst ops (e k₁).val (e d).val) nm₃ e₃ ((X.wbStage₆ Kt d).canon Kt) := hD₃
  have hp₆ : (X.wbStage₆ Kt d).pieces = [.face (ds₀.drop (turnTo (X.S.right (X.S.left k₁)) ds₀) ++
      ds₀.take (turnTo (X.S.right (X.S.left k₁)) ds₀))] := by
    show (X.wbStage₅ d).pieces.map (Piece.rotateBy (turnTo (X.S.right (X.S.left k₁)))) = _
    rw [hp₅]; rfl
  have hbk₂ : (X.wbStage₆ Kt d).S.left ((X.wbStage₆ Kt d).S.left k₂) ≠ k₂ := by
    rw [show (X.wbStage₆ Kt d).S = X.S from passNext_S_wb ..]
    rw [LLk₂]; exact hk₂d.symm
  have hidx : (r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val = r.diskIdx (e d).val := diskIdx_eq_of_dartsAt (hd₃ _)
  have hfi₃ : (r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val < (r.wbPassFirst ops (e k₁).val (e d).val).faces.length := by
    rw [hidx, length_eq_of_dartsAt (hd₃ (e d).val)]; exact hfi
  have hgL : ∀ n, (r.wbPassFirst ops (e k₁).val (e d).val).graph.L n = r.graph.L n := fun n => by rw [hg₃]
  have hgR : ∀ n, (r.wbPassFirst ops (e k₁).val (e d).val).graph.R n = r.graph.R n := fun n => by rw [hg₃]
  have hA₂ : (r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val = (e φd).val := by
    unfold Record.passA; rw [hgL, hgR, he₃, ← hL, Lk₂, ← hR, ← h.right_phi, hRR]
  have hB₂ : (r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val = (e d).val := by
    unfold Record.passB; rw [hgL, hgL, he₃, ← hL, ← hL, LLk₂]
  have hlist₃ : ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet (r.diskIdx (e d).val)).1 = [(e d).val, (e φd).val] ∨
      ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet (r.diskIdx (e d).val)).1 = [(e φd).val, (e d).val] := by
    by_cases hz : r.passFz (e k₁).val = []
    · rw [hz₃ hz]; exact hdisk
    · left; rw [hl₃ hz, hA₁, hB₁]
  have hdisk₂ : ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 = [(r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val, (r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val] ∨
      ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 = [(r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val, (r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val] := by
    rw [hA₂, hB₂, hidx]
    rcases hlist₃ with h' | h'
    · exact .inr h'
    · exact .inl h'
  have hkf₂ : (e₃ k₂).val ∉ ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 := by
    rw [hidx, he₃]
    rcases hlist₃ with h' | h' <;> rw [h'] <;> simp [hev hk₂d, hev hk₂φ]
  rw [← he₃ k₂]
  exact ⟨hS₃, hQ₃, hO₃, wbPassLast_occsKept ops hrot (hD₃'.1) PL M hbank hFC htr hCat hNew hWL hOW hrc hSp hnil
    happ hD₃' hS₃ hF₃ hP₃ hK laws hst₆.inv hst₆.supply hp₆ dat₂ G₆ (e d).val hfi₃ hdisk₂ hkf₂ hts₃ hrs₃ hQ₃⟩

end Passes

/-- **The records inside the clearing keep the invariants and the occurrences**: each of the four keeps the invariants
between the stages, the invariant of the expansion and the cover of its faces, and each step from `r` to the cleared
record keeps the occurrences of the old nodes. -/
def WBClearStagesHold (Cat : PlusCatalogue Pd) (K : RecordKit) (letters : List ℕ)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i : ℕ) : Prop :=
  (∀ c ∈ r.wbClearStages ops i, StageInv K letters c ∧ PlusInv Cat K c ∧ FaceCover Cat K c) ∧
    Record.OccsKept Cat K r (r.wbClearC₁ i) ∧ Record.OccsKept Cat K (r.wbClearC₁ i) (r.wbClearC₂ i) ∧
    Record.OccsKept Cat K (r.wbClearC₂ i) (r.wbClearC₃ ops i) ∧
    Record.OccsKept Cat K (r.wbClearC₃ ops i) (r.wbClearC₄ ops i) ∧
    Record.OccsKept Cat K (r.wbClearC₄ ops i) (r.wbClearRec ops i)

/-- **The records inside the clearing on records keep the invariants and the occurrences**, under the hypotheses of
`WBClearOcc`. -/
theorem wbClearStages_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hFC : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    ∀ (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs → (∀ c ∈ letters, 0 < Kt.dim c) →
    ops.rotInv = true → PassLaws Kt letters → MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left) →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → st.Clean → StageInv K letters r → r.TreesNormal →
    r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
      WBClearStagesHold Cat K letters ops r (e d).val := by
  intro st r nm e ds c d laws _ hrot PL M _ hD hu hcl hS hN hF hp spot hoi h hts hRS hP
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hdim : K.A.dim = Kt.dim := hD₀.1
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD₀.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD₀.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hFd : r.graph.F (e d).val = (e φd).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    rw [← hR, ← hL, hφ]; rfl
  -- the first clearing
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, hF₁⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  have hP₁ : PlusInv Cat K (r.clearVertex (e d).val) ∧ FaceCover Cat K (r.clearVertex (e d).val) :=
    ⟨plusInv_clearVertex_of Cat K htr hWL hOW hCat hNew hFC hK hs₁ hS hF hS₁ hP.1 hP.2,
      faceCover_clearVertex hFC hCat hNew hK hs₁ hS hS₁ hF (hWL _) (hOW _) (hWL _) (hOW _) hP.1 hP.2⟩
  -- the second clearing
  obtain ⟨nm₁, hD₁⟩ : ∃ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e)
      ((wbClearX X d).canon Kt) :=
    clearVertex_canon (wbClearAt_x laws hu hcl spot hoi h) hoi.inv hpX hoi.supply hD₀ hS hK hS.itemsOfTrees
  have hX₁ := WBAt.openInv_wbClearX laws hoi h
  have hu₁ := uinv_canon_of_stateInv hX₁.inv hX₁.supply (ds := ds) hpX
  obtain ⟨v₁, hv₁, hyv₁⟩ := uinv_vert_of_dart hu₁ φd
  have hs₂ : ClearSpot (r.clearVertex (e d).val) (e φd).val :=
    clearSpot_clearVertex hD₀ hN h.not_sameVertex (fun _ => rfl) hu₁ hD₁ hS₁ hv₁ hyv₁ h.black_phi
  obtain ⟨hS₂', -⟩ := Record.clearVertex_stageInv hK hdim PL M hS₁ hF₁ hs₂
  have hO₁ := clearVertex_occsKept Cat K htr hWL hOW hCat hNew hFC hK hs₁ hS hF hS₁ hP.1 hP.2
  have hO₂ : Record.OccsKept Cat K (r.clearVertex (e d).val)
      ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) := by
    rw [hFd]; exact clearVertex_occsKept Cat K htr hWL hOW hCat hNew hFC hK hs₂ hS₁ hF₁ hS₂' hP₁.1 hP₁.2
  have hP₂ : PlusInv Cat K ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) ∧
      FaceCover Cat K ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) := by
    rw [hFd]
    exact ⟨plusInv_clearVertex_of Cat K htr hWL hOW hCat hNew hFC hK hs₂ hS₁ hF₁ hS₂' hP₁.1 hP₁.2,
      faceCover_clearVertex hFC hCat hNew hK hs₂ hS₁ hS₂' hF₁ (hWL _) (hOW _) (hWL _) (hOW _) hP₁.1 hP₁.2⟩
  have hts₂ : ExprsTgtShape ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).exprs :=
    ((clearVertex_tgtGrow r _).trans (clearVertex_tgtGrow _ _)).shape hts
  have hrs₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).RotSides :=
    (Record.clearVertex_rotGrow hS₁ (r.graph.F (e d).val)).2 ((Record.clearVertex_rotGrow hS (e d).val).2 hRS)
  -- the two clearings on the state, and the passes
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hSP₂⟩ := wbClears_canon hK PL M laws hu hcl hp spot hoi h hD₀ hS hF hN
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi h hcl
  obtain ⟨nm₄, e₄, he₄, hD₄, hS₄, -⟩ := wbPasses_next ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂
  have hP₄ := plusInvCover_wbPasses ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂ hFC htr hCat hNew
    hWL hOW hrc hSp hnil happ hts₂ hrs₂ hP₂
  have hO₄ := wbPasses_occsKept ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂ hFC htr hCat hNew
    hWL hOW hrc hSp hnil happ hts₂ hrs₂ hP₂
  have hgr₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  have hi₂ : (e₂ d).val = (e d).val := he₂ d
  have hk1 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val) =
        r.graph.Linv (r.graph.R (e d).val) := by rw [hi₂, hgr₂]
  have hk2 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val) =
        r.graph.Linv (r.graph.Linv (e d).val) := by rw [hi₂, hgr₂]
  rw [hk1, hk2, hi₂] at hP₄ hS₄ hO₄
  have hT := wbPasses_stages ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂ hFC htr hCat hNew
    hWL hOW hrc hSp hnil happ hts₂ hrs₂ hP₂
  rw [hk1, hk2, hi₂] at hT
  obtain ⟨hS₃, hQ₃, hO₃, hO₄'⟩ := hT
  have hO₅ := flipStem_occsKept hFC hCat hNew hK hS₄ (r.graph.F (e d).val) hP₄
  have hS₂F : StageInv K letters ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) := by
    rw [hFd]; exact hS₂'
  refine ⟨fun c hc => ?_, hO₁, hO₂, hO₃, hO₄', hO₅⟩
  simp only [Record.wbClearStages, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨hS₁, hP₁.1, hP₁.2⟩
  · exact ⟨hS₂F, hP₂.1, hP₂.2⟩
  · exact ⟨hS₃, hQ₃.1, hQ₃.2⟩
  · exact ⟨hS₄, hP₄.1, hP₄.2⟩

/-- **Each record inside the clearing is reached by a row of steps of the wiring record** (Lemma 14.39 (b)): it keeps
the invariants between the stages and the runs of the diagram, is reached from the record before the clearing by a
row of steps, and its program is written before that of the cleared record. -/
theorem wbClearStages_run
    {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
    {r : Record} {i : ℕ} (hFC : Cat.FlatCat) (hS : StageInv K letters r) (hP : PlusInv Cat K r)
    (H : WBClearStagesHold Cat K letters ops r i) :
    ∀ c ∈ r.wbClearStages ops i, StageInv K letters c ∧ PlusRunInvW Cat K c ∧ Record.RunRow Cat K r c ∧
      c.program <+: (r.wbClearRec ops i).program := by
  obtain ⟨hI, o₁, o₂, o₃, o₄, o₅⟩ := H
  have kept : ∀ c ∈ r.wbClearStages ops i,
      Record.OccsKept Cat K r c ∧ Record.OccsKept Cat K c (r.wbClearRec ops i) := by
    intro c hc
    simp only [Record.wbClearStages, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨o₁, o₂.trans (o₃.trans (o₄.trans o₅))⟩
    · exact ⟨o₁.trans o₂, o₃.trans (o₄.trans o₅)⟩
    · exact ⟨o₁.trans (o₂.trans o₃), o₄.trans o₅⟩
    · exact ⟨o₁.trans (o₂.trans (o₃.trans o₄)), o₅⟩
  intro c hc
  obtain ⟨hSc, hPc, -⟩ := hI c hc
  obtain ⟨k₁, k₂⟩ := kept c hc
  exact ⟨hSc, hPc.runs, runRow_of_occRow hFC hS.backward hSc.backward hP.runs hPc.runs hS.keysNodup hS.treesBelow
    hSc.keysNodup hSc.treesBelow k₁.occRow, k₂.1⟩

end SymPlGH.Paper.Section14Record
