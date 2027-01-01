module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBMerge
public import SymPlGH.Paper.Section14RecordWiringSeriesNormRec

/-!
# The unshaded bigon keeps the occurrences of the old nodes (Lemma 14.39 (b))

`MoveSpecOcc kind op`: at a record of the run where the configuration of the move applies, the move writes its
program after the one before and sends every occurrence of a node of the program before it back to an occurrence of
the same letter. The unshaded bigon does (`ubOp_moveSpecOcc`): the clearing, the vacuum step, the host visit, the
merge and the normal form of the trees each do (`WBClearOcc`, `WBVacOcc`, `WBVisitOcc`, `WBMergeOcc`, `NormRecOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section NormOcc

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The normal form of the trees keeps the occurrences of the old nodes**, under the hypotheses of
`NormRecPlusCover`. -/
def NormRecOcc (normRec : Record → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count),
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → NoGhost st → StageInv K letters r → r.FormsSound K Kt →
    PlusInv Cat K r ∧ FaceCover Cat K r → Record.OccRow Cat K r (normRec r)

/-- **The normal form of the trees keeps the occurrences of the old nodes.** -/
theorem normRecOcc_normRec : NormRecOcc Cat Kt K letters decs PM normRec := by
  intro hF hCat hNew hK Dt _ _ st r nm e hd hu hng hs hfs hP
  obtain ⟨hpre, hO⟩ := normRec_oldOccBack hd hu hng hs hK hfs hF hCat hNew hP.1 le_rfl
  exact ⟨hpre, hO.1⟩

end NormOcc

section MoveOcc

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)
  {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **A move keeps the occurrences of the old nodes** (Lemma 14.39 (b)): at a record of the run keeping the
invariant of the expansion, the cover of its faces and split readout leaves, whose expressions have the shape for
their targets and whose maps of rotations read sides of rotations, where the configuration of the move applies, the
record that the move produces has its program written after the one before, and every occurrence of a node of the
program before it has an occurrence of the same letter before it. -/
def MoveSpecOcc (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit → ExprsTgtShape r.exprs → r.RotSides →
      ∀ r', op r d = some r' → Record.OccRow Cat K r r'

/-- **The unshaded bigon keeps the occurrences of the old nodes** (Theorem 14.10 with Lemma 14.39 (b)). -/
theorem ubOp_moveSpecOcc
    (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (clear vacR visitR : Record → ℕ → Record) (mergeR : Bool → Record → ℕ → Record) (normRec : Record → Record)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hclear : WBClearSpec Kt K letters decs PM clean ops₀ clear)
    (hdf : WBDiskFacts Kt letters decs PM clean)
    (hvac : WBVacSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvis : WBVisitSpec Kt K letters decs PM vac clean VOut visitR)
    (hmer : WBMergeSpec Kt K letters decs PM vac clean VOut mergeR)
    (hone : WBOneTerm Kt letters decs PM vac clean K.bank K.gen)
    (hclean : ∀ {E : Type} [Fintype E] [DecidableEq E] (s : OState E), (clean s).Clean)
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c)
    (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    (hrot : ops₀.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f)) (hK : K.DetachedLocal)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hbase : ∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a)
    (hclearP : WBClearPlusCover Cat Kt K letters decs PM ops₀ clear)
    (hvacP : WBVacPlusCover Cat Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvisP : WBVisitPlusCover Cat Kt K letters decs PM vac clean visitR)
    (hmerP : WBMergePlusCover Cat Kt K letters decs PM vac clean VOut mergeR)
    (hnormP : NormRecPlusCover Cat Kt K letters decs PM normRec)
    (hclearO : WBClearOcc Cat Kt K letters decs PM ops₀ clear)
    (hvacO : WBVacOcc Cat Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvisO : WBVisitOcc Cat Kt K letters decs PM vac clean visitR)
    (hmerO : WBMergeOcc Cat Kt K letters decs PM vac clean VOut mergeR)
    (hnormO : NormRecOcc Cat Kt K letters decs PM normRec)
    (hclearR : WBClearRotSpec Kt K letters decs PM ops₀ clear)
    (hvacR : WBVacRotSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvisR : WBVisitRotSpec Kt K letters decs PM vac clean visitR)
    (hclearT : ∀ r i, ExprsTgtShape r.exprs → ExprsTgtShape (clear r i).exprs)
    (hvacT : ∀ r i, ExprsTgtShape r.exprs → ExprsTgtShape (vacR r i).exprs)
    (hvisT : ∀ r i, ExprsTgtShape r.exprs → ExprsTgtShape (visitR r i).exprs)
    (hr : MoveSpecReadouts Cat K D Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec)) :
    MoveSpecOcc Cat K D Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) := by
  intro x r d hH hA hP hT₀ hRS r' hop
  have hsplit := hr x r d hH hA hP.1 hP.2.1 hP.2.2 r' hop
  have hPair : PlusInv Cat K r ∧ FaceCover Cat K r := ⟨hP.1, hP.2.1⟩
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  have hforms : ∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left :=
    fun fm hfm => ⟨fun b hb => (hrun.formsInBanks fm hfm).1 b hb, fun b hb => (hrun.formsInBanks fm hfm).2 b hb⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hdisk, hshX, hshY, hvsh, -, hs₁, hfs₁, -, hq₁, -⟩ :=
    hclear st r nm e ds c x₀ laws hdimpos hrot PL hmc hforms hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot hoi hwbL
  have hP₁ := hclearP st r nm e ds c x₀ laws hdimpos hrot PL hmc hforms hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot
    hoi hwbL hT₀ hRS hPair
  have O₁ := hclearO st r nm e ds c x₀ laws hdimpos hrot PL hmc hforms hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot
    hoi hwbL hT₀ hRS hPair
  have R₁ := hclearR st r nm e ds c x₀ laws hdimpos hrot PL hmc hforms hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp
    spot hoi hwbL hRS
  have he₁x : (e₁ x₀).val = (e x₀).val := he₁ x₀
  have he₁φ := he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)
  have hdisk' : DiskUnrotated K (clear r (e x₀).val) nm₁ (e₁ x₀).val ((st.liftAt c).wbPsX Kt x₀)
      ((st.liftAt c).wbPsY Kt x₀) (((st.liftAt c).wbClear Kt x₀).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt x₀) ++ stackFirst ((st.liftAt c).wbPsY Kt x₀))) := by
    rw [he₁x]; exact hdisk
  have hshX' : StackShape (clear r (e x₀).val) nm₁ (e₁ x₀).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ x₀)))
      ((st.liftAt c).wbPsX Kt x₀) := by
    rw [he₁x]; exact hshX
  have hshY' : StackShape (clear r (e x₀).val) nm₁ (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right x₀)))
      ((st.liftAt c).wbPsY Kt x₀) := by
    rw [he₁φ]; exact hshY
  have hvsh' : VisitShape (clear r (e x₀).val) (e₁ x₀).val (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right x₀)))
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ x₀)))
      ((st.liftAt c).wbPsY Kt x₀) := by
    rw [he₁x, he₁φ]; exact hvsh
  -- the term of the stored form of the disk
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hdf st ds c x₀ hu hcl hp spot hoi hwbL
  have hexp := wbTermOf_disk (letters := letters) (wire := K.wire) (vac := vac) (bank := K.bank) (GenMap := K.gen)
    hd₁ hs₁ hfs₁ hbase (fun fm hfm => hs₁.formsInBanks fm hfm) (fun fm hfm => hs₁.formsGen fm hfm) hdisk'
    d₁ d₂ d₃ d₄ d₅
  set τ := wbTermOf K K.wire (clear r (e x₀).val) (e₁ x₀).val with hτ
  -- the vacuum step
  obtain ⟨nmV, eV, hdV, heV, hsV, hfsV, hdiskV, hshXV, hshYV, hvshV, hgV, hqV, -⟩ :=
    hvac laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk' hshX' hshY'
      hvsh' hexp
  have hPV := hvacP hF hCat hNew laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk'
    hshX' hshY' hvsh' hexp (hclearT _ _ hT₀) R₁ hP₁
  have O₂ := hvacO hF hCat hNew laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk'
    hshX' hshY' hvsh' hexp (hclearT _ _ hT₀) R₁ hP₁
  have R₂ := hvacR laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁
    hs₁ hfs₁ hdisk' hshX' hshY' hvsh' hexp R₁
  have heVd : (eV x₀).val = (e₁ x₀).val := heV x₀
  have heVφ : (eV (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val = (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val := heV _
  -- the host visit
  have hW := hvis laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  have hPW := hvisP hF hCat hNew laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV) (hvacT _ _ (hclearT _ _ hT₀)) R₂ hPV
  have O₃ := hvisO hF hCat hNew laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV) (hvacT _ _ (hclearT _ _ hT₀)) R₂ hPV
  have R₃ := hvisR laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV) R₂
  rw [heVd] at hW hPW R₃ O₃
  obtain ⟨nmW, eW, hdW, heW, hsW, hfsW, hvo, hgW, hqW, -⟩ := hW
  have heWd : (eW x₀).val = (e₁ x₀).val := (heW x₀).trans heVd
  -- the merge
  have hq0 : 0 < (visitR (vacR (clear r (e x₀).val) (e₁ x₀).val) (e₁ x₀).val).q := by
    rw [hqW, hqV, hq₁]
    have := hcnt4; omega
  have hM := hmer laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW _ (by rw [heWd]; exact hvo) hq0
  have hPM := hmerP hF hCat hNew laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW (hvisT _ _ (hvacT _ _ (hclearT _ _ hT₀))) _ (by rw [heWd]; exact hvo) hq0 R₃ hPW
  have O₄ := hmerO hF hCat hNew laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW (hvisT _ _ (hvacT _ _ (hclearT _ _ hT₀))) _ (by rw [heWd]; exact hvo) hq0 R₃ hPW
  rw [heWd] at hM hPM O₄
  obtain ⟨nmM, eM, hdM, hsM, hfsM, -⟩ := hM
  -- the value of the term and the normal form
  obtain ⟨hu₂, -⟩ := hone laws wl st ds c x₀ _ hu hcl hp spot hwbL hexp
  have hPN := hnormP hF hCat hNew hK _ _ nmM eM hdM hu₂ (hclean _).1 hsM hfsM hPM
  have O₅ := hnormO hF hCat hNew hK _ _ nmM eM hdM hu₂ (hclean _).1 hsM hfsM hPM
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  rw [← hx₀]
  have Ot := O₁.occRow.trans (O₂.trans (O₃.trans (O₄.trans O₅ hPM.1.runs) hPW.1.runs) hPV.1.runs) hP₁.1.runs
  rw [he₁x] at Ot
  exact Ot

end MoveOcc

end SymPlGH.Paper.Section14Record
