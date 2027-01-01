module

public import SymPlGH.Paper.Section14RecordMoveSizeUbInner
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14RecordMoveSizeLeafMove
public import SymPlGH.Paper.Section14RecordMoveSizeUbMerge

/-!
# The records between the stages of the unshaded bigon (proof of Lemma 14.23)

Under the hypotheses of the unshaded bigon on records (`ubOp_moveSpec` with the stages of the term,
`wbTermSpec_of_stages`), the records between the steps of the clearing, after the clearing, the vacuum step, the host
visit and the merge keep the invariants between the stages, the roots of the vertex trees after the vacuum step are
darts, the hanging trees after the vacuum step are at most those of the record and its leaves, and the clearing
keeps the dart code (`ub_stages`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Stages

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The records between the stages of the unshaded bigon.** -/
theorem ub_stages
    {clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E}
    {VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hclear : WBClearSpec Kt K letters decs PM clean ops (Record.wbClearRec ops))
    (hvac : WBVacSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) (Record.vacRec ops))
    (hvis : WBVisitSpec Kt K letters decs PM vac clean VOut (Record.visitRec ops))
    (hmer : WBMergeSpec Kt K letters decs PM vac clean VOut (fun vis r i => r.mergeCloseRoot ops i vis))
    (hdf : WBDiskFacts Kt letters decs PM clean)
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c)
    (wl : WhiteLaws Kt decs PM K.bank vac K.gen) (hK : K.DetachedLocal)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrot : ops.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbase : ∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a)
    {x : Input D} {r : Record} {d i : ℕ} (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .unshadedBigon d)
    (hi : ubDart r.graph d = i) :
    StageInv K letters (r.clearVertex i) ∧
      StageInv K letters ((r.clearVertex i).clearVertex (r.graph.F i)) ∧
      StageInv K letters (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
        (r.graph.Linv (r.graph.R i)) i) ∧
      StageInv K letters ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
        (r.graph.Linv (r.graph.R i)) i).wbPassLast ops (r.graph.Linv (r.graph.Linv i)) i) ∧
      (∃ g ∈ ((r.clearVertex i).clearVertex (r.graph.F i)).forms,
        g.node = (((r.clearVertex i).clearVertex (r.graph.F i)).faceGet
          (((r.clearVertex i).clearVertex (r.graph.F i)).diskIdx i)).2.2) ∧
      (∃ g ∈ (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).forms,
        g.node = ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).faceGet
          ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).diskIdx i)).2.2) ∧
      StageInv K letters (Record.wbClearRec ops r i) ∧
      StageInv K letters (Record.vacRec ops (Record.wbClearRec ops r i) i) ∧
      (∀ v ∈ (Record.vacRec ops (Record.wbClearRec ops r i) i).vertexTrees,
        v.1 < (Record.vacRec ops (Record.wbClearRec ops r i) i).graph.count) ∧
      (Record.vacRec ops (Record.wbClearRec ops r i) i).hangCount ≤ r.hangCount + r.treeLeaves ∧
      StageInv K letters (Record.visitRec ops (Record.vacRec ops (Record.wbClearRec ops r i) i) i) ∧
      StageInv K letters ((Record.visitRec ops (Record.vacRec ops (Record.wbClearRec ops r i) i) i).mergeCloseRoot ops i
        ((Record.vacRec ops (Record.wbClearRec ops r i) i).hasQ i)) ∧
      (Record.wbClearRec ops r i).graph = r.graph := by
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  have hix : (e x₀).val = i := hx₀.trans hi
  -- the steps of the clearing
  obtain ⟨Sa, Sb, Sc, Sd, Fb, Fc⟩ := wbClear_inner ops hK hbl laws hrot PL hmc hde hu hcl (hrun.stageInv hon)
    hrun.normal hfs hp spot hoi hwbL
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hdisk, hshX, hshY, hvsh₁, hhang, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hcross₁, hp₁, hx₁⟩ :=
    hclear st r nm e ds c x₀ laws hdimpos hrot PL hmc
      (fun fm hfm => ⟨fun b hb => (hrun.formsInBanks fm hfm).1 b hb, fun b hb => (hrun.formsInBanks fm hfm).2 b hb⟩)
      hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot hoi hwbL
  have he₁x : (e₁ x₀).val = (e x₀).val := he₁ x₀
  -- the term of the disk
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hdf st ds c x₀ hu hcl hp spot hoi hwbL
  have hdisk' : DiskUnrotated K (Record.wbClearRec ops r (e x₀).val) nm₁ (e₁ x₀).val ((st.liftAt c).wbPsX Kt x₀) ((st.liftAt c).wbPsY Kt x₀)
      (((st.liftAt c).wbClear Kt x₀).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt x₀) ++ stackFirst ((st.liftAt c).wbPsY Kt x₀))) := by
    rw [he₁x]; exact hdisk
  have hexp := wbTermOf_disk (letters := letters) (wire := K.wire) (vac := vac) (bank := K.bank) (GenMap := K.gen)
    hd₁ hs₁ hfs₁ hbase (fun fm hfm => hs₁.formsInBanks fm hfm) (fun fm hfm => hs₁.formsGen fm hfm) hdisk' d₁ d₂ d₃ d₄ d₅
  -- the vacuum step
  obtain ⟨nmV, eV, hdV, heV, hsV, hfsV, hdiskV, hshXV, hshYV, hvshV, hgV, hqV, hcV, hrV, hvV, hlV, hhV, hpV, hkV,
      hxV⟩ :=
    hvac laws wl ops hrot hmc hK hbl hbase st (Record.wbClearRec ops r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk'
      (by rw [he₁x]; exact hshX) (by rw [he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)]; exact hshY)
      (by rw [he₁x, he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)]; exact hvsh₁) hexp
  have hroot := vertexRoot_lt_of_denotes hdV.denotes
  have heVd : (eV x₀).val = (e₁ x₀).val := heV x₀
  have heVφ : (eV (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val = (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val := heV _
  -- the host visit
  have hW := hvis laws wl ops hrot hmc hK hbl st (Record.vacRec ops (Record.wbClearRec ops r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀
    (wbTermOf K K.wire (Record.wbClearRec ops r (e x₀).val) (e₁ x₀).val) hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV)
    (by rw [heVd]; exact hshXV) (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  rw [heVd] at hW
  obtain ⟨nmW, eW, hdW, heW, hsW, hfsW, hvo, hgW, hqW, -⟩ := hW
  have heWd : (eW x₀).val = (e₁ x₀).val := (heW x₀).trans heVd
  -- the merge
  have hM := hmer laws wl ops hrot hmc hK hbl st _ nmW eW ds c x₀ (wbTermOf K K.wire (Record.wbClearRec ops r (e x₀).val) (e₁ x₀).val) hu hcl hp spot
    hoi hwbL hexp hdW hsW hfsW _ (by rw [heWd]; exact hvo) (by rw [hqW, hqV, hq₁]; omega)
  rw [heWd] at hM
  obtain ⟨-, -, -, hsM, -⟩ := hM
  rw [he₁x] at hsV hroot hhV hsW hsM
  subst hix
  exact ⟨Sa, Sb, Sc, Sd, Fb, Fc, hs₁, hsV, hroot, by rw [hhV]; exact hhang, hsW, hsM, hg₁⟩

end Stages

end SymPlGH.Paper.Section14Record
