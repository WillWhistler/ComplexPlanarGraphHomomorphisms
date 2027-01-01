module

public import SymPlGH.Paper.Section14RecordNodesNormRec
public import SymPlGH.Paper.Section14RecordWiringSeriesWBMove
public import SymPlGH.Paper.Section14RecordWiringSeriesMoveOcc

/-!
# The unshaded bigon writes every node for consecutive items, stage by stage (Lemma 14.39 (b))

The clearing, the vacuum step, the host visit, the merge and the normal form of the trees each write every node for
consecutive items (`WBClearNodes`, `WBVacNodes`, `WBVisitNodes`, `WBMergeNodes`, `NormRecNodes`). Each stage is a row
of steps of the wiring record (`runRow_of_occRow`, from the occurrences it keeps), so the unshaded bigon writes every
node for consecutive items (`ubOp_moveSpecNodes`); the normal form does (`normRecNodes_normRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A row of operations keeping the occurrences of the old nodes is a row of steps of the wiring record.** -/
theorem runRow_of_occRow {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {r s : Record} (hFC : Cat.FlatCat)
    (hB : Backward r.program) (hB' : Backward s.program) (hr : PlusRunInvW Cat K r) (hs : PlusRunInvW Cat K s)
    (hk : (r.rtrees.flatMap RTree.keys).Nodup) (ht : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hk' : (s.rtrees.flatMap RTree.keys).Nodup) (ht' : ∀ t ∈ s.trees, t.NodesBelow s.program.length)
    (h : Record.OccRow Cat K r s) : Record.RunRow Cat K r s :=
  Record.RunRow.of_step ⟨h.1, Record.RunSeriesBelow.of_occ hFC hB hB' le_rfl h.1 hr hs
    (Record.occLetters_of hk ht) (Record.occLetters_of hk' ht') (Record.OldOccs.of_back hs h.1.length_le h.2)⟩

section Spec

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The normal form of the trees writes every node for consecutive items**, under the hypotheses of
`NormRecOcc`. -/
def NormRecNodes (normRec : Record → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count),
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → NoGhost st → StageInv K letters r → r.FormsSound K Kt →
    PlusInv Cat K r ∧ FaceCover Cat K r → Record.NodesConsecutive Cat K r (normRec r)

theorem normRecNodes_normRec : NormRecNodes Cat Kt K letters decs PM normRec := by
  intro hF hCat hNew hK Dt _ _ st r nm e hd hu hng hs hfs hP
  exact normRec_nodes hd hu hng hs hK hfs hF hCat hNew hP.1

/-- **The clearing writes every node for consecutive items**, under the hypotheses of `WBClearOcc`. -/
def WBClearNodes (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (clear : Record → ℕ → Record) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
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
      Record.NodesConsecutive Cat K r (clear r (e d).val)

/-- **The vacuum step writes every node for consecutive items**, under the hypotheses of `WBVacOcc`. -/
def WBVacNodes (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (termOf : Record → ℕ → NFTerm) (vacR : Record → ℕ → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew →
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  (∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
    (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    DenotesE Kt K r nm e (clean ((st.liftAt c).wbClear Kt d)) → StageInv K letters r → r.FormsSound K Kt →
    DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d)
      (((st.liftAt c).wbClear Kt d).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))) →
    StackShape r nm (e d).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsX Kt d) →
    StackShape r nm (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      ((st.liftAt c).wbPsY Kt d) →
    VisitShape r (e d).val (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsY Kt d) →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [termOf r (e d).val] →
    ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
      Record.NodesConsecutive Cat K r (vacR r (e d).val)

/-- **The host visit writes every node for consecutive items**, under the hypotheses of `WBVisitOcc`. -/
def WBVisitNodes (visitR : Record → ℕ → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew →
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    DenotesE Kt K r nm e (clean (wbVacOut Kt vac st c d τ).1) → StageInv K letters r → r.FormsSound K Kt →
    DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) (wbVacOut Kt vac st c d τ).2.1
      ((wbVacOut Kt vac st c d τ).1.legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst (wbVacOut Kt vac st c d τ).2.1)) →
    StackShape r nm (e d).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsX Kt d) →
    StackShape r nm (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (wbVacOut Kt vac st c d τ).2.1 →
    VisitShape r (e d).val (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1 →
    ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
      Record.NodesConsecutive Cat K r (visitR r (e d).val)

/-- **The merge writes every node for consecutive items**, under the hypotheses of `WBMergeOcc`. -/
def WBMergeNodes (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (mergeR : Bool → Record → ℕ → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew →
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    DenotesE Kt K r nm e (clean (wbVisitOut Kt vac st c d τ)) → StageInv K letters r → r.FormsSound K Kt →
    ExprsTgtShape r.exprs → ∀ vis : Bool, VOut st c d τ r nm (e d).val vis → 0 < r.q →
    r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
      Record.NodesConsecutive Cat K r (mergeR vis r (e d).val)

end Spec

section MoveNodes

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)
  {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded bigon writes every node for consecutive items** (Lemma 14.39 (b)), when its stages do. -/
theorem ubOp_moveSpecNodes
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
    (hclearN : WBClearNodes Cat Kt K letters decs PM ops₀ clear)
    (hvacN : WBVacNodes Cat Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvisN : WBVisitNodes Cat Kt K letters decs PM vac clean visitR)
    (hmerN : WBMergeNodes Cat Kt K letters decs PM vac clean VOut mergeR)
    (hnormN : NormRecNodes Cat Kt K letters decs PM normRec)
    (hclearR : WBClearRotSpec Kt K letters decs PM ops₀ clear)
    (hvacR : WBVacRotSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvisR : WBVisitRotSpec Kt K letters decs PM vac clean visitR)
    (hclearT : ∀ r i, ExprsTgtShape r.exprs → ExprsTgtShape (clear r i).exprs)
    (hvacT : ∀ r i, ExprsTgtShape r.exprs → ExprsTgtShape (vacR r i).exprs)
    (hvisT : ∀ r i, ExprsTgtShape r.exprs → ExprsTgtShape (visitR r i).exprs)
    (hr : MoveSpecReadouts Cat K D Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec)) :
    MoveSpecNodes Cat K D Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) := by
  intro x r d hH hA hP hT₀ hRS r' hop
  have hsplit := hr x r d hH hA hP.1 hP.2.1 hP.2.2.1 r' hop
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
  have N₁ := hclearN st r nm e ds c x₀ laws hdimpos hrot PL hmc hforms hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot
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
  have N₂ := hvacN hF hCat hNew laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk'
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
  have N₃ := hvisN hF hCat hNew laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV) (hvacT _ _ (hclearT _ _ hT₀)) R₂ hPV
  have R₃ := hvisR laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV) R₂
  rw [heVd] at hW hPW R₃ O₃ N₃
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
  have N₄ := hmerN hF hCat hNew laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW (hvisT _ _ (hvacT _ _ (hclearT _ _ hT₀))) _ (by rw [heWd]; exact hvo) hq0 R₃ hPW
  rw [heWd] at hM hPM O₄ N₄
  obtain ⟨nmM, eM, hdM, hsM, hfsM, -⟩ := hM
  -- the value of the term and the normal form
  obtain ⟨hu₂, -⟩ := hone laws wl st ds c x₀ _ hu hcl hp spot hwbL hexp
  have hPN := hnormP hF hCat hNew hK _ _ nmM eM hdM hu₂ (hclean _).1 hsM hfsM hPM
  have O₅ := hnormO hF hCat hNew hK _ _ nmM eM hdM hu₂ (hclean _).1 hsM hfsM hPM
  have N₅ := hnormN hF hCat hNew hK _ _ nmM eM hdM hu₂ (hclean _).1 hsM hfsM hPM
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  rw [← hx₀]
  -- the stages as rows of steps of the wiring record
  have row₁ := runRow_of_occRow hF hrun.backward hs₁.backward hP.1.runs hP₁.1.runs hrun.keysNodup hrun.treesBelow
    hs₁.keysNodup hs₁.treesBelow O₁.occRow
  have row₂ := runRow_of_occRow hF hs₁.backward hsV.backward hP₁.1.runs hPV.1.runs hs₁.keysNodup hs₁.treesBelow
    hsV.keysNodup hsV.treesBelow O₂
  have row₃ := runRow_of_occRow hF hsV.backward hsW.backward hPV.1.runs hPW.1.runs hsV.keysNodup hsV.treesBelow
    hsW.keysNodup hsW.treesBelow O₃
  have row₄ := runRow_of_occRow hF hsW.backward hsM.backward hPW.1.runs hPM.1.runs hsW.keysNodup hsW.treesBelow
    hsM.keysNodup hsM.treesBelow O₄
  have Nt := (((N₁.trans N₂ hP₁.1.runs row₁).trans N₃ hPV.1.runs (row₁.trans row₂)).trans N₄ hPW.1.runs
    ((row₁.trans row₂).trans row₃)).trans N₅ hPM.1.runs (((row₁.trans row₂).trans row₃).trans row₄)
  rw [he₁x] at Nt
  exact Nt

end MoveNodes

end SymPlGH.Paper.Section14Record
