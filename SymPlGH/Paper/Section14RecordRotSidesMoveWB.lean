module

public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram
public import SymPlGH.Paper.Section14RecordRotSidesSteps
public import SymPlGH.Paper.Section14RecordRotSidesRun

/-!
# The unshaded bigon keeps the sides of the maps of the rotations (Theorem 14.10 on records)

The stages of the unshaded bigon (the clearing, the vacuum step, the host visit and the merge) each keep the sides of
the maps of the rotations at the records the stages describe (`WBClearRotSpec`, `WBVacRotSpec`, `WBVisitRotSpec`,
`WBMergeRotSpec`, with the hypotheses of `WBClearSpec`, `WBVacSpec`, `WBVisitSpec` and `WBMergeSpec`); the normal form
of the trees grows the program and keeps the expressions (`normRec_rotGrow`). So the unshaded bigon keeps them
(`ubOp_moveSpecRotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem normList_programGrow : ∀ (ts : List RTree) (s : WordProgram × ℕ), ∃ more, (normList ts s).2.1.1 = s.1 ++ more
  | [], s => ⟨[], by simp [normList]⟩
  | t :: ts, s => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := normList_programGrow ts (t.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [normList]; rw [h₂, h₁, List.append_assoc]⟩

/-- **The normal form of the trees grows the program and keeps the expressions.** -/
theorem normRec_rotGrow (r : Record) : r.RotGrow (normRec r) := by
  obtain ⟨m, hm⟩ := normList_programGrow r.trees (r.program, r.normKey)
  exact Record.RotGrow.plain (more := m) hm (new := []) (by simp [normRec]) (by simp)

section ClearSpec

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The clearing keeps the sides of the maps of the rotations**, with the hypotheses of `WBClearSpec`. -/
def WBClearRotSpec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (clear : Record → ℕ → Record) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs → (∀ c ∈ letters, 0 < Kt.dim c) →
    ops.rotInv = true → PassLaws Kt letters → MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left) →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → st.Clean → StageInv K letters r → r.TreesNormal → r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    r.RotSides → (clear r (e d).val).RotSides

end ClearSpec

section StageSpecs

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The vacuum step keeps the sides of the maps of the rotations**, with the hypotheses of `WBVacSpec`. -/
def WBVacRotSpec (termOf : Record → ℕ → NFTerm) (vacR : Record → ℕ → Record) : Prop :=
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
    r.RotSides → (vacR r (e d).val).RotSides

/-- **The host visit keeps the sides of the maps of the rotations**, with the hypotheses of `WBVisitSpec`. -/
def WBVisitRotSpec
    (visitR : Record → ℕ → Record) : Prop :=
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
    r.RotSides → (visitR r (e d).val).RotSides

/-- **The merge keeps the sides of the maps of the rotations**, with the hypotheses of `WBMergeSpec`. -/
def WBMergeRotSpec (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (mergeR : Bool → Record → ℕ → Record) : Prop :=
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
    ∀ vis : Bool, VOut st c d τ r nm (e d).val vis → 0 < r.q →
    r.RotSides → (mergeR vis r (e d).val).RotSides

end StageSpecs

section Move

variable {n : ℕ} {P : SymPlGH.TwoSorted.Presentation n n} {R : SymPlGH.TwoSorted.ResiduePalette P}
  (D : SymPlGH.TwoSorted.FramedProductData P R) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded bigon keeps the sides of the maps of the rotations** (Theorem 14.10 on records): from the clearing,
the vacuum step and the host visit (which give the records the next stages read), the facts of the disk, and the
clearing, the vacuum step, the host visit and the merge keeping the sides of the maps of the rotations. -/
theorem ubOp_moveSpecRotSides
    (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (clear vacR visitR : Record → ℕ → Record) (mergeR : Bool → Record → ℕ → Record)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hclear : WBClearSpec Kt K letters decs PM clean ops₀ clear)
    (hvac : WBVacSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvis : WBVisitSpec Kt K letters decs PM vac clean VOut visitR)
    (hdf : WBDiskFacts Kt letters decs PM clean)
    (hclearR : WBClearRotSpec Kt K letters decs PM ops₀ clear)
    (hvacR : WBVacRotSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvisR : WBVisitRotSpec Kt K letters decs PM vac clean visitR)
    (hmerR : WBMergeRotSpec Kt K letters decs PM vac clean VOut mergeR)
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c)
    (wl : WhiteLaws Kt decs PM K.bank vac K.gen) (hK : K.DetachedLocal)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrot : ops₀.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbase : ∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a) :
    MoveSpecRotSides D K Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) := by
  intro x r d hH hA hRS r' hop
  obtain ⟨hrun, -, -, -, hcnt4, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  have hbk : ∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left :=
    fun fm hfm => ⟨fun b hb => (hrun.formsInBanks fm hfm).1 b hb, fun b hb => (hrun.formsInBanks fm hfm).2 b hb⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hdisk, hshX, hshY, hvsh, -, hs₁, hfs₁, -, hq₁, -, -, -, -, -, -⟩ :=
    hclear st r nm e ds c x₀ laws hdimpos hrot PL hmc hbk hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot hoi
      hwbL
  have R₁ := hclearR st r nm e ds c x₀ laws hdimpos hrot PL hmc hbk hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp
    spot hoi hwbL hRS
  have he₁x : (e₁ x₀).val = (e x₀).val := he₁ x₀
  have hdisk' : DiskUnrotated K (clear r (e x₀).val) nm₁ (e₁ x₀).val ((st.liftAt c).wbPsX Kt x₀) ((st.liftAt c).wbPsY Kt x₀)
      (((st.liftAt c).wbClear Kt x₀).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt x₀) ++ stackFirst ((st.liftAt c).wbPsY Kt x₀))) := by
    rw [he₁x]; exact hdisk
  have hshX' : StackShape (clear r (e x₀).val) nm₁ (e₁ x₀).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ x₀)))
      ((st.liftAt c).wbPsX Kt x₀) := by rw [he₁x]; exact hshX
  have hshY' : StackShape (clear r (e x₀).val) nm₁ (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right x₀)))
      ((st.liftAt c).wbPsY Kt x₀) := by rw [he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)]; exact hshY
  have hvsh' : VisitShape (clear r (e x₀).val) (e₁ x₀).val
      (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right x₀)))
      (((st.liftAt c).wbClear Kt x₀).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ x₀)))
      ((st.liftAt c).wbPsY Kt x₀) := by
    rw [he₁x, he₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)]; exact hvsh
  -- the expansion of the disk
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hdf st ds c x₀ hu hcl hp spot hoi hwbL
  have hexp := wbTermOf_disk (letters := letters) (wire := K.wire) (vac := vac) (bank := K.bank) (GenMap := K.gen)
    hd₁ hs₁ hfs₁ hbase (fun fm hfm => hs₁.formsInBanks fm hfm) (fun fm hfm => hs₁.formsGen fm hfm) hdisk' d₁ d₂ d₃
    d₄ d₅
  -- the vacuum step
  obtain ⟨nmV, eV, hdV, heV, hsV, hfsV, hdiskV, hshXV, hshYV, hvshV, -, hqV, -⟩ :=
    hvac laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁ hdisk' hshX'
      hshY' hvsh' hexp
  have R₂ := hvacR laws wl ops₀ hrot hmc hK hbl hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁
    hdisk' hshX' hshY' hvsh' hexp R₁
  have heVd : (eV x₀).val = (e₁ x₀).val := heV x₀
  have heVφ : (eV (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val =
      (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val := heV _
  -- the host visit
  have hW := hvis laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀
    (wbTermOf K K.wire (clear r (e x₀).val) (e₁ x₀).val) hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV)
    (by rw [heVd]; exact hshXV) (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  have R₃ := hvisR laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀
    (wbTermOf K K.wire (clear r (e x₀).val) (e₁ x₀).val) hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV)
    (by rw [heVd]; exact hshXV) (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV) R₂
  rw [heVd] at hW R₃
  obtain ⟨nmW, eW, hdW, heW, hsW, hfsW, hvo, -, hqW, -⟩ := hW
  have heWd : (eW x₀).val = (e₁ x₀).val := (heW x₀).trans heVd
  -- the merge
  have h4 : 4 ≤ r.graph.count := by
    have := ubCode_count (C := st.C) hwb.move r.graph e hde.2.1.1 hde.2.1.2.1 (d := (e x₀).val) (.inl rfl)
    omega
  have R₄ := hmerR laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ (wbTermOf K K.wire (clear r (e x₀).val) (e₁ x₀).val) hu hcl hp
    spot hoi hwbL hexp hdW hsW hfsW _ (by rw [heWd]; exact hvo) (by rw [hqW, hqV, hq₁]; omega) R₃
  rw [heWd] at R₄
  simp only [ubOp, ← hx₀, Option.some.injEq] at hop
  subst hop
  rw [he₁x] at R₄
  exact (normRec_rotGrow _).2 R₄

end Move

end SymPlGH.Paper.Section14Record
