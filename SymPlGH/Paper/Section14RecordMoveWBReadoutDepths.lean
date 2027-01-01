module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReadouts
public import SymPlGH.Paper.Section14RecordMoveWBClearReadoutDepths
public import SymPlGH.Paper.Section14RecordNormRecReadoutDepths
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWBClearSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeSpec

/-!
# The unshaded bigon keeps the readout depths below the program (Theorem 14.10, Lemma 14.23)

The readout leaves of the trees keep depths at most the length of the program (`Record.ReadoutDepths`) through the
stages of the unshaded bigon: the clearing (`Record.wbClearRec_readoutDepths`), the vacuum step, which inserts a
crossing above a corner (`Record.vacRec_readoutDepths`), the host visit, which drops a crossing and renames corners
(`Record.visitRec_readoutDepths`), the merge, which drops the chains of the deleted corners and, at a dead root, a
whole vertex tree (`Record.mergeCloseRoot_readoutDepths`), and the normal form (`normRec_readoutDepths`). Each writes
new nodes after the program. So the unshaded bigon on records keeps them (`ubOp_moveSpecDepths`), and so does the
move at the matrix of the datum (`concrete_ubOp_depths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The vacuum step -/

section Vac

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem Record.vacFull_readoutDepths
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i : ℕ) (hR : r.ReadoutDepths) : (r.vacFull ops i).ReadoutDepths := by
  cases hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 with
  | none =>
    have e : r.vacFull ops i = r := by simp only [Record.vacFull, hfm]
    rw [e]; exact hR
  | some fm =>
    cases hL : fm.left with
    | none => rw [vacFull_eq_none ops hfm hL]; exact hR
    | some N =>
      have hs := vacSame_full ops hfm hL
      have hx := (vacTrees_extends r i (K.wire N)).vacTrans (vacFull_ext_trees ops hfm hL)
      refine Record.ReadoutDepths.of_leaves hR hx.program fun t ht o ho => ?_
      have htr : (r.vacFull ops i).trees = (r.vacTrees i (K.wire N)).trees := by
        unfold Record.trees; rw [hs.vertexTrees, hs.stretches]
      rw [htr] at ht
      unfold Record.trees Record.vacTrees at ht
      simp only [List.map_map] at ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
        refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
        simp only [Function.comp_apply] at ho
        split at ho
        · rwa [RTree.readoutLeaves_vacAt] at ho
        · exact ho
      · exact ⟨t, List.mem_append_right _ ht, ho⟩


/-- **The vacuum step on records keeps the readout depths below the program.** -/
theorem Record.vacRec_readoutDepths
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record) (i : ℕ)
    (hR : r.ReadoutDepths) : (Record.vacRec ops r i).ReadoutDepths :=
  Record.vacFull_readoutDepths ops r i hR

end Vac

/-! ## The host visit -/

section Visit

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The host visit keeps the readout depths below the program.** -/
theorem WBVisitKeys.visitRecord_readoutDepths (V : WBVisitKeys) (ops : KitFormOps K Kt letters bank Gen)
    (r : Record) (hR : r.ReadoutDepths) : (V.visitRecord r ops).ReadoutDepths := by
  obtain ⟨more, hm⟩ := (V.shapeKept_visitRecord r ops).program
  intro t ht
  rw [V.visitRecord_trees r ops] at ht
  rw [hm]
  refine V.visitBase_trees_forall r
    (fun t => ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ ((V.visitBase r).program ++ more).length)
    (fun v _ hv => ?_) (fun _ _ ht => ht) (fun u hu y hy => ?_) t ht
  · rw [WBVisitKeys.vertexTree_snd]
    split
    · intro y hy
      simp only [RTree.readoutLeaves] at hy
      rw [V.innerTree_readoutLeaves r v.2] at hy
      exact hv y hy
    · intro y hy
      rw [V.innerTree_readoutLeaves r v.2] at hy
      exact hv y hy
  · have := hR u hu y hy
    show y.2.2.2 ≤ (r.program ++ more).length
    rw [List.length_append]
    omega

/-- **The host visit on records keeps the readout depths below the program.** -/
theorem Record.visitRec_readoutDepths
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record) (i : ℕ)
    (hR : r.ReadoutDepths) : (Record.visitRec ops r i).ReadoutDepths := by
  unfold Record.visitRec
  split
  · exact WBVisitKeys.visitRecord_readoutDepths _ _ r hR
  · exact hR

end Visit

/-! ## The merge -/

section Merge

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The merge with the dead root closed keeps the readout depths below the program**: its readout leaves are
readout leaves of the trees before it, over a grown program. -/
theorem Record.mergeCloseRoot_readoutDepths (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) (hR : r.ReadoutDepths) : (r.mergeCloseRoot ops i vis).ReadoutDepths := by
  obtain ⟨fm₀, moreC, esC, hpC, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hpM : (r.mergeOp i vis ops).program = r.program ++ moreC := hpC
  obtain ⟨hV', hSt', -⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  -- the readout leaves after the merge are readout leaves before it
  have hsub : ∀ v : ℕ × RTree, ∀ o ∈ (r.mgVertex i (r.mgRoot i vis) v).2.readoutLeaves, o ∈ v.2.readoutLeaves := by
    intro v o ho
    simp only [Record.mgVertex] at ho
    split at ho
    · exact RTree.readoutLeaves_dropAt_sub _ _ _ o ho
    · split at ho
      · exact RTree.readoutLeaves_dropAt_sub false (r.mgKbN i) v.2 o ho
      · exact ho
  have hM : ∀ t ∈ (r.mergeOp i vis ops).trees, ∀ o ∈ t.readoutLeaves, ∃ u ∈ r.trees, o ∈ u.readoutLeaves := by
    intro t ht o ho
    simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, g, hg', rfl⟩
    · rw [hV'] at hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv), hsub v o ho⟩
    · rw [hSt'] at hs
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      exact ⟨g.2, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, List.mem_of_mem_filter hs₀,
        List.mem_map_of_mem hg'⟩), ho⟩
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
    rw [hshc]
    refine Record.ReadoutDepths.of_leaves hR ⟨moreC ++ more, by
      show (r.mergeOp i vis ops).program ++ more = _; rw [hpM, List.append_assoc]⟩ fun t ht o ho => ?_
    rcases trees_replace_mem (s := r.mergeOp i vis ops) ht with rfl | ht'
    · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
    · exact hM t ht' o ho
  · rw [Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩]
    exact Record.ReadoutDepths.of_leaves hR ⟨moreC, hpM⟩ hM

end Merge

/-! ## The stages and the move -/

section Stages

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The merge keeps the readout depths below the program**, under the hypotheses of `WBMergeSpec`. -/
def WBMergeDepths (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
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
    r.ReadoutDepths → (mergeR vis r (e d).val).ReadoutDepths


end Stages

section MoveDepths

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

theorem ubOp_moveSpecDepths
    (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (clear vacR visitR : Record → ℕ → Record) (mergeR : Bool → Record → ℕ → Record) (normRec : Record → Record)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hclear : WBClearSpec Kt K letters decs PM clean ops₀ clear)
    (hdf : WBDiskFacts Kt letters decs PM clean)
    (hvac : WBVacSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvis : WBVisitSpec Kt K letters decs PM vac clean VOut visitR)
    (hmer : WBMergeSpec Kt K letters decs PM vac clean VOut mergeR)
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c)
    (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    (hrot : ops₀.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f)) (hK : K.DetachedLocal)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hbase : ∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a)
    (hclearD : ∀ (r : Record) (i : ℕ), r.ReadoutDepths → (clear r i).ReadoutDepths)
    (hvacD : ∀ (r : Record) (i : ℕ), r.ReadoutDepths → (vacR r i).ReadoutDepths)
    (hvisD : ∀ (r : Record) (i : ℕ), r.ReadoutDepths → (visitR r i).ReadoutDepths)
    (hmerD : WBMergeDepths Kt K letters decs PM vac clean VOut mergeR)
    (hnormD : ∀ r : Record, r.ReadoutDepths → (normRec r).ReadoutDepths) :
    MoveSpecDepths D K Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) := by
  intro x r d hH hA r' hop
  obtain ⟨hrun, hR, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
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
  have hR₁ := hclearD r (e x₀).val hR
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
  have hRV := hvacD (clear r (e x₀).val) (e₁ x₀).val hR₁
  have heVd : (eV x₀).val = (e₁ x₀).val := heV x₀
  have heVφ : (eV (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val = (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val := heV _
  -- the host visit
  have hW := hvis laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  have hRW := hvisD (vacR (clear r (e x₀).val) (e₁ x₀).val) (e₁ x₀).val hRV
  rw [heVd] at hW
  obtain ⟨nmW, eW, hdW, heW, hsW, hfsW, hvo, hgW, hqW, -⟩ := hW
  have heWd : (eW x₀).val = (e₁ x₀).val := (heW x₀).trans heVd
  -- the merge
  have hq0 : 0 < (visitR (vacR (clear r (e x₀).val) (e₁ x₀).val) (e₁ x₀).val).q := by
    rw [hqW, hqV, hq₁]
    have := hcnt4; omega
  have hM := hmer laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW _ (by rw [heWd]; exact hvo) hq0
  have hRM := hmerD laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW _ (by rw [heWd]; exact hvo) hq0 hRW
  rw [heWd] at hM hRM
  obtain ⟨nmM, eM, hdM, hsM, hfsM, -⟩ := hM
  -- the value of the term and the normal form
  have hRN := hnormD _ hRM
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  rw [← hx₀]
  rw [he₁x] at hRN
  exact hRN

end MoveDepths

/-! ## At the matrix of the datum -/

/-- **The merge of a term on records keeps the readout depths below the program**, at the shapes after the visit. -/
theorem wbMergeDepths_mergeCloseRoot {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    WBMergeDepths Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbVisitOutShape Kt vac)
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro laws wl _ _ hmc hK hbl Dt _ _ st r nm e ds c d τ _ _ hp _ hoi h hexp hD hS hF vis hvo _ hR
  obtain ⟨hsh, ht⟩ := wbMerge_shapes laws wl st r nm e ds c d τ hp hoi h hexp hD hS vis hvo
  exact Record.mergeCloseRoot_readoutDepths hK hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hmc hbl hS hF hsh ht hR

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
  (r : ℕ)

/-- **The unshaded bigon at the matrix of the datum keeps the readout depths below the program** (Theorem 14.10
with Lemma 14.23). -/
theorem concrete_ubOp_depths (W : RouteWireSystem X) :
    MoveSpecDepths D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedBigon (ubOp (Record.wbClearRec (concreteFormOps X r))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i
          (fun vis r₁ i => Record.mergeCloseRoot r₁ (concreteFormOps X r) i vis) (v.hasQ i)
            (Record.visitRec (concreteFormOps X r) v i) i) normRec) :=
  ubOp_moveSpecDepths (D := D) (vac := (routeBanks X).vac)
    (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
    (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac)
    (clear := Record.wbClearRec (concreteFormOps X r)) (vacR := Record.vacRec (concreteFormOps X r))
    (visitR := Record.visitRec (concreteFormOps X r))
    (mergeR := fun vis r₀ i => r₀.mergeCloseRoot (concreteFormOps X r) i vis) (normRec := normRec)
    (ops₀ := concreteFormOps X r)
    (hclear := wbClearSpec_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
    (hdf := wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
    (hvac := wbVacSpec_holds _ (concreteFormOps_rotInv X r))
    (hvis := wbVisitSpec_holds _ (concreteFormOps_rotInv X r))
    (hmer := wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X r)) (laws := kitLaws W (routeBlocks X))
    (hdimpos := kit_letters_dim_pos (routeBlocks X)) (wl := whiteLaws (routeBanks X))
    (hrot := concreteFormOps_rotInv X r)
    (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩) (hmc := recordKit_mapClosure X r)
    (hK := recordKit_detachedLocal X r) (hbl := recordKit_bank_letters X r)
    (hbase := fun N _ => recordKit_base_vac X r N)
    (hclearD := fun _ i h => Record.wbClearRec_readoutDepths _ i h)
    (hvacD := fun r₀ i h => Record.vacRec_readoutDepths _ r₀ i h)
    (hvisD := fun r₀ i h => Record.visitRec_readoutDepths _ r₀ i h)
    (hmerD := wbMergeDepths_mergeCloseRoot _) (hnormD := fun _ h => normRec_readoutDepths h)

end Route

end SymPlGH.Paper.Section14Record
