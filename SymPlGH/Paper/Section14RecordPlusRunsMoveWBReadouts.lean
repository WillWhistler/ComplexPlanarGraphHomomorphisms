module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMoveCover
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShapesOut
public import SymPlGH.Paper.Section14RecordMoveWBTermVacRest
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvTreesRec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDenotesRaw

/-!
# The unshaded bigon keeps the readout leaves split (Theorem 14.10, Lemma 14.23)

The readout leaves of the trees stay split (`Record.ReadoutsSplit`) through the stages of the unshaded bigon: every
stage writes new nodes after the program and keeps the readout leaves of the trees, or drops some of them. The vacuum
step (`Record.readoutsSplit_vacRec`) inserts a crossing above a corner (`RTree.readoutLeaves_vacAt`); the host visit
(`Record.readoutsSplit_visitRec`) drops a crossing and renames corners (`innerTree_readoutLeaves`); the merge
(`Record.readoutsSplit_mergeCloseRoot`) drops the chains of the deleted corners and, at a dead root, a whole vertex
tree; the normal form keeps them split (`Record.readoutsSplit_normRec`). When the clearing keeps them split
(`WBClearReadouts`), so does the unshaded bigon on records (`ubOp_moveSpecReadouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Trees with the same readout leaves -/

theorem RTree.readoutsSplit_congr {ws : WordProgram} {t u : RTree} (h : t.readoutLeaves = u.readoutLeaves)
    (hu : u.ReadoutsSplit ws) : t.ReadoutsSplit ws := by
  intro o ho; rw [h] at ho; exact hu o ho

/-! ## The vacuum step -/

section Vac

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The vacuum step keeps the readout leaves split.** -/
theorem Record.readoutsSplit_vacFull
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i : ℕ) (hR : r.ReadoutsSplit) : (r.vacFull ops i).ReadoutsSplit := by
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
      refine Record.readoutsSplit_of_leaves hR hx.program fun t ht o ho => ?_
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

/-- **The vacuum step on records keeps the readout leaves split.** -/
theorem Record.readoutsSplit_vacRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record) (i : ℕ)
    (hR : r.ReadoutsSplit) : (Record.vacRec ops r i).ReadoutsSplit :=
  Record.readoutsSplit_vacFull ops r i hR

end Vac

/-! ## The host visit -/

section Visit

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The host visit keeps the readout leaves split.** -/
theorem WBVisitKeys.readoutsSplit_visitRecord (V : WBVisitKeys) (ops : KitFormOps K Kt letters bank Gen)
    (r : Record) (hR : r.ReadoutsSplit) : (V.visitRecord r ops).ReadoutsSplit := by
  obtain ⟨more, hm⟩ := (V.shapeKept_visitRecord r ops).program
  intro t ht
  rw [V.visitRecord_trees r ops] at ht
  rw [hm]
  refine V.visitBase_trees_forall r (fun t => t.ReadoutsSplit ((V.visitBase r).program ++ more))
    (fun v _ hv => ?_) (fun _ _ ht => ht) (fun u hu => RTree.readoutsSplit_append more (hR u hu)) t ht
  rw [WBVisitKeys.vertexTree_snd]
  split
  · exact RTree.readoutsSplit_congr (V.innerTree_readoutLeaves r v.2) hv
  · exact RTree.readoutsSplit_congr (V.innerTree_readoutLeaves r v.2) hv

/-- **The host visit on records keeps the readout leaves split.** -/
theorem Record.readoutsSplit_visitRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record) (i : ℕ)
    (hR : r.ReadoutsSplit) : (Record.visitRec ops r i).ReadoutsSplit := by
  unfold Record.visitRec
  split
  · exact WBVisitKeys.readoutsSplit_visitRecord _ _ r hR
  · exact hR

end Visit

/-! ## The merge -/

section Merge

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The merge with the dead root closed keeps the readout leaves split**: its readout leaves are readout leaves of
the trees before it, over a grown program. -/
theorem Record.readoutsSplit_mergeCloseRoot (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) (hR : r.ReadoutsSplit) : (r.mergeCloseRoot ops i vis).ReadoutsSplit := by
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
    refine Record.readoutsSplit_of_leaves hR ⟨moreC ++ more, by
      show (r.mergeOp i vis ops).program ++ more = _; rw [hpM, List.append_assoc]⟩ fun t ht o ho => ?_
    rcases trees_replace_mem (s := r.mergeOp i vis ops) ht with rfl | ht'
    · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
    · exact hM t ht' o ho
  · rw [Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩]
    exact Record.readoutsSplit_of_leaves hR ⟨moreC, hpM⟩ hM

end Merge

/-! ## The stages and the move -/

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The clearing keeps the readout leaves split**, under the hypotheses of `WBClearSpec`. -/
def WBClearReadouts (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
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
    r.ReadoutsSplit → (clear r (e d).val).ReadoutsSplit

/-- **The vacuum step keeps the readout leaves split.** -/
def WBVacReadouts (vacR : Record → ℕ → Record) : Prop :=
  ∀ (r : Record) (i : ℕ), r.ReadoutsSplit → (vacR r i).ReadoutsSplit

/-- **The host visit keeps the readout leaves split.** -/
def WBVisitReadouts (visitR : Record → ℕ → Record) : Prop :=
  ∀ (r : Record) (i : ℕ), r.ReadoutsSplit → (visitR r i).ReadoutsSplit

/-- **The merge keeps the readout leaves split**, under the hypotheses of `WBMergeSpec`. -/
def WBMergeReadouts (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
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
    r.ReadoutsSplit → (mergeR vis r (e d).val).ReadoutsSplit

/-- **The normal form of the trees keeps the readout leaves split**, its trees on the program. -/
def NormRecReadouts (normRec : Record → Record) : Prop :=
  ∀ r : Record, (∀ t ∈ r.trees, t.NodesBelow r.program.length) → r.ReadoutsSplit → (normRec r).ReadoutsSplit

theorem wbVacReadouts_vacRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    WBVacReadouts (Record.vacRec ops) :=
  fun r i hR => Record.readoutsSplit_vacRec ops r i hR

theorem wbVisitReadouts_visitRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    WBVisitReadouts (Record.visitRec ops) :=
  fun r i hR => Record.readoutsSplit_visitRec ops r i hR

theorem normRecReadouts_normRec : NormRecReadouts normRec :=
  fun _ hb hR => Record.readoutsSplit_normRec hb hR

end Stages

section MoveReadouts

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded bigon keeps the readout leaves split** (Theorem 14.10 with Lemma 14.23): from the descriptions of
its stages and the preservation of the split readout leaves by each stage and by the normal form. -/
theorem ubOp_moveSpecReadouts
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
    (hclearR : WBClearReadouts Kt K letters decs PM ops₀ clear)
    (hvacR : WBVacReadouts vacR) (hvisR : WBVisitReadouts visitR)
    (hmerR : WBMergeReadouts Kt K letters decs PM vac clean VOut mergeR)
    (hnormR : NormRecReadouts normRec) :
    MoveSpecReadouts Cat K D Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) := by
  intro x r d hH hA _ _ hR r' hop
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
  have hR₁ := hclearR st r nm e ds c x₀ laws hdimpos hrot PL hmc hforms hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot
    hoi hwbL hR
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
  have hRV := hvacR (clear r (e x₀).val) (e₁ x₀).val hR₁
  have heVd : (eV x₀).val = (e₁ x₀).val := heV x₀
  have heVφ : (eV (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val = (e₁ (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S x₀)).val := heV _
  -- the host visit
  have hW := hvis laws wl ops₀ hrot hmc hK hbl st (vacR (clear r (e x₀).val) (e₁ x₀).val) nmV eV ds c x₀ τ
    hu hcl hp spot hoi hwbL hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  have hRW := hvisR (vacR (clear r (e x₀).val) (e₁ x₀).val) (e₁ x₀).val hRV
  rw [heVd] at hW
  obtain ⟨nmW, eW, hdW, heW, hsW, hfsW, hvo, hgW, hqW, -⟩ := hW
  have heWd : (eW x₀).val = (e₁ x₀).val := (heW x₀).trans heVd
  -- the merge
  have hq0 : 0 < (visitR (vacR (clear r (e x₀).val) (e₁ x₀).val) (e₁ x₀).val).q := by
    rw [hqW, hqV, hq₁]
    have := hcnt4; omega
  have hM := hmer laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW _ (by rw [heWd]; exact hvo) hq0
  have hRM := hmerR laws wl ops₀ hrot hmc hK hbl st _ nmW eW ds c x₀ τ hu hcl hp spot hoi hwbL hexp
    hdW hsW hfsW _ (by rw [heWd]; exact hvo) hq0 hRW
  rw [heWd] at hM hRM
  obtain ⟨nmM, eM, hdM, hsM, hfsM, -⟩ := hM
  -- the value of the term and the normal form
  have hRN := hnormR _ hsM.treesBelow hRM
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  rw [← hx₀]
  rw [he₁x] at hRN
  exact hRN

end MoveReadouts

end SymPlGH.Paper.Section14Record
