module

public import SymPlGH.Paper.Section14RecordMoveSizeUbStages
public import SymPlGH.Paper.Section14RecordMoveWBReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveSizeUbClear
public import SymPlGH.Paper.Section14RecordMoveSizeUbMerge
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWBClearSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeSpec

/-!
# The unshaded bigon keeps the records small (proof of Lemma 14.23)

At the matrix of the datum the unshaded bigon (`ubOp` with the clearing `wbClearRec`, the vacuum step, the host visit,
the merge and `normRec`) keeps the records of the run small (`concrete_ubOp_size`). The clearing writes nodes of the
expressions with their free numbers at most `X` and trees of numbers `O(Y + L + T)` and of `O(T)` tokens
(`wbClearRec_parts`); the vacuum step, the host visit and the merge do the same, the positions being bounded through
the items of the records, at most twice the tokens of their trees, and the host visit adding, for each dart, the keys
of the visits of the hanging trees. The numbers are then below `2 ^ (b + c (|G| + 1))` (`ub_nums_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Keys and wires -/

/-- **The keys of the items of a record are at most the bound of the numbers of its trees**, when the items are
keyed. -/
theorem keys_le_of_keyed {r : Record} {P : ℕ} (hk : r.ItemsKeyed) (ht : ∀ t ∈ r.rtrees, t.Payload P) :
    ∀ it ∈ r.allItems, it.key ≤ P := by
  intro it hit
  have h := hk.2 it hit
  cases hs : it.side with
  | none =>
    obtain ⟨t, htm, hkt⟩ := List.mem_flatMap.1 ((h.2 hs))
    exact keys_payload t (ht t htm) _ (RTree.readoutKeys_keys hkt)
  | some _ =>
    obtain ⟨t, htm, hkt⟩ := List.mem_flatMap.1 (h.1 (by simp [hs]))
    exact keys_payload t (ht t htm) _ (RTree.crossingKeys_keys hkt)


/-! ## The chain of the stages -/

section Chain

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The parts of the clearing and the term of the unshaded bigon**: when the numbers of the operations of the kit
and the positions of `30 (1485 T + 1296) + 3` items, for the tokens of the program `Lp` of the merge, are at most
`Xb`, the new nodes of the expressions have their free numbers at most `Xb` and no detached tree, at most two forms
are added and no face, and the trees after the merge have numbers `O(Y + Lp + T)` plus the keys of the visits of the
hanging trees, and `O(T)` tokens. -/
theorem ub_chain {r rd v w r₅ : Record} {i Y Z Xb Lp : ℕ} (hrd : rd = Record.wbClearRec ops r i)
    (hv : v = Record.vacRec ops rd i) (hw : w = Record.visitRec ops v i) (h₅ : r₅ = w.mergeCloseRoot ops i (v.hasQ i))
    (hLp : r₅.program.length = Lp) (hLd : rd.program.length ≤ Lp)
    (hOld : r.Old Y) (hforms : r.FormsWiresLe Z)
    (hSa : StageInv K letters (r.clearVertex i))
    (hSb : StageInv K letters ((r.clearVertex i).clearVertex (r.graph.F i)))
    (hSc : StageInv K letters (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i))
    (hSd : StageInv K letters ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i).wbPassLast ops (r.graph.Linv (r.graph.Linv i)) i))
    (hFb : ∃ g ∈ ((r.clearVertex i).clearVertex (r.graph.F i)).forms,
      g.node = (((r.clearVertex i).clearVertex (r.graph.F i)).faceGet
        (((r.clearVertex i).clearVertex (r.graph.F i)).diskIdx i)).2.2)
    (hFc : ∃ g ∈ (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).forms,
      g.node = ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).faceGet
        ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).diskIdx i)).2.2)
    (hSrd : StageInv K letters rd) (hSv : StageInv K letters v) (hSw : StageInv K letters w)
    (hroot : ∀ x ∈ v.vertexTrees, x.1 < v.graph.count)
    (hFd : rd.FormsWiresLe Z) (hFw : w.FormsWiresLe Z)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Xb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Xb)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ Xb) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ Xb)
    (hu : ops.unitTag ≤ Xb) (hbt : ∀ a, a ≤ Z → ops.baseTag a ≤ Xb) (h1 : 1 ≤ Xb)
    (hXb : (30 * (1485 * r.treeNodes + 1296) + 3) * 2 ^ Lp ≤ Xb) :
    r.AppendsOK Lp Xb r₅ ∧ r₅.forms.length ≤ r.forms.length + 2 ∧ r₅.faces.length ≤ r.faces.length ∧
      (∀ t ∈ r₅.rtrees, t.Payload (64 * Y + 25 * Lp + 76 * r.treeNodes + 154 + rd.graph.count * (v.hangCount + 1))) ∧
      treesCode r₅.trees ≤ 15 * (1485 * r.treeNodes + 1296) ∧ r₅.graph = wbCode rd.graph i := by
  set Tn := r.treeNodes with hTn
  have e₁ : 3 * (2970 * Tn + 2592) ≤ 30 * (1485 * Tn + 1296) + 3 := by omega
  have h2 : 2 ^ Lp ≤ Xb := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hXb
  -- the clearing
  obtain ⟨Ad, fd, ad, -, pd, cd⟩ := wbClearRec_parts ops (X := Xb) (L := Lp) (T := Tn) hOld le_rfl hforms hSa hSb hSc hSd
    hFb hFc (by rw [← hrd]; exact hLd) hW hR hWZ (le_trans (Nat.mul_le_mul_right _ e₁) hXb) h2
  rw [← hrd] at Ad fd ad pd cd
  -- the vacuum step
  have hid : rd.items ≤ 2 * (1485 * Tn + 1296) := (items_le_treesCode hSrd.keyed).trans (by omega)
  have Gv := vacRec_grows ops (A := 0) (L := Lp) hW hR hWZ hT hC hu hbt h1 rd i hFd
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hXb)
  rw [← hv] at Gv
  obtain ⟨gv, -, fv, -⟩ := vacRec_fields ops rd i
  rw [← hv] at gv fv
  have pv := vacRec_trees ops pd (keys_le_of_keyed hSrd.keyed pd) i
  rw [← hv] at pv
  have cv := vacRec_treesCode ops rd i
  rw [← hv] at cv
  -- the host visit
  have cw := visitRec_treesCode ops v i
  rw [← hw] at cw
  have hiw : w.items ≤ 30 * (1485 * Tn + 1296) := (items_le_treesCode hSw.keyed).trans (by omega)
  have hwX : w.items * 2 ^ Lp ≤ Xb :=
    le_trans (Nat.mul_le_mul_right (2 ^ Lp) (Nat.le_add_right_of_le hiw)) hXb
  have Gw := visitRec_grows ops (A := 0) (L := Lp) hW hR h2 v i (by rw [← hw]; exact hwX)
  rw [← hw] at Gw
  obtain ⟨gw, -, fw, -⟩ := visitRec_fields ops v i
  rw [← hw] at gw fw
  have pw := visitRec_trees ops pv hroot hSv.stretchesKeyed.2 i
  rw [← hw] at pw
  -- the merge
  have Gm := mergeCloseRoot_grows ops (A := 0) (L := Lp) hW hR hWZ hT hC w i (v.hasQ i) hFw hwX
  rw [← h₅] at Gm
  obtain ⟨gm, fm⟩ := mergeCloseRoot_fields ops w i (v.hasQ i)
  rw [← h₅] at gm fm
  have pm := mergeCloseRoot_trees ops pw i (v.hasQ i)
  rw [← h₅] at pm
  have cm := mergeCloseRoot_treesCode ops w i (v.hasQ i)
  rw [← h₅] at cm
  have hLv : rd.program.length ≤ Lp := hLd
  refine ⟨Ad.trans ((Record.AppendsOK.of_grows Gv).trans ((Record.AppendsOK.of_grows Gw).trans
    (Record.AppendsOK.of_grows Gm))), by have := Gv.2.1; have := Gw.2.1; have := Gm.2.1; omega, by omega,
    fun t ht => (pm t ht).mono ?_, by omega, by rw [gm, gw, gv]⟩
  rw [gv]
  omega

end Chain

/-! ## Numbers -/

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

/-- **The numbers of the unshaded bigon.** -/
theorem ub_nums_le {b G Lp Tn K₀ c : ℕ} (hL : Lp ≤ b + 83 * G + 32) (hT : Tn ≤ 38 * G) (hc : c = 400 + K₀) :
    (30 * (1485 * Tn + 1296) + 3) * 2 ^ Lp + K₀ + 1 ≤ 2 ^ (b + c * (G + 1)) ∧
      2 ^ b ≤ 2 ^ (b + c * (G + 1)) ∧
      ∀ H, H ≤ 4 * G + 1 →
        2 * (64 * 2 ^ b + 25 * Lp + 76 * Tn + 154 + 2 ^ b * H + 5 * (15 * (1485 * Tn + 1296)) + 3) + Lp + 4 +
          12 * (15 * (1485 * Tn + 1296)) ≤ 2 ^ (b + c * (G + 1)) := by
  subst hc
  have hcG : (400 + K₀) * (G + 1) = 400 * G + 400 + K₀ * G + K₀ := by ring
  have hG := succ_le_two_pow G
  have hK := succ_le_two_pow K₀
  have hbG := succ_le_two_pow (b + G)
  set E := b + (400 + K₀) * (G + 1) with hE
  refine ⟨?_, Nat.pow_le_pow_right (by norm_num) (by omega), fun H hH => ?_⟩
  · have a : 30 * (1485 * Tn + 1296) + 3 ≤ 2 ^ 21 * (G + 1) := by omega
    have b₁ : (30 * (1485 * Tn + 1296) + 3) * 2 ^ Lp ≤ 2 ^ (21 + G + Lp) := by
      calc (30 * (1485 * Tn + 1296) + 3) * 2 ^ Lp ≤ 2 ^ 21 * (G + 1) * 2 ^ Lp := Nat.mul_le_mul_right _ a
        _ ≤ 2 ^ 21 * 2 ^ G * 2 ^ Lp := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG)
        _ = 2 ^ (21 + G + Lp) := by rw [pow_add, pow_add]
    have b₂ : 2 ^ (21 + G + Lp) ≤ 2 ^ (b + 84 * G + 53 + K₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b₃ : 2 ^ K₀ ≤ 2 ^ (b + 84 * G + 53 + K₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b₄ : 2 ^ (b + 84 * G + 53 + K₀ + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at b₄
    omega
  · have c₁ : 2 ^ b * H ≤ 2 ^ b * 2 ^ (G + 3) := Nat.mul_le_mul_left _ (by
      have : 2 ^ (G + 3) = 8 * 2 ^ G := by rw [pow_add]; ring
      omega)
    have c₂ : 2 ^ b * 2 ^ (G + 3) = 2 ^ (b + G + 3) := by rw [← pow_add, Nat.add_assoc]
    have c₃ : 2 ^ (b + G + 25) = 2 ^ 25 * 2 ^ (b + G) := by
      rw [show b + G + 25 = 25 + (b + G) by omega, pow_add]
    have c₄ : 2 ^ (b + 7) = 2 ^ 7 * 2 ^ b := by rw [pow_add, Nat.mul_comm]
    have c₅ : 2 ^ (b + G + 3) ≤ 2 ^ (b + G + 25) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c₆ : 2 ^ b ≤ 2 ^ (b + G) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c₇ : 2 ^ (b + G + 27) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c₈ : 2 ^ (b + G + 27) = 4 * 2 ^ (b + G + 25) := by rw [show b + G + 27 = b + G + 25 + 2 by omega, pow_add]; ring
    omega

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- The constant of the numbers of the unshaded bigon at the matrix of the datum. -/
abbrev ubC : ℕ := 400 + (wlpZ X + wlpW X)

/-- **The stored forms of a record between the stages have their wires at most `wlpZ`.** -/
theorem stage_formsWiresLe {r : Record} (hS : StageInv (recordKit X rk) (routeBlocks X).letters r) :
    r.FormsWiresLe (wlpZ X) := by
  intro g hg
  have hb := (route_letters_banks_le X rk).2
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact (hb _ _ ((hS.formsInBanks g hg).1 w hw)).trans (by unfold wlpZ; omega)
  · exact (hb _ _ ((hS.formsInBanks g hg).2 w hw)).trans (by unfold wlpZ; omega)

/-- The unshaded bigon at the matrix of the datum. -/
abbrev ubConcreteOp : Record → ℕ → Option Record :=
  ubOp (Record.wbClearRec (concreteFormOps X rk))
    (fun r₀ i => let v := r₀.vacRec (concreteFormOps X rk) i;
      (v.visitRec (concreteFormOps X rk) i).mergeCloseRoot (concreteFormOps X rk) i (v.hasQ i)) normRec

theorem ub_kit_at {Xb : ℕ} (h : wlpZ X + wlpW X + 1 ≤ Xb) :
    (∀ s Q b, (concreteFormOps X rk).rotWire s Q b ≤ Xb) ∧ (∀ R₀ L₀ Q, (concreteFormOps X rk).rotConst R₀ L₀ Q ≤ Xb) ∧
      (∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ wlpZ X) → (∀ w ∈ L₁, w ≤ wlpZ X) → (∀ w ∈ R₂, w ≤ wlpZ X) →
        (∀ w ∈ L₂, w ≤ wlpZ X) → (concreteFormOps X rk).gatherTag R₁ L₁ R₂ L₂ ≤ Xb) ∧
      (∀ R₁ L₁ R₂ L₂, (concreteFormOps X rk).gatherConst R₁ L₁ R₂ L₂ ≤ Xb) ∧ (concreteFormOps X rk).unitTag ≤ Xb ∧
      (∀ a, a ≤ wlpZ X → (concreteFormOps X rk).baseTag a ≤ Xb) := by
  obtain ⟨K₁, K₂, -, K₄, K₅, K₆, K₇, -, -⟩ := wlp_kit_nums X rk
  exact ⟨fun s Q b => (K₁ s Q b).trans (by omega), fun R₀ L₀ Q => (K₂ R₀ L₀ Q).trans (by omega),
    fun R₁ L₁ R₂ L₂ a b c e => (K₄ R₁ L₁ R₂ L₂ a b c e).trans (by omega), fun R₁ L₁ R₂ L₂ => (K₅ R₁ L₁ R₂ L₂).trans (by omega),
    K₆.trans (by omega), fun a ha => (K₇ a).trans (by omega)⟩

/-- The arithmetic of the payload bound after the normal form. -/
private theorem ub_fin_le {M P₅ B Lp T A Pr Q tc Xb : ℕ} (hM : M = P₅ + 5 * A + 3)
    (hP : P₅ = 64 * B + 25 * Lp + 76 * T + 154 + Pr) (hHb : Pr ≤ Q) (hc : tc ≤ A)
    (hfin : 2 * (64 * B + 25 * Lp + 76 * T + 154 + Q + 5 * A + 3) + Lp + 4 + 12 * A ≤ Xb) :
    2 * M + Lp + 4 + 12 * tc ≤ Xb := by
  subst hM hP
  omega

/-- **The parts of the unshaded bigon** at the matrix of the datum. -/
theorem ub_parts (W : RouteWireSystem X) {x : Input D} {r r' : Record} {d : ℕ}
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedBigon d) (hop : ubConcreteOp X rk r d = some r')
    (hp : r'.programNodes ≤ r.programNodes + 83 * gsize D x + 32) (hq : r'.q + 1 = r.q) :
    r'.graph.width ≤ 5 * r'.graph.count ∧ r'.faces.length ≤ r.faces.length + 2 ∧
      r'.forms.length ≤ r.forms.length + 2 ∧ (∃ l, r'.exprs = r.exprs ++ l ∧ ∀ e ∈ l, e.isDet = false) ∧
      ∀ b, r.programNodes ≤ b → (∀ t ∈ r.tokens, t < 2 ^ b) →
        r'.FreeFieldsLe (2 ^ (b + ubC X * (gsize D x + 1))) := by
  obtain ⟨Sa, Sb, Sc, Sd, Fb, Fc, S₁, SV, hroot, hhang, SW, SM, hg₁⟩ :=
    ub_stages (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac) (concreteFormOps X rk)
      (wbClearSpec_rec _ (recordKit_detachedLocal X rk) (recordKit_bank_letters X rk))
      (wbVacSpec_holds _ (concreteFormOps_rotInv X rk)) (wbVisitSpec_holds _ (concreteFormOps_rotInv X rk))
      (wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X rk))
      (wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X))) (kitLaws W (routeBlocks X))
      (kit_letters_dim_pos (routeBlocks X)) (whiteLaws (routeBanks X)) (recordKit_detachedLocal X rk)
      (recordKit_bank_letters X rk) (concreteFormOps_rotInv X rk)
      ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X rk)
      (fun N _ => recordKit_base_vac X rk N) hH hA rfl
  have hop' := hop
  simp only [ubConcreteOp, ubOp, Option.some.injEq] at hop'
  subst hop'
  generalize hi : ubDart r.graph d = i at *
  obtain ⟨rd, hrd⟩ : ∃ rd, rd = Record.wbClearRec (concreteFormOps X rk) r i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Record.vacRec (concreteFormOps X rk) rd i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Record.visitRec (concreteFormOps X rk) v i := ⟨_, rfl⟩
  obtain ⟨r₅, h₅⟩ : ∃ r₅, r₅ = w.mergeCloseRoot (concreteFormOps X rk) i (v.hasQ i) := ⟨_, rfl⟩
  rw [← hrd] at S₁ SV hroot hhang SW SM hg₁ hp hq ⊢
  rw [← hv] at SV hroot hhang SW SM hp hq ⊢
  rw [← hw] at SW SM hp hq ⊢
  rw [← h₅] at SM hp hq ⊢
  have hI := hH.1
  have hlam := hH.2.2.1
  obtain ⟨hparts, hcnt⟩ := width_parts_le hH
  have hhr := Record.hangCount_le hI.normal
  have hTN : r.treeNodes ≤ 38 * gsize D x := by omega
  have hforms : r.FormsWiresLe (wlpZ X) := wlp_forms_wiresLe X rk hI
  have hFd := stage_formsWiresLe X rk S₁
  have hFw := stage_formsWiresLe X rk SW
  obtain ⟨-, -, hWZ, -, -, -, -, -, -⟩ := wlp_kit_nums X rk
  -- the programs
  obtain ⟨Lp, hLp⟩ : ∃ Lp, r₅.program.length = Lp := ⟨_, rfl⟩
  have hLd : rd.program.length ≤ Lp := by
    have hA : ∀ y, y ≤ (rd.items + 3) * 2 ^ Lp + w.items * 2 ^ Lp + 2 ^ Lp →
        y ≤ wlpZ X + wlpW X + 1 + ((rd.items + 3) * 2 ^ Lp + w.items * 2 ^ Lp + 2 ^ Lp) :=
      fun y hy => hy.trans (Nat.le_add_left _ _)
    obtain ⟨k₁, k₂, k₄, k₅, k₆, k₇⟩ := ub_kit_at X rk
      (Xb := wlpZ X + wlpW X + 1 + ((rd.items + 3) * 2 ^ Lp + w.items * 2 ^ Lp + 2 ^ Lp)) (Nat.le_add_right _ _)
    have h1' : 1 ≤ wlpZ X + wlpW X + 1 + ((rd.items + 3) * 2 ^ Lp + w.items * 2 ^ Lp + 2 ^ Lp) :=
      le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _)
    have hwA : w.items * 2 ^ Lp ≤ wlpZ X + wlpW X + 1 + ((rd.items + 3) * 2 ^ Lp + w.items * 2 ^ Lp + 2 ^ Lp) :=
      hA _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    have Gv := vacRec_grows (concreteFormOps X rk) (A := 0) (L := Lp) k₁ k₂ hWZ k₄ k₅ k₆ k₇ h1' rd i hFd
      (hA _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have Gw := visitRec_grows (concreteFormOps X rk) (A := 0) (L := Lp) k₁ k₂ (hA _ (Nat.le_add_left _ _)) v i
      (by rw [← hw]; exact hwA)
    have Gm := mergeCloseRoot_grows (concreteFormOps X rk) (A := 0) (L := Lp) k₁ k₂ hWZ k₄ k₅ w i (v.hasQ i) hFw hwA
    rw [← hv] at Gv; rw [← hw] at Gw; rw [← h₅] at Gm
    have a₁ := (Record.AppendsOK.of_grows Gv).program_length_le
    have a₂ := (Record.AppendsOK.of_grows Gw).program_length_le
    have a₃ := (Record.AppendsOK.of_grows Gm).program_length_le
    omega
  have chain : ∀ Y Xb, r.Old Y → (30 * (1485 * r.treeNodes + 1296) + 3) * 2 ^ Lp + (wlpZ X + wlpW X) + 1 ≤ Xb →
      r.AppendsOK Lp Xb r₅ ∧ r₅.forms.length ≤ r.forms.length + 2 ∧ r₅.faces.length ≤ r.faces.length ∧
      (∀ t ∈ r₅.rtrees, t.Payload (64 * Y + 25 * Lp + 76 * r.treeNodes + 154 + rd.graph.count * (v.hangCount + 1))) ∧
      treesCode r₅.trees ≤ 15 * (1485 * r.treeNodes + 1296) ∧ r₅.graph = wbCode rd.graph i := by
    intro Y Xb hY hXb
    obtain ⟨k₁, k₂, k₄, k₅, k₆, k₇⟩ := ub_kit_at X rk (Xb := Xb) (by omega)
    exact ub_chain (concreteFormOps X rk) hrd hv hw h₅ hLp hLd hY hforms Sa Sb Sc Sd Fb Fc S₁ SV SW hroot hFd hFw
      k₁ k₂ hWZ k₄ k₅ k₆ k₇ (by omega) (by omega)
  -- the first pass, for the parts that do not depend on `b`
  have O₀ : r.Old (r.tokens.foldr max 0) := old_of_tokens fun y hy => le_foldr_max_nat hy
  obtain ⟨⟨-, l, hl, hlok⟩, hf, hb, -, -, hg⟩ := chain _ _ O₀ le_rfl
  refine ⟨by rw [normRec_graph, hg, wbCode_width], by rw [normRec_faces_length]; omega, by rw [normRec_forms]; omega,
    ⟨l, by rw [normRec_exprs, hl], fun e he => isDet_of_sizeOK (hlok hLp.le e he)⟩, fun b hpn ht => ?_⟩
  -- the second pass, at `b`
  have hY : r.Old (2 ^ b) := old_of_tokens fun y hy => (ht y hy).le
  have hLb : Lp ≤ b + 83 * gsize D x + 32 := by
    obtain ⟨m, hm⟩ := normRec_program_ext r₅
    have := congrArg List.length hm
    simp only [List.length_append] at this
    unfold Record.programNodes at hp hpn
    omega
  obtain ⟨n₁, n₂, n₃⟩ := ub_nums_le (K₀ := wlpZ X + wlpW X) (c := ubC X) hLb hTN rfl
  set Xb := 2 ^ (b + ubC X * (gsize D x + 1)) with hXb
  obtain ⟨⟨-, l', hl', hlok'⟩, -, -, pm, cm, -⟩ := chain _ Xb hY (by omega)
  -- the trees after the normal form
  have hH4 : v.hangCount + 1 ≤ 4 * gsize D x + 1 := by omega
  set P₅ := 64 * 2 ^ b + 25 * Lp + 76 * r.treeNodes + 154 + rd.graph.count * (v.hangCount + 1) with hP₅
  set M := P₅ + 5 * (15 * (1485 * r.treeNodes + 1296)) + 3 with hM
  have hcodes : ∀ t ∈ r₅.trees, AllLe M t.code := by
    intro t ht'
    refine (allLe_code_of_payload (pm t ht')).mono ?_
    have h₁ := RTree.nodes_le_code_length t
    have h₂ := code_le_treesCode ht'
    omega
  have hk₅ : ∀ it ∈ r₅.allItems, it.key ≤ M := fun it h => (keys_le_of_keyed SM.keyed pm it h).trans (by omega)
  have hpay := normRec_payload (r := r₅) (M := M) (by omega) hcodes hk₅
  have hcount : rd.graph.count ≤ 2 ^ b := by rw [hg₁]; exact hY.count
  have hHb : rd.graph.count * (v.hangCount + 1) ≤ 2 ^ b * (v.hangCount + 1) := Nat.mul_le_mul_right _ hcount
  have hfin := n₃ (v.hangCount + 1) hH4
  obtain ⟨e₁, e₂, e₃, e₄⟩ := wbCode_le r.graph i hY.left hY.right hY.names
  have hYc := hY.count
  have hYq := hY.q
  have hg' : (normRec r₅).graph = wbCode r.graph i := by rw [normRec_graph, hg, hg₁]
  refine ⟨by rw [hg']; omega, fun y hy => (e₂ y (by rw [← hg']; exact hy)).trans (by omega),
    fun y hy => (e₃ y (by rw [← hg']; exact hy)).trans (by omega),
    fun y hy => (e₄ y (by rw [← hg']; exact hy)).trans (by omega),
    fun t ht' => (hpay t ht').mono ?_, fun e he => ?_, by omega⟩
  · have hc5 : treesCode r₅.trees ≤ 15 * (1485 * r.treeNodes + 1296) := cm
    rw [hLp]
    generalize 2 ^ b * (v.hangCount + 1) = Q at hHb hfin
    generalize rd.graph.count * (v.hangCount + 1) = Pr at hHb hP₅
    generalize 2 ^ (b + ubC X * (gsize D x + 1)) = F at hfin hXb
    generalize 2 ^ b = B at hfin hP₅
    exact ub_fin_le hM hP₅ hHb hc5 hfin
  · rw [normRec_exprs, hl'] at he
    rcases List.mem_append.1 he with he | he
    · exact (freeLe_of_code (hY.expr e he)).mono (by omega)
    · exact (hlok' hLp.le e he).1

/-- **The unshaded bigon keeps the records small** (Lemma 14.23) at the matrix of the datum. -/
theorem concrete_ubOp_size (W : RouteWireSystem X) :
    MoveSpecSize D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedBigon (ubConcreteOp X rk)
      (ubC X + 1100 + 400 * ((recordKit X rk).arity + routeLetterBound X) + routeLetterBound X) := by
  have hmove := concrete_unshadedBigon (X := X) (r := rk) W (wbVisitOutShape (concreteKt X) (routeBanks X).vac)
    (Record.wbClearRec (concreteFormOps X rk)) (Record.vacRec (concreteFormOps X rk))
    (Record.visitRec (concreteFormOps X rk)) (fun vis r i => r.mergeCloseRoot (concreteFormOps X rk) i vis)
    (wbClearSpec_rec _ (recordKit_detachedLocal X rk) (recordKit_bank_letters X rk))
    (wbVacSpec_holds _ (concreteFormOps_rotInv X rk)) (wbVisitSpec_holds _ (concreteFormOps_rotInv X rk))
    (wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X rk)) (wbOneTerm _ _ _ _ _ _ _)
    (concrete_ubOp_depths X rk W)
  refine moveSpecSize_of_parts (c := ubC X) (A := routeLetterBound X) hmove (route_letters_banks_le X rk).1
    (route_letters_banks_le X rk).2 fun x r r' d hH hA hop => ?_
  have hM := hmove x r d hH hA
  rw [hop] at hM
  obtain ⟨-, hq, -, hp, -, -, -⟩ := hM
  have hq' : r'.q + 1 = r.q := by simpa [MoveKind.delta] using hq
  obtain ⟨hw, hf, hm, ⟨l, hl, hd⟩, hfree⟩ := ub_parts X rk W hH hA hop hp hq'
  refine ⟨hw, hf, hm, ⟨l, hl, fun e he t w' het => ?_⟩, fun b _ hpn _ ht => hfree b hpn ht⟩
  have := hd e he
  rw [het] at this
  exact absurd this (by simp)
end Route

end SymPlGH.Paper.Section14Record
