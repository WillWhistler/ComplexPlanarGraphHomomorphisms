module

public import SymPlGH.Paper.Section14RecordMoveSizeLeafRoute
public import SymPlGH.Paper.Section14RecordMoveSizeContract
public import SymPlGH.Paper.Section14RecordMoveSizeSubdivide
public import SymPlGH.Paper.Section14RecordRunSizeParts

/-!
# The unshaded doubled leaf keeps the records small (proof of Lemma 14.23)

At the matrix of the datum the unshaded doubled leaf (`wlpOp` with the emission of the kit and `normRec`) keeps the
records of the run small (`concrete_wlpOp_size`): outside the residual configuration its parts are those of the
pipeline of the clearing, the move for the term and the normal form (`wlpPipe_parts`); in the residual configuration
the subdivided record goes through the same pipeline, then the contraction and the normal form, whose numbers are
bounded through the tokens of the record before the contraction (`tokens_allLe_of_parts`, `m2Op_allLe`). The numbers
are then below `2 ^ (b + c (|G| + 1))` (`wlp_nums_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Numbers -/

theorem le_two_pow_self' (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

theorem mul_pow_le_pow {a k m n : ℕ} (ha : a ≤ 2 ^ k) (h : k + m ≤ n) : a * 2 ^ m ≤ 2 ^ n :=
  calc a * 2 ^ m ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (k + m) := by rw [pow_add]
    _ ≤ 2 ^ n := pow_le_pow_of_le' h

/-- **The numbers of the unshaded doubled leaf outside the residual configuration are small.** -/
theorem wlp_nums_le {b G L I T K₀ c : ℕ} (hL : L ≤ b + 83 * G + 32) (hI : I ≤ 14 * G) (hT : T ≤ 38 * G + 1)
    (hc : c = 20000 + 3 * K₀) {Z W : ℕ} (hK : 5 * Z + W + 6 = K₀) :
    (3 * I + 2) * 2 ^ L ≤ 2 ^ (b + c * (G + 1)) ∧ 5 * Z + W ≤ 2 ^ (b + c * (G + 1)) ∧
      2 ^ b ≤ 2 ^ (b + c * (G + 1)) ∧ wlpTreeBound (2 ^ b) Z W L T ≤ 2 ^ (b + c * (G + 1)) := by
  have hE : 20000 * G + 20000 + 3 * K₀ ≤ c * (G + 1) := by subst hc; nlinarith
  generalize c * (G + 1) = E at hE
  have hb : b ≤ 2 ^ b := le_two_pow_self' b
  refine ⟨?_, ?_, pow_le_pow_of_le' (by omega), ?_⟩
  · exact mul_pow_le_pow (k := 3 * I + 2) (le_two_pow_self' _) (by omega)
  · exact (le_two_pow_self' _).trans (pow_le_pow_of_le' (by omega))
  · unfold wlpTreeBound wlpStepTreeBound
    obtain ⟨k, hk⟩ : ∃ k, k = 13100 * G + 2 * K₀ + 800 := ⟨_, rfl⟩
    have h₁ : 5 * L + 332 * T + 2 * Z + 2 * W + 700 ≤ 2 ^ (b + k + 3) := by
      have e : 5 * L + 332 * T + 2 * Z + 2 * W + 700 ≤ 5 * (b + k) := by omega
      have f : 5 * (b + k) ≤ 2 ^ (b + k + 3) := by
        have := le_two_pow_self' (b + k)
        have e8 : 2 ^ (b + k + 3) = 8 * 2 ^ (b + k) := by rw [pow_add]; ring
        omega
      omega
    have h₂ : 16 * 2 ^ (b + k + 3) ≤ 2 ^ (b + E) := by
      have e16 : 16 * 2 ^ (b + k + 3) = 2 ^ (b + k + 7) := by rw [pow_add 2 (b + k + 3) 4]; ring
      rw [e16]; exact pow_le_pow_of_le' (by omega)
    have h₃ : 2 ^ b ≤ 2 ^ (b + k + 3) := pow_le_pow_of_le' (by omega)
    generalize 2 ^ (b + k + 3) = P at h₁ h₂ h₃
    generalize 2 ^ (b + E) = Q at h₂ ⊢
    generalize 2 ^ b = B at h₃ ⊢
    clear hk hb
    linarith


/-! ## Counts of a record with the invariants of the run -/

/-- **The parts of a record with the invariants of the run and the corner identity**: at most `13 λ + 6 n` for `λ`
leaves of the trees and `n` darts. -/
theorem run_counts_le {K : RecordKit} {r : Record} (hI : RunInv K r)
    (hc : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) :
    r.vertexTrees.length + r.treeNodes + r.stretches.length + r.hangingTrees + r.faceDarts + r.faceEntries +
      r.items ≤ 13 * r.treeLeaves + 6 * r.graph.count ∧ r.treeNodes ≤ 4 * r.treeLeaves + r.graph.count ∧
      r.items ≤ 5 * r.treeLeaves := by
  have hT := (Record.treeNodes_le hI.normal).1
  have hX := Record.treeCrossings_le hI.normal
  have hit := r.items_le hI.keyed
  have hle := Record.treeLeaves_eq r
  have hs : r.stretches.length ≤ r.graph.count := by
    have := nodup_length_le hI.stretchesKeyed.1 fun i hi => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
      exact hI.stretchesKeyed.2 s hs
    simpa using this
  have hf : r.faceDarts ≤ r.graph.count := by
    rw [faceDarts_eq_flatMap]
    exact nodup_length_le hI.facesNodup.1 fun i hi => by
      obtain ⟨f, hf, hif⟩ := List.mem_flatMap.1 hi
      exact hI.facesNodup.2.1 f hf i hif
  have he := faceEntries_eq r hI.facesNodup.2.2
  have hh := hangingTrees_le r
  refine ⟨by omega, by omega, by omega⟩

/-- **The free numbers of a record at most `X` are at most any larger bound.** -/
theorem Record.FreeFieldsLe.mono {X Y : ℕ} {r : Record} (h : r.FreeFieldsLe X) (hXY : X ≤ Y) : r.FreeFieldsLe Y :=
  ⟨h.count.trans hXY, fun x hx => (h.left x hx).trans hXY, fun x hx => (h.right x hx).trans hXY,
    fun x hx => (h.names x hx).trans hXY, fun t ht => (h.trees t ht).mono hXY, fun e he => (h.exprs e he).mono hXY,
    h.q.trans hXY⟩


/-- **The numbers after the contraction in the residual configuration are small.** -/
theorem wlp_res_nums_le {b G c₂ W' : ℕ} :
    3 * 2 ^ (20 + 2 * (5 * (40 * (G + 1)) + 1) + (W' + 1) +
        m2Lf (40 * (G + 1)) (b + c₂ * (G + 1) + 3 + 2 * (40 * (G + 1)))) + 4 + 12 * (5 * (40 * (G + 1))) ≤
      2 ^ (b + (c₂ + 4800 + W' + 305) * (G + 1)) := by
  have hL : m2Lf (40 * (G + 1)) (b + c₂ * (G + 1) + 3 + 2 * (40 * (G + 1))) =
      b + c₂ * (G + 1) + 3 + 80 * (G + 1) + 720 * (G + 1) + 6 + 3 * (1200 * (G + 1) + 90) := by
    unfold m2Lf m2nb; ring
  rw [hL]
  obtain ⟨E, hE⟩ : ∃ E, E = 20 + 2 * (5 * (40 * (G + 1)) + 1) + (W' + 1) +
      (b + c₂ * (G + 1) + 3 + 80 * (G + 1) + 720 * (G + 1) + 6 + 3 * (1200 * (G + 1) + 90)) := ⟨_, rfl⟩
  rw [← hE]
  have h₁ : 12 * (5 * (40 * (G + 1))) + 4 ≤ 2 ^ E := (le_two_pow_self' _).trans (pow_le_pow_of_le' (by omega))
  have h₂ : 8 * 2 ^ E ≤ 2 ^ (b + (c₂ + 4800 + W' + 305) * (G + 1)) := by
    have e8 : 8 * 2 ^ E = 2 ^ (E + 3) := by rw [pow_add]; ring
    rw [e8]
    refine pow_le_pow_of_le' ?_
    have : (c₂ + 4800 + W' + 305) * (G + 1) = c₂ * (G + 1) + 4800 * (G + 1) + W' * (G + 1) + 305 * (G + 1) := by ring
    rw [this]
    have : W' ≤ W' * (G + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  generalize 2 ^ E = P at h₁ h₂ ⊢
  generalize 2 ^ (b + (c₂ + 4800 + W' + 305) * (G + 1)) = Q at h₂ ⊢
  clear hE
  linarith

theorem small_le_pow {b G c n : ℕ} (hc : 400 ≤ c) (hn : n ≤ 2 * b + 200 * G + 200) : n ≤ 2 ^ (b + c * (G + 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = b + 100 * G + 100 := ⟨_, rfl⟩
  have h₁ : k ≤ 2 ^ k := le_two_pow_self' k
  have h₂ : 2 * 2 ^ k ≤ 2 ^ (b + c * (G + 1)) := by
    have e : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    rw [e]; exact pow_le_pow_of_le' (by have : 400 * (G + 1) ≤ c * (G + 1) := Nat.mul_le_mul_right _ hc; omega)
  generalize 2 ^ k = P at h₁ h₂
  generalize 2 ^ (b + c * (G + 1)) = Q at h₂ ⊢
  omega

theorem add_four_le_pow {b E : ℕ} (h : b + 3 ≤ E) : 2 ^ b + 4 ≤ 2 ^ E := by
  have h₁ : 8 * 2 ^ b ≤ 2 ^ E := by
    have e : 8 * 2 ^ b = 2 ^ (b + 3) := by rw [pow_add]; ring
    rw [e]; exact pow_le_pow_of_le' h
  have h₂ : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize 2 ^ b = P at h₁ h₂
  generalize 2 ^ E = Q at h₁ ⊢
  omega


theorem wlpStepTreeBound_le_tree {Y Z W L T : ℕ} :
    wlpStepTreeBound (4 * Y + 5 + L + T) Z W L (15 * T + 16) ≤ wlpTreeBound Y Z W L (T + 1) := by
  simp only [wlpTreeBound, wlpStepTreeBound]; omega

/-! ## Roots -/

theorem vertexRoot_lt_of_denotes {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {st : OState Dt} (hD : Denotes Kt K r nm st) : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count := by
  obtain ⟨e, -, -, -, -, -, ⟨vs, -, hvs⟩, -⟩ := hD.darts
  intro w hw
  obtain ⟨v, -, hv, -⟩ := forall₂_exists_left hvs w hw
  rw [← hv]
  exact (e v.root).isLt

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

/-- The bound of the wires of the forms of the leaf at the matrix of the datum. -/
abbrev wlpZ : ℕ := routeLetterBound X + routeRotBound X

/-- The bound of the scalars and labels of the leaf at the matrix of the datum. -/
abbrev wlpW : ℕ := routeOpsBound X + routeGatherBound X (wlpZ X)

/-- The constant of the numbers of the leaf at the matrix of the datum. -/
abbrev wlpC : ℕ := 20000 + 3 * (5 * wlpZ X + wlpW X + 6)

theorem wlp_kit_nums :
    (∀ s Q b, (concreteFormOps X rk).rotWire s Q b ≤ wlpW X) ∧
      (∀ R L Q, (concreteFormOps X rk).rotConst R L Q ≤ wlpW X) ∧
      (∀ s Q b, (concreteFormOps X rk).rotWire s Q b ≤ wlpZ X) ∧
      (∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ wlpZ X) → (∀ w ∈ L₁, w ≤ wlpZ X) → (∀ w ∈ R₂, w ≤ wlpZ X) →
        (∀ w ∈ L₂, w ≤ wlpZ X) → (concreteFormOps X rk).gatherTag R₁ L₁ R₂ L₂ ≤ wlpW X) ∧
      (∀ R₁ L₁ R₂ L₂, (concreteFormOps X rk).gatherConst R₁ L₁ R₂ L₂ ≤ wlpW X) ∧
      (concreteFormOps X rk).unitTag ≤ wlpW X ∧ (∀ a, (concreteFormOps X rk).baseTag a ≤ a + wlpW X) ∧
      (∀ m, vacScalar m ≤ 4 * m + wlpW X) ∧ (∀ s m, routeDecoder s m ≤ m + wlpW X) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := concreteFormOps_nums X rk
  have hW1 : 1 ≤ wlpW X := by unfold wlpW routeOpsBound; omega
  have hOW : routeOpsBound X ≤ wlpW X := by unfold wlpW; omega
  have hGW : routeGatherBound X (wlpZ X) ≤ wlpW X := by unfold wlpW; omega
  have hRZ : routeRotBound X ≤ wlpZ X := by unfold wlpZ; omega
  refine ⟨fun s Q b => (h₁ s Q b).trans (by omega), fun R L Q => (h₃ R L Q).trans (by omega),
    fun s Q b => (h₂ s Q b).trans (by omega), fun R₁ L₁ R₂ L₂ a b c e => (h₇ _ R₁ L₁ R₂ L₂ a b c e).trans (by omega),
    fun R₁ L₁ R₂ L₂ => (h₄ R₁ L₁ R₂ L₂).trans (by omega), h₅.trans (by omega), fun a => (h₆ a).trans (by omega),
    fun m => (vacScalar_le m).trans (by omega), fun s m => (routeDecoder_le s m).trans (by omega)⟩

/-- **The forms of a record of the run have their wires at most `wlpZ`.** -/
theorem wlp_forms_wiresLe {r : Record} (hI : RunInv (recordKit X rk) r) : ∀ g ∈ r.forms, g.WiresLe (wlpZ X) := by
  intro g hg
  have hb := (route_letters_banks_le X rk).2
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact (hb _ _ ((hI.formsInBanks g hg).1 w hw)).trans (by unfold wlpZ; omega)
  · exact (hb _ _ ((hI.formsInBanks g hg).2 w hw)).trans (by unfold wlpZ; omega)

theorem isDet_of_sizeOK {X : ℕ} {e : ENode} (h : e.SizeOK X 0) : e.isDet = false := by
  cases e with
  | detached t w => have := h.2 t w rfl; have := RTree.one_le_nodes t; omega
  | _ => rfl

/-- **The parts of the unshaded doubled leaf outside the residual configuration** at the matrix of the datum. -/
theorem wlp_nonres_parts (W : RouteWireSystem X) {x : Input D} {r r' : Record} {d : ℕ}
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = false)
    (hop : wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec r d =
      some r')
    (hp : r'.programNodes ≤ r.programNodes + 83 * gsize D x + 32) :
    r'.graph.width ≤ 5 * r'.graph.count ∧ r'.faces.length ≤ r.faces.length + 2 ∧
      r'.forms.length ≤ r.forms.length + 2 ∧ (∃ l, r'.exprs = r.exprs ++ l ∧ ∀ e ∈ l, e.isDet = false) ∧
      ∀ b, r.programNodes ≤ b → (∀ t ∈ r.tokens, t < 2 ^ b) →
        r'.FreeFieldsLe (2 ^ (b + wlpC X * (gsize D x + 1))) := by
  obtain ⟨r₂, hstep, hI₁, hS₁, hI₃, hX₁, hρ₁⟩ := wlpRoute_stages X rk W x r d hH hA hR
  have hop' := hop
  simp only [wlpOp, hR, Bool.false_eq_true, ite_false, hstep, Option.map_some, Option.some.injEq] at hop'
  subst hop'
  obtain ⟨K₁, K₂, K₃, K₄, K₅, K₆, K₇, K₈, K₉⟩ := wlp_kit_nums X rk
  have hI := hH.1
  have hforms := wlp_forms_wiresLe X rk hI
  have hX₁r := Record.treeCrossings_le hI.normal
  have hlam := hH.2.2.1
  have hlame := Record.treeLeaves_eq r
  obtain ⟨hparts, -⟩ := width_parts_le hH
  set L := (normRec (wlpDead (wlpClear r d) d r₂)).program.length with hLdef
  set I₁ := 2 * (wlpClear r d).treeCrossings + (wlpClear r d).treeReadouts with hI₁def
  have hI₁b : I₁ ≤ 14 * gsize D x := by omega
  have hTN : r.treeNodes ≤ 38 * gsize D x := by omega
  -- the first pass, for the parts that do not depend on `b`
  have O₀ : r.Old (r.tokens.foldr max 0) := old_of_tokens fun y hy => le_foldr_max_nat hy
  obtain ⟨hg, hf, hb, -, ⟨l, hl, hlok⟩, -⟩ := wlpPipe_parts (concreteFormOps X rk) vacScalar routeDecoder
    (A := 0) (X := (3 * I₁ + 2) * 2 ^ L + (5 * wlpZ X + wlpW X) + 1) (L := L) O₀ hforms le_rfl hI₁ hS₁ hstep
    hI₃.itemsOfTrees le_rfl K₁ K₂ K₃ K₄ K₅ K₆ K₇ K₈ K₉ (by show (3 * I₁ + 2) * 2 ^ L ≤ _; omega) (by omega)
    (by omega)
  refine ⟨by rw [hg, DartCode.leafGraph_width], by omega, by omega, ⟨l, hl, fun e he => isDet_of_sizeOK (hlok e he)⟩,
    fun b hpn ht => ?_⟩
  -- the second pass, at `b`
  have hY : r.Old (2 ^ b) := old_of_tokens fun y hy => (ht y hy).le
  have hLb : L ≤ b + 83 * gsize D x + 32 := by unfold Record.programNodes at hp hpn; omega
  obtain ⟨n₁, n₂, n₃, n₄⟩ := wlp_nums_le (Z := wlpZ X) (W := wlpW X) (K₀ := 5 * wlpZ X + wlpW X + 6)
    (c := wlpC X) (T := r.treeNodes) hLb hI₁b (by omega) rfl rfl
  obtain ⟨-, -, -, hq, ⟨l', hl', hlok'⟩, htr⟩ := wlpPipe_parts (concreteFormOps X rk) vacScalar routeDecoder
    (A := 0) (X := 2 ^ (b + wlpC X * (gsize D x + 1))) (L := L) hY hforms le_rfl hI₁ hS₁ hstep
    hI₃.itemsOfTrees le_rfl K₁ K₂ K₃ K₄ K₅ K₆ K₇ K₈ K₉ n₁ n₂ (Nat.one_le_two_pow)
  obtain ⟨e₁, e₂, e₃⟩ := DartCode.leafGraph_le r.graph d hY.left hY.right hY.names
  have hcnt : (r.graph.leafGraph d).count ≤ r.graph.count := by
    simp only [DartCode.leafGraph, DartCode.restrict]
    exact (List.length_filter_le _ _).trans (by simp)
  set X' := 2 ^ (b + wlpC X * (gsize D x + 1))
  refine ⟨by rw [hg]; exact hcnt.trans (hY.count.trans n₃), fun y hy => (e₁ y (by rw [← hg]; exact hy)).trans n₃,
    fun y hy => (e₂ y (by rw [← hg]; exact hy)).trans n₃, fun y hy => (e₃ y (by rw [← hg]; exact hy)).trans n₃,
    fun t ht' => (htr t ht').mono n₄, fun e he => ?_, by rw [hq]; exact hY.q.trans n₃⟩
  rw [hl'] at he
  rcases List.mem_append.1 he with he | he
  · exact (freeLe_of_code (hY.expr e he)).mono n₃
  · exact (hlok' e he).1

/-- **The pipeline of the residual configuration before the contraction**: the clearing, the subdivision, the move for
the term and the normal form. -/
theorem wlp_res_pipe {r r₀ : Record} {d Y Xb T : ℕ} (hOld : r.Old Y) (hTN : r.treeNodes ≤ T)
    (hforms : ∀ g ∈ r.forms, g.WiresLe (wlpZ X))
    (hs₁ : StageInv (recordKit X rk) (routeBlocks X).letters (wlpClear r d))
    (hIs : StageInv (recordKit X rk) (routeBlocks X).letters ((wlpClear r d).wlpSub d))
    (hSs : LeafShape ((wlpClear r d).wlpSub d) d)
    (h₀ : wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
      ((wlpClear r d).wlpSub d) d = some r₀)
    (hit₃ : ∀ it ∈ (wlpDead ((wlpClear r d).wlpSub d) d r₀).allItems,
      it ∈ (wlpDead ((wlpClear r d).wlpSub d) d r₀).rtrees.flatMap RTree.ritems)
    (hX : (3 * (2 * (wlpClear r d).treeCrossings + (wlpClear r d).treeReadouts) + 2) *
      2 ^ (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).program.length ≤ Xb)
    (hZX : 5 * wlpZ X + wlpW X ≤ Xb) (h1 : 1 ≤ Xb) :
    (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).graph = ((wlpClear r d).wlpSub d).graph.leafGraph d ∧
      (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).faces.length ≤ r.faces.length ∧
      (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).forms.length ≤ r.forms.length + 1 ∧
      (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).q = r.q ∧
      (∃ l, (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).exprs = r.exprs ++ l ∧ ∀ e ∈ l, e.SizeOK Xb 0) ∧
      ∀ t ∈ (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).rtrees,
        t.Payload (wlpStepTreeBound (4 * Y + 5 + (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).program.length + T)
          (wlpZ X) (wlpW X) (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).program.length (15 * T + 16)) := by
  obtain ⟨K₁, K₂, K₃, K₄, K₅, K₆, K₇, K₈, K₉⟩ := wlp_kit_nums X rk
  set r₁ := wlpClear r d with hr₁
  set r₁s := r₁.wlpSub d with hr₁s
  set L₂ := (normRec (wlpDead r₁s d r₀)).program.length with hL₂
  have hforms₁ : ∀ g ∈ r₁.forms, g.WiresLe (wlpZ X) := by
    intro g hg
    obtain ⟨g₀, hg₀, e₁, e₂⟩ := (clearVertex_forms r _).2 g hg
    obtain ⟨w₁, w₂⟩ := hforms g₀ hg₀
    exact ⟨e₁ ▸ w₁, e₂ ▸ w₂⟩
  have hfk : r.freshKey ≤ Y + 1 := freshKey_le hOld.tree_payload hOld.items_key
  have htrc : ∀ t ∈ r₁.trees, t.Payload (Y + 3 * r.freshKey + 2 + r₁.program.length + r.treeNodes) :=
    clearVertex_trees hOld.tree_payload (fun i => hOld.name_le i) _
  have hL₁ : r₁.program.length ≤ L₂ := by
    obtain ⟨-, -, -, -, -, -, -, ⟨m₂, hm₂⟩, -⟩ := wlpStep_parts h₀
    obtain ⟨m₃, hm₃⟩ := normRec_program_ext (wlpDead r₁s d r₀)
    have e₃ : (wlpDead r₁s d r₀).program = r₀.program := rfl
    have e₄ : r₁s.program = r₁.program := rfl
    have : L₂ = r₁.program.length + m₂.length + m₃.length := by
      rw [hL₂, hm₃, e₃, hm₂, e₄]; simp only [List.length_append]
    omega
  have htr₁s : ∀ t ∈ r₁s.rtrees, t.Payload (4 * Y + 5 + L₂ + T) := by
    intro t ht
    rcases subdivide_trees r₁ _ _ t ht with ht | rfl
    · exact (htrc t ht).mono (by omega)
    · exact trivial
  have hC₁s : treesCode r₁s.trees ≤ 15 * T + 16 := by
    have a₀ : treesCode r₁s.trees = treesCode r₁.trees + 4 := subdivide_treesCode r₁ _ _
    have a₂ : treesCode r₁.trees ≤ treesCode r.trees + 10 * r.treeNodes + 12 :=
      clearVertex_treesCode r (r.graph.R (r.graph.L d))
    have a₃ := treesCode_le r.trees
    rw [← Record.treeNodes_eq_sum] at a₃
    omega
  have hforms₁s : ∀ g ∈ r₁s.forms, g.WiresLe (wlpZ X) := hforms₁
  have hXs : (3 * (2 * r₁s.treeCrossings + r₁s.treeReadouts) + 2) * 2 ^ L₂ ≤ Xb := by
    have e₁ : r₁s.treeCrossings = r₁.treeCrossings := subdivide_treeCrossings
    have e₂ : r₁s.treeReadouts = r₁.treeReadouts := subdivide_treeReadouts
    rw [e₁, e₂]; exact hX
  obtain ⟨hg, hf, hb, hq, -, ⟨l, hl, hlok⟩, hpay⟩ := wlpStepPipe_parts (concreteFormOps X rk) vacScalar routeDecoder
    (A := 0) (X := Xb) (L := L₂) htr₁s hC₁s hforms₁s hIs hSs h₀ hit₃ le_rfl K₁ K₂ K₃ K₄ K₅ K₆ K₇ K₈ K₉ hXs hZX h1
  have hclear := clearVertex_grows (A := 0) (L := L₂) (X := Xb) r (r.graph.R (r.graph.L d))
    ((Nat.mul_le_mul_right _ (Record.items_le r₁ hs₁.keyed)).trans ((Nat.mul_le_mul_right _ (by omega)).trans hX))
  obtain ⟨-, -, l₀, hl₀, hql₀⟩ := hclear
  refine ⟨hg, ?_, ?_, ?_, ⟨l₀ ++ l, ?_, ?_⟩, hpay⟩
  · have e : r₁s.faces.length = r₁.faces.length := subdivide_faces_length r₁ _ _
    have e' : r₁.faces.length = r.faces.length := faces_length_clearVertex r _
    omega
  · have e : r₁s.forms.length = r₁.forms.length := rfl
    have e' : r₁.forms.length = r.forms.length := (clearVertex_forms r (r.graph.R (r.graph.L d))).1
    omega
  · rw [hq]; show r₁.q = r.q; exact Record.clearVertex_q r _
  · have hl₀' : r₁s.exprs = r.exprs ++ l₀ := hl₀
    rw [hl, hl₀', List.append_assoc]
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hql₀ hL₁ e he
    · exact hlok e he

/-- The constant of the numbers of the leaf in the residual configuration. -/
abbrev wlpCr : ℕ := wlpC X + 4800 + wlpW X + 305

/-- **The parts of the unshaded doubled leaf in the residual configuration** at the matrix of the datum. -/
theorem wlp_res_parts (W : RouteWireSystem X) {x : Input D} {r r' : Record} {d : ℕ}
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = true)
    (hop : wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec r d =
      some r') :
    r'.graph.width ≤ 5 * r'.graph.count ∧ r'.faces.length ≤ r.faces.length + 2 ∧
      r'.forms.length ≤ r.forms.length + 2 ∧ (∃ l, r'.exprs = r.exprs ++ l ∧ ∀ e ∈ l, e.isDet = false) ∧
      ∀ b, r.programNodes ≤ b → r.exprNodes ≤ b → (∀ t ∈ r.tokens, t < 2 ^ b) →
        r'.FreeFieldsLe (2 ^ (b + wlpCr X * (gsize D x + 1))) := by
  obtain ⟨K₁, K₂, K₃, K₄, K₅, K₆, K₇, K₈, K₉⟩ := wlp_kit_nums X rk
  obtain ⟨r₀, h₀, hs₁, hIs, hSs, hI₃, hX₁, hρ₁⟩ := wlpRoute_res_stages X rk W x r d hH hA hR
  obtain ⟨r₂, hr₂, -, hrun₂, hon₂, hfs₂, ⟨nm₂, E, i₁, i₂, Z, hden₂, hu₂, hZc, -⟩, hA₂, hq₂, hc₂, hl₂, hro₂, hcv₂,
    hp₂, hx₂⟩ := wlp_residual_contractible X rk W x r d hH hA hR
  have e₂ : r₂ = normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀) := by
    rw [h₀] at hr₂; simp only [Option.map_some, Option.some.injEq] at hr₂; exact hr₂.symm
  have hop' := hop
  simp only [wlpOp, hR, ite_true] at hop'
  unfold wlpResidualOp at hop'
  rw [hr₂, Option.bind_some] at hop'
  obtain ⟨r₄, h₄, rfl⟩ := Option.map_eq_some_iff.mp hop'
  obtain ⟨R⟩ := m2_record_run (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
    (PM := concretePM X) hden₂ hu₂ hA₂
  obtain ⟨c₄, ro₄, l₄, v₄, n₄, q₄⟩ := R.m2Op_counts (concreteFormOps X rk) hu₂ hrun₂ h₄
  obtain ⟨hrun₄, -⟩ := concrete_contraction_run W hden₂ hu₂ hZc hrun₂ hfs₂ hon₂ R h₄
  obtain ⟨mf, mb, mw⟩ := m2Op_size_parts (concreteFormOps X rk) h₄
  obtain ⟨la, hla, hlad⟩ := m2Op_appends (concreteFormOps X rk) h₄
  have hI := hH.1
  have hforms := wlp_forms_wiresLe X rk hI
  have hlam := hH.2.2.1
  have hcnt := hH.2.2.2.1
  have hlame := Record.treeLeaves_eq r
  have hXr := Record.treeCrossings_le hI.normal
  obtain ⟨hparts, -⟩ := width_parts_le hH
  set G := gsize D x with hG
  have hGe : gsize D x = vertices D x + edges D x := rfl
  have hcv₄ : 2 * (r₄.treeCorners + r₄.vertexTrees.length) = r₄.graph.count := by omega
  obtain ⟨P₂, PT₂, PI₂⟩ := run_counts_le hrun₂ hcv₂
  obtain ⟨-, PT₄, PI₄⟩ := run_counts_le hrun₄ hcv₄
  set L₂ := r₂.program.length with hL₂
  set I₁ := 2 * (wlpClear r d).treeCrossings + (wlpClear r d).treeReadouts with hI₁def
  have hI₁b : I₁ ≤ 14 * G := by omega
  have hTN : r.treeNodes ≤ 38 * G := by omega
  -- the first pass
  have O₀ : r.Old (r.tokens.foldr max 0) := old_of_tokens fun y hy => le_foldr_max_nat hy
  have hL₂' : (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)).program.length = L₂ := by rw [hL₂, e₂]
  obtain ⟨-, hf₂, hb₂, -, ⟨l, hl, hlok⟩, -⟩ := wlp_res_pipe X rk (Xb := (3 * I₁ + 2) * 2 ^ L₂ + (5 * wlpZ X + wlpW X) + 1)
    O₀ le_rfl hforms hs₁ hIs hSs h₀ hI₃.itemsOfTrees (by rw [hL₂']; show (3 * I₁ + 2) * 2 ^ L₂ ≤ _; omega)
    (by omega) (by omega)
  rw [← e₂] at hf₂ hb₂ hl
  refine ⟨by rw [normRec_graph, mw], by rw [normRec_faces_length, mf]; omega,
    by rw [normRec_forms]; omega, ⟨l ++ la, by rw [normRec_exprs, hla, hl, List.append_assoc], fun e he => ?_⟩,
    fun b hpn hen ht => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact isDet_of_sizeOK (hlok e he)
    · exact hlad e he
  -- the numbers at `b`
  have hY : r.Old (2 ^ b) := old_of_tokens fun y hy => (ht y hy).le
  have hLb : L₂ ≤ b + 83 * G + 32 := by
    unfold Record.programNodes at hp₂ hpn
    have := Record.treeCrossings_le hrun₂.normal
    omega
  obtain ⟨n₁, n₂, n₃, n₄⟩ := wlp_nums_le (Z := wlpZ X) (W := wlpW X) (K₀ := 5 * wlpZ X + wlpW X + 6)
    (c := wlpC X) (T := r.treeNodes + 1) hLb hI₁b (by omega) rfl rfl
  set X₂ := 2 ^ (b + wlpC X * (G + 1)) with hX₂
  obtain ⟨hg₂, -, -, hq₂', ⟨l', hl', hlok'⟩, htr₂⟩ := wlp_res_pipe X rk (Xb := X₂) hY le_rfl hforms hs₁ hIs hSs h₀
    hI₃.itemsOfTrees (by rw [hL₂']; exact n₁) n₂ Nat.one_le_two_pow
  rw [← e₂] at hg₂ hq₂' hl' htr₂
  have hC4 : 20000 ≤ wlpC X := by unfold wlpC; omega
  have hCG : wlpC X ≤ wlpC X * (G + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsmall : ∀ n, n ≤ 2 * b + 200 * G + 200 → n ≤ X₂ := fun n hn => small_le_pow (by omega) hn
  have hYX : 2 ^ b + 4 ≤ X₂ := add_four_le_pow (by omega)
  have hX16 : 16 ≤ X₂ := hsmall 16 (by omega)
  -- the dart code before the contraction
  have hg₁ : (wlpClear r d).graph = r.graph := Record.clearVertex_graph r _
  have hl₁ : ∀ y ∈ (wlpClear r d).graph.left, y ≤ 2 ^ b := by rw [hg₁]; exact hY.left
  have hr₁ : ∀ y ∈ (wlpClear r d).graph.right, y ≤ 2 ^ b := by rw [hg₁]; exact hY.right
  have hn₁ : ∀ y ∈ (wlpClear r d).graph.cornerNames, y ≤ 2 ^ b := by rw [hg₁]; exact hY.names
  have hc₁ : (wlpClear r d).graph.count ≤ 2 ^ b := by rw [hg₁]; exact hY.count
  obtain ⟨s₁, s₂, s₃, -⟩ := subGraph_le hc₁ hl₁ hr₁ hn₁ (j := (wlpClear r d).wlpSubDart d)
    (c := (wlpClear r d).subFresh) (getD_le_of_forall hl₁ _) (by have := subFresh_le hn₁; omega)
  obtain ⟨t₁, t₂, t₃⟩ := DartCode.leafGraph_le ((wlpClear r d).wlpSub d).graph d s₁ s₂ s₃
  rw [← hg₂] at t₁ t₂ t₃
  have hcnt₂ : r₂.graph.count ≤ 2 ^ b := by rw [hc₂]; exact hY.count
  have hw₂ : r₂.graph.width = 5 * r₂.graph.count := by rw [hg₂, DartCode.leafGraph_width]
  have harity : (recordKit X rk).arity = 6 := rfl
  have hlb := route_letters_banks_le X rk
  have hAX : routeLetterBound X ≤ X₂ := le_trans (by unfold wlpZ; omega) n₂
  have hen₂ : r₂.exprs.length ≤ r.exprs.length + 14 * r.treeLeaves + 56 := by
    unfold Record.exprNodes clearVertexExprBound normExprBound at hx₂; omega
  have htok := tokens_allLe_of_parts hrun₂ hon₂ hX16 (fun a ha => (hlb.1 a ha).trans hAX)
    (fun s N hN => (hlb.2 s N hN).trans hAX) (hcnt₂.trans (by omega)) (fun y hy => (t₁ y hy).trans hYX)
    (fun y hy => (t₂ y hy).trans hYX) (fun y hy => (t₃ y hy).trans hYX) (by rw [hw₂]; exact hsmall _ (by
      have := le_two_pow_self' b; omega))
    (fun v hv => ((vertexRoot_lt_of_denotes hden₂ v hv).le.trans hcnt₂).trans (by omega))
    (fun t ht' => (htr₂ t ht').mono (wlpStepTreeBound_le_tree.trans n₄))
    (fun e he => by
      rw [hl'] at he
      rcases List.mem_append.1 he with he | he
      · exact (freeLe_of_code (hY.expr e he)).mono (by omega)
      · exact (hlok' e he).1)
    (by rw [hq₂']; exact hY.q.trans (by omega))
    (by
      rw [harity]
      refine hsmall _ ?_
      simp only [Record.programNodes, Record.exprNodes] at hpn hen
      omega)
  -- the contraction
  set Lr := b + wlpC X * (G + 1) + 3 with hLr
  have hT₂ : r₂.treeNodes ≤ 40 * (G + 1) := by omega
  have hI₂ : r₂.items ≤ 40 * (G + 1) := by omega
  have hD₂ : r₂.faceDarts ≤ 40 * (G + 1) := by omega
  have hTn : r₄.treeNodes ≤ 40 * (G + 1) := by omega
  have hIb : r₄.items ≤ 40 * (G + 1) := by omega
  have hLr₂ : r₂.program.length ≤ Lr := by
    have : 83 * G + 32 ≤ wlpC X * (G + 1) := by
      have : 20000 * (G + 1) ≤ wlpC X * (G + 1) := Nat.mul_le_mul_right _ hC4
      omega
    omega
  have h4 := m2Op_allLe (concreteFormOps X rk) K₁ K₂ (Y := 6 * X₂ + 3) (by omega) h₄ htok hT₂ hI₂ hD₂ hLr₂ hTn hIb
  have hYL : 6 * X₂ + 3 ≤ 2 ^ Lr := by
    obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = b + wlpC X * (G + 1) := ⟨_, rfl⟩
    have e₁ : Lr = E₂ + 3 := by rw [hLr, hE₂]
    have e₂ : X₂ = 2 ^ E₂ := by rw [hX₂, hE₂]
    have : 2 ^ Lr = 8 * X₂ := by rw [e₁, e₂, pow_add]; norm_num; ring
    omega
  have hB := m2OpBound_le (Wb := wlpW X) (Tn := 40 * (G + 1)) (Ib := 40 * (G + 1)) (D := 40 * (G + 1)) hYL
    (T := 40 * (G + 1)) (I := 40 * (G + 1))
  have hP := pow_bound (40 * (G + 1) + 40 * (G + 1) + 40 * (G + 1) + 40 * (G + 1) + 40 * (G + 1) + 1) (wlpW X)
    (m2Lf (40 * (G + 1)) (Lr + 2 * (40 * (G + 1))))
  have hS : 40 * (G + 1) + 40 * (G + 1) + 40 * (G + 1) + 40 * (G + 1) + 40 * (G + 1) + 1 = 5 * (40 * (G + 1)) + 1 := by
    ring
  rw [hS] at hP hB
  have hF := normRec_freeFields (r := r₄)
    (by unfold m2OpBound; exact le_trans (by norm_num : 1 ≤ 20) (Nat.le_add_left 20 _)) h4
  have hc₄ : treesCode r₄.trees ≤ 5 * (40 * (G + 1)) := by
    have := treesCode_le r₄.trees
    rw [← Record.treeNodes_eq_sum] at this
    omega
  have hfin := wlp_res_nums_le (b := b) (G := G) (c₂ := wlpC X) (W' := wlpW X)
  rw [hLr] at hP
  refine hF.mono ?_
  show _ ≤ 2 ^ (b + (wlpC X + 4800 + wlpW X + 305) * (G + 1))
  generalize 2 ^ (20 + 2 * (5 * (40 * (G + 1)) + 1) + (wlpW X + 1) +
    m2Lf (40 * (G + 1)) (b + wlpC X * (G + 1) + 3 + 2 * (40 * (G + 1)))) = Q at hP hfin
  generalize 2 ^ 20 * ((5 * (40 * (G + 1)) + 1) ^ 2 * (wlpW X + 1) *
    2 ^ m2Lf (40 * (G + 1)) (Lr + 2 * (40 * (G + 1)))) = M at hB hP
  generalize 2 ^ (b + (wlpC X + 4800 + wlpW X + 305) * (G + 1)) = F at hfin ⊢
  omega

/-- **The unshaded doubled leaf keeps the records small at the matrix of the datum** (proof of Lemma 14.23). -/
theorem concrete_wlpOp_size (W : RouteWireSystem X) :
    MoveSpecSize D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedLeaf (wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec)
      (wlpCr X + 1100 + 400 * ((recordKit X rk).arity + routeLetterBound X) + routeLetterBound X) := by
  have hmove := concrete_unshadedLeaf X rk W (concrete_wlpResidualSpec X rk W) (wlpOp_moveSpecDepths _ _ _ _ _ _ _ _)
  refine moveSpecSize_of_parts (c := wlpCr X) (A := routeLetterBound X) hmove (route_letters_banks_le X rk).1
    (route_letters_banks_le X rk).2 fun x r r' d hH hA hop => ?_
  have hnd : ∀ {l : List ENode}, (∀ e ∈ l, e.isDet = false) →
      ∀ e ∈ l, ∀ t w, e = .detached t w → t.nodes ≤ routeLetterBound X * (gsize D x + 1) := by
    intro l hl e he t w het
    have := hl e he
    rw [het] at this
    exact absurd this (by simp)
  by_cases hR : (wlpClear r d).wlpResidual d = true
  · obtain ⟨hw, hf, hm, ⟨l, hl, hd⟩, hfree⟩ := wlp_res_parts X rk W hH hA hR hop
    exact ⟨hw, hf, hm, ⟨l, hl, hnd hd⟩, fun b _ hpn hen ht => hfree b hpn hen ht⟩
  · have hR' : (wlpClear r d).wlpResidual d = false := by simpa using hR
    have hM := hmove x r d hH hA
    rw [hop] at hM
    obtain ⟨-, -, -, hp, -, -, -⟩ := hM
    obtain ⟨hw, hf, hm, ⟨l, hl, hd⟩, hfree⟩ := wlp_nonres_parts X rk W hH hA hR' hop hp
    refine ⟨hw, hf, hm, ⟨l, hl, hnd hd⟩, fun b _ hpn _ ht => (hfree b hpn ht).mono ?_⟩
    exact pow_le_pow_of_le' (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold wlpCr; omega)) _)

end Route

end SymPlGH.Paper.Section14Record
