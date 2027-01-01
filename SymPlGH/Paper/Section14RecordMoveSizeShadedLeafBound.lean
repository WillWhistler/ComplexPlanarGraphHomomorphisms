module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedLeafMove
public import SymPlGH.Paper.Section14RecordMoveSizeShadedMove
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBounds

/-!
# The shaded doubled leaf keeps the records small (proof of Lemma 14.23)

The shaded doubled leaf writes the dart code `ubCode`, one more form, the faces kept or one, and the trees of the
record with the tree of the hub (`shadedLeafOpAt_parts`); its closed trees have fewer than `8 |G|` nodes. With the
bound of its new nodes (`shadedLeafOpAt_exprs`) and `sl_bound_le` it keeps the records small (`shadedLeafOp_size`)
with the constant `(5000 + Wb) + 1100 + 400 (arity + Wb + 8) + Wb + 8`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem Record.old_tokens_max (r : Record) : r.Old (r.tokens.foldr max 0) :=
  old_of_tokens fun y hy => by
    have : ∀ l : List ℕ, ∀ y ∈ l, y ≤ l.foldr max 0 := by
      intro l; induction l with
      | nil => simp
      | cons z l ih =>
          intro y hy; simp only [List.foldr_cons]
          rcases List.mem_cons.1 hy with rfl | hy
          · exact le_max_left _ _
          · exact (ih y hy).trans (le_max_right _ _)
    exact this _ y hy

/-- **The bound of the numbers after the shaded doubled leaf** is below `2 ^ (b + (5000 + Wb) (|G| + 1))`. -/
theorem sl_bound_le {b G Wb T I L S : ℕ} (hTI : T + I ≤ 38 * G) (hL : L ≤ b + 83 * G + 32) (hS : S ≤ L) :
    2 ^ b + (Wb + (10 * I + 40 * T + 21) * 2 ^ L + 6 * 2 ^ b + 6 * S + 120 * ((T + 2) * (6 * T + 3)) +
      5 * (8 * G) + 33) ≤ 2 ^ (b + (5000 + Wb) * (G + 1)) := by
  set P := 2 ^ (b + 2500 * (G + 1) + Wb) with hP
  have hPe : 8 * P ≤ 2 ^ (b + (5000 + Wb) * (G + 1)) := by
    have e8 : ∀ e : ℕ, 8 * 2 ^ e = 2 ^ (e + 3) := fun e => by rw [pow_add]; ring
    have : 8 * P = 2 ^ (b + 2500 * (G + 1) + Wb + 3) := by rw [hP, e8]
    rw [this]; exact pow_le_pow' (by nlinarith)
  have t1 : 7 * 2 ^ b + 40 * G + 33 ≤ P := by
    have e₁ : 2 ^ (b + G + 7) = 2 ^ b * 2 ^ (G + 7) := by rw [← pow_add]; ring_nf
    have e₂ : 2 ^ (G + 7) = 64 * 2 ^ (G + 1) := by rw [show G + 7 = (G + 1) + 6 by omega, pow_add]; ring
    have h₁ := (lt_two_pow' (G + 1)).le
    have h₂ := Nat.one_le_two_pow (n := b)
    have h₃ := Nat.one_le_two_pow (n := G + 1)
    have a1 : 7 * 2 ^ b ≤ 2 ^ (b + G + 7) := by rw [e₁, e₂]; nlinarith
    have a2 : 40 * G + 33 ≤ 2 ^ (b + G + 7) := by rw [e₁, e₂]; nlinarith
    have a3 : 2 * 2 ^ (b + G + 7) ≤ P := by
      have : 2 * 2 ^ (b + G + 7) = 2 ^ (b + G + 7 + 1) := by rw [pow_succ]; ring
      rw [this]; exact pow_le_pow' (by omega)
    omega
  have t2 : Wb ≤ P := ((lt_two_pow' Wb).le).trans (pow_le_pow' (by omega))
  have t3 : (10 * I + 40 * T + 21) * 2 ^ L ≤ P := by
    have h₁ : 10 * I + 40 * T + 21 ≤ 2 ^ (1900 * G + 21) := le_trans (by omega) (lt_two_pow' _).le
    calc (10 * I + 40 * T + 21) * 2 ^ L ≤ 2 ^ (1900 * G + 21) * 2 ^ (b + 83 * G + 32) :=
          Nat.mul_le_mul h₁ (pow_le_pow' hL)
      _ = 2 ^ (1900 * G + 21 + (b + 83 * G + 32)) := by rw [← pow_add]
      _ ≤ P := pow_le_pow' (by omega)
  have t4 : 6 * S ≤ P := by
    have h₁ : S ≤ 2 ^ (b + 83 * G + 32) := le_trans (hS.trans hL) (lt_two_pow' _).le
    have h₄ : 8 * 2 ^ (b + 83 * G + 32) ≤ P := by
      have : 8 * 2 ^ (b + 83 * G + 32) = 2 ^ (b + 83 * G + 32 + 3) := by rw [pow_add 2 _ 3]; ring
      rw [this]; exact pow_le_pow' (by omega)
    omega
  have t5 : 120 * ((T + 2) * (6 * T + 3)) ≤ P := by
    have h₂ : (T + 2) * (6 * T + 3) ≤ 2 ^ (T + 2) * 2 ^ (6 * T + 3) :=
      Nat.mul_le_mul (lt_two_pow' _).le (lt_two_pow' _).le
    have h₃ : 2 ^ (T + 2) * 2 ^ (6 * T + 3) ≤ 2 ^ (266 * G + 5) := by
      rw [← pow_add]; exact pow_le_pow' (by omega)
    have h₄ : 128 * 2 ^ (266 * G + 5) ≤ P := by
      have : 128 * 2 ^ (266 * G + 5) = 2 ^ (266 * G + 5 + 7) := by rw [pow_add 2 _ 7]; ring
      rw [this]; exact pow_le_pow' (by omega)
    omega
  omega

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The parts of the record after the shaded doubled leaf.** -/
theorem shadedLeafOpAt_parts (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record}
    {d : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r') :
    r'.graph = ubCode r.graph d ∧ r'.forms.length ≤ r.forms.length + 1 ∧ r'.faces.length ≤ r.faces.length + 1 ∧
      (∀ t ∈ r'.rtrees, t ∈ r.rtrees ∨ t = r.slHubTree d) ∧ r'.q ≤ r.q := by
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · exact absurd hop (by simp)
  · split at hop
    · split at hop
      · exact absurd hop (by simp)
      · simp only [Option.some.injEq] at hop
        subst hop
        refine ⟨rfl, ?_, by simp, fun t ht => by simp [Record.rtrees] at ht, Nat.sub_le _ _⟩
        simp only [List.length_append, List.length_singleton]
        have := List.length_filter_le (fun h : BVForm => decide (h.node ≠
          (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)).2.2)) r.forms
        omega
    · simp only [Option.some.injEq] at hop
      subst hop
      refine ⟨rfl, ?_, by simp, fun t ht => ?_, Nat.sub_le _ _⟩
      · simp only [List.length_append, List.length_singleton]
        have := List.length_filter_le (fun h : BVForm => decide (h.node ≠
          (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)).2.2)) r.forms
        omega
      · unfold Record.rtrees at ht ⊢
        simp only [List.map_map, List.mem_append, List.mem_map, List.mem_flatMap, Function.comp_def] at ht
        rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, ht⟩
        · have hv' := List.mem_of_mem_eraseIdx hv
          rcases List.mem_or_eq_of_mem_set hv' with hv' | rfl
          · exact .inl (List.mem_append_left _ (List.mem_map_of_mem hv'))
          · exact .inr rfl
        · obtain ⟨s₀, hs₀, rfl⟩ := hs
          exact .inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨s₀, (List.mem_filter.1 hs₀).1, by simpa using ht⟩))

section Size

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The shaded doubled leaf keeps the records small** (proof of Lemma 14.23), with the constant
`(5000 + Wb) + 1100 + 400 (arity + Wb + 8) + Wb + 8`, when its records are records of the run (`MoveSpec`) and `Wb`
bounds the wires and the scalars of the rotations, the labels and the scalars of the gathering maps, the label of the
unit and the scalar of the number of colours, the label, the scalar and the wire of each box the test returns, the
listed letters and the bank wires of the kit. -/
theorem shadedLeafOp_size (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    (hmove : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale)) {Wb : ℕ}
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hT : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
      OptBank bank false L₂ → ops.gatherTag R₁ L₁ R₂ L₂ ≤ Wb)
    (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ Wb)
    (hu : ops.unitTag ≤ Wb) (hq : ops.qConst ≤ Wb)
    (hWb : ∀ s Q b, bank s b → bank s (ops.rotWire s Q b)) (hbk : ∀ s N, K.bank s (K.wire N) → bank s N)
    (htest : ∀ y N, test y = some N → bank y.1 N ∧ ops.baseTag N ≤ Wb ∧ scale N ≤ Wb ∧ N ≤ Wb)
    (hlet : ∀ a ∈ letters, a ≤ Wb) (hbank : ∀ s N, K.bank s (K.wire N) → N ≤ Wb) :
    MoveSpecSize D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale)
      ((5000 + Wb) + 1100 + 400 * (K.arity + (Wb + 8)) + (Wb + 8)) := by
  refine moveSpecSize_of_parts (c := 5000 + Wb) (A := Wb + 8) hmove (fun a ha => (hlet a ha).trans (by omega))
    (fun s N h => (hbank s N h).trans (by omega)) fun x r r' d hH hA hop => ?_
  have hM := hmove x r d hH hA
  rw [hop] at hM
  obtain ⟨-, -, -, hpn', -, -, -⟩ := hM
  have hI := hH.1
  obtain ⟨hparts, -⟩ := width_parts_le hH
  -- the dart of the move and the closed trees
  have hH' := hH
  obtain ⟨-, -, hleaves, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu', -⟩ := hH'
  obtain ⟨en, hde⟩ := hden.exists_e
  have hop' : shadedLeafOpAt ops test scale r (r.graph.slDart d) = some r' := hop
  have hA' := (sl_applies_slDart hde hu' hA).1
  generalize r.graph.slDart d = d₁ at hop' hA'
  have hsh := slShape_of_denotes hde hu' hI hA'
  have hg : 0 < 2 * gsize D x := by
    have := hA'.1
    have := hH.2.2.2.1
    unfold gsize
    omega
  have hA₁ : (r.slLeafTree d₁).nodes ≤ 8 * gsize D x := by
    have := norm_out_nodes_lt (sl_leafTree_norm r d₁) ((sl_leafTree_leaves hsh).trans hleaves) hg
    omega
  have hA₂ : r.graph.slFinal d₁ = true → (r.slHubTree d₁).nodes ≤ 8 * gsize D x := fun hfin => by
    have := norm_out_nodes_lt (sl_hubTree_norm r d₁) ((sl_hubTree_leaves hsh hfin).trans hleaves) hg
    omega
  obtain ⟨hgr, hfm, hfc, htr, hqq⟩ := shadedLeafOpAt_parts ops test scale hop'
  obtain ⟨l, hl, hlP, -⟩ := shadedLeafOpAt_exprs ops hW hR hT hG hu hq hWb hbk test scale htest hI r.old_tokens_max hA₁ hA₂
    hop'
  refine ⟨?_, by omega, by omega, ⟨l, hl, fun e he t w het => ?_⟩, fun b hb hpn hen ht => ?_⟩
  · rw [hgr]; exact (restrict_width _ _ _ _).le
  · have := (hlP e he).2 t w het
    exact this.trans (by nlinarith)
  · -- the free numbers
    have hY : r.Old (2 ^ b) := old_of_tokens fun y hy => (ht y hy).le
    obtain ⟨l', hl', hlP', hsp⟩ := shadedLeafOpAt_exprs ops hW hR hT hG hu hq hWb hbk test scale htest hI hY hA₁ hA₂ hop'
    obtain ⟨hcnt, hlf, hrt, hnm⟩ := ubCode_entries_le hY d₁
    have hHP := sl_hubTree_payload hI hY d₁
    obtain ⟨mL, eL⟩ := sl_program_ext_norm hI hY d₁
    have hTI : r.treeNodes + r.items ≤ 38 * gsize D x := by omega
    have hLb : r'.program.length ≤ b + 83 * gsize D x + 32 := by
      unfold Record.programNodes at hpn' hpn; omega
    have hSL : (r.sbParts d₁).sLL.2.length ≤ r'.program.length := (Record.sl_sLL_le hI d₁).trans hsp
    have hB := sl_bound_le (Wb := Wb) hTI hLb hSL
    have hsbN : sbN r = (r.treeNodes + 2) * (6 * r.treeNodes + 3) := rfl
    set Z := 2 ^ (b + (5000 + Wb) * (gsize D x + 1)) with hZ
    have hXZ : slX r d₁ (2 ^ b) Wb (8 * gsize D x) r'.program.length ≤ Z := by
      unfold slX; rw [hsbN]; omega
    have hYZ : 2 ^ b ≤ Z := by omega
    refine ⟨?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun t ht' => ?_, fun e he => ?_, ?_⟩
    · rw [hgr]; exact hcnt.trans hYZ
    · rw [hgr] at hy; exact (hlf y hy).trans hYZ
    · rw [hgr] at hy; exact (hrt y hy).trans hYZ
    · rw [hgr] at hy; exact (hnm y hy).trans hYZ
    · rcases htr t ht' with ht' | rfl
      · exact (hY.tree_payload t ht').mono hYZ
      · exact hHP.mono (by rw [hsbN]; omega)
    · rw [hl'] at he
      rcases List.mem_append.1 he with he | he
      · exact (freeLe_of_tokens (hY.expr e he)).mono hYZ
      · exact (hlP' e he).1.mono hXZ
    · exact hqq.trans (hY.q.trans hYZ)

end Size

end SymPlGH.Paper.Section14Record
