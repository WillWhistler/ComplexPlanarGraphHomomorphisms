module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedLeaf

/-!
# The expressions written by the shaded doubled leaf (proof of Lemma 14.23)

The shaded doubled leaf appends to the expressions of the record nodes whose free numbers are at most `slX` and
whose detached trees have at most `A` nodes, for the program of the move and `A` bounding the closed trees it boxes
(`shadedLeafOpAt_exprs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem pos_aux {nX c v w L X n : ℕ} (hnX : nX ≤ w * 2 ^ n) (hn : n ≤ L) (hv : v ≤ c)
    (hk : (w + 2 * c) * 2 ^ L ≤ X) : nX + c * 2 ^ L + v * 2 ^ L ≤ X := by
  have h₁ : w * 2 ^ n ≤ w * 2 ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hn)
  have h₂ : v * 2 ^ L ≤ c * 2 ^ L := Nat.mul_le_mul_right _ hv
  have e : (w + 2 * c) * 2 ^ L = w * 2 ^ L + c * 2 ^ L + c * 2 ^ L := by ring
  omega

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slRotItems_len {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (l : List (ℕ × Bool)) (rf : Record × BVForm) :
    rf.1.program.length ≤ (slRotItems ops l rf).1.program.length :=
  (slRotItems_grows (L := 0) (X := Wb + 1) (A := 0) ops (fun s Q b => (hW s Q b).trans (by omega))
    (fun R L Q => (hR R L Q).trans (by omega)) (by simp) l rf).program_length_le

/-- **The shaded doubled leaf appends nodes within the bounds of Lemma 14.23** to the expressions. -/
theorem shadedLeafOpAt_exprs {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb)
    (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hT : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
      OptBank bank false L₂ → ops.gatherTag R₁ L₁ R₂ L₂ ≤ Wb)
    (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ Wb) (hu : ops.unitTag ≤ Wb) (hq : ops.qConst ≤ Wb)
    (hWb : ∀ s Q b, bank s b → bank s (ops.rotWire s Q b)) (hbk : ∀ s N, K.bank s (K.wire N) → bank s N)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    (htest : ∀ y N, test y = some N → bank y.1 N ∧ ops.baseTag N ≤ Wb ∧ scale N ≤ Wb ∧ N ≤ Wb)
    {r r' : Record} {d A Y : ℕ} (hI : RunInv K r) (hY : r.Old Y) (hA₁ : (r.slLeafTree d).nodes ≤ A)
    (hA₂ : r.graph.slFinal d = true → (r.slHubTree d).nodes ≤ A)
    (hop : shadedLeafOpAt ops test scale r d = some r') :
    ∃ l, r'.exprs = r.exprs ++ l ∧ (∀ e ∈ l, e.SizeOK (slX r d Y Wb A r'.program.length) A) ∧
      (r.slProgram d).length ≤ r'.program.length := by
  -- the bounds
  have hTP := sl_leafTree_payload hI hY d
  have hHP := sl_hubTree_payload hI hY d
  obtain ⟨mws, ews⟩ := sl_program_ext_norm hI hY d
  -- the counts
  have hen_sum : ((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.map List.length).sum ≤ r.items := by
    rw [endAt_sum]; exact face_flatten_le_items r _
  have hA := stretchItemsOf_lookup_le r (r.graph.R (r.graph.L d))
  have hBs := stretchItemsOf_lookup_le r d
  have hc₁ := sl_contour_le (r := r) d (r.graph.slSide d)
  have hc₂ := sl_contour_le' (r := r) d (r.graph.slSide d)
  have hgh : (if r.graph.slSide d then (r.slParts d).xg else (r.slParts d).yg).ritems.length ≤
      12 * r.treeNodes + 4 := by
    have hx := sb_xg_nodes (r := r) d
    have hy := sb_yg_nodes (r := r) d
    have rx := ritems_length_le (r.sbParts d).xg
    have ry := ritems_length_le (r.sbParts d).yg
    split
    · show (r.sbParts d).xg.ritems.length ≤ _; omega
    · show (r.sbParts d).yg.ritems.length ≤ _; omega
  have hsegR : (((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.getD ((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.length - 2) []).drop
      (stretchItemsOf ((r.stretches.lookup d).getD [])).length).length ≤ r.items := by
    have := getD_length_le_sum (endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1 ((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.length - 2); simp only [List.length_drop]; omega
  have hsegU : (((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.getLastD []).drop
      (stretchItemsOf ((r.stretches.lookup (r.graph.R (r.graph.L d))).getD [])).length).length ≤ r.items := by
    have := getLastD_length_le (endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1; simp only [List.length_drop]; omega
  have hrest : ((((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.take ((endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1.length - 2)).reverse).flatten).length ≤ r.items :=
    (take_flatten_le (endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1 _).trans hen_sum
  have hhead := headD_length_le (endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1
  have hmid := drop_dropLast_dropLast_sum_le (endAt r.program (r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0)) (r.graph.L d)).2.1
  have hX2 : ∀ L, 2 ^ L ≤ slX r d Y Wb A L := fun L => by
    unfold slX; nlinarith [Nat.one_le_two_pow (n := L)]
  have hXk : ∀ L k, k ≤ 10 * r.items + 40 * r.treeNodes + 21 → k * 2 ^ L ≤ slX r d Y Wb A L := fun L k hk => by
    have := Nat.mul_le_mul_right (2 ^ L) hk
    unfold slX; omega
  have hXW : ∀ L, Wb ≤ slX r d Y Wb A L := fun L => by unfold slX; omega
  have hXt : ∀ L (t : RTree), t.Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) →
      t.nodes ≤ A → AllLe (slX r d Y Wb A L) t.code := fun L t ht hn =>
    (allLe_code_of_payload ht).mono (by unfold slX; omega)
  have hp₀ : ∀ (L : ℕ) (P : ENode → Prop), Grows L P r ({ r with program := r.slProgram d } : Record) :=
    fun L P => ⟨⟨mws, ews⟩, le_rfl, [], by simp, fun _ e he => by simp at he⟩
  have hrf₀ : ∀ n, (r.slFormOf n).Banked bank := by
    intro n
    unfold Record.slFormOf
    rcases h : r.forms.find? (fun f => decide (f.node = n)) with _ | g
    · simp only [h, Option.getD_none]; exact banked_none bank _ _
    · simp only [h, Option.getD_some]
      have hg := List.mem_of_find?_eq_some h
      exact ⟨fun N hN => hbk _ _ ((hI.formsInBanks g hg).1 N hN),
        fun N hN => hbk _ _ ((hI.formsInBanks g hg).2 N hN)⟩
  have hrf₂ : ∀ (l₁ l₂ : List (ℕ × Bool)) (rf : Record × BVForm), rf.2.Banked bank →
      (slRotItems ops l₁ (slRotItems ops l₂ rf)).2.Banked bank := fun l₁ l₂ rf h =>
    slRotItems_banked ops hWb _ _ (slRotItems_banked ops hWb _ _ h)
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · exact absurd hop (by simp)
  · next N hN =>
      obtain ⟨hk₁, hb₁, hs₁, hN₁⟩ := htest _ _ hN
      split at hop
      · next hfin =>
          split at hop
          · exact absurd hop (by simp)
          · next N' hN' =>
              obtain ⟨hk₂, hb₂, hs₂, hN₂⟩ := htest _ _ hN'
              simp only [Option.some.injEq] at hop
              subst hop
              dsimp only
              refine Grows.extract (s₀ := ({ r with program := r.slProgram d } : Record)) ?_ le_rfl rfl
              have hA₂' := hA₂ hfin
              refine Grows.back (slRetire_grows' ops (fun s Q b => (hW s Q b).trans (hXW _))
                (fun R L Q => (hR R L Q).trans (hXW _)) (fun _ _ _ _ a b c e => (hT _ _ _ _ a b c e).trans (hXW _))
                (fun _ _ _ _ => (hG _ _ _ _).trans (hXW _)) (hu.trans (hXW _)) (hq.trans (hXW _)) (hX2 _) scale _ _ _
                N' (hb₂.trans (hXW _)) (hs₂.trans (hXW _)) (hN₂.trans (hXW _)) (hXt _ _ hHP hA₂') hA₂' _ _ _ _ _
                (slRetire_banked ops hWb _ _ _ _ _ _ _ _ _ _ (hrf₂ _ _ _ (hrf₀ _)) hk₁) hk₂
                (fun _ => ?_)) ?_
              · refine le_trans (le_of_eq (by rw [Nat.zero_add, ← Nat.add_mul])) (hXk _ _ ?_)
                simp only [List.length_drop] at hsegR
                omega
              refine Grows.back (slRetire_grows' ops (fun s Q b => (hW s Q b).trans (hXW _))
                (fun R L Q => (hR R L Q).trans (hXW _)) (fun _ _ _ _ a b c e => (hT _ _ _ _ a b c e).trans (hXW _))
                (fun _ _ _ _ => (hG _ _ _ _).trans (hXW _)) (hu.trans (hXW _)) (hq.trans (hXW _)) (hX2 _) scale _ _ _ N
                (hb₁.trans (hXW _)) (hs₁.trans (hXW _)) (hN₁.trans (hXW _)) (hXt _ _ hTP hA₁) hA₁ _ _ _ _ _
                (hrf₂ _ _ _ (hrf₀ _)) hk₁
                (fun hL => pos_aux (slLetters_le _ _) ?_ ((List.take_sublist _ _).length_le) (hXk _ _ ?_))) ?_
              · refine le_trans ?_ hL
                refine le_trans ?_ (slRotItems_len ops hW hR _ _)
                refine le_trans ?_ (slRotItems_len ops hW hR _ _)
                show r.program.length ≤ (r.slProgram d).length
                rw [ews]; simp
              · simp only [List.length_map, List.length_append]
                omega
              refine Grows.back (slRotItems_grows ops (fun s Q b => (hW s Q b).trans (hXW _))
                (fun R L Q => (hR R L Q).trans (hXW _)) (hX2 _) _ _) ?_
              refine Grows.back (slRotItems_grows ops (fun s Q b => (hW s Q b).trans (hXW _))
                (fun R L Q => (hR R L Q).trans (hXW _)) (hX2 _) _ _) ?_
              exact Grows.refl _ _ _
      · simp only [Option.some.injEq] at hop
        subst hop
        dsimp only
        refine Grows.extract (s₀ := ({ r with program := r.slProgram d } : Record)) ?_ le_rfl rfl
        refine Grows.back (slStubCloses_grows _ _ _ (hXk _ _ ?_)) ?_
        · simp only [Record.faceReading, List.length_flatten, List.map_reverse, List.sum_reverse, List.map_cons,
            List.sum_cons, List.map_map, Function.comp_def, List.length_map, List.length_append]
          have e₀ : (fun x : List RItem => x.length) = List.length := rfl
          rw [e₀]
          omega
        refine Grows.back (slRotItems_grows ops (fun s Q b => (hW s Q b).trans (hXW _))
          (fun R L Q => (hR R L Q).trans (hXW _)) (hX2 _) _ _) ?_
        refine Grows.back (slRetire_grows' ops (fun s Q b => (hW s Q b).trans (hXW _))
          (fun R L Q => (hR R L Q).trans (hXW _)) (fun _ _ _ _ a b c e => (hT _ _ _ _ a b c e).trans (hXW _))
          (fun _ _ _ _ => (hG _ _ _ _).trans (hXW _)) (hu.trans (hXW _)) (hq.trans (hXW _)) (hX2 _) scale _ _ _ N
          (hb₁.trans (hXW _)) (hs₁.trans (hXW _)) (hN₁.trans (hXW _)) (hXt _ _ hTP hA₁) hA₁ _ _ _ _ _
          (hrf₂ _ _ _ (hrf₀ _)) hk₁
          (fun hL => pos_aux (slLetters_le _ _) ?_ ((List.take_sublist _ _).length_le) (hXk _ _ ?_))) ?_
        · refine le_trans ?_ hL
          refine le_trans ?_ (slRotItems_len ops hW hR _ _)
          refine le_trans ?_ (slRotItems_len ops hW hR _ _)
          show r.program.length ≤ (r.slProgram d).length
          rw [ews]; simp
        · simp only [List.length_map, List.length_append]
          omega
        refine Grows.back (slRotItems_grows ops (fun s Q b => (hW s Q b).trans (hXW _))
          (fun R L Q => (hR R L Q).trans (hXW _)) (hX2 _) _ _) ?_
        refine Grows.back (slRotItems_grows ops (fun s Q b => (hW s Q b).trans (hXW _))
          (fun R L Q => (hR R L Q).trans (hXW _)) (hX2 _) _ _) ?_
        exact Grows.refl _ _ _

end SymPlGH.Paper.Section14Record
