module

public import SymPlGH.Paper.Section14RecordMoveSizeShaded

/-!
# The shaded bigon keeps the records small: the bound (proof of Lemma 14.23)

The free numbers of a node of an expression are among its tokens (`freeLe_of_tokens`). From the parts of the shaded
bigon (`Section14RecordMoveSizeShaded`), its numbers are at most `7 Y + Wb + (6 I + 30 T + 11) 2^L + 6 L +
120 (T + 2) (6 T + 3) + 30` for a record of numbers at most `Y = 2^b`, `T` nodes of trees, `I` items and a program of
`L` nodes after the move; with `T + I ≤ 38 |G|` and `L ≤ b + 83 |G| + 32` this is below `2 ^ (b + (3000 + Wb)
(|G| + 1))` (`sb_bound_le`). So the shaded bigon keeps the records small (`sbF_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem freeLe_of_tokens {Y : ℕ} {e : ENode} (h : AllLe Y e.code) : e.FreeLe Y := by
  simp only [ENode.code, Function.comp_apply, enodeFieldsCode, allLe_pairCode, allLe_natCode] at h
  obtain ⟨-, h1, -, -, h5⟩ := h
  rw [allLe_listCode] at h1
  obtain ⟨-, h1⟩ := h1
  cases e <;> simp only [ENode.fields, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    allLe_natCode] at h1 h5 <;> simp only [ENode.FreeLe] <;> try omega
  · simp only [optCode, allLe_cons] at h5
    exact ⟨h1, h5.2⟩

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

theorem pow_le_pow' {m n : ℕ} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h

/-- **The bound of the numbers after the shaded bigon** is below `2 ^ (b + (3000 + Wb) (|G| + 1))`. -/
theorem sb_bound_le {b G Wb T I L S : ℕ} (hTI : T + I ≤ 38 * G) (hL : L ≤ b + 83 * G + 32) (hS : S ≤ L) :
    7 * 2 ^ b + (Wb + (6 * I + 30 * T + 11) * 2 ^ L) + 6 * S + 120 * ((T + 2) * (6 * T + 3)) + 30 ≤
      2 ^ (b + (3000 + Wb) * (G + 1)) := by
  set P := 2 ^ (b + 1500 * (G + 1) + Wb) with hP
  have hPe : 8 * P ≤ 2 ^ (b + (3000 + Wb) * (G + 1)) := by
    have e8 : ∀ e : ℕ, 8 * 2 ^ e = 2 ^ (e + 3) := fun e => by rw [pow_add]; ring
    have : 8 * P = 2 ^ (b + 1500 * (G + 1) + Wb + 3) := by rw [hP, e8]
    rw [this]; exact pow_le_pow' (by nlinarith)
  have t1 : 7 * 2 ^ b + 30 ≤ P := by
    have : 2 ^ (b + 6) ≤ P := pow_le_pow' (by omega)
    have e : 2 ^ (b + 6) = 64 * 2 ^ b := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := b)
    omega
  have t2 : Wb ≤ P := ((lt_two_pow' Wb).le).trans (pow_le_pow' (by omega))
  have t3 : (6 * I + 30 * T + 11) * 2 ^ L ≤ P := by
    have h₁ : 6 * I + 30 * T + 11 ≤ 2 ^ (1140 * G + 11) := le_trans (by omega) (lt_two_pow' _).le
    calc (6 * I + 30 * T + 11) * 2 ^ L ≤ 2 ^ (1140 * G + 11) * 2 ^ (b + 83 * G + 32) :=
          Nat.mul_le_mul h₁ (pow_le_pow' hL)
      _ = 2 ^ (1140 * G + 11 + (b + 83 * G + 32)) := by rw [← pow_add]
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

section Size

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded bigon keeps the records small** (proof of Lemma 14.23), with the constant
`(3000 + Wb) + 1100 + 400 (arity + Wb) + Wb`, when its records are records of the run (`MoveSpec`) and `Wb` bounds the
wires and the scalars of the rotations, the labels and the scalars of the gathering maps, the listed letters and the
bank wires of the kit. -/
theorem sbF_size (ops : KitFormOps K Kt letters bank Gen)
    (hmove : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops))) {Wb Wt : ℕ}
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Wb) → (∀ w ∈ L₁, w ≤ Wb) → (∀ w ∈ R₂, w ≤ Wb) → (∀ w ∈ L₂, w ≤ Wb) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ Wt) (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ Wb)
    (hlet : ∀ a ∈ letters, a ≤ Wb) (hbank : ∀ s N, K.bank s (K.wire N) → N ≤ Wb) :
    MoveSpecSize D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops))
      ((3000 + (Wb + Wt)) + 1100 + 400 * (K.arity + Wb) + Wb) := by
  refine moveSpecSize_of_parts (c := 3000 + (Wb + Wt)) (A := Wb) hmove hlet hbank fun x r r' d hH hA hop => ?_
  simp only [Option.some.injEq] at hop
  subst hop
  have hI := hH.1
  have hM := hmove x r d hH hA
  simp only at hM
  obtain ⟨-, -, -, hpn', -, -, -⟩ := hM
  obtain ⟨hparts, -⟩ := width_parts_le hH
  -- the programs
  obtain ⟨m₀, e₀⟩ := (Record.sb_sLL_spec hI d).1
  obtain ⟨a, ea⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b', eb⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  have hp : ∃ m, (r.sb d).program = r.program ++ m :=
    ⟨m₀ ++ a ++ b', by rw [Record.sb_program, eb, ea, e₀]; simp⟩
  obtain ⟨more, hmore, -⟩ := Record.sbF_program r d ops
  set L := (r.sbF d ops).program.length with hLdef
  have hsbL : (r.sb d).program.length ≤ L := by rw [hLdef, hmore]; simp
  obtain ⟨mL, eL⟩ := Record.sbF_program_sLL hI d ops
  have hSL : (r.sbParts d).sLL.2.length ≤ L := by rw [hLdef, eL]; simp
  -- the counts of the merged content
  set C := 6 * r.items + 30 * r.treeNodes + 10 with hC
  set X₀ := (Wb + Wt) + (C + 1) * 2 ^ L with hX₀
  have hF : r.FormsWiresLe Wb := fun g hg =>
    ⟨fun w hw => hbank _ _ ((hI.formsInBanks g hg).1 w hw), fun w hw => hbank _ _ ((hI.formsInBanks g hg).2 w hw)⟩
  have h2 : 2 ^ L ≤ X₀ := by rw [hX₀]; nlinarith
  have hcl : ∀ k, k ≤ C → k * 2 ^ L ≤ X₀ := fun k hk => by
    rw [hX₀]; nlinarith
  have hJI := sb_JI_nodes (r := r) d
  have hc₁ := stretchContour_length_le_nodes (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)
  have hf₁ := sum_nodes_filter_le ((r.sbParts d).J ++ (r.sbParts d).I) fun f => !f.1
  have hc₂ := stretchContour_length_le_nodes (r.sbParts d).I
  have hI₂ := sum_nodes_lookup_le r (r.graph.sbE₁ d)
  have hrd := sb_reading_length (r := r) d
  have hFM : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map (fun f => f.2.nodes) =
      ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map Prod.snd).map RTree.nodes := by
    rw [List.map_map]; rfl
  have G := sbPipe_grows ops (X := X₀) (A := Wb) (L := L) (Z := Wb) (fun s Q b => (hW s Q b).trans (by omega))
    (fun R L Q => (hR R L Q).trans (by omega)) hW
    (fun R₁ L₁ R₂ L₂ a b c e => (hT R₁ L₁ R₂ L₂ a b c e).trans (by omega))
    (fun R₁ L₁ R₂ L₂ => (hG R₁ L₁ R₂ L₂).trans (by omega)) h2 r hF d hp hsbL
    (hcl _ (by rw [hFM] at hc₁; omega)) (hcl _ (by
      have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
      rw [hI'] at hc₂ ⊢; omega))
    (hcl _ (by omega))
  obtain ⟨-, hfm, l, hl, hlP⟩ := G
  have hlP' := hlP le_rfl
  refine ⟨?_, ?_, hfm.trans (by omega), ⟨l, hl, fun e he t w het => ?_⟩, fun b hb hpn hen ht => ?_⟩
  · exact (restrict_width _ _ _ _).le
  · show ((r.sb d).faces.modify _ _).length ≤ r.faces.length + 2
    rw [List.length_modify, Record.sb_faces r d]
    have : (r.sbOthers d).length ≤ r.faces.length := by
      unfold Record.sbOthers; simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    split <;> simp <;> omega
  · have := (hlP' e he).2 t w het
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  · -- the free numbers
    have hY : r.Old (2 ^ b) := old_of_tokens fun y hy => (ht y hy).le
    obtain ⟨hcnt, hlf, hrt, hnm⟩ := ubCode_entries_le hY d
    have htr := sb_trees_payload hI hY d
    have hTI : r.treeNodes + r.items ≤ 38 * gsize D x := by omega
    have hLb : L ≤ b + 83 * gsize D x + 32 := by
      unfold Record.programNodes at hpn' hpn; omega
    have hB := sb_bound_le (Wb := Wb + Wt) hTI hLb hSL
    have hsbN : sbN r = (r.treeNodes + 2) * (6 * r.treeNodes + 3) := rfl
    set Z := 2 ^ (b + (3000 + (Wb + Wt)) * (gsize D x + 1)) with hZ
    have hXe : X₀ = (Wb + Wt) + (6 * r.items + 30 * r.treeNodes + 11) * 2 ^ L := by rw [hX₀, hC]
    have hX₀Z : X₀ ≤ Z := by rw [hXe]; omega
    have hYZ : 2 ^ b ≤ Z := by omega
    refine ⟨hcnt.trans hYZ, fun y hy => (hlf y hy).trans hYZ, fun y hy => (hrt y hy).trans hYZ,
      fun y hy => (hnm y hy).trans hYZ, fun t ht' => (htr t ht').mono (by rw [hsbN]; omega),
      fun e he => ?_, (Nat.sub_le _ _).trans (hY.q.trans hYZ)⟩
    have he' : e ∈ r.exprs ++ l := by rw [← hl]; exact he
    rcases List.mem_append.1 he' with he' | he'
    · exact (freeLe_of_tokens (hY.expr e he')).mono hYZ
    · exact (hlP' e he').1.mono hX₀Z

end Size

end SymPlGH.Paper.Section14Record
