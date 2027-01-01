module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedPipe
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The numbers written by the steps of the shaded doubled leaf (proof of Lemma 14.23)

The steps on a node with its form of the shaded doubled leaf grow the record (`Grows`, on the record of the pair)
with new nodes within the bounds of Lemma 14.23: the rotations by items (`slRotItems`), the closings at a letter at
most `X` (`closeStep`, `slCloseItems`, `slStubCloses`), the cups (`slCupChain`), the juxtaposition (`slJuxtStep`), the
boxes of a closed tree (`slBoxStep` with its label, scalar and wire at most `X` and its tree of at most `A` nodes,
`slUnitBox`) and the regrouping of a box (`slRegroup`); so does the retirement of a closed tree (`slRetire_grows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {X A L : ℕ}

theorem itemsString_length_le_pow (ws : WordProgram) : ∀ l : List (ℕ × Bool),
    (itemsString ws l).length ≤ l.length * 2 ^ ws.length
  | [] => by simp [itemsString]
  | x :: l => by
      have h₁ := itemsString_length_le_pow ws l
      have h₂ := crossWord_length_le ws x.1 x.2
      simp only [itemsString, List.flatMap_cons, List.length_append, List.length_cons] at h₁ ⊢
      nlinarith

theorem slLetters_le (ws : WordProgram) (l : List (ℕ × Bool)) : slLetters ws l ≤ l.length * 2 ^ ws.length :=
  itemsString_length_le_pow ws l

theorem slNearNode_ext (ws : WordProgram) (p : ℕ) (inv : Bool) : ∃ m, (slNearNode ws p inv).2 = ws ++ m := by
  unfold slNearNode
  split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

/-- A step on a pair grows the record of the pair. -/
theorem Grows.near {P : ENode → Prop} (rf : Record × BVForm) (p : ℕ) (inv : Bool) :
    Grows L P rf.1 { rf.1 with program := (slNearNode rf.1.program p inv).2 } := by
  obtain ⟨m, hm⟩ := slNearNode_ext rf.1.program p inv
  exact ⟨⟨m, hm⟩, le_rfl, [], by simp, fun _ e he => by simp at he⟩

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slRotItem_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hX : 2 ^ L ≤ X) (x : ℕ × Bool) (rf : Record × BVForm) :
    Grows L (ENode.SizeOK X A) rf.1 (slRotItem ops x rf).1 :=
  (Grows.near rf x.1 x.2).trans (Grows.pushExprs _ fun hL => rotateNodes_sizeOK ops hW hR _ _ _ _
    ((word_length_le_pow _ _).trans ((Nat.pow_le_pow_right (by norm_num) hL).trans hX)))

theorem slRotItems_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hX : 2 ^ L ≤ X) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
      Grows L (ENode.SizeOK X A) rf.1 (slRotItems ops l rf).1
  | [], rf => Grows.refl L _ rf.1
  | x :: xs, rf => (slRotItem_grows ops hW hR hX x rf).trans (slRotItems_grows hW hR hX xs _)

theorem closeStep_grows (i p : ℕ) (rf : Record × BVForm) (hi : rf.1.program.length ≤ L → i ≤ X) :
    Grows L (ENode.SizeOK X A) rf.1 (closeStep i p rf).1 :=
  Grows.pushExprs _ fun hL e he => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨hi hL, fun t w h => by simp at h⟩

theorem slCloseItems_grows (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    i₀ + l.length * 2 ^ L ≤ X → Grows L (ENode.SizeOK X A) rf.1 (slCloseItems i₀ l rf).1
  | [], rf, _ => Grows.refl L _ rf.1
  | x :: xs, rf, h => by
      obtain ⟨m, hm⟩ := slNearNode_ext rf.1.program x.1 x.2
      refine (Grows.near rf x.1 x.2).trans ((closeStep_grows _ _ _ fun hL => ?_).trans
        (slCloseItems_grows i₀ xs _ (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp)) _) h)))
      have hL' : rf.1.program.length ≤ L := by
        dsimp only at hL
        rw [hm, List.length_append] at hL; omega
      have h₁ := slLetters_le rf.1.program xs
      have h₂ := Nat.pow_le_pow_right (n := 2) (by norm_num) hL'
      calc i₀ + slLetters rf.1.program xs ≤ i₀ + xs.length * 2 ^ L :=
            Nat.add_le_add_left (h₁.trans (Nat.mul_le_mul_left _ h₂)) _
        _ ≤ i₀ + (x :: xs).length * 2 ^ L := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp)) _
        _ ≤ X := h

theorem cupAtStep_grows (k p : ℕ) (rf : Record × BVForm) (hk : k ≤ X) :
    Grows L (ENode.SizeOK X A) rf.1 (cupAtStep k p rf).1 :=
  Grows.pushExprs _ fun _ e he => by
    simp only [cupNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨hk, fun t w h => by simp at h⟩

theorem slCupChain_grows (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    (∀ c ∈ cs, c.2.1 ≤ X) → Grows L (ENode.SizeOK X A) rf.1 (slCupChain ws cs rf).1
  | [], rf, _ => Grows.refl L _ rf.1
  | (j, k, p, inv) :: rest, rf, h =>
      (Grows.near rf p inv).trans ((cupAtStep_grows _ _ _ (h (j, k, p, inv) (by simp))).trans
        (slCupChain_grows ws rest _ fun c hc => h c (by simp [hc])))

theorem slStubCloses_grows : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    its.length * 2 ^ L ≤ X → Grows L (ENode.SizeOK X A) rf.1 (slStubCloses cs its rf).1
  | [], _, rf, _ => Grows.refl L _ rf.1
  | (key, p, inv) :: rest, its, rf, h => by
      obtain ⟨m, hm⟩ := slNearNode_ext rf.1.program p inv
      refine (Grows.near rf p inv).trans ((closeStep_grows _ _ _ fun hL => ?_).trans
        (slStubCloses_grows rest _ _ (le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) h)))
      have hL' : rf.1.program.length ≤ L := by
        dsimp only at hL
        rw [hm, List.length_append] at hL; omega
      have h₁ := slLetters_le rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)
      have h₂ : ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
          ({ rf.1 with program := rf.1.program } : Record).slItemFlag it).length ≤ its.length := by
        rw [List.length_map]; exact (List.takeWhile_prefix _).length_le
      have h₃ := Nat.pow_le_pow_right (n := 2) (by norm_num) hL'
      calc _ ≤ _ := h₁
        _ ≤ its.length * 2 ^ L := Nat.mul_le_mul h₂ h₃
        _ ≤ X := h

theorem slJuxtStep_grows (hT : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ →
      OptBank bank true R₂ → OptBank bank false L₂ → ops.gatherTag R₁ L₁ R₂ L₂ ≤ X)
    (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X) (f₂ : BVForm) (rf : Record × BVForm)
    (h₁ : rf.2.Banked bank) (h₂ : f₂.Banked bank) :
    Grows L (ENode.SizeOK X A) rf.1 (slJuxtStep ops f₂ rf).1 := by
  refine (Grows.push_program rf.1 _).trans (Grows.pushExprs _ fun _ e he => ?_)
  rcases List.mem_append.1 he with he | he
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨hT _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2, fun t w h => by simp at h⟩
  · exact juxtNodes_sizeOK _ _ _ _ _ (hG _ _ _ _) e he

theorem slBoxStep_grows (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (hb : ops.baseTag N ≤ X)
    (hsc : scale N ≤ X) (hN : N ≤ X) (ht : AllLe X t.code) (htn : t.nodes ≤ A) (r : Record) :
    Grows L (ENode.SizeOK X A) r (slBoxStep ops scale s t N r).1 := by
  refine (Grows.push_program r _).trans (Grows.pushExprs _ fun _ e he => ?_)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨hb, fun t w h => by simp at h⟩
  · exact ⟨⟨hN, ht⟩, fun t' w h => by simp only [ENode.detached.injEq] at h; rw [← h.1]; exact htn⟩
  · exact ⟨hsc, fun t w h => by simp at h⟩
  · exact ⟨trivial, fun t w h => by simp at h⟩

theorem slUnitBox_grows (hu : ops.unitTag ≤ X) (hq : ops.qConst ≤ X) (r : Record) :
    Grows L (ENode.SizeOK X A) r (slUnitBox ops r).1 :=
  Grows.pushExprs _ fun _ e he => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨by simp [ENode.FreeLe, hu, hq], fun t w h => by simp at h⟩

theorem slBoxOf_grows (hu : ops.unitTag ≤ X) (hq : ops.qConst ≤ X) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    (hb : ops.baseTag N ≤ X) (hsc : scale N ≤ X) (hN : N ≤ X) (ht : AllLe X t.code) (htn : t.nodes ≤ A)
    (r : Record) : Grows L (ENode.SizeOK X A) r (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact slUnitBox_grows ops hu hq r
  · exact slBoxStep_grows ops scale s t N hb hsc hN ht htn r

theorem slRegroupNodes_ext : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)), ∃ m, (slRegroupNodes ws cs).2 = ws ++ m
  | ws, [] => ⟨[], by simp [slRegroupNodes]⟩
  | ws, x :: xs => by
      obtain ⟨m₁, h₁⟩ := slNearNode_ext ws x.1 x.2
      obtain ⟨m₂, h₂⟩ := slRegroupNodes_ext (slNearNode ws x.1 x.2).2 xs
      exact ⟨m₁ ++ m₂, by simp only [slRegroupNodes]; rw [h₂, h₁, List.append_assoc]⟩

theorem slRegroupNodes_length_size : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (slRegroupNodes ws cs).1.length = cs.length
  | _, [] => rfl
  | ws, x :: xs => by simp [slRegroupNodes, slRegroupNodes_length_size _ xs]

theorem slIdents_free : ∀ (g : ℕ) (l : List ℕ), ∀ e ∈ slIdents g l, e.SizeOK X A
  | _, [] => by simp [slIdents]
  | _, [q] => by simp only [slIdents, List.mem_singleton]; rintro e rfl; exact ⟨trivial, fun t w h => by simp at h⟩
  | g, q :: q' :: qs => by
      rw [slIdents]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨trivial, fun t w h => by simp at h⟩
      rcases List.mem_append.1 he with he | he
      · exact slIdents_free (g + 1) (q' :: qs) e he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨trivial, fun t w h => by simp at h⟩

theorem slRegroup_grows (cs : List (ℕ × Bool)) (rf : Record × BVForm) :
    Grows L (ENode.SizeOK X A) rf.1 (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact Grows.refl L _ rf.1
  · obtain ⟨m, hm⟩ := slRegroupNodes_ext rf.1.program cs
    refine Grows.trans (s₂ := { rf.1 with program := (slRegroupNodes rf.1.program cs).2 })
      ⟨⟨m, hm⟩, le_rfl, [], by simp, fun _ e he => by simp at he⟩ (Grows.pushExprs _ fun _ e he => ?_)
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact slIdents_free _ _ e he
      · exact slIdents_free _ _ e he
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨trivial, fun t w h => by simp at h⟩

theorem slRegroupOut_grows (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm),
      Grows L (ENode.SizeOK X A) rf.1 (slRegroupOut V cf rf).1
  | none, rf => Grows.refl L _ rf.1
  | some _, rf => slRegroup_grows _ rf

/-! ## The banks of the forms -/

theorem slBoxOf_banked (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) (hN : bank s N) :
    (slBoxOf ops scale s t N r).2.Banked bank := by
  unfold slBoxOf
  split
  · exact banked_none bank _ _
  · cases s
    · exact ⟨fun b hb => by simp [slBoxStep] at hb, fun b hb => by simp [slBoxStep] at hb; subst hb; exact hN⟩
    · exact ⟨fun b hb => by simp [slBoxStep] at hb; subst hb; exact hN, fun b hb => by simp [slBoxStep] at hb⟩

theorem slRegroup_banked (cs : List (ℕ × Bool)) (rf : Record × BVForm) (h : rf.2.Banked bank) :
    (slRegroup cs rf).2.Banked bank := by
  unfold slRegroup
  split
  · exact h
  · exact h

theorem slRegroupOut_banked (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), rf.2.Banked bank → (slRegroupOut V cf rf).2.Banked bank
  | none, _, h => h
  | some _, rf, h => slRegroup_banked _ rf h

theorem slCupChain_banked (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    rf.2.Banked bank → (slCupChain ws cs rf).2.Banked bank
  | [], _, h => h
  | _ :: cs, _, h => slCupChain_banked ws cs _ h

theorem closeStep_banked (i p : ℕ) (rf : Record × BVForm) (h : rf.2.Banked bank) :
    (closeStep i p rf).2.Banked bank := h

theorem slCloseItems_banked (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    rf.2.Banked bank → (slCloseItems i₀ l rf).2.Banked bank
  | [], _, h => h
  | _ :: l, _, h => slCloseItems_banked i₀ l _ h

theorem slRotItem_banked (hWb : ∀ s Q b, bank s b → bank s (ops.rotWire s Q b)) (x : ℕ × Bool)
    (rf : Record × BVForm) (h : rf.2.Banked bank) : (slRotItem ops x rf).2.Banked bank :=
  rotateForm_banked ops hWb _ _ _ h

theorem slRotItems_banked (hWb : ∀ s Q b, bank s b → bank s (ops.rotWire s Q b)) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), rf.2.Banked bank → (slRotItems ops l rf).2.Banked bank
  | [], _, h => h
  | x :: l, rf, h => slRotItems_banked hWb l _ (slRotItem_banked ops hWb x rf h)

theorem slJuxtStep_banked (f₂ : BVForm) (rf : Record × BVForm) (h₁ : rf.2.Banked bank) (h₂ : f₂.Banked bank) :
    (slJuxtStep ops f₂ rf).2.Banked bank :=
  ⟨ops.gather_bankR _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2, ops.gather_bankL _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2⟩

/-- **The form after the retirement of a closed tree is banked.** -/
theorem slRetire_banked (hWb : ∀ s Q b, bank s b → bank s (ops.rotWire s Q b)) (scale : ℕ → ℕ) (s : Bool)
    (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ)
    (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) (hrb : rf.2.Banked bank) (hNb : bank s N) :
    (slRetire ops scale s t t₀ N stubs V nX cf rf).2.Banked bank := by
  unfold slRetire
  dsimp only
  exact slCloseItems_banked _ _ _ (slRotItems_banked ops hWb _ _ (slJuxtStep_banked ops _ _ hrb
    (slRegroupOut_banked _ _ _ (slCupChain_banked _ _ _ (slRegroup_banked _ _ (slBoxOf_banked ops scale s t N _ hNb))))))

/-- **The retirement of a closed tree grows the record** within the bounds of Lemma 14.23, when `X` bounds the wires
and the scalars of the kit, the label, the scalar and the wire of the box and the tokens of its tree, the letters of
the cups of the removed crossings and `i₀ + |V| 2^L`, and the tree of the box has at most `A` nodes. -/
theorem slRetire_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hT : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
      OptBank bank false L₂ → ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (hu : ops.unitTag ≤ X) (hq : ops.qConst ≤ X) (h2 : 2 ^ L ≤ X) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (hb : ops.baseTag N ≤ X) (hsc : scale N ≤ X) (hN : N ≤ X) (ht : AllLe X t.code) (htn : t.nodes ≤ A)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hrb : rf.2.Banked bank) (hNb : bank s N)
    (hcups : ∀ c ∈ slStubCups rf.1.program t₀ stubs, c.2.1 ≤ X)
    (hclose : nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V) + V.length * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) rf.1 (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  refine Grows.back (slCloseItems_grows _ _ _ (by rw [List.length_map, (slRegroupNodes_length_size _ _)]; exact hclose)) ?_
  refine Grows.back (slRotItems_grows ops hW hR h2 _ _) ?_
  refine Grows.back (slJuxtStep_grows ops hT hG _ _ hrb (slRegroupOut_banked _ _ _
    (slCupChain_banked _ _ _ (slRegroup_banked _ _ (slBoxOf_banked ops scale s t N _ hNb))))) ?_
  have h₁ : Grows L (ENode.SizeOK X A) rf.1 (slRegroupOut V cf (slCupChain rf.1.program
      (slStubCups rf.1.program t₀ stubs) (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1)))).1 :=
    (((slBoxOf_grows ops hu hq scale s t N hb hsc hN ht htn rf.1).trans (slRegroup_grows _ _)).trans
      (slCupChain_grows _ _ _ hcups)).trans (slRegroupOut_grows _ _ _)
  obtain ⟨m, hm⟩ := slRegroupNodes_ext (slRegroupOut V cf (slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs)
      (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1)))).1.program V
  exact h₁.trans ⟨⟨m, hm⟩, le_rfl, [], by simp, fun _ e he => by simp at he⟩

end SymPlGH.Paper.Section14Record
