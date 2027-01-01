module

public import SymPlGH.Paper.Section14CompositeDiscsEntrance
public import SymPlGH.Paper.Section14CompositeDiscsMoveShaded
public import SymPlGH.Paper.Section14CompositeRegroupLeaf
public import SymPlGH.Paper.Section14CompositeSourcesMoveLeafOp
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgramKit
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubBox

/-!
# The discs at the shaded doubled leaf (Lemma 14.9(b) with Lemma 14.22; Section 14.10, Lemma 14.43)

The shaded doubled leaf retires a closed tree into the content of the face `W` across the leaf (`slRetire`), by steps
on a node with its form that write nodes of the program as they go (`Record.LPGrow`, `Record.LBGrow`): the box of the
tree, whose map applied to the base vector is a critical node with the local tensor of the base vector in its port and
the disc of the detached tree in its body (`lBGrow_slBoxStep`), or the number `1` (`lBGrow_slUnitBox`); the box
regrouped along the entries of the contour, whose two composites keep the discs of the map and of the box
(`slRegroup_box_open`, `slRegroup_open_kept`); the cups of the removed crossings; the juxtaposition with the content;
rotations, whose sides are read, and closings. The string of the node of every rotation is a string of the program,
since the record where the discs are read has the sides of its rotations (`rotNodes_lt`). So every step grows the node
with its form, and the shaded doubled leaf checks the discs (`shadedLeaf_moveSpecDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit KitLaws)

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (bank : Bool → ℕ → Prop)

/-- **A step grows a node with its form**, the program growing too, read in every final record. -/
structure Record.LPGrow (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  banked : rf.2.Banked bank → rf'.2.Banked bank
  step : rf.2.Banked bank → ∀ Rf, rf'.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → PF Rf rf →
    PF Rf rf' ∧ DCrit Cat K leg Rf rf.1 rf'.1

/-- **A step writes a node with its form from a record**, the program growing too, read in every final record. -/
structure Record.LBGrow (r : Record) (rf' : Record × BVForm) : Prop where
  ext : r.Extends rf'.1
  banked : rf'.2.Banked bank
  step : ∀ Rf, rf'.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → PF Rf rf' ∧ DCrit Cat K leg Rf r rf'.1

variable {Cat dimE K wk m leg bank}

theorem Record.LPGrow.refl (rf : Record × BVForm) : Record.LPGrow Cat dimE K wk m leg bank rf rf :=
  ⟨extends_refl _, id, fun _ _ _ _ h => ⟨h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem Record.LPGrow.trans {rf rf' rf'' : Record × BVForm} (h : Record.LPGrow Cat dimE K wk m leg bank rf rf')
    (h' : Record.LPGrow Cat dimE K wk m leg bank rf' rf'') : Record.LPGrow Cat dimE K wk m leg bank rf rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hb => h'.banked (h.banked hb), fun hb Rf hR hH hF => ?_⟩
  obtain ⟨hF', hc⟩ := h.step hb Rf (extends_trans h'.ext hR) hH hF
  obtain ⟨hF'', hc'⟩ := h'.step (h.banked hb) Rf hR hH hF'
  exact ⟨hF'', dCrit_trans h'.ext.length_le hc hc'⟩

theorem Record.LBGrow.then {r : Record} {rf' rf'' : Record × BVForm} (h : Record.LBGrow Cat dimE K wk m leg bank r rf')
    (h' : Record.LPGrow Cat dimE K wk m leg bank rf' rf'') : Record.LBGrow Cat dimE K wk m leg bank r rf'' := by
  refine ⟨extends_trans h.ext h'.ext, h'.banked h.banked, fun Rf hR hH => ?_⟩
  obtain ⟨hF', hc⟩ := h.step Rf (extends_trans h'.ext hR) hH
  obtain ⟨hF'', hc'⟩ := h'.step h.banked Rf hR hH hF'
  exact ⟨hF'', dCrit_trans h'.ext.length_le hc hc'⟩

theorem Record.DPGrow.toLP {rf rf' : Record × BVForm} (h : Record.DPGrow Cat dimE K wk m leg bank rf rf') :
    Record.LPGrow Cat dimE K wk m leg bank rf rf' := ⟨h.ext, h.banked, h.step⟩

/-- **Nodes written to the program** grow the node with its form. -/
theorem lPGrow_program (rf : Record × BVForm) (ws : WordProgram) (hws : ∃ more, ws = rf.1.program ++ more) :
    Record.LPGrow Cat dimE K wk m leg bank rf ({ rf.1 with program := ws }, rf.2) := by
  obtain ⟨more, hm⟩ := hws
  exact ⟨⟨⟨more, hm⟩, ⟨[], by simp⟩⟩, id, fun _ _ _ _ hF => ⟨hF, fun j h1 h2 => absurd h2 (by simp; omega)⟩⟩

/-! ## Rotations -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The node of a rotation is a node of the program**, read in a final record with the sides of its rotations
and nonempty words: else its string, and so the rotated letters, would be empty. -/
theorem rotNodes_lt {s : Record} {fm : BVForm} {p k : ℕ} (hk : k = (s.program.word p).length) {Rf : Record}
    (hR : (s.pushExprs (rotateNodes ops s fm p k)).Extends Rf) (hH : Record.DiscHyps Cat dimE K wk m leg Rf) :
    p < s.program.length := by
  have hn := Record.pushExprs_exprs s (rotateNodes ops s fm p k)
  have a0 := at_new hn hR (i := 0) (by simp [rotateNodes])
  have a2 := at_new hn hR (i := 2) (by simp [rotateNodes])
  simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a2
  obtain ⟨⟨-, p', hp', hk', hside⟩, -⟩ := hH.value.rots _ _ _ _ _ a2
  have hpp : p' = p := by
    rw [a0] at hside
    generalize fm.right = o at hside
    cases o <;> simp [rotSideNode] at hside <;>
      first | exact hside.symm | omega | (obtain ⟨_, h1, _⟩ := hside; exact h1.symm) |
        (obtain ⟨h1, _⟩ := hside; exact h1.symm) | (obtain ⟨_, h1⟩ := hside; exact h1.1.symm)
  subst hpp
  by_contra hlt
  rw [WordProgram.word_of_le _ hlt] at hk
  simp at hk
  subst hk
  exact hH.run.wordsNonempty p' hp' (List.length_eq_zero_iff.mp hk')

/-- **The rotation of a node with its form** grows it, when the sides of the rotations are read and the string of its
node is on the listed letters where it is a node of the program. -/
theorem lPGrow_rotNodes (hR : RotReadSpec Cat dimE wk m leg ops) (rf : Record × BVForm) (p k : ℕ)
    (hk : k = (rf.1.program.word p).length)
    (hon : p < rf.1.program.length → MagicBlocks.OnWord letters (rf.1.program.word p)) :
    Record.LPGrow Cat dimE K wk m leg bank rf
      (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k), rotateForm ops rf.1 rf.2 p) := by
  have hon' : MagicBlocks.OnWord letters (rf.1.program.word p) := by
    by_cases h : p < rf.1.program.length
    · exact hon h
    · rw [WordProgram.word_of_le _ h]; intro a ha; cases ha
  have hn : (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)).exprs = rf.1.exprs ++ rotateNodes ops rf.1 rf.2 p k :=
    Record.pushExprs_exprs _ _
  refine ⟨pushExprs_ext _ _, fun hb => rotateForm_banked' rf.1 rf.2 p hon' hb, fun hb Rf hRf hH hF => ⟨?_, ?_⟩⟩
  · have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
    have a3 := at_new hn hRf (i := 3) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
    exact ⟨by show rf.1.exprs.length + 3 < (rf.1.pushExprs _).exprs.length; rw [hn]; simp [rotateNodes],
      not_loose_scalar a3 (not_loose_of_kind a2 trivial)⟩
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hRf hj1 hj2 he
    simp only [rotateNodes, List.length_cons, List.length_nil] at hi
    have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2
    match i, hi, hie with
    | 0, _, hie =>
        simp only [rotateNodes, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 1, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 2, _, _ =>
        have hJ := (hlt rf.2.map (by have := hF.1; omega)).1 hF.2
        have hp := rotNodes_lt ops hk hRf hH
        exact nodeDisc_rotMap hH.run.typed hH.run.exprLinear hH.shape a2 hJ
          (hR rf.1 rf.2 p k hp hk hb hon' Rf hRf hH)
    | 3, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])
    | 4, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])

theorem slRotItem_program_eq (x : ℕ × Bool) (rf : Record × BVForm) :
    (slRotItem ops x rf).1.program = (slNearNode rf.1.program x.1 x.2).2 := by
  simp [slRotItem, Record.pushExprs_program]

theorem slRotItems_program_ext : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    ∃ more, (slRotItems ops l rf).1.program = rf.1.program ++ more
  | [], rf => ⟨[], by simp [slRotItems]⟩
  | x :: xs, rf => by
      obtain ⟨m₁, h₁⟩ := slNearNode_extends rf.1.program x.1 x.2
      obtain ⟨m₂, h₂⟩ := slRotItems_program_ext xs (slRotItem ops x rf)
      exact ⟨m₁ ++ m₂, by
        show (slRotItems ops xs (slRotItem ops x rf)).1.program = _
        rw [h₂, slRotItem_program_eq, h₁, List.append_assoc]⟩

/-- **The rotation by the letters of one item** grows the node with its form, when the words of a program that
extends the program after it are on the listed letters. -/
theorem lPGrow_slRotItem (hR : RotReadSpec Cat dimE wk m leg ops) {W : WordProgram}
    (hW : ∀ q < W.length, MagicBlocks.OnWord letters (W.word q)) (x : ℕ × Bool) (rf : Record × BVForm)
    (hpre : ∃ more, W = (slRotItem ops x rf).1.program ++ more) :
    Record.LPGrow Cat dimE K wk m leg bank rf (slRotItem ops x rf) := by
  rw [slRotItem_program_eq] at hpre
  obtain ⟨mm, hmm⟩ := slNearNode_extends rf.1.program x.1 x.2
  refine (lPGrow_program rf _ ⟨mm, hmm⟩).trans (lPGrow_rotNodes ops hR _ _ _ rfl fun hq => ?_)
  obtain ⟨more, hm⟩ := hpre
  have hq' : (slNearNode rf.1.program x.1 x.2).1 < (slNearNode rf.1.program x.1 x.2).2.length := hq
  have := hW (slNearNode rf.1.program x.1 x.2).1 (by rw [hm, List.length_append]; omega)
  rw [hm, WordProgram.word_append _ _ hq'] at this
  exact this

theorem lPGrow_slRotItems (hR : RotReadSpec Cat dimE wk m leg ops) {W : WordProgram}
    (hW : ∀ q < W.length, MagicBlocks.OnWord letters (W.word q)) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), (∃ more, W = (slRotItems ops l rf).1.program ++ more) →
      Record.LPGrow Cat dimE K wk m leg bank rf (slRotItems ops l rf)
  | [], rf, _ => Record.LPGrow.refl rf
  | x :: xs, rf, hpre => by
      have e : slRotItems ops (x :: xs) rf = slRotItems ops xs (slRotItem ops x rf) := rfl
      rw [e] at hpre ⊢
      obtain ⟨m₂, h₂⟩ := slRotItems_program_ext ops xs (slRotItem ops x rf)
      refine (lPGrow_slRotItem ops hR hW x rf ?_).trans (lPGrow_slRotItems hR hW xs _ hpre)
      obtain ⟨more, hm⟩ := hpre
      exact ⟨m₂ ++ more, by rw [hm, h₂, List.append_assoc]⟩

end Rot

/-! ## Closings and cups -/

theorem lPGrow_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    Record.LPGrow Cat dimE K wk m leg bank rf (slCloseItems i₀ l rf)
  | [], rf => Record.LPGrow.refl rf
  | x :: xs, rf => by
      obtain ⟨mm, hm⟩ := slNearNode_extends rf.1.program x.1 x.2
      exact ((lPGrow_program rf _ ⟨mm, hm⟩).trans (dPGrow_closeStep _ _ _).toLP).trans (lPGrow_slCloseItems i₀ xs _)

theorem lPGrow_slStubCloses : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    Record.LPGrow Cat dimE K wk m leg bank rf ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1)
  | [], _, rf => Record.LPGrow.refl rf
  | (key, p, inv) :: rest, its, rf => by
      rw [slStubCloses]
      obtain ⟨mm, hm⟩ := slNearNode_extends rf.1.program p inv
      exact ((lPGrow_program rf _ ⟨mm, hm⟩).trans (dPGrow_closeStep _ _ _).toLP).trans (lPGrow_slStubCloses rest _ _)

theorem lPGrow_cupAtStep (k p : ℕ) (rf : Record × BVForm) :
    Record.LPGrow Cat dimE K wk m leg bank rf (cupAtStep k p rf) := by
  have hn : (cupAtStep k p rf).1.exprs = rf.1.exprs ++ [.placeCup p rf.2.map k, .placeCup p rf.2.node k] :=
    Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [cupAtStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun hb => ⟨hb.1, hb.2⟩,
    fun _ Rf hR _ hF => ⟨?_, dCrit_of_none hn hR ?_⟩⟩
  · have a0 := at_new hn hR (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    exact ⟨by show rf.1.exprs.length < (cupAtStep k p rf).1.exprs.length; rw [hn]; simp,
      not_loose_placeCup a0 hF.2⟩
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

theorem lPGrow_slCupChain (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    Record.LPGrow Cat dimE K wk m leg bank rf (slCupChain ws l rf)
  | [], rf => Record.LPGrow.refl rf
  | (_, k, p, inv) :: rest, rf => by
      obtain ⟨mm, hm⟩ := slNearNode_extends rf.1.program p inv
      exact ((lPGrow_program rf _ ⟨mm, hm⟩).trans (lPGrow_cupAtStep _ _ _)).trans (lPGrow_slCupChain ws rest _)

/-! ## The boxes -/

section Box

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The map `φ_ψ` of a detached tree has its disc** in a covered well-typed record. -/
theorem detached_disc_isSome {Rf : Record} (hT : Rf.WellTyped K) (hcov : Rf.Covered Cat K) {j : ℕ} {t : RTree}
    {w : ℕ} (he : Rf.exprs[j]? = some (.detached t w)) : (Record.partsAt Cat leg K Rf j).disc.isSome := by
  have hcv : Cat.NodeCovered Rf.program K (.detached t w) := hcov _ (exprs_mem_of he)
  simp only [PlusCatalogue.NodeCovered] at hcv
  obtain ⟨mm, hm, hi, h1, h2, ht⟩ := hcv
  obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp
    (detachedDisc_isSome Cat Rf.program leg j (Record.gapPlan Cat K Rf) hi h1 h2 ht)
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, hm, hΔ] at hpa
  rw [hpa]; rfl

/-- **The box of a closed tree** writes its form from a record: the map applied to the base vector has the local
tensor of the base vector in its port and the disc of the detached tree in its body. -/
theorem lBGrow_slBoxStep (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) (hN : bank s N) :
    Record.LBGrow Cat dimE K wk m leg bank r (slBoxStep ops scale s t N r) := by
  obtain ⟨hx, hmap, hnode, hlen, hat⟩ := slBoxStep_layout ops scale s t N r
  set n := r.exprs.length
  refine ⟨hx, ?_, fun Rf hR hH => ⟨?_, fun j hj1 hj2 hlt e he hce => ?_⟩⟩
  · cases s
    · exact ⟨fun b hb => by simp [slBoxStep] at hb, fun b hb => by simp [slBoxStep] at hb; rw [← hb]; exact hN⟩
    · exact ⟨fun b hb => by simp [slBoxStep] at hb; rw [← hb]; exact hN, fun b hb => by simp [slBoxStep] at hb⟩
  · obtain ⟨-, b1, b2, -⟩ := hat Rf hR
    refine ⟨by rw [hmap, hlen]; omega, ?_⟩
    rw [hmap]; exact not_loose_scalar b2 (not_loose_of_kind b1 trivial)
  · obtain ⟨b0, b1, b2, b3⟩ := hat Rf hR
    have hj : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 := by rw [hlen] at hj2; omega
    rcases hj with rfl | rfl | rfl | rfl
    · rw [b0] at he; cases he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [b1] at he; cases he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [b2] at he; cases he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [b3] at he; cases he
      have hd1 := detached_disc_isSome (leg := leg) hH.run.typed hH.covered b1
      have hB : Record.Bodied Cat leg K Rf (n + 2) := by
        unfold Record.Bodied
        rw [partsAt_scalar' b2 (by omega)]
        exact (hlt (n + 1) (by omega)).2 hd1
      exact nodeDisc_apply b3 (by omega) (by omega) (portPos_fixed hH.covered b0).1 hB

/-- **The box of a closed tree with no legs**: the number `1`, no critical node. -/
theorem lBGrow_slUnitBox (r : Record) : Record.LBGrow Cat dimE K wk m leg bank r (slUnitBox ops r) := by
  set n := r.exprs.length
  have hn : (slUnitBox ops r).1.exprs = r.exprs ++ [.fixed ops.unitTag [] [], .scalar ops.qConst n,
      .fixed ops.unitTag [] [], .scalar ops.qConst (n + 2)] := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [slUnitBox, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩,
    ⟨fun b hb => by simp [slUnitBox] at hb, fun b hb => by simp [slUnitBox] at hb⟩,
    fun Rf hR _ => ⟨?_, dCrit_of_none hn hR ?_⟩⟩
  · have a0 := at_new hn hR (i := 0) (by simp)
    have a1 := at_new hn hR (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
    exact ⟨by show n + 1 < (slUnitBox ops r).1.exprs.length; rw [hn]; simp [n],
      not_loose_scalar a1 (not_loose_of_kind a0 trivial)⟩
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [ENode.DiscCritical]

end Box

/-! ## Regroupings -/

theorem slRegroup_form {cs : List (ℕ × Bool)} (hcs : cs ≠ []) (rf : Record × BVForm) :
    (slRegroup cs rf).2.right = rf.2.right ∧ (slRegroup cs rf).2.left = rf.2.left := by
  unfold slRegroup; rw [if_neg hcs]; exact ⟨rfl, rfl⟩

/-- **A regrouping grows the node with its form** when its two composites keep the discs of the map and the node. -/
theorem lPGrow_slRegroup (cs : List (ℕ × Bool)) (rf : Record × BVForm)
    (hkept : cs ≠ [] → ∀ Rf, (slRegroup cs rf).1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf →
      Record.Kept Cat K leg Rf (slRegroup cs rf).2.map ∧ Record.Kept Cat K leg Rf (slRegroup cs rf).2.node) :
    Record.LPGrow Cat dimE K wk m leg bank rf (slRegroup cs rf) := by
  by_cases hcs : cs = []
  · have e : slRegroup cs rf = rf := by unfold slRegroup; rw [if_pos hcs]
    rw [e]; exact Record.LPGrow.refl rf
  obtain ⟨hx, qs, g, nA, nB, hg, hnA, hnB, hA, hB, hmap', hnode', hlen, hnodes, hat⟩ := slRegroup_layout hcs rf
  obtain ⟨hr, hl⟩ := slRegroup_form hcs rf
  refine ⟨hx, fun hb => ⟨by rw [hr]; exact hb.1, by rw [hl]; exact hb.2⟩, fun _ Rf hR hH _ => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, aM, -⟩ := hat Rf hR
    unfold PF
    rw [hmap']
    exact ⟨by rw [hlen]; omega, not_loose_of_kind aM trivial⟩
  · intro j hj1 hj2 _ e he hce
    rw [← hg] at hj1
    rw [hlen] at hj2
    by_cases hj : j < g + nA + nB
    · rcases hnodes j hj1 hj Rf hR e he with ⟨q, rfl⟩ | ⟨a, b, rfl⟩ <;> exact absurd hce (by simp [ENode.DiscCritical])
    · obtain ⟨km, kn⟩ := hkept hcs Rf hR hH
      rw [hmap'] at km
      rw [hnode'] at kn
      have : j = g + nA + nB ∨ j = g + nA + nB + 1 := by omega
      rcases this with rfl | rfl
      · obtain ⟨Δ, hΔ⟩ := km; exact nodeDisc_of_eq_discParts hΔ
      · obtain ⟨Δ, hΔ⟩ := kn; exact nodeDisc_of_eq_discParts hΔ

/-- The hypotheses of a regrouping from the properties of a final record. -/
theorem guardHyps_of {Rf : Record} (hH : Record.DiscHyps Cat dimE K wk m leg Rf) :
    Record.GuardHyps Cat dimE K wk m leg Rf :=
  ⟨hH.value, hH.noColour, hH.readouts, hH.covered⟩

/-! ## The juxtaposition with the content -/

section Juxt

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The juxtaposition of a node with its form and a box** writes the gathering map, whose composite with the tensor
product of the maps of the two forms is the critical node. -/
theorem slJuxtStep_dgrow (f₂ : BVForm) (rf : Record × BVForm) :
    rf.1.Extends (slJuxtStep ops f₂ rf).1 ∧ (rf.2.Banked bank → f₂.Banked bank → (slJuxtStep ops f₂ rf).2.Banked bank) ∧
      ∀ Rf, (slJuxtStep ops f₂ rf).1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → PF Rf rf →
        (f₂.map < rf.1.exprs.length ∧ ¬ Record.Loose Rf f₂.map) →
        PF Rf (slJuxtStep ops f₂ rf) ∧ DCrit Cat K leg Rf rf.1 (slJuxtStep ops f₂ rf).1 := by
  unfold slJuxtStep
  dsimp only
  set R := ops.gatherR rf.2.right rf.2.left f₂.right f₂.left
  set L := ops.gatherL rf.2.right rf.2.left f₂.right f₂.left
  set src := slOptWires R L
  set tgt := slOptWires rf.2.right rf.2.left ++ slOptWires f₂.right f₂.left
  set n₀ := rf.1.program.length
  set g := rf.1.exprs.length
  set new : List ENode := [.fixedMap (ops.gatherTag rf.2.right rf.2.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) rf.2 f₂ g (ops.gatherConst rf.2.right rf.2.left f₂.right f₂.left) with hnew
  set r₁ : Record := { rf.1 with program := rf.1.program ++ slWireNodes K (src ++ tgt) }
  have hn : (r₁.pushExprs new).exprs = rf.1.exprs ++ new := by simp [r₁, Record.pushExprs_exprs]
  have hp : (r₁.pushExprs new).program = rf.1.program ++ slWireNodes K (src ++ tgt) := by
    simp [r₁, Record.pushExprs_program]
  have hl : (r₁.pushExprs new).exprs.length = g + 5 := by rw [hn]; simp [new, juxtNodes, g]
  refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun hb₁ hb₂ => ⟨ops.gather_bankR _ _ _ _ hb₁.1 hb₁.2 hb₂.1 hb₂.2,
    ops.gather_bankL _ _ _ _ hb₁.1 hb₁.2 hb₂.1 hb₂.2⟩, fun Rf hR hH hF₁ hF₂ => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp [new, juxtNodes])
  have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
  have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
  have a3 := at_new hn hR (i := 3) (by simp [new, juxtNodes])
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.add_zero] at a0 a1 a2 a3
  refine ⟨⟨by rw [hl]; show g + 3 < g + 5; omega, not_loose_scalar a3 (not_loose_of_kind a2 trivial)⟩,
    fun j hj1 hj2 hlt e he hce => ?_⟩
  obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 hj2 he
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi
  match i, hi, hie with
  | 0, _, hie => simp only [new, juxtNodes, List.cons_append, List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])
  | 1, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                   List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])
  | 2, _, _ =>
      have hB₁ := bodied_of_nodeDisc (hlt rf.2.map (by have := hF₁.1; omega)) hF₁.2
      have hB₂ := bodied_of_nodeDisc (hlt f₂.map (by have := hF₂.1; omega)) hF₂.2
      exact nodeDisc_mcomp a2 (by omega) (by omega) (portPos_fixedMap hH.covered a0).1
        (bodied_mtensor a1 (by have := hF₁.1; omega) (by have := hF₂.1; omega) hB₁ hB₂)
  | 3, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                   List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])
  | 4, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                   List.getElem_cons_zero] at hie
                 subst hie; exact absurd hce (by simp [ENode.DiscCritical])

/-- The juxtaposition of the content with a box written from the record of the content. -/
theorem lPGrow_slJuxt {rf b : Record × BVForm} (hb : Record.LBGrow Cat dimE K wk m leg bank rf.1 b) (ws' : WordProgram)
    (hws : ∃ more, ws' = b.1.program ++ more) :
    Record.LPGrow Cat dimE K wk m leg bank rf (slJuxtStep ops b.2 ({ b.1 with program := ws' }, rf.2)) := by
  obtain ⟨more, hm⟩ := hws
  have hV : b.1.Extends { b.1 with program := ws' } := ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩
  obtain ⟨hJe, hJb, hJ⟩ := slJuxtStep_dgrow (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops b.2
    ({ b.1 with program := ws' }, rf.2)
  refine ⟨extends_trans (extends_trans hb.ext hV) hJe, fun hb₁ => hJb hb₁ hb.banked, fun hb₁ Rf hR hH hF => ?_⟩
  have hRb : b.1.Extends Rf := extends_trans (extends_trans hV hJe) hR
  obtain ⟨hFb, hcb⟩ := hb.step Rf hRb hH
  obtain ⟨hFj, hcj⟩ := hJ Rf hR hH ⟨by show rf.2.map < b.1.exprs.length; have := hF.1; have := hb.ext.length_le; omega,
    hF.2⟩ hFb
  exact ⟨hFj, dCrit_trans (s' := b.1) (by exact hJe.length_le) hcb hcj⟩

end Juxt

/-! ## The retirement of a closed tree -/

section Retire

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **A fixed tensor has its disc** in a covered record. -/
theorem fixed_disc_isSome {Rf : Record} (hcov : Rf.Covered Cat K) {j t : ℕ} {s g : List ℕ}
    (he : Rf.exprs[j]? = some (.fixed t s g)) : (Record.partsAt Cat leg K Rf j).disc.isSome := by
  have hcv : Cat.NodeCovered Rf.program K (.fixed t s g) := hcov _ (exprs_mem_of he)
  simp only [PlusCatalogue.NodeCovered] at hcv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (occSelAt_isSome Cat Rf.program leg j 0 hcv
    (Cat.flatW (legWord Rf.program s)) (Cat.flatW (legWord Rf.program g)))
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, hx] at hpa
  rw [hpa]; rfl

/-- **The number `1` with its form has open cuts**: its map and its node have discs and the empty target. -/
theorem openPair_slUnitBox (r : Record) : OpenPair Cat dimE K wk m leg (slUnitBox ops r) := by
  set n := r.exprs.length
  have hn : (slUnitBox ops r).1.exprs = r.exprs ++ [.fixed ops.unitTag [] [], .scalar ops.qConst n,
      .fixed ops.unitTag [] [], .scalar ops.qConst (n + 2)] := Record.pushExprs_exprs _ _
  have hlen : (slUnitBox ops r).1.exprs.length = n + 4 := by rw [hn]; simp [n]
  refine openPair_of_word_nil _ (by simp only [slUnitBox, Record.pushExprs_length, List.length_cons, List.length_nil]; omega)
    (by simp only [slUnitBox, Record.pushExprs_length, List.length_cons, List.length_nil]; omega)
    fun Rf hR hH => ?_
  obtain ⟨H, -, -, hcov⟩ := hH
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  have a2 := at_new hn hR (i := 2) (by simp)
  have a3 := at_new hn hR (i := 3) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3
  have w0 : ∀ j, ∀ (hj : Rf.exprs[j]? = some (.fixed ops.unitTag [] [])), ∀ S T, Rf.exprLegs K j = some (S, T) →
      itemsWord Rf.program T = [] := by
    intro j hj S T hl
    rw [legs_at hj] at hl
    simp only [ENode.legs, List.map_nil, Option.some.injEq, Prod.mk.injEq] at hl
    rw [← hl.2]; rfl
  have ws : ∀ j a, Rf.exprs[j]? = some (.scalar ops.qConst a) → a < j →
      Rf.exprs[a]? = some (.fixed ops.unitTag [] []) → ∀ S T, Rf.exprLegs K j = some (S, T) →
        itemsWord Rf.program T = [] := by
    intro j a hj ha haf S T hl
    rw [legs_at hj] at hl
    simp only [ENode.legs, if_pos ha] at hl
    exact w0 a haf S T hl
  refine ⟨?_, ?_, ws _ _ a1 (show n < n + 1 by omega) a0, ws _ _ a3 (show n + 2 < n + 3 by omega) a2⟩
  · show (Record.partsAt Cat leg K Rf (n + 1)).disc.isSome
    rw [partsAt_scalar' a1 (by omega)]; exact fixed_disc_isSome hcov a0
  · show (Record.partsAt Cat leg K Rf (n + 3)).disc.isSome
    rw [partsAt_scalar' a3 (by omega)]; exact fixed_disc_isSome hcov a2

/-- **The box of a closed tree, regrouped along the entries of its contour, has open cuts**, and its regrouping keeps
the discs. -/
theorem openPair_slBoxRegroup (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (r : Record)
    (hU : t.isEmptyEquality = true → t₀.clearStubs.contour = [])
    (hNil : t₀.clearStubs.contour.reverse = [] → ∀ Rf, (slBoxStep ops scale s t N r).1.Extends Rf →
      (K.detached t Rf.program N).tgt = []) :
    OpenPair Cat dimE K wk m leg (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N r)) ∧
      (t₀.clearStubs.contour.reverse ≠ [] → ∀ Rf,
        (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N r)).1.Extends Rf →
        Record.GuardHyps Cat dimE K wk m leg Rf →
        Record.Kept Cat K leg Rf (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N r)).2.map ∧
          Record.Kept Cat K leg Rf (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N r)).2.node) := by
  unfold slBoxOf
  by_cases hu : t.isEmptyEquality = true
  · rw [if_pos hu]
    have hc : t₀.clearStubs.contour.reverse = [] := by rw [hU hu]; rfl
    have e : slRegroup t₀.clearStubs.contour.reverse (slUnitBox ops r) = slUnitBox ops r := by
      unfold slRegroup; rw [if_pos hc]
    rw [e]
    exact ⟨openPair_slUnitBox ops r, fun h => absurd hc h⟩
  · rw [if_neg hu]
    obtain ⟨-, -, -, hlenb, hatb⟩ := slBoxStep_layout ops scale s t N r
    have hpre : ∀ Rf, (slBoxStep ops scale s t N r).1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
        (Record.partsAt Cat leg K Rf (r.exprs.length + 1)).disc.isSome ∧
          ∃ l, (Record.partsAt Cat leg K Rf r.exprs.length).port = some l ∧ 0 < l.atoms := by
      intro Rf hR hH
      obtain ⟨b0, b1, -, -⟩ := hatb Rf hR
      exact ⟨detached_disc_isSome hH.1.typed hH.2.2.2 b1, (portPos_fixed hH.2.2.2 b0).1⟩
    by_cases hcs : t₀.clearStubs.contour.reverse = []
    · have e : slRegroup t₀.clearStubs.contour.reverse (slBoxStep ops scale s t N r) = slBoxStep ops scale s t N r := by
        unfold slRegroup; rw [if_pos hcs]
      rw [e]
      refine ⟨slBoxStep_openPair_nil ops scale s t N r fun Rf hR hH => ?_, fun h => absurd hcs h⟩
      obtain ⟨h1, h2⟩ := hpre Rf hR hH
      exact ⟨h1, h2, hNil hcs Rf hR⟩
    · exact ⟨(slRegroup_box_open ops scale s t N r hcs hpre).1, fun _ => (slRegroup_box_open ops scale s t N r hcs hpre).2⟩

theorem slCupChain_program_ext (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    ∃ more, (slCupChain ws l rf).1.program = rf.1.program ++ more
  | [], rf => ⟨[], by simp [slCupChain]⟩
  | (_, k, p, inv) :: rest, rf => by
      obtain ⟨m₁, h₁⟩ := slNearNode_extends rf.1.program p inv
      obtain ⟨m₂, h₂⟩ := slCupChain_program_ext ws rest
        (cupAtStep k (slNearNode rf.1.program p inv).1 ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))
      refine ⟨m₁ ++ m₂, ?_⟩
      show (slCupChain ws rest _).1.program = _
      rw [h₂]
      simp [cupAtStep, Record.pushExprs_program, h₁]

/-- **The retirement of a closed tree into a content grows the content with its form**, when the sides of the
rotations are read, the words of a program that extends the program after it are on the listed letters, the wire of
the box is a bank wire, a tree in normal form without legs has no entries, and a tree without entries gives a map with
the empty target. -/
theorem lPGrow_slRetire (hR : RotReadSpec Cat dimE wk m leg ops) {W : WordProgram}
    (hW : ∀ q < W.length, MagicBlocks.OnWord letters (W.word q)) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hN : t.isEmptyEquality = false → bank s N)
    (hU : t.isEmptyEquality = true → t₀.clearStubs.contour = [])
    (hNil : t₀.clearStubs.contour.reverse = [] → ∀ Rf, (slBoxStep ops scale s t N rf.1).1.Extends Rf →
      (K.detached t Rf.program N).tgt = [])
    (hpre : ∃ more, W = (slRetire ops scale s t t₀ N stubs V nX cf rf).1.program ++ more) :
    Record.LPGrow Cat dimE K wk m leg bank rf (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  unfold slRetire at hpre ⊢
  dsimp only at hpre ⊢
  set ws := rf.1.program
  set cs := t₀.clearStubs.contour.reverse
  set rb := slBoxOf ops scale s t N rf.1
  set rbg := slRegroup cs rb
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg
  set rbo := slRegroupOut V cf rbc
  set nV := slRegroupNodes rbo.1.program V
  set V' := nV.1.map fun q => (q, true)
  set rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)
  set rr := slRotItems ops V' rj
  obtain ⟨hOg, hKg⟩ := openPair_slBoxRegroup (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops scale
    s t t₀ N rf.1 hU hNil
  have hOc : OpenPair Cat dimE K wk m leg rbc := openPair_slCupChain ws _ rbg hOg
  have hbox : Record.LBGrow Cat dimE K wk m leg bank rf.1 rb := by
    show Record.LBGrow Cat dimE K wk m leg bank rf.1 (slBoxOf ops scale s t N rf.1)
    unfold slBoxOf
    split
    · exact lBGrow_slUnitBox ops rf.1
    · next hu => exact lBGrow_slBoxStep ops scale s t N rf.1 (hN (by simpa using hu))
  have hg : Record.LPGrow Cat dimE K wk m leg bank rb rbg :=
    lPGrow_slRegroup cs rb fun hcs Rf hR hH => hKg hcs Rf hR (guardHyps_of hH)
  have hc : Record.LPGrow Cat dimE K wk m leg bank rbg rbc := lPGrow_slCupChain ws _ rbg
  have ho : Record.LPGrow Cat dimE K wk m leg bank rbc rbo := by
    show Record.LPGrow Cat dimE K wk m leg bank rbc (slRegroupOut V cf rbc)
    cases cf with
    | none => exact Record.LPGrow.refl rbc
    | some C =>
      exact lPGrow_slRegroup _ rbc fun hcs Rf hR hH => slRegroup_open_kept hcs rbc hOc Rf hR (guardHyps_of hH)
  have hB : Record.LBGrow Cat dimE K wk m leg bank rf.1 rbo := ((hbox.then hg).then hc).then ho
  obtain ⟨mV, hmV⟩ := slRegroupNodes_extends rbo.1.program V
  have hJ : Record.LPGrow Cat dimE K wk m leg bank rf rj := lPGrow_slJuxt ops hB nV.2 ⟨mV, hmV⟩
  have hCl := lPGrow_slCloseItems (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg) (bank := bank)
    (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr
  have hRot : Record.LPGrow Cat dimE K wk m leg bank rj rr := by
    refine lPGrow_slRotItems ops hR hW V' rj ?_
    obtain ⟨more, hm⟩ := hpre
    obtain ⟨m₂, h₂⟩ := hCl.ext.program
    exact ⟨m₂ ++ more, by rw [hm, h₂, List.append_assoc]⟩
  exact (hJ.trans hRot).trans hCl

end Retire

theorem slJuxtStep_extends {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (f₂ : BVForm) (rf : Record × BVForm) : rf.1.Extends (slJuxtStep ops f₂ rf).1 := by
  unfold slJuxtStep
  dsimp only
  exact extends_trans ⟨⟨_, rfl⟩, ⟨[], by simp⟩⟩ (pushExprs_ext _ _)

theorem slCloseItems_program_ext (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    ∃ more, (slCloseItems i₀ l rf).1.program = rf.1.program ++ more
  | [], rf => ⟨[], by simp [slCloseItems]⟩
  | x :: xs, rf => by
      obtain ⟨m₁, h₁⟩ := slNearNode_extends rf.1.program x.1 x.2
      obtain ⟨m₂, h₂⟩ := slCloseItems_program_ext i₀ xs (closeStep (i₀ + slLetters rf.1.program xs)
        (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))
      refine ⟨m₁ ++ m₂, ?_⟩
      show (slCloseItems i₀ xs _).1.program = _
      rw [h₂]
      simp [closeStep, Record.pushExprs_program, h₁]

theorem slRegroup_program_ext (cs : List (ℕ × Bool)) (rf : Record × BVForm) :
    ∃ more, (slRegroup cs rf).1.program = rf.1.program ++ more := by
  by_cases hcs : cs = []
  · exact ⟨[], by unfold slRegroup; rw [if_pos hcs]; simp⟩
  · exact (slRegroup_layout hcs rf).1.program

section RetireProg

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The retirement of a closed tree writes nodes after the program.** -/
theorem slRetire_program_ext (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    ∃ more, (slRetire ops scale s t t₀ N stubs V nX cf rf).1.program = rf.1.program ++ more := by
  unfold slRetire
  dsimp only
  set ws := rf.1.program
  set rb := slBoxOf ops scale s t N rf.1
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg
  set rbo := slRegroupOut V cf rbc
  have e₁ : ∃ more, rb.1.program = rf.1.program ++ more := by
    show ∃ more, (slBoxOf ops scale s t N rf.1).1.program = _
    unfold slBoxOf; split
    · exact ⟨[], by simp [slUnitBox, Record.pushExprs_program]⟩
    · exact (slBoxStep_layout ops scale s t N rf.1).1.program
  have e₂ := slRegroup_program_ext t₀.clearStubs.contour.reverse rb
  have e₃ := slCupChain_program_ext ws (slStubCups ws t₀ stubs) rbg
  have e₄ : ∃ more, rbo.1.program = rbc.1.program ++ more := by
    show ∃ more, (slRegroupOut V cf rbc).1.program = _
    cases cf with
    | none => exact ⟨[], by simp [slRegroupOut]⟩
    | some C => exact slRegroup_program_ext _ rbc
  obtain ⟨m₅, h₅⟩ := slRegroupNodes_extends rbo.1.program V
  have e₆ := (slJuxtStep_extends ops rbo.2
    ({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 }, rf.2)).program
  have e₇ := slRotItems_program_ext ops ((slRegroupNodes rbo.1.program V).1.map fun q => (q, true))
    (slJuxtStep ops rbo.2 ({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 }, rf.2))
  have e₈ := slCloseItems_program_ext
    (nX + (slLetters ws t₀.contour - slLetters ws (V))) ((slRegroupNodes rbo.1.program V).1.map fun q => (q, true))
    (slRotItems ops ((slRegroupNodes rbo.1.program V).1.map fun q => (q, true))
      (slJuxtStep ops rbo.2 ({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 }, rf.2)))
  exact progExt_trans (progExt_trans (progExt_trans (progExt_trans (progExt_trans (progExt_trans
    (progExt_trans (by obtain ⟨a, b⟩ := e₁; exact ⟨a, b⟩) e₂) e₃) e₄) ⟨m₅, h₅⟩) e₆) e₇) e₈

end RetireProg

/-! ## The move -/

/-- **The end of a move written by steps on a node with its form**: the record with the program, the expressions and
the forms of the last step grows from the record. -/
theorem dGrow_of_lPGrow {r : Record} {rf₀ rfE : Record × BVForm} (h0 : r.Extends rf₀.1) (hex : rf₀.1.exprs = r.exprs)
    (hP : Record.LPGrow Cat dimE K wk m leg bank rf₀ rfE)
    (hF0 : ∀ Rf, rfE.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf r → PF Rf rf₀)
    (hb0 : Banked bank r → rf₀.2.Banked bank) {forms₀ : List BVForm} (hf₀ : ∀ fm ∈ forms₀, fm ∈ r.forms) :
    Record.DGrow Cat dimE K wk m leg bank r
      { r with program := rfE.1.program, exprs := rfE.1.exprs, forms := forms₀ ++ [rfE.2] } := by
  have hext : r.Extends rfE.1 := extends_trans h0 hP.ext
  set s' : Record := { r with program := rfE.1.program, exprs := rfE.1.exprs, forms := forms₀ ++ [rfE.2] }
  have e' : ∀ Rf, s'.Extends Rf → rfE.1.Extends Rf := fun Rf hR => ⟨hR.program, hR.exprs⟩
  have hl : r.exprs.length ≤ s'.exprs.length := hext.length_le
  refine ⟨⟨hext.program, hext.exprs⟩, fun hb fm hfm => ?_, fun hb Rf hR hH hF => ⟨⟨fun fm hfm => ?_, hF.faces,
    hF.zero⟩, ?_⟩⟩
  · rcases List.mem_append.mp hfm with h | h
    · exact hb fm (hf₀ fm h)
    · rw [List.mem_singleton.mp h]; exact hP.banked (hb0 hb)
  · have hPE := (hP.step (hb0 hb) Rf (e' Rf hR) hH (hF0 Rf (e' Rf hR) hH hF)).1
    rcases List.mem_append.mp hfm with h | h
    · exact hF.old hl (hf₀ fm h)
    · rw [List.mem_singleton.mp h]; exact hPE
  · intro j hj1 hj2 hlt e he hce
    exact (hP.step (hb0 hb) Rf (e' Rf hR) hH (hF0 Rf (e' Rf hR) hH hF)).2 j (by rw [hex]; exact hj1) hj2 hlt e he hce

section Move

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp) {Kt : OpenKit}
  {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Gen : NVal → Prop}

set_option maxHeartbeats 1600000 in
/-- **The shaded doubled leaf checks the discs** (Lemma 14.9(b) with Lemma 14.22), when the sides of the rotations are
read and the boxes of the closed trees have their forms. -/
theorem shadedLeaf_moveSpecDisc (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    (hR : RotReadSpec Cat dimE wk m leg ops) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    (hBF : DetachedBoxForm K Kt letters decs test scale) :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg (fun s b => K.bank s (K.wire b)) .shadedLeaf
      (shadedLeafOp ops test scale) := by
  refine moveSpecDisc_of_dGrow D fun x r r' d hH hA hop hH' => ?_
  have hH₀ := hH
  obtain ⟨hI, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, hFS, -⟩ := hH₀
  obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', -, -, -, hon', -, -⟩ := hH'
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨hA', -, -, hfs⟩ := sl_applies_slDart hde hu hA
  set d' := r.graph.slDart d
  have hcase : r.graph.slFinal d' = false ∨ r.graph.slSide d' = true := by
    cases hfd : r.graph.slFinal d'
    · exact Or.inl rfl
    · exact Or.inr (hfs hfd)
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hSl, -⟩ := slAt_of_holds D hH hA' hcase
  have hf := slFace_mem hde hu hA'
  set f := r.faces.getD (Section14Record.faceOf r (r.graph.L d')) ([], [], 0)
  obtain ⟨hfm, -⟩ := Record.slFormOf_mem (hFS.2 f hf)
  set ws := r.slProgram d'
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d'
  have hB : Backward ws := (Record.sl_norm_y hI d' shadedKit₀ false).backward
  set rf₀ : Record × BVForm := ({ r with program := ws }, r.slFormOf f.2.2)
  have h0 : r.Extends rf₀.1 := ⟨⟨more, hmore⟩, ⟨[], by simp [rf₀]⟩⟩
  have hF0 : ∀ Rf, Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf r → PF Rf rf₀ := fun Rf _ hF =>
    ⟨(hFS.1 _ hfm).2.1, (hF.maps _ hfm).2⟩
  have hb0 : Banked (fun s b => K.bank s (K.wire b)) r → rf₀.2.Banked (fun s b => K.bank s (K.wire b)) :=
    fun hb => hb _ hfm
  have hfo : ∀ fm ∈ r.forms.filter (fun h => decide (h.node ≠ f.2.2)), fm ∈ r.forms :=
    fun fm h => List.mem_of_mem_filter h
  -- the facts of the box of the leaf
  have nil_of : ∀ (sd : Bool) {t t₀ : RTree} {N : ℕ}, t.NodesBelow ws.length →
      (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t₀.clearStubs.contour) →
      ∀ rf : Record × BVForm, (∃ mm, rf.1.program = ws ++ mm) →
      t₀.clearStubs.contour.reverse = [] → ∀ Rf, (slBoxStep ops scale sd t N rf.1).1.Extends Rf →
        (K.detached t Rf.program N).tgt = [] := by
    intro sd t t₀ N ht hDet rf hrf hc Rf hR
    obtain ⟨mm, hmm⟩ := hrf
    obtain ⟨m₁, hm₁⟩ := hR.program
    refine detached_tgt_nil_of_contour hK hB ht hDet hc ⟨mm ++ [.letter (K.wire N).1 (K.wire N).2] ++ m₁, ?_⟩
    rw [hm₁]; simp [slBoxStep, Record.pushExprs_program, hmm]
  have hop' : shadedLeafOpAt ops test scale r d' = some r' := hop
  have hW : ∀ q < r'.program.length, MagicBlocks.OnWord letters (r'.program.word q) := hon'
  have hws₂ : ∃ mm, (r.slRf₂ ops d').1.program = ws ++ mm := by
    obtain ⟨m₁, h₁⟩ := slRotItems_program_ext ops ((r.slY₀ d').map r.slItemFlag) (r.slRf₀ d')
    obtain ⟨m₂, h₂⟩ := slRotItems_program_ext ops ((r.slA d').map r.slItemFlag)
      (slRotItems ops ((r.slY₀ d').map r.slItemFlag) (r.slRf₀ d'))
    exact ⟨m₁ ++ m₂, by unfold Record.slRf₂; rw [h₂, h₁, List.append_assoc]; rfl⟩
  have hF0' : ∀ rfE : Record × BVForm, ∀ Rf, rfE.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf r →
      PF Rf (r.slRf₀ d') := fun _ Rf _ hH hF => hF0 Rf hH hF
  -- the rotations of the content before the retirement
  have pre₂ : ∀ {Wp : WordProgram}, (∀ q < Wp.length, MagicBlocks.OnWord letters (Wp.word q)) →
      (∃ mm, Wp = (r.slRf₂ ops d').1.program ++ mm) →
      Record.LPGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) (r.slRf₀ d') (r.slRf₂ ops d') := by
    intro Wp hWp hpre
    obtain ⟨mm, hmm⟩ := hpre
    have g2 := lPGrow_slRotItems (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hWp
      ((r.slA d').map r.slItemFlag) (slRotItems ops ((r.slY₀ d').map r.slItemFlag) (r.slRf₀ d')) ⟨mm, hmm⟩
    obtain ⟨m₂, h₂⟩ := slRotItems_program_ext ops ((r.slA d').map r.slItemFlag)
      (slRotItems ops ((r.slY₀ d').map r.slItemFlag) (r.slRf₀ d'))
    have g1 := lPGrow_slRotItems (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hWp
      ((r.slY₀ d').map r.slItemFlag) (r.slRf₀ d') ⟨m₂ ++ mm, by
        rw [hmm]; show (slRotItems ops _ (slRotItems ops _ _)).1.program ++ mm = _
        rw [h₂, List.append_assoc]⟩
    exact g1.trans g2
  by_cases hfin : r.graph.slFinal d' = true
  · obtain ⟨N, N', hN, hN', hp, he, hfr, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop' hfin
    have hside := hfs hfin
    obtain ⟨ht, hbank, -, -, -, -, htgt, -, hdw, hU⟩ := hSl.leaf_box laws hBF hN
    obtain ⟨ht', hbank', -, -, -, -, htgt', -, hdw', hU'⟩ := hSl.hub_box laws hBF hfin hside hN'
    have e₃ := slRetire_program_ext ops scale (r.graph.slSide d') (r.slLeafTree d') (r.slTu₀ d') N (r.slStubs d')
      (r.slV d') (r.slNX d') (some (r.slCfine d')) (r.slRf₂ ops d')
    have e₄ := slRetire_program_ext ops scale (!r.graph.slSide d') (r.slHubTree d') (r.slTh₀ d') N' (r.slStubs d')
      (r.slTh₀ d').contour 0 none (r.slRf₃ ops scale d' N)
    have hws₃ : ∃ mm, (r.slRf₃ ops scale d' N).1.program = ws ++ mm := by
      obtain ⟨a, ha⟩ := hws₂; obtain ⟨b, hb⟩ := e₃
      exact ⟨a ++ b, by unfold Record.slRf₃; rw [hb, ha, List.append_assoc]⟩
    have g4 := lPGrow_slRetire (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hW scale
      (!r.graph.slSide d') (r.slHubTree d') (r.slTh₀ d') N' (r.slStubs d') (r.slTh₀ d').contour 0 none
      (r.slRf₃ ops scale d' N) (fun _ => hbank') hU' (nil_of (!r.graph.slSide d') ht' (htgt'.trans hdw') _ hws₃)
      ⟨[], by rw [hp]; simp [Record.slRf₄F]⟩
    have g3 := lPGrow_slRetire (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hW scale
      (r.graph.slSide d') (r.slLeafTree d') (r.slTu₀ d') N (r.slStubs d') (r.slV d') (r.slNX d')
      (some (r.slCfine d')) (r.slRf₂ ops d') (fun _ => hbank) hU (nil_of (r.graph.slSide d') ht (htgt.trans hdw) _ hws₂)
      (by obtain ⟨b, hb⟩ := e₄; exact ⟨b, by rw [hp]; unfold Record.slRf₄F; rw [hb]; rfl⟩)
    have g12 := pre₂ hW (by
      obtain ⟨a, ha⟩ := e₃; obtain ⟨b, hb⟩ := e₄
      exact ⟨a ++ b, by rw [hp]; unfold Record.slRf₄F; rw [hb]; unfold Record.slRf₃; rw [ha, List.append_assoc]⟩)
    exact ⟨_, dGrow_of_lPGrow h0 rfl (g12.trans (g3.trans g4)) (hF0' _) hb0 hfo, he, hp, hfr⟩
  · have hnf : r.graph.slFinal d' = false := by simpa using hfin
    obtain ⟨N, hN, hp, he, hfr, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop' hnf
    obtain ⟨ht, hbank, -, -, -, -, htgt, -, hdw, hU⟩ := hSl.leaf_box laws hBF hN
    have g5 := lPGrow_slStubCloses (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
      (bank := fun s b => K.bank s (K.wire b)) (r.slStubsH d') (r.slReading₀ d') (r.slRf₄ ops scale d' N)
    obtain ⟨m₅, h₅⟩ := g5.ext.program
    have h₅' : (r.slCl ops scale d' N).1.program = (r.slRf₄ ops scale d' N).1.program ++ m₅ := h₅
    obtain ⟨m₄, h₄⟩ := slRotItems_program_ext ops ((r.slSegR d').map r.slItemFlag) (r.slRf₃ ops scale d' N)
    have e₃ := slRetire_program_ext ops scale (r.graph.slSide d') (r.slLeafTree d') (r.slTu₀ d') N (r.slStubs d')
      (r.slV d') (r.slNX d') (some (r.slCfine d')) (r.slRf₂ ops d')
    have g4 := lPGrow_slRotItems (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hW
      ((r.slSegR d').map r.slItemFlag) (r.slRf₃ ops scale d' N) ⟨m₅, by rw [hp]; exact h₅'⟩
    have g3 := lPGrow_slRetire (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hW scale
      (r.graph.slSide d') (r.slLeafTree d') (r.slTu₀ d') N (r.slStubs d') (r.slV d') (r.slNX d')
      (some (r.slCfine d')) (r.slRf₂ ops d') (fun _ => hbank) hU (nil_of (r.graph.slSide d') ht (htgt.trans hdw) _ hws₂)
      ⟨m₄ ++ m₅, by rw [hp, h₅']; unfold Record.slRf₄; rw [h₄, List.append_assoc]; rfl⟩
    have g12 := pre₂ hW (by
      obtain ⟨a, ha⟩ := e₃
      exact ⟨a ++ m₄ ++ m₅, by
        rw [hp, h₅']; unfold Record.slRf₄; rw [h₄]; unfold Record.slRf₃; rw [ha]; simp⟩)
    exact ⟨_, dGrow_of_lPGrow (rfE := ((r.slCl ops scale d' N).1, (r.slCl ops scale d' N).2.1)) h0 rfl
      (g12.trans ((g3.trans g4).trans g5)) (hF0' _) hb0 hfo, he, hp, hfr⟩

end Move

end SymPlGH.Paper.Section14Composite
