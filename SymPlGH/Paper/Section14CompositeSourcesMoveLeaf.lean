module

public import SymPlGH.Paper.Section14CompositeSourcesPairs
public import SymPlGH.Paper.Section14CompositeSourcesMoveShaded
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDart
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeStart
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The sources at the shaded doubled leaf (Lemma 14.9(b) with Lemma 14.22; Section 14.10, Lemma 14.43)

The shaded doubled leaf retires a closed tree into the content of the face `W` across the leaf (`slRetire`): the box
of the tree, on the base vector of one displacement wire (`slBoxStep`), or the number `1` (`slUnitBox`); the box
regrouped along the entries of the contour (`slRegroup`), whose identities are loose and whose two composites have the
sources of the map and the node of the box; the cups of the removed crossings; the juxtaposition with the content
(`slJuxtStep`, the critical nodes of the gathering map); rotations and closings. So every step grows the node with its
form (`pGrow_slRetire`), and the shaded doubled leaf checks the sources (`shadedLeaf_moveSpecSrc`). The form of the
content of `W` is a stored form, since `W` is a face of the record (`slFace_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slNearNode_extends (ws : WordProgram) (p : ℕ) (inv : Bool) : ∃ more, (slNearNode ws p inv).2 = ws ++ more := by
  unfold slNearNode; split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

theorem slRegroupNodes_extends : ∀ (ws : WordProgram) (l : List (ℕ × Bool)),
    ∃ more, (slRegroupNodes ws l).2 = ws ++ more
  | ws, [] => ⟨[], by simp [slRegroupNodes]⟩
  | ws, x :: xs => by
      obtain ⟨m, hm⟩ := slNearNode_extends ws x.1 x.2
      obtain ⟨m', hm'⟩ := slRegroupNodes_extends (slNearNode ws x.1 x.2).2 xs
      exact ⟨m ++ m', by simp only [slRegroupNodes]; rw [hm', hm, List.append_assoc]⟩

/-! ## Rotations, closings and cups -/

section Rot

variable (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

theorem pGrow_slRotItem (x : ℕ × Bool) (rf : Record × BVForm) : PGrow K rf (slRotItem ops x rf) :=
  (pGrow_program rf _ (slNearNode_extends _ _ _)).trans (pGrow_rotStep ops hrot _ _ _)

theorem pGrow_slRotItems : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), PGrow K rf (slRotItems ops l rf)
  | [], rf => PGrow.refl rf
  | x :: xs, rf => (pGrow_slRotItem ops hrot x rf).trans (pGrow_slRotItems xs _)

end Rot

theorem pGrow_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    PGrow K rf (slCloseItems i₀ l rf)
  | [], rf => PGrow.refl rf
  | x :: xs, rf => ((pGrow_program rf _ (slNearNode_extends _ _ _)).trans (pGrow_closeStep _ _ _)).trans
      (pGrow_slCloseItems i₀ xs _)

theorem pGrow_slStubCloses : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    PGrow K rf ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1)
  | [], _, rf => PGrow.refl rf
  | (key, p, inv) :: rest, its, rf => by
      rw [slStubCloses]
      exact ((pGrow_program (K := K) rf _ (slNearNode_extends rf.1.program p inv)).trans
        (pGrow_closeStep _ _ _)).trans (pGrow_slStubCloses rest _ _)

theorem pGrow_slCupChain (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    PGrow K rf (slCupChain ws l rf)
  | [], rf => PGrow.refl rf
  | (_, _, _, _) :: rest, rf => ((pGrow_program rf _ (slNearNode_extends _ _ _)).trans
      (pGrow_cupAtStep _ _ _)).trans (pGrow_slCupChain ws rest _)

/-! ## The identities of a regrouping -/

/-- **The identities of a regrouping are loose**, read where they are written. -/
theorem slIdents_loose {Rf : Record} : ∀ (l : List ℕ) (g : ℕ),
    (∀ i (hi : i < (slIdents g l).length), Rf.exprs[g + i]? = some (slIdents g l)[i]) →
    ∀ i, i < (slIdents g l).length → Record.Loose Rf (g + i)
  | [], _, _, i, hi => by simp [slIdents] at hi
  | [q], g, h, i, hi => by
      simp only [slIdents, List.length_singleton] at hi
      have := h 0 (by simp [slIdents])
      obtain rfl : i = 0 := by omega
      exact .ident (p := q) (by simpa [slIdents] using this)
  | q :: q' :: qs, g, h, i, hi => by
      set S := slIdents (g + 1) (q' :: qs)
      have hL : slIdents g (q :: q' :: qs) = ENode.ident q :: (S ++ [.mtensor g (g + S.length)]) := rfl
      have h0 : Rf.exprs[g]? = some (.ident q) := by
        have := h 0 (by rw [hL]; simp); simpa [hL] using this
      have hS : ∀ i (hi : i < S.length), Rf.exprs[g + 1 + i]? = some S[i] := by
        intro i hi
        have := h (i + 1) (by rw [hL]; simp; omega)
        rw [show g + (i + 1) = g + 1 + i by omega] at this
        simpa [hL, List.getElem_append_left hi] using this
      rw [hL] at hi
      have hi' : i ≤ S.length + 1 := by simp at hi; omega
      rcases Nat.lt_or_ge i 1 with h1 | h1
      · obtain rfl : i = 0 := by omega
        exact .ident h0
      rcases Nat.lt_or_ge (i - 1) S.length with h2 | h2
      · have := slIdents_loose (q' :: qs) (g + 1) hS (i - 1) h2
        rwa [show g + 1 + (i - 1) = g + i by omega] at this
      · obtain rfl : i = S.length + 1 := by omega
        have := h (S.length + 1) (by rw [hL]; simp)
        simp only [hL, List.getElem_cons_succ, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at this
        exact .left this (by simpa using Record.Loose.ident h0)

theorem getElem_append3_left {α : Type} (A B C : List α) {i : ℕ} (hi : i < A.length) :
    (A ++ B ++ C)[i]'(by simp; omega) = A[i] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]

theorem getElem_append3_mid {α : Type} (A B C : List α) {i : ℕ} (hi : i < B.length) :
    (A ++ B ++ C)[A.length + i]'(by simp; omega) = B[i] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem getElem_append3_right {α : Type} (A B C : List α) {i : ℕ} (hi : i < C.length) :
    (A ++ B ++ C)[A.length + B.length + i]'(by simp; omega) = C[i] := by
  rw [List.getElem_append_right (by simp)]
  simp

/-- **The regrouping of a box grows the pair.** -/
theorem pGrow_slRegroup (cs : List (ℕ × Bool)) (rf : Record × BVForm) : PGrow K rf (slRegroup cs rf) := by
  unfold slRegroup
  split
  · exact PGrow.refl rf
  dsimp only
  obtain ⟨more, hm⟩ := slRegroupNodes_extends rf.1.program cs
  set nq := slRegroupNodes rf.1.program cs
  set r₁ : Record := { rf.1 with program := nq.2 }
  set g := r₁.exprs.length
  set A := slIdents g nq.1
  set B := slIdents (g + A.length) nq.1
  set C : List ENode := [.mcomp rf.2.map (g + A.length - 1), .mcomp rf.2.node (g + A.length + B.length - 1)]
  have hn : (r₁.pushExprs (A ++ B ++ C)).exprs = rf.1.exprs ++ (A ++ B ++ C) := Record.pushExprs_exprs _ _
  have hg : g = rf.1.exprs.length := rfl
  refine ⟨⟨⟨more, by simp only [Record.pushExprs_program, r₁]; exact hm⟩, ⟨_, hn⟩⟩, fun Rf hR _ hF => ?_⟩
  have hat : ∀ i (hi : i < (A ++ B ++ C).length), Rf.exprs[g + i]? = some (A ++ B ++ C)[i] :=
    fun i hi => at_new hn hR hi
  have hI₁ : ∀ i (hi : i < A.length), Rf.exprs[g + i]? = some A[i] := by
    intro i hi
    rw [hat i (by simp; omega), getElem_append3_left A B C hi]
  have hI₂ : ∀ i (hi : i < B.length), Rf.exprs[g + A.length + i]? = some B[i] := by
    intro i hi
    rw [Nat.add_assoc, hat (A.length + i) (by simp; omega), getElem_append3_mid A B C hi]
  have hl₁ := slIdents_loose nq.1 g hI₁
  have hl₂ := slIdents_loose nq.1 (g + A.length) hI₂
  have aM : Rf.exprs[g + A.length + B.length]? = some (.mcomp rf.2.map (g + A.length - 1)) := by
    rw [show g + A.length + B.length = g + (A.length + B.length + 0) by omega,
      hat _ (by simp [C]), getElem_append3_right A B C (by simp [C])]
    rfl
  have aN : Rf.exprs[g + A.length + B.length + 1]? =
      some (.mcomp rf.2.node (g + A.length + B.length - 1)) := by
    rw [show g + A.length + B.length + 1 = g + (A.length + B.length + 1) by omega,
      hat _ (by simp [C]; omega), getElem_append3_right A B C (by simp [C])]
    rfl
  have hM : Record.MapW K Rf 2 (g + A.length + B.length) := mapW_mcomp hF.1 aM
  have hN : Record.MapW K Rf 0 (g + A.length + B.length + 1) := mapW_mcomp hF.2 aN
  refine ⟨⟨hM, hN⟩, fun j hj1 hj2 e he hce => ?_⟩
  rw [hn] at hj2
  simp only [List.length_append, C, List.length_cons, List.length_nil] at hj2
  rw [← hg] at hj1
  rcases Nat.lt_or_ge (j - g) A.length with h1 | h1
  · have := hl₁ (j - g) h1; rw [show g + (j - g) = j by omega] at this; exact Or.inl this
  rcases Nat.lt_or_ge (j - g - A.length) B.length with h2 | h2
  · have := hl₂ (j - g - A.length) h2
    rw [show g + A.length + (j - g - A.length) = j by omega] at this; exact Or.inl this
  have : j = g + A.length + B.length ∨ j = g + A.length + B.length + 1 := by omega
  rcases this with rfl | rfl
  · exact (hM.mono (by omega)).srcOK
  · exact (hN.mono (by omega)).srcOK

/-! ## The boxes -/

/-- **The box of a closed tree** on the base vector of one displacement wire. -/
theorem bGrow_slBoxStep (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) (scale : ℕ → ℕ) (s : Bool)
    (t : RTree) (N : ℕ) (r : Record) : BGrow K r (slBoxStep ops scale s t N r) := by
  unfold slBoxStep
  dsimp only
  set n := r.exprs.length
  set L : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n]
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] }
  have hn : (r₁.pushExprs L).exprs = r.exprs ++ L := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[.letter (K.wire N).1 (K.wire N).2], by simp [Record.pushExprs_program, r₁]⟩, ⟨_, hn⟩⟩, fun Rf hR _ => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp [L])
  have a1 := at_new hn hR (i := 1) (by simp [L])
  have a2 := at_new hn hR (i := 2) (by simp [L])
  have a3 := at_new hn hR (i := 3) (by simp [L])
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3
  have h0 : Record.MapW K Rf 0 n := (mapW_fixed a0 (fun p hp => by cases hp))
  have h2 : Record.MapW K Rf 1 (n + 2) := mapW_scalar (mapW_detached a1 hdet) a2
  have h3 : Record.MapW K Rf 0 (n + 3) := mapW_apply h0 a3
  refine ⟨⟨h2.mono (by omega), h3⟩, fun j hj1 hj2 e he hce => ?_⟩
  rw [hn] at hj2
  simp only [List.length_append, L, List.length_cons, List.length_nil] at hj2
  have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact (h0.mono (by omega)).srcOK
  · exact ((mapW_detached a1 hdet).mono (by omega)).srcOK
  · exact (h2.mono (by omega)).srcOK
  · exact (h3.mono (by omega)).srcOK

/-- **The box of a closed tree with no legs**: the number `1`. -/
theorem bGrow_slUnitBox (r : Record) : BGrow K r (slUnitBox ops r) := by
  unfold slUnitBox
  dsimp only
  set n := r.exprs.length
  set L : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)]
  have hn : (r.pushExprs L).exprs = r.exprs ++ L := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun Rf hR _ => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp [L])
  have a1 := at_new hn hR (i := 1) (by simp [L])
  have a2 := at_new hn hR (i := 2) (by simp [L])
  have a3 := at_new hn hR (i := 3) (by simp [L])
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3
  have h0 : Record.MapW K Rf 0 n := mapW_fixed a0 (fun p hp => by cases hp)
  have h2 : Record.MapW K Rf 0 (n + 2) := mapW_fixed a2 (fun p hp => by cases hp)
  refine ⟨⟨(mapW_scalar h0 a1).mono (by omega), mapW_scalar h2 a3⟩, critOK_of_none hn hR fun e he => ?_⟩
  simp only [L, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [ENode.Critical]

theorem bGrow_slBoxOf (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) (scale : ℕ → ℕ) (s : Bool)
    (t : RTree) (N : ℕ) (r : Record) : BGrow K r (slBoxOf ops scale s t N r) := by
  unfold slBoxOf
  split
  · exact bGrow_slUnitBox ops r
  · exact bGrow_slBoxStep ops hdet scale s t N r

/-! ## The juxtaposition with the content -/

/-- **The juxtaposition of a node with its form and a box** writes the gathering map and the critical nodes of
`juxtNodes`, with the sources of the two forms. -/
theorem slJuxtStep_srcGrow (f₂ : BVForm) (rf : Record × BVForm) :
    rf.1.Extends (slJuxtStep ops f₂ rf).1 ∧ ∀ Rf, (slJuxtStep ops f₂ rf).1.Extends Rf → FormW K Rf rf.2 →
      FormW K Rf f₂ → FormW K Rf (slJuxtStep ops f₂ rf).2 ∧ CritOK K Rf rf.1 (slJuxtStep ops f₂ rf).1 := by
  unfold slJuxtStep
  dsimp only
  set f₁ := rf.2
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := slOptWires R L
  set tgt := slOptWires f₁.right f₁.left ++ slOptWires f₂.right f₂.left
  set n₀ := rf.1.program.length
  set g := rf.1.exprs.length
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left) with hnew
  set r₁ : Record := { rf.1 with program := rf.1.program ++ slWireNodes K (src ++ tgt) }
  have hn : (r₁.pushExprs new).exprs = rf.1.exprs ++ new := Record.pushExprs_exprs _ _
  have hp : (r₁.pushExprs new).program = rf.1.program ++ slWireNodes K (src ++ tgt) := by
    simp [r₁, Record.pushExprs_program]
  refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun Rf hR hF₁ hF₂ => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp [new, juxtNodes])
  have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
  have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
  have a3 := at_new hn hR (i := 3) (by simp [new, juxtNodes])
  have a4 := at_new hn hR (i := 4) (by simp [new, juxtNodes])
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.add_zero] at a0 a1 a2 a3 a4
  have hwn : WireNodes K Rf.program ((List.range src.length).map (n₀ + ·)) := by
    intro p hp'
    simp only [List.mem_map, List.mem_range] at hp'
    obtain ⟨i, hi, rfl⟩ := hp'
    refine ⟨(src ++ tgt)[i]'(by simp; omega), ?_⟩
    have hlt : n₀ + i < (rf.1.program ++ slWireNodes K (src ++ tgt)).length := by
      simp [slWireNodes, n₀]; omega
    rw [extends_word hR (by rw [hp]; exact hlt), hp]
    exact word_sbWireNodes K (src ++ tgt) rf.1.program i (by simp; omega)
  have hG : Record.MapW K Rf 2 g := by
    have := mapW_fixedMap a0 hwn
    simp only [List.length_map, List.length_range] at this
    exact this.mono (sbOptWires_length R L)
  have hT : Record.MapW K Rf 4 (g + 1) := mapW_mtensor hF₁.1 hF₂.1 a1
  have hC : Record.MapW K Rf 2 (g + 2) := mapW_mcomp hG a2
  have hS : Record.MapW K Rf 2 (g + 3) := mapW_scalar hC a3
  have hJ : Record.MapW K Rf 0 (g + 4) := mapW_juxt hF₁.2 hF₂.2 a4
  refine ⟨⟨hS, hJ⟩, fun j hj1 hj2 e he _ => ?_⟩
  rw [hn] at hj2
  simp only [List.length_append, new, juxtNodes, List.length_cons, List.length_nil] at hj2
  have : j = g ∨ j = g + 1 ∨ j = g + 2 ∨ j = g + 3 ∨ j = g + 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (hG.mono (by omega)).srcOK
  · exact hT.srcOK
  · exact (hC.mono (by omega)).srcOK
  · exact (hS.mono (by omega)).srcOK
  · exact (hJ.mono (by omega)).srcOK

/-! ## The retirement of a closed tree -/

theorem pGrow_slRegroupOut (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), PGrow K rf (slRegroupOut V cf rf)
  | none, rf => PGrow.refl rf
  | some _, rf => pGrow_slRegroup _ rf

/-- **The retirement of a closed tree into a content grows the content with its form.** -/
theorem pGrow_slRetire (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) : PGrow K rf (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  unfold slRetire
  dsimp only
  set ws := rf.1.program
  set rb := slBoxOf ops scale s t N rf.1
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg
  set rbo := slRegroupOut V cf rbc
  set nV := slRegroupNodes rbo.1.program V
  set V' := nV.1.map fun q => (q, true)
  set rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)
  set rr := slRotItems ops V' rj
  have hB : BGrow K rf.1 rbo := (((bGrow_slBoxOf ops hdet scale s t N rf.1).then
    (pGrow_slRegroup _ _)).then (pGrow_slCupChain _ _ _)).then
    (pGrow_slRegroupOut _ _ _)
  obtain ⟨mV, hmV⟩ := slRegroupNodes_extends rbo.1.program V
  have hV : rbo.1.Extends { rbo.1 with program := nV.2 } := ⟨⟨mV, hmV⟩, ⟨[], by simp⟩⟩
  obtain ⟨hJe, hJ⟩ := slJuxtStep_srcGrow ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)
  have hRest : PGrow K rj (slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr) :=
    (pGrow_slRotItems ops hrot V' rj).trans (pGrow_slCloseItems _ _ rr)
  have e₀ : rf.1.Extends rj.1 := extends_trans (extends_trans hB.ext hV) hJe
  refine ⟨extends_trans e₀ hRest.ext, fun Rf hR hrot' hF => ?_⟩
  have hRj : rj.1.Extends Rf := extends_trans hRest.ext hR
  have hl := hRest.ext.length_le
  have hlj : rbo.1.exprs.length ≤ rj.1.exprs.length := hJe.length_le
  obtain ⟨hFb, hcb⟩ := hB.step Rf (extends_trans (extends_trans hV hJe) hRj)
    (fun i hi => hrot' i (by omega))
  obtain ⟨hFj, hcj⟩ := hJ Rf hRj hF hFb
  obtain ⟨hFr, hcr⟩ := hRest.step Rf hR hrot' hFj
  refine ⟨hFr, critOK_trans (s' := rj.1) (by omega) ?_ hcr⟩
  refine critOK_trans (s' := rbo.1) (by have := hV.length_le; omega) hcb ?_
  intro j hj1 hj2 e he hce
  exact hcj j (by simpa using hj1) hj2 e he hce

end SymPlGH.Paper.Section14Composite
