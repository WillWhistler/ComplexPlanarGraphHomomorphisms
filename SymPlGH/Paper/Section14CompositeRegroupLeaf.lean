module

public import SymPlGH.Paper.Section14CompositeRegroupChecks
public import SymPlGH.Paper.Section14CompositeSourcesMoveLeaf
public import SymPlGH.Paper.Section14RecordMoveSizeShadedLeafSteps

/-!
# The regroupings of the shaded doubled leaf keep their discs (Section 14.10, Lemma 14.43, 'A cup in a front')

In every final record that extends the record after the steps of the retirement of a closed tree (proof of
Lemma 14.23): the regrouping of the box (`slRegroup` after `slBoxStep`) keeps the discs of the map and of the box, with
their cuts open (`slRegroup_box_open`); the cups of the removed crossings (`slCupChain`) keep the cuts open
(`openPair_slCupChain`); and the second regrouping (`slRegroupOut`) keeps the discs (`slRegroup_open_kept`). The new
composites of a regrouping are the only nodes of these steps that are not checked by their shapes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The hypotheses of a final record under which a regrouping keeps a disc: the hypotheses of the values, no colour
among the letters of the items, split readout leaves, and covered by the catalogue. -/
def Record.GuardHyps (Rf : Record) : Prop :=
  ValueHyps Cat dimE K wk m leg Rf ∧ NoColourLegs Cat K Rf ∧ Record.DetachedShapes Rf ∧ Rf.Covered Cat K

/-- **A node with a disc whose cuts are open.** -/
def Record.OpenAt (Rf : Record) (a : ℕ) : Prop :=
  ∃ Δ, (Record.partsAt Cat leg K Rf a).disc = some Δ ∧
    ∃ S T, Rf.exprLegs K a = some (S, T) ∧ CutsOpen Cat Rf.program (Record.gapOff Cat K Rf) Δ T

/-- **A node whose parts are those of a disc.** -/
def Record.Kept (Rf : Record) (j : ℕ) : Prop := ∃ Δ, Record.partsAt Cat leg K Rf j = discParts Δ

/-- **The map and the node of a form have discs with open cuts**, in every final record that extends the record. -/
def OpenPair (rf : Record × BVForm) : Prop :=
  rf.2.map < rf.1.exprs.length ∧ rf.2.node < rf.1.exprs.length ∧
    ∀ Rf, rf.1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
      Record.OpenAt Cat K leg Rf rf.2.map ∧ Record.OpenAt Cat K leg Rf rf.2.node

variable {Cat dimE K wk m leg}

/-! ## The layout of a regrouping -/

/-- **The nodes of a regrouping**: two chains of identities, then the composites of the map and of the node with
their roots. -/
theorem slRegroup_layout {cs : List (ℕ × Bool)} (hcs : cs ≠ []) (rf : Record × BVForm) :
    rf.1.Extends (slRegroup cs rf).1 ∧ ∃ (qs : List ℕ) (g nA nB : ℕ), g = rf.1.exprs.length ∧
      nA = (slIdents g qs).length ∧ nB = (slIdents (g + nA) qs).length ∧ 0 < nA ∧ 0 < nB ∧
      (slRegroup cs rf).2.map = g + nA + nB ∧ (slRegroup cs rf).2.node = g + nA + nB + 1 ∧
      (slRegroup cs rf).1.exprs.length = g + nA + nB + 2 ∧
      (∀ j, g ≤ j → j < g + nA + nB → ∀ Rf, (slRegroup cs rf).1.Extends Rf → ∀ e, Rf.exprs[j]? = some e →
        (∃ q, e = .ident q) ∨ (∃ a b, e = .mtensor a b)) ∧
      ∀ Rf, (slRegroup cs rf).1.Extends Rf → IdentsAt Rf g qs ∧ IdentsAt Rf (g + nA) qs ∧
        Rf.exprs[g + nA + nB]? = some (.mcomp rf.2.map (g + nA - 1)) ∧
        Rf.exprs[g + nA + nB + 1]? = some (.mcomp rf.2.node (g + nA + nB - 1)) := by
  unfold slRegroup
  rw [if_neg hcs]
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
  have hx : rf.1.Extends (r₁.pushExprs (A ++ B ++ C)) :=
    ⟨⟨more, by simp only [Record.pushExprs_program, r₁]; exact hm⟩, ⟨_, hn⟩⟩
  have hne : nq.1 ≠ [] := by
    intro h0
    have := slRegroupNodes_length_size rf.1.program cs
    rw [h0] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  have hA : 0 < A.length := slIdents_length_pos_rg g _ hne
  have hB : 0 < B.length := slIdents_length_pos_rg _ _ hne
  have at_all : ∀ Rf, (r₁.pushExprs (A ++ B ++ C)).Extends Rf →
      ∀ i (hi : i < (A ++ B ++ C).length), Rf.exprs[g + i]? = some (A ++ B ++ C)[i] :=
    fun Rf hR i hi => at_new hn hR hi
  refine ⟨hx, nq.1, g, A.length, B.length, rfl, rfl, rfl, hA, hB, rfl, rfl, ?_, ?_, fun Rf hR => ?_⟩
  · rw [hn]; simp [C, hg]; omega
  · intro j hj1 hj2 Rf hR e he
    have := at_all Rf hR (j - g) (by simp only [List.length_append]; omega)
    rw [show g + (j - g) = j by omega, he, Option.some.injEq] at this
    rw [this]
    rcases Nat.lt_or_ge (j - g) A.length with h1 | h1
    · rw [getElem_append3_left A B C h1]
      exact slIdents_kinds _ _ _ (List.getElem_mem _)
    · have h2 : j - g - A.length < B.length := by omega
      have e2 : (A ++ B ++ C)[j - g]'(by simp only [List.length_append]; omega) = B[j - g - A.length] := by
        have := getElem_append3_mid A B C h2
        simp only [show A.length + (j - g - A.length) = j - g by omega] at this
        exact this
      rw [e2]
      exact slIdents_kinds _ _ _ (List.getElem_mem _)
  · refine ⟨⟨hne, fun i hi => ?_⟩, ⟨hne, fun i hi => ?_⟩, ?_, ?_⟩
    · have hi' : i < A.length := hi
      rw [at_all Rf hR i (by simp only [List.length_append]; omega), getElem_append3_left A B C hi']
    · have hi' : i < B.length := hi
      rw [Nat.add_assoc, at_all Rf hR (A.length + i) (by simp only [List.length_append]; omega),
        getElem_append3_mid A B C hi']
    · rw [show g + A.length + B.length = g + (A.length + B.length + 0) by omega,
        at_all Rf hR _ (by simp [C]), getElem_append3_right A B C (by simp [C])]
      rfl
    · rw [show g + A.length + B.length + 1 = g + (A.length + B.length + 1) by omega,
        at_all Rf hR _ (by simp [C]; omega), getElem_append3_right A B C (by simp [C])]
      rfl

/-! ## The regrouping of the box -/

section Box

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The nodes of the box of a closed tree**: the base vector, the map `φ_ψ`, its fixed scalar and the map applied to
the base vector. -/
theorem slBoxStep_layout (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    r.Extends (slBoxStep ops scale s t N r).1 ∧
      (slBoxStep ops scale s t N r).2.map = r.exprs.length + 2 ∧
      (slBoxStep ops scale s t N r).2.node = r.exprs.length + 3 ∧
      (slBoxStep ops scale s t N r).1.exprs.length = r.exprs.length + 4 ∧
      ∀ Rf, (slBoxStep ops scale s t N r).1.Extends Rf →
        Rf.exprs[r.exprs.length]? = some (.fixed (ops.baseTag N) [] [r.program.length]) ∧
        Rf.exprs[r.exprs.length + 1]? = some (.detached t N) ∧
        Rf.exprs[r.exprs.length + 2]? = some (.scalar (scale N) (r.exprs.length + 1)) ∧
        Rf.exprs[r.exprs.length + 3]? = some (.apply (r.exprs.length + 2) r.exprs.length) := by
  unfold slBoxStep
  dsimp only
  set n := r.exprs.length
  set L : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n]
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] }
  have hn : (r₁.pushExprs L).exprs = r.exprs ++ L := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[.letter (K.wire N).1 (K.wire N).2], by simp [Record.pushExprs_program, r₁]⟩, ⟨_, hn⟩⟩, rfl, rfl,
    by rw [hn]; simp [L, n], fun Rf hR => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp [L])
  have a1 := at_new hn hR (i := 1) (by simp [L])
  have a2 := at_new hn hR (i := 2) (by simp [L])
  have a3 := at_new hn hR (i := 3) (by simp [L])
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3
  exact ⟨a0, a1, a2, a3⟩

/-- **The regrouping of the box keeps the discs of the map and of the box, with their cuts open**, when the detached
tree has its disc and the base vector a local tensor with a part in its port. -/
theorem slRegroup_box_open (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) {cs : List (ℕ × Bool)}
    (hcs : cs ≠ [])
    (hpre : ∀ Rf, (slBoxStep ops scale s t N r).1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
      (Record.partsAt Cat leg K Rf (r.exprs.length + 1)).disc.isSome ∧
        ∃ l, (Record.partsAt Cat leg K Rf r.exprs.length).port = some l ∧ 0 < l.atoms) :
    OpenPair Cat dimE K wk m leg (slRegroup cs (slBoxStep ops scale s t N r)) ∧
      ∀ Rf, (slRegroup cs (slBoxStep ops scale s t N r)).1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
        Record.Kept Cat K leg Rf (slRegroup cs (slBoxStep ops scale s t N r)).2.map ∧
          Record.Kept Cat K leg Rf (slRegroup cs (slBoxStep ops scale s t N r)).2.node := by
  set rb := slBoxStep ops scale s t N r with hrb
  obtain ⟨hxb, hmap, hnode, hlenb, hatb⟩ := slBoxStep_layout ops scale s t N r
  obtain ⟨hx, qs, g, nA, nB, hg, hnA, hnB, hA, hB, hmap', hnode', hlen, -, hat⟩ := slRegroup_layout hcs rb
  rw [← hrb] at hxb hmap hnode hlenb hatb
  set n := r.exprs.length
  have key : ∀ Rf, (slRegroup cs rb).1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
      (Record.Kept Cat K leg Rf (g + nA + nB) ∧ Record.OpenAt Cat K leg Rf (g + nA + nB)) ∧
        (Record.Kept Cat K leg Rf (g + nA + nB + 1) ∧ Record.OpenAt Cat K leg Rf (g + nA + nB + 1)) := by
    intro Rf hR ⟨H, hnc, hsh, hcov⟩
    obtain ⟨i1, i2, aM, aN⟩ := hat Rf hR
    obtain ⟨b0, b1, b2, b3⟩ := hatb Rf (extends_trans hx hR)
    obtain ⟨hd, l, hl, hpos⟩ := hpre Rf (extends_trans hx hR) ⟨H, hnc, hsh, hcov⟩
    obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp hd
    have hgb : n + 4 = g := by rw [hg, hlenb]
    have hlen' : g + nA + nB + 1 < Rf.exprs.length := by
      have := lt_of_getElem?_some aN; omega
    rw [hmap] at aM
    rw [hnode] at aN
    obtain ⟨hM, oM⟩ := regroup_map_open (leg := leg) H hnc hsh (d := n + 1) (a := n + 2) (c := scale N) (t := t)
      (w := N) (e := g + nA + nB) (g := g) (qs := qs) (by omega)
      (by rw [← hnA]; exact getElem_of_getElem?_some aM) (by omega) (by rw [← hnA]; omega) (by omega)
      (getElem_of_getElem?_some b2) (getElem_of_getElem?_some b1) hΔ i1
    obtain ⟨hN, oN⟩ := regroup_box_open (leg := leg) H hnc hsh (d := n + 1) (mm := n + 2) (z := n) (a := n + 3)
      (c := scale N) (t := t) (w := N) (e := g + nA + nB + 1) (g := g + nA) (qs := qs)
      (by omega) (by rw [← hnB]; exact getElem_of_getElem?_some aN) (by omega) (by rw [← hnB]; omega) (by omega)
      (by omega) (by omega) (getElem_of_getElem?_some b3) (getElem_of_getElem?_some b2)
      (getElem_of_getElem?_some b1) hΔ hl hpos i2
    exact ⟨⟨⟨_, hM⟩, Δ, by rw [hM]; rfl, oM⟩, ⟨⟨_, hN⟩, _, by rw [hN]; rfl, oN⟩⟩
  refine ⟨⟨by rw [hmap', hlen]; omega, by rw [hnode', hlen]; omega, fun Rf hR hH => ?_⟩, fun Rf hR hH => ?_⟩
  · rw [hmap', hnode']
    exact ⟨(key Rf hR hH).1.2, (key Rf hR hH).2.2⟩
  · rw [hmap', hnode']
    exact ⟨(key Rf hR hH).1.1, (key Rf hR hH).2.1⟩

end Box

/-! ## The cups and the second regrouping -/

theorem openPair_program (rf : Record × BVForm) (ws : WordProgram) (hws : ∃ more, ws = rf.1.program ++ more)
    (hk : OpenPair Cat dimE K wk m leg rf) : OpenPair Cat dimE K wk m leg ({ rf.1 with program := ws }, rf.2) := by
  obtain ⟨more, hm⟩ := hws
  refine ⟨hk.1, hk.2.1, fun Rf hR => ?_⟩
  exact hk.2.2 Rf (extends_trans ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩ hR)

/-- **Placing a cup keeps the cuts of the map and of the node open.** -/
theorem openPair_cupAtStep (k p : ℕ) (rf : Record × BVForm) (hk : OpenPair Cat dimE K wk m leg rf) :
    OpenPair Cat dimE K wk m leg (cupAtStep k p rf) := by
  have hn : (cupAtStep k p rf).1.exprs = rf.1.exprs ++ [.placeCup p rf.2.map k, .placeCup p rf.2.node k] :=
    Record.pushExprs_exprs _ _
  have hx : rf.1.Extends (cupAtStep k p rf).1 := ⟨⟨[], by simp [cupAtStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  refine ⟨by simp only [cupAtStep, closeForm, Record.pushExprs_length, cupNodes, List.length_cons, List.length_nil]; omega,
    by simp only [cupAtStep, closeForm, Record.pushExprs_length, cupNodes, List.length_cons, List.length_nil]; omega,
    fun Rf hR hH => ?_⟩
  obtain ⟨H, hnc, hsh, hcov⟩ := hH
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
  obtain ⟨⟨Δm, hΔm, Sm, Tm, hlm, hcm⟩, ⟨Δn, hΔn, Sn, Tn, hln, hcn⟩⟩ := hk.2.2 Rf (extends_trans hx hR) ⟨H, hnc, hsh, hcov⟩
  have hm' := hk.1
  have hn' := hk.2.1
  have j0 := lt_of_getElem?_some a0
  have j1 := lt_of_getElem?_some a1
  obtain ⟨S0, T0, hl0, -, -, -⟩ := H.typed _ j0
  obtain ⟨S1, T1, hl1, -, -, -⟩ := H.typed _ j1
  obtain ⟨Δ0, h0, c0⟩ := cutsOpen_placeCup leg H hnc j0 (getElem_of_getElem?_some a0) (by omega) hlm hl0 hΔm hcm
  obtain ⟨Δ1, h1, c1⟩ := cutsOpen_placeCup leg H hnc j1 (getElem_of_getElem?_some a1) (by omega) hln hl1 hΔn hcn
  simp only [cupAtStep, closeForm]
  exact ⟨⟨Δ0, h0, S0, T0, hl0, c0⟩, ⟨Δ1, h1, S1, T1, hl1, c1⟩⟩

/-- **The cups of the removed crossings keep the cuts of the map and of the node open.** -/
theorem openPair_slCupChain (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    OpenPair Cat dimE K wk m leg rf → OpenPair Cat dimE K wk m leg (slCupChain ws l rf)
  | [], rf, hk => hk
  | (_, k, p, inv) :: rest, rf, hk => by
      have h₁ := openPair_program rf _ (slNearNode_extends rf.1.program p inv) hk
      exact openPair_slCupChain ws rest _ (openPair_cupAtStep k _ _ h₁)

/-- **A regrouping of a map and a node with discs whose cuts are open keeps their discs.** -/
theorem slRegroup_open_kept {cs : List (ℕ × Bool)} (hcs : cs ≠ []) (rf : Record × BVForm)
    (hk : OpenPair Cat dimE K wk m leg rf) :
    ∀ Rf, (slRegroup cs rf).1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
      Record.Kept Cat K leg Rf (slRegroup cs rf).2.map ∧ Record.Kept Cat K leg Rf (slRegroup cs rf).2.node := by
  obtain ⟨hx, qs, g, nA, nB, hg, hnA, hnB, hA, hB, hmap', hnode', hlen, -, hat⟩ := slRegroup_layout hcs rf
  intro Rf hR hH
  obtain ⟨H, hnc, hsh, hcov⟩ := hH
  obtain ⟨i1, i2, aM, aN⟩ := hat Rf hR
  obtain ⟨oM, oN⟩ := hk.2.2 Rf (extends_trans hx hR) ⟨H, hnc, hsh, hcov⟩
  obtain ⟨Δm, hΔm, Sm, Tm, hlm, hcm⟩ := oM
  obtain ⟨Δn, hΔn, Sn, Tn, hln, hcn⟩ := oN
  have hm' : rf.2.map < g := by rw [hg]; exact hk.1
  have hn' : rf.2.node < g := by rw [hg]; exact hk.2.1
  have hlen' : g + nA + nB + 1 < Rf.exprs.length := lt_of_getElem?_some aN
  obtain ⟨Δ1, -, e1⟩ := regroup_out_keep (leg := leg) H hnc (a₀ := rf.2.map)
    ⟨Δm, hΔm, Sm, Tm, hlm, hcm⟩ .base (e := g + nA + nB) (g := g) (qs := qs) (by omega)
    (by rw [← hnA]; exact getElem_of_getElem?_some aM) (by omega) (by rw [← hnA]; omega)
    i1
  obtain ⟨Δ2, -, e2⟩ := regroup_out_keep (leg := leg) H hnc (a₀ := rf.2.node)
    ⟨Δn, hΔn, Sn, Tn, hln, hcn⟩ .base (e := g + nA + nB + 1) (g := g + nA) (qs := qs) (by omega)
    (by rw [← hnB]; exact getElem_of_getElem?_some aN) (by omega) (by rw [← hnB]; omega)
    i2
  rw [hmap', hnode']
  exact ⟨⟨Δ1, e1⟩, ⟨Δ2, e2⟩⟩


/-! ## Targets with the empty word -/

/-- **The cuts of a disc are open when the items of its target spell the empty word**: every requested position is
the start of the front. -/
theorem cutsOpen_of_word_nil {ws : WordProgram} (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {Off : ℕ → Prop} {Δ : Disc Letter (Piece P)} {T : List Item} (hT : itemsWord ws T = [])
    (hin : ∀ it ∈ T, it.InProgram ws) : CutsOpen Cat ws Off Δ T := by
  intro Pf x Q hTe k _
  have hw : itemsWord ws Pf ++ (x.word ws ++ itemsWord ws Q) = [] := by
    rw [← hT, hTe]; simp [itemsWord]
  have hP : itemsWord ws Pf = [] := (List.append_eq_nil_iff.mp hw).1
  have hx : x.word ws = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hw).2).1
  have hinP : ∀ it ∈ Pf, it.InProgram ws := fun it hit => hin it (by rw [hTe]; exact List.mem_append_left _ hit)
  rw [discLetters, pws_ports h hwl _ hinP, hP, hx]
  simpa [PlusCatalogue.flatW] using placeable_zero'' (Cat := Cat) (ws := ws) Δ

/-- **A node with a disc whose target spells the empty word has open cuts.** -/
theorem openAt_of_word_nil {Rf : Record} (H : ValueHyps Cat dimE K wk m leg Rf) {a : ℕ} (ha : a < Rf.exprs.length)
    (hd : (Record.partsAt Cat leg K Rf a).disc.isSome)
    (hw : ∀ S T, Rf.exprLegs K a = some (S, T) → itemsWord Rf.program T = []) :
    Record.OpenAt Cat K leg Rf a := by
  obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨S, T, hl, -, -, hin⟩ := H.typed a ha
  exact ⟨Δ, hΔ, S, T, hl, cutsOpen_of_word_nil H.pieces H.laws.dims.wl (hw S T hl)
    (fun it hit => hin it (List.mem_append_right _ hit))⟩

/-- **A form whose map and node have discs and targets with the empty word** has open cuts. -/
theorem openPair_of_word_nil (rf : Record × BVForm) (hm : rf.2.map < rf.1.exprs.length)
    (hn : rf.2.node < rf.1.exprs.length)
    (h : ∀ Rf, rf.1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
      (Record.partsAt Cat leg K Rf rf.2.map).disc.isSome ∧ (Record.partsAt Cat leg K Rf rf.2.node).disc.isSome ∧
      (∀ S T, Rf.exprLegs K rf.2.map = some (S, T) → itemsWord Rf.program T = []) ∧
      (∀ S T, Rf.exprLegs K rf.2.node = some (S, T) → itemsWord Rf.program T = [])) :
    OpenPair Cat dimE K wk m leg rf := by
  refine ⟨hm, hn, fun Rf hR hH => ?_⟩
  obtain ⟨d1, d2, w1, w2⟩ := h Rf hR hH
  have hl : rf.1.exprs.length ≤ Rf.exprs.length := by
    obtain ⟨new, hnew⟩ := hR.exprs; rw [hnew, List.length_append]; omega
  exact ⟨openAt_of_word_nil hH.1 (by omega) d1 w1, openAt_of_word_nil hH.1 (by omega) d2 w2⟩


/-! ## A box without entries -/

section BoxNil

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A box whose map `φ_ψ` has the empty target has open cuts** (no regrouping is made for no entries): the map and
the box have discs, and their targets spell the empty word. -/
theorem slBoxStep_openPair_nil (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record)
    (hpre : ∀ Rf, (slBoxStep ops scale s t N r).1.Extends Rf → Record.GuardHyps Cat dimE K wk m leg Rf →
      (Record.partsAt Cat leg K Rf (r.exprs.length + 1)).disc.isSome ∧
        (∃ l, (Record.partsAt Cat leg K Rf r.exprs.length).port = some l ∧ 0 < l.atoms) ∧
        (K.detached t Rf.program N).tgt = []) :
    OpenPair Cat dimE K wk m leg (slBoxStep ops scale s t N r) := by
  obtain ⟨-, hmap, hnode, hlen, hat⟩ := slBoxStep_layout ops scale s t N r
  set n := r.exprs.length
  refine openPair_of_word_nil _ (by rw [hmap, hlen]; omega) (by rw [hnode, hlen]; omega) fun Rf hR hH => ?_
  obtain ⟨b0, b1, b2, b3⟩ := hat Rf hR
  obtain ⟨hd, ⟨l, hl, hpos⟩, hw⟩ := hpre Rf hR hH
  obtain ⟨H, -, -, -⟩ := hH
  have j1 := lt_of_getElem?_some b1
  have j2 := lt_of_getElem?_some b2
  have j3 := lt_of_getElem?_some b3
  -- the value of the map `φ_ψ` has the empty target
  have hv1 : (nodeValue K Rf (n + 1)).tgt = [] := by
    rw [nodeValue_eq K Rf _ j1, getElem_of_getElem?_some b1]; exact hw
  have hv2 : (nodeValue K Rf (n + 2)).tgt = [] := by
    rw [nodeValue_eq K Rf _ j2, getElem_of_getElem?_some b2]
    simp only [ENode.value, if_pos (show n + 1 < n + 2 by omega)]
    simpa [NVal.smul] using hv1
  have word_nil : ∀ j, j < Rf.exprs.length → (nodeValue K Rf j).tgt = [] →
      ∀ S T, Rf.exprLegs K j = some (S, T) → itemsWord Rf.program T = [] := by
    intro j hj hv S T hl
    obtain ⟨S', T', hl', -, hwt, -⟩ := H.typed j hj
    rw [hl] at hl'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
    rw [hwt, hv]
  have hp2 : Record.partsAt Cat leg K Rf (n + 2) = Record.partsAt Cat leg K Rf (n + 1) :=
    partsAt_scalar leg j2 (getElem_of_getElem?_some b2) (by omega)
  obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp hd
  have hbm : (Record.partsAt Cat leg K Rf (n + 2)).body = some (.disc Δ .nil) := by
    rw [hp2, partsAt_eq Cat leg K Rf (n + 1) j1, getElem_of_getElem?_some b1]
    rw [partsAt_eq Cat leg K Rf (n + 1) j1, getElem_of_getElem?_some b1] at hΔ
    simp only [nodeParts] at hΔ ⊢
    revert hΔ
    split
    · split
      · intro hΔ; simp only [discParts, Option.some.injEq] at hΔ ⊢; rw [hΔ]
      · simp
    · simp
  have hd3 := partsAt_apply leg j3 (getElem_of_getElem?_some b3) (by omega) (by omega) hl hpos hbm
  rw [hmap, hnode]
  refine ⟨by rw [hp2, hΔ]; rfl, by rw [hd3]; rfl, word_nil _ j2 hv2, word_nil _ j3 ?_⟩
  rw [nodeValue_eq K Rf _ j3, getElem_of_getElem?_some b3]
  simp only [ENode.value, if_pos (show n + 2 < n + 3 by omega), if_pos (show n < n + 3 by omega)]
  simp [NVal.comp, hv2]


/-- **A closed tree without entries gives a map `φ_ψ` with the empty target** in every record whose program extends
the program of the move: its target is the dual of the string of the contour of the tree before its normal form with
the removed crossings cleared, which is empty. -/
theorem detached_tgt_nil_of_contour (hK : K.DetachedLocal) {ws : WordProgram} (hB : Backward ws) {t t₀ : RTree}
    {N : ℕ} (ht : t.NodesBelow ws.length)
    (hDet : (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t₀.clearStubs.contour))
    (hc : t₀.clearStubs.contour.reverse = []) {ws' : WordProgram} (hws : ∃ more, ws' = ws ++ more) :
    (K.detached t ws' N).tgt = [] := by
  obtain ⟨more, rfl⟩ := hws
  rw [hK t ws more N hB ht, hDet, List.reverse_eq_nil_iff.mp hc]
  rfl

end BoxNil

end SymPlGH.Paper.Section14Composite
