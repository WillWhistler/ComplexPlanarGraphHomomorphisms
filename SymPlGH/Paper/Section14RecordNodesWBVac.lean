module

public import SymPlGH.Paper.Section14RecordNodesWLPStep
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord

/-!
# The nodes written by the vacuum step of the unshaded bigon (Lemma 14.39 (b))

The rotation of a content by the letters of a list of items writes the dual chain of their strings (`dualChain`): every
node it writes reads, through its children, the dual of an interval of the items, each read as its node with its
orientation (`dualChain_nodes`, `vacRotStep_nodes`). The juxtaposition with a base vector writes letters only
(`vacJuxtStep_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem Record.itemDualFlag_eq_pair (r : Record) (it : RItem) : r.itemDualFlag it = (r.wlpItemPair it).2 := by
  rcases it with ⟨k, _ | _ | _, p⟩ <;> rfl

/-- **The node of the dual of the string of one item.** -/
theorem dualItemNode_nodes (r : Record) (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) (it : RItem) :
    WReads (ws ++ (dualItemNode r ws.length it).1) N (dualItemNode r ws.length it).2
        (wlpDualPairs [r.wlpItemPair it]) ∧
      NodesFrom (ws ++ (dualItemNode r ws.length it).1) N ws.length (ws ++ (dualItemNode r ws.length it).1).length
        (fun L => wlpDualPairs L <:+: [r.wlpItemPair it]) := by
  have hf := r.itemDualFlag_eq_pair it
  unfold dualItemNode
  split
  · next h =>
    rw [h] at hf
    simp only [List.append_nil]
    refine ⟨?_, NodesFrom.empty le_rfl⟩
    have : r.wlpItemPair it = (it.node, true) := by rw [Prod.ext_iff]; exact ⟨rfl, hf.symm⟩
    rw [this, wlpDualPairs_single]
    exact .atom _
  · next h =>
    have hf' : (r.wlpItemPair it).2 = false := by rw [← hf]; simpa using h
    have : r.wlpItemPair it = (it.node, false) := by rw [Prod.ext_iff]; exact ⟨rfl, hf'⟩
    rw [this, wlpDualPairs_single]
    have hg : (ws ++ [WordNode.dual it.node]).getD ws.length .empty = .dual it.node := by
      simp [List.getD_eq_getElem?_getD]
    have hd := WReads.dual (ws := ws ++ [.dual it.node]) (N := N) hN hg (WReads.atom it.node)
    rw [wlpDualPairs_single] at hd
    refine ⟨hd, fun q hq hq' _ => ?_⟩
    have : q = ws.length := by simp at hq'; omega
    subst this
    refine ⟨[(it.node, true)], .inr ⟨it.node, [(it.node, false)], hg, .atom _, by rw [wlpDualPairs_single]; rfl⟩, ?_⟩
    show wlpDualPairs [(it.node, true)] <:+: _
    rw [wlpDualPairs_single]; exact List.infix_refl _

/-- **The dual chain of a list of items reads the dual of their nodes**, and every node it writes reads the dual of
an interval of them. -/
theorem dualChain_nodes (r : Record) (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) :
    ∀ Y : List RItem, Y ≠ [] →
      WReads (ws ++ (dualChain r ws.length Y).1) N (dualChain r ws.length Y).2 (wlpDualPairs (Y.map r.wlpItemPair)) ∧
      NodesFrom (ws ++ (dualChain r ws.length Y).1) N ws.length (ws ++ (dualChain r ws.length Y).1).length
        (fun L => wlpDualPairs L <:+: Y.map r.wlpItemPair)
  | [], h => absurd rfl h
  | [it], _ => by simpa [dualChain] using dualItemNode_nodes r ws hN it
  | it :: it' :: rest, _ => by
    obtain ⟨ha, na⟩ := dualChain_nodes r ws hN (it' :: rest) (by simp)
    set a := dualChain r ws.length (it' :: rest)
    set A := ws ++ a.1 with hA
    have hAl : A.length = ws.length + a.1.length := by simp [hA]
    have hb := dualItemNode_nodes r A (le_trans hN (by simp [hA])) it
    rw [hAl] at hb
    obtain ⟨hbR, nb⟩ := hb
    rw [hAl] at na
    set b := dualItemNode r (ws.length + a.1.length) it
    have hprog : ws ++ (dualChain r ws.length (it :: it' :: rest)).1 = (A ++ b.1) ++ [.cat a.2 b.2] := by
      simp [dualChain, a, b, hA, List.append_assoc]
    have hnode : (dualChain r ws.length (it :: it' :: rest)).2 = (A ++ b.1).length := by
      simp [dualChain, a, b, hA, List.append_assoc, Nat.add_assoc]
    rw [hprog, hnode]
    have p₁ : A <+: (A ++ b.1) ++ [.cat a.2 b.2] := (List.prefix_append _ _).trans (List.prefix_append _ _)
    have p₂ : A ++ b.1 <+: (A ++ b.1) ++ [.cat a.2 b.2] := List.prefix_append _ _
    have hg : ((A ++ b.1) ++ [WordNode.cat a.2 b.2]).getD (A ++ b.1).length .empty = .cat a.2 b.2 := by
      simp [List.getD_eq_getElem?_getD]
    have hN' : N ≤ (A ++ b.1).length := by simp only [hA, List.length_append]; omega
    have hcat := WReads.cat hN' hg (ha.of_prefix p₁) (hbR.of_prefix p₂)
    have heq : wlpDualPairs ((it' :: rest).map r.wlpItemPair) ++ wlpDualPairs [r.wlpItemPair it] =
        wlpDualPairs ((it :: it' :: rest).map r.wlpItemPair) := by
      rw [← wlpDualPairs_append_rev]; rfl
    rw [heq] at hcat
    refine ⟨hcat, NodesFrom.append (mid := (A ++ b.1).length) (NodesFrom.append (mid := ws.length + a.1.length) ?_ ?_) ?_⟩
    · refine (na.of_prefix p₁ (le_of_eq hAl.symm)).mono fun L h => h.trans ?_
      exact (List.suffix_cons _ _).isInfix
    · refine (nb.of_prefix p₂ le_rfl).mono fun L h => h.trans ?_
      exact (List.prefix_cons_inj _ |>.mpr List.nil_prefix).isInfix
    · intro q hq hq' _
      have : q = (A ++ b.1).length := by
        have h' := hq'; simp only [List.length_append, List.length_singleton] at h' hq ⊢; omega
      subst this
      refine ⟨_, .inl ⟨a.2, b.2, _, _, hg, ha.of_prefix p₁, hbR.of_prefix p₂, rfl⟩, ?_⟩
      show wlpDualPairs _ <:+: _
      rw [heq, wlpDualPairs_invol]

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of a content by the letters of the items `Y`** (their strings in `r₀`) writes every node for
the dual of an interval of `Y`. -/
theorem vacRotStep_nodes (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) {N : ℕ}
    (hN : N ≤ rf.1.program.length) :
    rf.1.program <+: (vacRotStep ops r₀ Y rf).1.program ∧
      NodesFrom (vacRotStep ops r₀ Y rf).1.program N rf.1.program.length (vacRotStep ops r₀ Y rf).1.program.length
        (fun L => wlpDualPairs L <:+: Y.map r₀.wlpItemPair) := by
  unfold vacRotStep
  split
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  · next hY =>
    simp only [Record.pushExprs_program, Record.vacPushWords]
    exact ⟨List.prefix_append _ _, (dualChain_nodes r₀ rf.1.program hN Y hY).2⟩

/-- **The juxtaposition with the base vector writes letters only.** -/
theorem vacJuxtStep_nodes (N₀ pA : ℕ) (rf : Record × BVForm) {N : ℕ} {P : List (ℕ × Bool) → Prop} :
    rf.1.program <+: (vacJuxtStep ops N₀ pA rf).1.program ∧
      NodesFrom (vacJuxtStep ops N₀ pA rf).1.program N rf.1.program.length (vacJuxtStep ops N₀ pA rf).1.program.length
        P := by
  simp only [vacJuxtStep, Record.pushExprs_program, Record.pushExpr, Record.vacPushWords]
  refine ⟨List.prefix_append _ _, nodesFrom_letters _ fun x hx => ?_⟩
  simp only [wireNodes, List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **The trees after the vacuum letter left the disk**: the letter of the new wire, and the crossing joined with it
(its string after the new letter, and the dual of its node for the inverse passage). -/
theorem vacTrees_nodes (r : Record) (i : ℕ) (M : Letter) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.vacTrees i M).program ∧
      NodesFrom (r.vacTrees i M).program N r.program.length (r.vacTrees i M).program.length
        (fun L => ∃ x ∈ r.vacCross i, L = [(x.2.1, true)] ∨ L = [(r.program.length, false), (x.2.1, x.2.2)]) := by
  simp only [Record.vacTrees]
  refine ⟨List.prefix_append _ _, ?_⟩
  rcases hc : r.vacCross i with _ | ⟨κ, p, inv⟩
  · simp only [vacNodes]
    exact nodesFrom_letters _ fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · cases inv
    · simp only [vacNodes]
      intro q hq hq' hcd
      have : q = r.program.length ∨ q = r.program.length + 1 := by simp at hq'; omega
      rcases this with rfl | rfl
      · exfalso
        rcases hcd with ⟨a, b, h⟩ | ⟨a, h⟩ <;> simp [List.getD_eq_getElem?_getD] at h
      · refine ⟨[(r.program.length, false), (p, false)], .inl ⟨r.program.length, p, _, _,
          by simp [List.getD_eq_getElem?_getD], .atom _, .atom _, rfl⟩, ⟨(κ, p, false), rfl, .inr rfl⟩⟩
    · simp only [vacNodes]
      intro q hq hq' hcd
      have : q = r.program.length ∨ q = r.program.length + 1 ∨ q = r.program.length + 2 := by simp at hq'; omega
      have hd := WReads.dual (ws := r.program ++ [.letter M.1 M.2, .dual p, .cat r.program.length (r.program.length + 1)])
        (N := N) (q := r.program.length + 1) (by omega) (by simp [List.getD_eq_getElem?_getD]) (WReads.atom p)
      rw [wlpDualPairs_single] at hd
      rcases this with rfl | rfl | rfl
      · exfalso
        rcases hcd with ⟨a, b, h⟩ | ⟨a, h⟩ <;> simp [List.getD_eq_getElem?_getD] at h
      · refine ⟨[(p, true)], .inr ⟨p, [(p, false)], by simp [List.getD_eq_getElem?_getD], .atom p,
          by rw [wlpDualPairs_single]; rfl⟩, ⟨(κ, p, true), rfl, .inl rfl⟩⟩
      · refine ⟨[(r.program.length, false), (p, true)], .inl ⟨r.program.length, r.program.length + 1, _, _,
          by simp [List.getD_eq_getElem?_getD], .atom _, hd, rfl⟩, ⟨(κ, p, true), rfl, .inr rfl⟩⟩

/-- **The disk after the vacuum step** writes the dual of the new letter at `pA` and letters. -/
theorem vacDiskStep_nodes (uTag pA fi : ℕ) (fm : BVForm) (r : Record) {N : ℕ} :
    r.program <+: (vacDiskStep ops uTag pA fi fm r).program ∧
      NodesFrom (vacDiskStep ops uTag pA fi fm r).program N r.program.length
        (vacDiskStep ops uTag pA fi fm r).program.length (fun L => L = [(pA, true)]) := by
  simp only [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_program, Record.vacPushWords]
  refine ⟨List.prefix_append _ _, fun q hq hq' hcd => ?_⟩
  by_cases hq0 : q = r.program.length
  · subst hq0
    refine ⟨[(pA, true)], .inr ⟨pA, [(pA, false)], by simp [List.getD_eq_getElem?_getD], .atom pA,
      by rw [wlpDualPairs_single]; rfl⟩, rfl⟩
  · exfalso
    have hget : (r.program ++ ([WordNode.dual pA] ++ fm.right.toList.map fun b =>
        (WordNode.letter (K.wire b).1 (K.wire b).2 : WordNode ℕ ℕ))).getD q .empty =
        (fm.right.toList.map fun b => (WordNode.letter (K.wire b).1 (K.wire b).2 : WordNode ℕ ℕ)).getD
          (q - r.program.length - 1) .empty := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hq]
      rw [show q - r.program.length = (q - r.program.length - 1) + 1 by omega]
      simp
    rcases hcd with ⟨a, b, h⟩ | ⟨a, h⟩ <;> rw [hget] at h <;>
      rcases hR : fm.right with _ | w <;> simp [hR, List.getD_eq_getElem?_getD, List.getElem?_singleton] at h <;>
      split at h <;> simp_all

/-- **The face beyond after the vacuum step**: the rotation by `Y₁`, the juxtaposition, the rotation by `Y₂`. -/
theorem vacBeyondStep_nodes (r₀ : Record) (N₀ pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) {N : ℕ}
    (hN : N ≤ r.program.length) :
    r.program <+: (vacBeyondStep ops r₀ N₀ pA fj fm Y₁ Y₂ r).program ∧
      NodesFrom (vacBeyondStep ops r₀ N₀ pA fj fm Y₁ Y₂ r).program N r.program.length
        (vacBeyondStep ops r₀ N₀ pA fj fm Y₁ Y₂ r).program.length
        (fun L => wlpDualPairs L <:+: Y₁.map r₀.wlpItemPair ∨ wlpDualPairs L <:+: Y₂.map r₀.wlpItemPair) := by
  simp only [vacBeyondStep, Record.vacSetForm, Record.vacSetContent]
  set x₁ := vacRotStep ops r₀ Y₁ (r, fm)
  set x₂ := vacJuxtStep ops N₀ pA x₁
  obtain ⟨p₁, n₁⟩ := vacRotStep_nodes ops r₀ Y₁ (r, fm) (N := N) hN
  obtain ⟨p₂, n₂⟩ := vacJuxtStep_nodes ops N₀ pA x₁ (N := N)
    (P := fun L => wlpDualPairs L <:+: Y₁.map r₀.wlpItemPair ∨ wlpDualPairs L <:+: Y₂.map r₀.wlpItemPair)
  obtain ⟨p₃, n₃⟩ := vacRotStep_nodes ops r₀ Y₂ x₂ (N := N) (le_trans hN (p₁.trans p₂).length_le)
  refine ⟨p₁.trans (p₂.trans p₃), NodesFrom.append (mid := x₂.1.program.length)
    (NodesFrom.append (mid := x₁.1.program.length) ?_ ?_) ?_⟩
  · exact (n₁.mono fun L h => .inl h).of_prefix (p₂.trans p₃) le_rfl
  · exact n₂.of_prefix p₃ le_rfl
  · exact n₃.mono fun L h => .inr h

/-- **The vacuum step writes every node for the letter that leaves the disk, the joined crossing, or the dual of an
interval of the items of the face beyond before or from the place of the base vector.** -/
theorem vacFull_nodes (r : Record) (i : ℕ) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.vacFull ops i).program ∧
      NodesFrom (r.vacFull ops i).program N r.program.length (r.vacFull ops i).program.length
        (fun L => ∃ M : Letter, (∃ x ∈ r.vacCross i, L = [(x.2.1, true)] ∨
            L = [(r.program.length, false), (x.2.1, x.2.2)]) ∨ L = [(r.program.length, true)] ∨
          wlpDualPairs L <:+: (r.vacSplit i M).1.map r.wlpItemPair ∨
          wlpDualPairs L <:+: (r.vacSplit i M).2.map r.wlpItemPair) := by
  unfold Record.vacFull
  simp only
  split
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  · next fm _ =>
    split
    · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
    · next N₀ _ =>
      obtain ⟨p₁, n₁⟩ := vacTrees_nodes r i (K.wire N₀) hN
      obtain ⟨p₂, n₂⟩ := vacDiskStep_nodes ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N₀))
        (N := N)
      have pr₂ := p₁.trans p₂
      have m₁ : NodesFrom (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
          (r.vacTrees i (K.wire N₀))).program N r.program.length
          (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N₀))).program.length
          (fun L => ∃ M : Letter, (∃ x ∈ r.vacCross i, L = [(x.2.1, true)] ∨
              L = [(r.program.length, false), (x.2.1, x.2.2)]) ∨ L = [(r.program.length, true)] ∨
            wlpDualPairs L <:+: (r.vacSplit i M).1.map r.wlpItemPair ∨
            wlpDualPairs L <:+: (r.vacSplit i M).2.map r.wlpItemPair) :=
        NodesFrom.append (mid := (r.vacTrees i (K.wire N₀)).program.length)
          ((n₁.mono fun L h => ⟨K.wire N₀, .inl h⟩).of_prefix p₂ le_rfl)
          (n₂.mono fun L h => ⟨K.wire N₀, .inr (.inl h)⟩)
      split
      · exact ⟨pr₂, m₁⟩
      · next fm₂ _ =>
        obtain ⟨p₃, n₃⟩ := vacBeyondStep_nodes ops r N₀ r.program.length (r.vacFaceIdx (r.graph.vacKb i)) fm₂
          (r.vacSplit i (K.wire N₀)).1 (r.vacSplit i (K.wire N₀)).2
          (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N₀)))
          (N := N) (le_trans hN pr₂.length_le)
        exact ⟨pr₂.trans p₃, NodesFrom.append (m₁.of_prefix p₃ le_rfl)
          (n₃.mono fun L h => ⟨K.wire N₀, .inr (.inr h)⟩)⟩

end SymPlGH.Paper.Section14Record
