module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCoarsePairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxed

/-!
# The facts of the box of a closed tree put into a box (Lemma 14.40, (R3); Lemma 14.22)

For the box of a closed tree regrouped along the contour of the tree before its normal form, with its cups
(`coarseBox`), at a record `R` extending it, the facts that a tree put into a box with that content
(`Record.treeBoxed`) asks of the box hold (`coarseBox_treeBoxed_inputs`): the box is a tangle with no source whose
target places are paired as the map of the tree `t₀` pairs them, its items read the map of `t₀`, and, for a record
`R'` with the same program and expressions and every tree `t₀` of it put into the box, the chains through the box
follow from the ports of the box (`Record.BoxPorts`), the fresh crossings, and the chains of the nodes from `n₀` on.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem expAt_congr_pe {R R' : Record} (hp : R'.program = R.program) (he : R'.exprs = R.exprs) {c : ℕ}
    {x : CExpr P.R.signature} {ta : List Item} (h : Record.ExpAt Cat K R c x ta) : Record.ExpAt Cat K R' c x ta := by
  unfold Record.ExpAt Record.plusAt Record.exprLegs at h ⊢
  rw [hp, he]; exact h

section Coarse

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The facts of the box put into a box** (see the head of the file). -/
theorem coarseBox_treeBoxed_inputs (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hcl : ∀ x ∈ t₀.clearStubs.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (coarseBox ops scale s t t₀ N stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t)
    (hw₀ : WidthOK Cat R.program t₀)
    (hnorm : mapTreeLen Cat R.program t = mapTreeLen Cat R.program t₀.clearStubs ∧
      ∀ k, k < mapTreeLen Cat R.program t₀.clearStubs →
        mapTreePart Cat R.program t k = mapTreePart Cat R.program t₀.clearStubs k)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) (hcov : Cat.TreeCovered R.program (Cat.side (K.wire N)) t)
    (hns : t.ReadoutsNodeShape R.program) {n₀ : ℕ} (hn₀ : n₀ ≤ R.program.length)
    (hM : ∀ q, q < n₀ → ∀ l, t.items = some l →
      PortMap Cat R.program (Cat.flatAddr R.program q) (Cat.ports R.program (dualItems l))
        ((slRegroupNodes (slBoxStep ops scale s t N r).1.program t₀.clearStubs.contour.reverse).1.map
          fun q' => (Cat.flatAddr R.program q', false)))

    (hM' : ∀ q, q < n₀ → ∀ l, t.items = some l →
      PortMap Cat R.program (Cat.flatAddr R.program q)
        ((slRegroupNodes (slBoxStep ops scale s t N r).1.program t₀.clearStubs.contour.reverse).1.map
          fun q' => (Cat.flatAddr R.program q', false)) (Cat.ports R.program (dualItems l))) :
    ∃ (π : TPt → TPt) (ta : List Item),
      Tangle (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node) 0 π ∧
      (runSrc (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node) 0).length = 0 ∧
      (runTgt (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node) 0).length =
        mapTreeLen Cat R.program t₀ ∧
      (∀ j, j < mapTreeLen Cat R.program t₀ → (match mapTreePart Cat R.program t₀ j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x)) ∧
      R.exprLegs K (coarseBox ops scale s t t₀ N stubs r).2.node = some ([], ta) ∧
      itemsWord R.program ta = mapTreeWord R.program t₀ ∧
      ∀ (R' : Record) (i : ℕ) (kf : ℕ → ℕ), R'.program = R.program → R'.exprs = R.exprs →
        ∀ (wp : ℕ → ℕ × Bool), Record.BoxPorts Cat R' t₀ wp n₀ →
        (∀ j, j < t₀.ritems.length → (Record.crossingInvs (R'.treeBoxed i t₀ kf
          (coarseBox ops scale s t t₀ N stubs r).2.node)).lookup (kf j) =
          some (!Record.sideDual R' (tItem t₀ j).key (tItem t₀ j).sideCode)) →
        (∀ j, j < t₀.ritems.length → (tItem t₀ j).node < R'.program.length) →
        boxPortList t₀ wp = Cat.ports R'.program ta →
        (∀ q, n₀ ≤ q → q < R'.program.length → ∀ B B',
          Record.WBlockAt Cat K (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) q B →
          Record.WBlockAt Cat K (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) q B' →
          Record.WChainLinked Cat K (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) q B B') →
        Record.TreeBox Cat K R' (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) t₀ kf π →
        Record.TreeBoxBlocks Cat K R' (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) t₀ kf n₀ := by
  obtain ⟨x, ta, hx, hs, hw', -, hF, hRr⟩ := coarseBox_facts ops scale s t t₀ N stubs r hne hnodes hcl hk hmine hR hT
    hsome hcol hok hw hw₀ hnorm hFC hBk hcov hns hn₀ hM
  have hbox := nodeTagged_of_expAt hx
  obtain ⟨π, h1, h2, h3, h4⟩ := hs
  refine ⟨π, ta, by rw [hbox]; exact h1, by rw [hbox]; exact h2, by rw [hbox]; exact h3, h4, hx.2, hw',
    fun R' i kf hp he wp hP hsdF hnd hW hN H => ?_⟩
  have hc : Record.faceContent (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) R'.faces.length =
      (coarseBox ops scale s t t₀ N stubs r).2.node := by
    unfold Record.faceContent; rw [Record.treeBoxed_getD_box]
  have hx' : Record.ExpAt Cat K (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node)
      (Record.faceContent (R'.treeBoxed i t₀ kf (coarseBox ops scale s t t₀ N stubs r).2.node) R'.faces.length) x ta := by
    rw [hc]; exact expAt_congr_pe (by rw [Record.treeBoxed_program, hp]) (by rw [Record.treeBoxed_exprs, he]) hx
  have hlen : ∀ q, 0 < Record.itemLen Cat R' q → 0 < Record.itemLen Cat R q := fun q h => by
    unfold Record.itemLen at h ⊢; rw [hp] at h; exact h
  refine H.treeBoxBlocks_of_box hP (by rw [hp]; exact hn₀) hsdF hnd hx' hW (fun q hq hn => ?_) ?_
    (fun q hq hn => ?_) hN
  · rw [hp]; exact hF q hq (hlen q hn)
  · rw [hp]; exact hRr
  · rw [hp]
    exact fun TB TB' hB hB' j j' hj hpart hxj hxj' => coarseBox_pairs ops scale s t t₀ N stubs r hne hnodes hcl hk hmine
      hR hT hsome hcol hok hw hw₀ hnorm hFC hBk hns (by omega) (hlen q hn) (hM' q hq) hx hB hB' hj hpart hxj hxj'

end Coarse

end SymPlGH.Paper.Section14Record
