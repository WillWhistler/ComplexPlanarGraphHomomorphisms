module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedOfBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenodeCrossings

/-!
# A tree put into a box and fresh crossings re-noded: the occurrences of the old nodes (Lemma 14.39 (d))

A tree of a record put into a box (`Record.treeBoxed`) is a transfer of runs whose old nodes are those below the
cutoff `n₀` and the letters (`tbRunTransferL`), and fresh crossings re-noded by the inverse passage
(`Record.renoded`) rename the letters, the new nodes, all from `n₀` on, being the only nodes that are not old. So
along both the old nodes, those below `n₀`, occur only where they occurred (`Record.treeBoxed_oldOccs_of_box`,
`Record.renoded_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}

/-- **A tree put into a box: the old nodes occur only where they occurred**, from a record keeping the runs of the
diagram, given the facts of `Record.treeBoxed_runLink_of_box`, the nodes below `n` taken as old, `n` at most the
cutoff `n₀`. -/

theorem treeBoxed_oldOccs_of_box (hi : r.vertexTrees[i]? = some (root, t))
    (hkeys : (r.trees.flatMap RTree.keys).Nodup) (hslot : SlotOK r t) (hback : Backward r.program)
    (hread : ∀ f, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode)
    (hinj : ∀ j j', j < t.ritems.length → j' < t.ritems.length → kf j = kf j' → j = j')
    (hfk : ∀ j, j < t.ritems.length → kf j ∉ r.trees.flatMap RTree.keys)
    (hfr : ∀ j, j < t.ritems.length → ∀ f, f < r.faces.length →
      ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ≠ kf j)
    (hla : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r)
    (hnodes : ∀ p, p ∈ Record.itemNodes (r.treeBoxed i t kf c) ↔ p ∈ Record.itemNodes r)
    {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hbox : ∃ (π : TPt → TPt) (ta : List Item),
      Tangle (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0 π ∧
      (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length = 0 ∧
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length = mapTreeLen Cat r.program t ∧
      (∀ j, j < mapTreeLen Cat r.program t → (match mapTreePart Cat r.program t j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x)) ∧
      r.exprLegs K c = some ([], ta) ∧
      itemsWord r.program ta = mapTreeWord r.program t ∧
      ∀ (R' : Record) (i' : ℕ) (kf' : ℕ → ℕ), R'.program = r.program → R'.exprs = r.exprs →
        ∀ (wp : ℕ → ℕ × Bool), Record.BoxPorts Cat R' t wp n₀ →
        (∀ j, j < t.ritems.length → (Record.crossingInvs (R'.treeBoxed i' t kf' c)).lookup (kf' j) =
          some (!Record.sideDual R' (tItem t j).key (tItem t j).sideCode)) →
        (∀ j, j < t.ritems.length → (tItem t j).node < R'.program.length) →
        boxPortList t wp = Cat.ports R'.program ta →
        (∀ q, n₀ ≤ q → q < R'.program.length → ∀ B B',
          Record.WBlockAt Cat K (R'.treeBoxed i' t kf' c) q B →
          Record.WBlockAt Cat K (R'.treeBoxed i' t kf' c) q B' →
          Record.WChainLinked Cat K (R'.treeBoxed i' t kf' c) q B B') →
        Record.TreeBox Cat K R' (R'.treeBoxed i' t kf' c) t kf' π →
        Record.TreeBoxBlocks Cat K R' (R'.treeBoxed i' t kf' c) t kf' n₀)
    (wp : ℕ → ℕ × Bool) (hP : Record.BoxPorts Cat r t wp n₀)
    (hW : ∀ ta, r.exprLegs K c = some ([], ta) → boxPortList t wp = Cat.ports r.program ta)
    (hN : PlusRunInvW Cat K r → ∀ π, Record.TreeBox Cat K r (r.treeBoxed i t kf c) t kf π → ∀ q, n₀ ≤ q →
      q < r.program.length → ∀ B B',
      Record.WBlockAt Cat K (r.treeBoxed i t kf c) q B → Record.WBlockAt Cat K (r.treeBoxed i t kf c) q B' →
      Record.WChainLinked Cat K (r.treeBoxed i t kf c) q B B')
    (hcbox : ∀ e e', e ∈ markers (Record.nodeTagged Cat K r c) → e' ∈ markers (Record.nodeTagged Cat K r c) →
      e.2.1 = e'.2.1 → e = e')
    (hcdisj : ∀ f, f < r.faces.length → ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K r c), e.2.1 ≠ e'.2.1)
    (hnew : ∀ q, n₀ ≤ q → (∃ c o, r.program.getD q .empty = .letter c o) →
      (∀ f, f < r.faces.length → ∀ p x,
        ¬ OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f))
          (Cat.flatAddr r.program q) p x) ∧
      (∀ B, ¬ OccAtO Cat r.program (Record.nodeTagged Cat K r c) 0 (Cat.flatAddr r.program q) B) ∧
      (∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems r) ∨ (∃ κ d, (κ, p', d) ∈ Record.readoutItems r) ∨
          ∃ j, j < t.ritems.length ∧ p' = (tItem t j).node) →
        ∀ b, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p', b) = []))
    (hr : PlusRunInvW Cat K r) {n : ℕ} (hn : n ≤ n₀) :
    Record.OldOccs Cat K n r (r.treeBoxed i t kf c) := by
  obtain ⟨π, ta, htang, hsrc, htgt, hpair, hlm, hw, hB⟩ := hbox
  have hlm' : (r.treeBoxed i t kf c).exprLegs K c = some ([], ta) := by
    rw [exprLegs_eq_of K (Record.treeBoxed_program (r := r) (i := i) (t := t) (kf := kf) (c := c))
      (Record.treeBoxed_exprs (r := r) (i := i) (t := t) (kf := kf) (c := c))]
    exact hlm
  have H := treeBoxed_treeBox (Cat := Cat) (K := K) (c := c) hi hkeys hslot hback hread hinj hfk hfr htang hsrc htgt
    hpair
  have hcont : Record.faceContent (r.treeBoxed i t kf c) r.faces.length = c := by
    unfold Record.faceContent; rw [treeBoxed_getD_box]
  have hnd : ∀ j, j < t.ritems.length → (tItem t j).node < r.program.length := fun j hj =>
    slotOK_ritems_lt t hslot _ (tItem_mem hj)
  have hE' : Record.ExpOK Cat K (r.treeBoxed i t kf c) := ⟨hE.listed, hE.old, hE.typed,
    by unfold Record.Covered; exact hE.cov⟩
  have hBB := hB r i kf rfl rfl wp hP (fun j hj => treeBoxed_lookup_fresh hi hinj hfk hj)
    (fun j hj => slotOK_ritems_lt t hslot _ (tItem_mem hj)) (hW ta hlm) (hN hr π H) H
  have T := H.tbRunTransferL (fun j hj => treeBoxed_lookup_fresh hi hinj hfk hj)
    (fun κ hκ hf => treeBoxed_lookup_old hi hκ hf) hnd hla htr hE' (by rw [hcont]; exact hlm') hw hnodes
    (Record.treeBoxed_codes hr.codes hcbox hcdisj) hn₀ hBB hr (fun q hq hl p x => by
      obtain ⟨h1, h2, h3⟩ := hnew q hq hl
      exact Record.treeBoxed_noWOcc hi h1 h2 h3 p x)
  exact T.oldOccs fun q hq => .inl (by omega)

end Record

section Renode

variable {r : Record} {A : List (ℕ × RTree)} {es : List (ℕ × ℕ × Bool × ℕ)} {n₀ : ℕ}

/-- **Fresh crossings re-noded by the inverse passage: the old nodes occur only where they occurred**, given that the
contents do not use the nodes from `n₀` on, the nodes below `n` taken as old, `n` at most `n₀` and the length of the
program. -/
theorem Record.renoded_oldOccs (H : RenodeSpot Cat r A es n₀)
    (habs : ∀ q, n₀ ≤ q → q < r.program.length → ∀ f < r.faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.flatAddr r.program q) X)
    {n : ℕ} (hn : n ≤ n₀) (hnl : n ≤ r.program.length) :
    Record.OldOccs Cat K n r (r.renoded A es) := by
  have HS := H.swapSpot (K := K)
  have hfresh : ∀ q < (r.renoded A es).program.length, ¬ rnOld r es q →
      (∀ p x y, Record.WOcc Cat K (r.renoded A es) q p x → Record.WOcc Cat K (r.renoded A es) q p y →
        Record.WLinked Cat K (r.renoded A es) x y) ∧
      ∀ B B', Record.WBlockAt Cat K (r.renoded A es) q B → Record.WBlockAt Cat K (r.renoded A es) q B' →
        Record.WChainLinked Cat K (r.renoded A es) q B B' := by
    intro q hq ho
    obtain ⟨e, he, hv, rfl⟩ := RenodeSpot.not_old hq ho
    refine Record.freshNode_runs (κ := e.1) (H.mem_CI'.mpr (.inr ⟨e, he, rfl, rfl⟩))
      (fun κ c kd h => H.sideOcc_new he hv h) (fun f X hX => ?_)
    obtain ⟨hf, hX⟩ := hX
    rw [HS.tag] at hX
    exact habs _ (H.hi e he hv) hq f (by rw [← HS.same.faces]; exact hf) X hX
  have hI := HS.runIso (K := K) ?_ (fun q hq ho => (hfresh q hq ho).1) (fun q hq ho => (hfresh q hq ho).2)
  · exact hI.oldOccs fun q hq => ⟨by omega, fun e he hv h => by have := H.hi e he hv; omega⟩
  rintro q ho ⟨c, o, hl⟩
  change r.program.getD q .empty = _ at hl
  by_cases hq : q < r.program.length
  · obtain ⟨e, he, hv, rfl⟩ := RenodeSpot.not_old hq ho
    rcases H.node e he with ⟨hv', -⟩ | ⟨-, -, -, hd⟩
    · rw [hv] at hv'; cases hv'
    · rw [hd] at hl; cases hl
  · rw [List.getD_eq_default _ _ (by omega)] at hl; cases hl

end Renode

end SymPlGH.Paper.Section14Record
