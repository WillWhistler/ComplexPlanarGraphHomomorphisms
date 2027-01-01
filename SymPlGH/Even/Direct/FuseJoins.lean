module

public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec
public import SymPlGH.Even.Direct.RegionStepLabels
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace

/-!
# The fusion of a disk as a step in region form, and its strand correspondence

Lemma 14.23 (a fusion cuts ribbons at a contour and restores them
by caps; the strands run through the owners and start once). The fusion of a disk of nodes over its internal ribbons
into one owner (`ReplayTable.FoldedExtraction.fuseWrite`) is a step in region form without events and without fresh
ribbons (`ReplayTable.FoldedExtraction.fuseWrite_regionStep`): the nodes of the disk are replaced by the fused owner,
whose ports are the boundary ports, the internal ribbons are removed and the words of the fusion are appended to the
program; a node outside the disk has no port on an internal ribbon, both ends of which are ports of the disk.

The label components pass through such a step when its new region joins what the old region joined and its node starts
continue those of the state (`RegionStep.labelComponents`). For the fusion these are two statements about the strands of
the fused recipe, on every state on which the fusion of a disk of record nodes writes a well-formed drawing: two
letters of the fused owner whose origins are joined by passages of old letters through the disk are joined by passages
through the fused owner (`ReplayTable.FoldedExtraction.FuseJoinsStmt`), and, when the owner recipes are typed by the
labels of their ports, their tables continue every letter at most once and the ribbons of the disk carry as many
replayed letters as their words, the node starts of the new state continue node starts of the state with their labels
(`ReplayTable.FoldedExtraction.FuseStartsStmt`): a strand of the fused recipe that ends inside the owner comes from a
passage path of the disk that ends at a start of one of its nodes. The coupons of a disk of record nodes are old, so no
node of the disk is a strip or a host passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The fused owner joins what the disk joined** (for Lemma 14.13): on every state on which the fusion of a disk
`O` of record nodes over its internal ribbons `IO` with boundary ports `Bd` writes a well-formed drawing, two letters of
the new region whose origins are joined by passages of old letters through the nodes of the disk are joined by passages
of old letters through the fused owner. -/
def FuseJoinsStmt (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) : Prop :=
  ∀ (st : MacroState) (O Z : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)),
    st.1.WellFormed → st.1.2.2.Perm (O ++ Z) → (∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) →
    (∀ v ∈ O, T.RecordNode st.1 v) →
    (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd) → IO.Nodup → (∀ q ∈ Bd, q.1 ∉ IO) → (Bd.map Prod.fst).Nodup →
    (∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst) →
    (∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e)) →
    PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse]) → RowsJoined (O.map Prod.snd) Bd →
    LocalJoins T listOne tsrc st (st.afterMove (X.fuseWrite st.1 O IO Bd) []) [] O [X.fusedOwner st.1 O IO Bd] []

/-- **The node starts of the fused owner continue node starts of the disk** (Lemma 14.23: a strand has one start): on
every state on which the fusion of a disk `O` of record nodes over its internal ribbons `IO` with boundary ports `Bd`
writes a well-formed drawing, whose owner recipes are typed by the labels of their ports, whose recipes in the disk
continue every letter at most once at their tables and whose ribbons of the disk carry as many replayed letters as
their words, every node start of the new state continues a node start of the state with its label, distinct starts
continuing distinct ones, or carries a label of no other node start. -/
def FuseStartsStmt (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) : Prop :=
  ∀ (st : MacroState) (O Z : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)),
    st.1.WellFormed → st.1.2.2.Perm (O ++ Z) → (∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) →
    (∀ v ∈ O, T.RecordNode st.1 v) →
    (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd) → IO.Nodup → (∀ q ∈ Bd, q.1 ∉ IO) → (Bd.map Prod.fst).Nodup →
    (∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst) →
    (∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e)) →
    PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse]) → RowsJoined (O.map Prod.snd) Bd →
    OwnerLabels listOne tsrc st → (∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce st.1.1 listOne tsrc) →
    (∀ e ∈ IO ++ Bd.map Prod.fst,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length) →
    NewNodeStarts T listOne tsrc st (st.afterMove (X.fuseWrite st.1 O IO Bd) [])

/-- **An internal ribbon of a disk is read twice by the nodes of the disk**: both of its ends are ports of the disk. -/
theorem count_portList_internal {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO) {e : ℕ}
    (he : e ∈ IO) : (portList O).count e = 2 := by
  have hBd : (Bd.map Prod.fst).count e = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact bd_out q hq he
  rw [(portList_of_ports ports).count_eq, List.count_append, List.count_append, List.count_eq_one_of_mem nd he, hBd]

/-- **The fusion of a disk is a step in region form** (Section 14): without events and fresh ribbons, the nodes of the
disk replaced by the fused owner, its internal ribbons removed, the words of the fusion appended to the program. -/
theorem fuseWrite_regionStep {st : MacroState} {O Z : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed) (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO) (bdNd : (Bd.map Prod.fst).Nodup)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd) :
    RegionStep st (st.afterMove (X.fuseWrite st.1 O IO Bd) []) [] (X.fuseMoreOf st.1 O IO Bd) O
      [X.fusedOwner st.1 O IO Bd] IO [] := by
  obtain ⟨-, -, wf', -, hBd, -⟩ :=
    X.fuseWrite_spec st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  have sub : O.Subperm st.1.2.2 := (List.sublist_append_left O Z).subperm.trans hn.symm.subperm
  refine
    { drawing := rfl
      strands := rfl
      wiring := rfl
      record := by rw [List.append_nil]; exact rec
      once := by simp [WritesOnce]
      wf := wf
      wf' := wf'
      nodes := fun v hv => sub.subset hv
      outside := fun v hvs hvR q hq hqI => ?_
      outputs := fun _ hev => absurd hev List.not_mem_nil
      inputs := fun _ hev => absurd hev List.not_mem_nil
      ports := fun v hv q hq hqI => ?_
      new := fun _ hr => absurd hr List.not_mem_nil }
  · have keep : v ∈ eraseAll st.1.2.2 O := by
      refine mem_eraseAll_of_subperm st.1.2.2 O v ?_
      exact List.cons_subperm_of_not_mem_of_mem hvR hvs sub
    exact eraseAll_away st.1 wf O sub q.1 (count_portList_internal ports nd bd_out hqI) v keep (List.mem_map_of_mem hq)
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    show q ∈ (X.fusedNode st.1 O IO Bd).1
    rw [hBd]
    rcases List.mem_append.mp (ports.subset (List.mem_flatMap.mpr ⟨v, hv, hq⟩)) with h | h
    · exact absurd (mem_bothEnds.mp h) hqI
    · exact h

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
