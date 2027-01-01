module

public import SymPlGH.Even.Direct.Route.RouteLiveLabels
public import SymPlGH.Even.Direct.Replay.ReplayOracleFinal
public import SymPlGH.Even.Direct.StripPositions

/-!
# The labels of the letters read by the oracle values along the elimination

Section 14 (each segment of a word refers to an interval of a ribbon, forward or in reversed dual order, or starts
a fresh letter; a turn dualizes, a join concatenates and a split cuts; the snake).

The instrumented elimination keeps the labels of the letters its oracle values read (`TurnsLabelled`, in a set `Cov`
of labels). A substitution of the members and the shifts of a tensor product change no reference
(`turnsLabelled_substW`, `turnsLabelled_tensorW`). The only values the elimination creates are the read cup and the
read cap of a rotation and the read cap of a cap, and each reads the runs of the two ends of one port of the row: the
references `.ref s.1 g s.2` at the segments `s` of the port (`refsLabelled_runSel`). So a rotation and a cap keep the
labels when the segments of the moved or capped port carry letters with labels in `Cov` (`PortLabelled`;
`turnsLabelled_rotNodeW`, `turnsLabelled_capNodeW`). The rows of the elimination are rotations of the rows of the
nodes, concatenated and cut (`rowLabelled_rotKW`, `rowLabelled_fuseNodesW`, `rowLabelled_capLoopW`), so every port
of every row is a port of a node of the state. Hence the fusions, the caps of loops, each step and the whole
elimination keep the labels of the rows and of the values together (`labelled_elimStepW`, `labelled_eliminateW`), and
so does the closure (`turnsLabelled_closeNodesW`). The oracle values of the compiled expression of a state read
letters with labels in `Cov` when those of its nodes do and the segments of the ports of its nodes carry such letters
(`turnsLabelled_finalW`); at the decorated replay, `turnsLabelled_decoFinalW`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The steps of the elimination -/

section Elim

variable {L : ExactFieldPresentation} {R : RecordDatum L} {P : DecoProgram} {Cov : ℕ × ℕ → Prop}
  (segs : ℕ → List (ℕ × Bool))

/-- **A substitution of the members keeps the labels** of the letters read by the oracle values: the members do not
change the references (`refsLabelled_map`). -/
theorem turnsLabelled_substW (f : AccTerm → AccTerm) {x : NodeW R} (h : TurnsLabelled P Cov x) :
    TurnsLabelled P Cov (substW f x) := by
  intro t ht
  simp only [substW] at ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact (refsLabelled_map P Cov f t'.2).mpr (h t' ht')

/-- **The tensor product keeps the labels**: the values of the second state are shifted, keeping their references. -/
theorem turnsLabelled_tensorW {x y : NodeW R} (hx : TurnsLabelled P Cov x) (hy : TurnsLabelled P Cov y) :
    TurnsLabelled P Cov (tensorW x y) := by
  intro t ht
  simp only [tensorW, shiftTurns] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (refsLabelled_map P Cov _ t'.2).mpr (hy t' ht')

variable (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **A rotation keeps the labels** when the segments of its moved port carry letters with labels in the set
(Section 14: a turn dualizes the word): its read cup and its read cap read the runs of the two ends
of the port. -/
theorem turnsLabelled_rotNodeW {p : ℕ × Bool} (hp : PortLabelled P segs Cov p) (row : List (ℕ × Bool)) {x : NodeW R}
    (hx : TurnsLabelled P Cov x) : TurnsLabelled P Cov (rotNodeW segs e0 addr p row x) := by
  have hp' : PortLabelled P segs Cov (p.1, !p.2) := hp
  intro t ht
  simp only [rotNodeW, shiftTurns, List.mem_append, List.mem_singleton] at ht
  rcases ht with (rfl | ht) | rfl
  · exact ⟨refsLabelled_runSel hp' _, refsLabelled_runSel hp _⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (refsLabelled_map P Cov _ t'.2).mpr (hx t' ht')
  · exact ⟨refsLabelled_runSel hp' _, refsLabelled_runSel hp _⟩

/-- **A cap keeps the labels** when the segments of its port carry letters with labels in the set: the substitution
of the paired runs changes no reference, and its read cap reads the runs of the two ends of the port. -/
theorem turnsLabelled_capNodeW {p' : ℕ × Bool} (hp : PortLabelled P segs Cov p') (row : List (ℕ × Bool))
    {x : NodeW R} (hx : TurnsLabelled P Cov x) : TurnsLabelled P Cov (capNodeW segs e0 addr ent p' row x) := by
  have hp' : PortLabelled P segs Cov (p'.1, !p'.2) := hp
  intro t ht
  simp only [capNodeW, substW, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (refsLabelled_map P Cov _ t'.2).mpr (hx t' ht')
  · exact (refsLabelled_map P Cov _ _).mpr ⟨refsLabelled_runSel hp' _, refsLabelled_runSel hp _⟩

/-- The rotations keep the ports of a row. -/
theorem rowLabelled_rotKW (k : ℕ) (s : List (ℕ × Bool) × NodeW R) (h : RowLabelled P Cov segs s.1) :
    RowLabelled P Cov segs (rotKW segs e0 addr k s).1 := fun q hq =>
  h q (List.mem_rotate.mp (by rwa [rotKW_fst] at hq))

/-- **The rotations keep the labels** when the segments of the ports of the row carry letters with labels in the set:
each moved port is a port of the row. -/
theorem turnsLabelled_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), RowLabelled P Cov segs s.1 →
    TurnsLabelled P Cov s.2 → TurnsLabelled P Cov (rotKW segs e0 addr k s).2
  | 0, _, _, h => h
  | _ + 1, ([], _), _, h => h
  | k + 1, (p :: row, c), hr, h =>
      turnsLabelled_rotKW k (row ++ [p], rotNodeW segs e0 addr p row c)
        (fun q hq => hr q (by
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_cons_of_mem _ hq
          · rw [List.mem_singleton.mp hq]; exact List.mem_cons_self))
        (turnsLabelled_rotNodeW segs e0 addr (hr p List.mem_cons_self) row h)

/-- The ports of a fusion are ports of its two nodes. -/
theorem rowLabelled_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R}
    (hx : RowLabelled P Cov segs x.1) (hy : RowLabelled P Cov segs y.1) :
    RowLabelled P Cov segs (fuseNodesW segs e0 addr ent e b x y).1 := fun q hq => by
  simp only [fuseNodesW, rotKW_fst] at hq
  rcases List.mem_append.mp (List.mem_rotate.mp (List.mem_of_mem_drop hq)) with h | h
  · exact hx q (List.mem_rotate.mp h)
  · exact hy q (List.mem_rotate.mp h)

/-- The ports of the cap of a loop are ports of its node. -/
theorem rowLabelled_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} (hx : RowLabelled P Cov segs x.1) :
    RowLabelled P Cov segs (capLoopW segs e0 addr ent e b x).1 := fun q hq => by
  simp only [capLoopW, rotKW_fst] at hq
  exact hx q (List.mem_rotate.mp (List.mem_of_mem_drop hq))

/-- **The fusion keeps the labels** (Section 14: a join concatenates the words): the rotations, the tensor product and
the cap of the joined port `(e, b)` of the first node. -/
theorem turnsLabelled_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1)
    (rx : RowLabelled P Cov segs x.1) (ry : RowLabelled P Cov segs y.1) (hx : TurnsLabelled P Cov x.2)
    (hy : TurnsLabelled P Cov y.2) : TurnsLabelled P Cov (fuseNodesW segs e0 addr ent e b x y).2 := by
  have ix := turnsLabelled_rotKW segs e0 addr (x.1.idxOf (e, b) + 1) x rx hx
  have iy := turnsLabelled_rotKW segs e0 addr (y.1.idxOf (e, !b)) y ry hy
  have rxy : RowLabelled P Cov segs ((rotKW segs e0 addr (x.1.idxOf (e, b) + 1) x).1 ++
      (rotKW segs e0 addr (y.1.idxOf (e, !b)) y).1) := fun q hq =>
    (List.mem_append.mp hq).elim (rowLabelled_rotKW segs e0 addr _ x rx q) (rowLabelled_rotKW segs e0 addr _ y ry q)
  have it := turnsLabelled_rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotKW segs e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e, !b)) y).1,
      tensorW (rotKW segs e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e, !b)) y).2)
    rxy (turnsLabelled_tensorW ix iy)
  have hp : PortLabelled P segs Cov (e, !b) := rx (e, b) hex
  exact turnsLabelled_capNodeW segs e0 addr ent hp _ it

/-- **The cap of a loop keeps the labels**: the rotation and the cap of the port `(e, b)` of its node. -/
theorem turnsLabelled_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1)
    (rx : RowLabelled P Cov segs x.1) (hx : TurnsLabelled P Cov x.2) :
    TurnsLabelled P Cov (capLoopW segs e0 addr ent e b x).2 := by
  have ix := turnsLabelled_rotKW segs e0 addr (x.1.idxOf (e, b)) x rx hx
  have hp : PortLabelled P segs Cov (e, !b) := rx (e, b) hex
  exact turnsLabelled_capNodeW segs e0 addr ent hp _ ix

/-- **One step of the elimination keeps the labels of the rows and of the values of every node.** -/
theorem labelled_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R))
    (h : ∀ n ∈ nodes, RowLabelled P Cov segs n.1 ∧ TurnsLabelled P Cov n.2) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, RowLabelled P Cov segs n.1 ∧ TurnsLabelled P Cov n.2 := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · dsimp only
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · dsimp only
      obtain ⟨perm, hp, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        exact ⟨rowLabelled_capLoopW segs e0 addr ent p.1 p.2 hx.1,
          turnsLabelled_capLoopW segs e0 addr ent p.1 p.2 hp hx.1 hx.2⟩
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · dsimp only
    obtain ⟨perm, hp, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨rowLabelled_fuseNodesW segs e0 addr ent p.1 p.2 hx.1 hy.1,
        turnsLabelled_fuseNodesW segs e0 addr ent p.1 p.2 hp hx.1 hy.1 hx.2 hy.2⟩
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- **The elimination keeps the labels of the rows and of the values of every node.** -/
theorem labelled_eliminateW : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)),
    (∀ n ∈ nodes, RowLabelled P Cov segs n.1 ∧ TurnsLabelled P Cov n.2) →
    ∀ n ∈ eliminateW segs e0 addr ent k nodes, RowLabelled P Cov segs n.1 ∧ TurnsLabelled P Cov n.2
  | 0, _, h => h
  | k + 1, nodes, h => labelled_eliminateW k _ (labelled_elimStepW segs e0 addr ent nodes h)

/-- **The closure keeps the labels**: the tensor product of the remaining nodes. -/
theorem turnsLabelled_closeNodesW : ∀ nodes : List (List (ℕ × Bool) × NodeW R),
    (∀ n ∈ nodes, TurnsLabelled P Cov n.2) → TurnsLabelled P Cov (closeNodesW e0 nodes)
  | [], _ => fun t ht => by simp [closeNodesW] at ht
  | x :: rest, h => turnsLabelled_tensorW (h x List.mem_cons_self)
      (turnsLabelled_closeNodesW rest fun n hn => h n (List.mem_cons_of_mem _ hn))

end Elim

/-! ## The compiled expression of a state -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- **The oracle values of the compiled expression of a state read letters with labels in a set** (Section 14; each
segment refers to an interval of a ribbon), when those of its nodes do and the segments of the ports of its nodes
carry such letters: every node starts with its row and its values with shifted frames (`mem_nodesFrom`), the
elimination keeps the labels of the rows and of the values (`labelled_eliminateW`), and so does the closure. -/
theorem turnsLabelled_finalW (p : MacroState) (Cov : ℕ × ℕ → Prop)
    (hrow : RowLabelled (compressDeco progOf addrOf p) Cov (segsOf p) (p.1.2.2.flatMap (·.2)))
    (hnodes : ∀ v ∈ p.1.2.2, ∀ t ∈ nodeTurns p v, RefsLabelled (compressDeco progOf addrOf p) Cov t.2) :
    TurnsLabelled (compressDeco progOf addrOf p) Cov
      (finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) := by
  refine turnsLabelled_closeNodesW (progOf p).length _ fun n hn => ?_
  refine (labelled_eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) _ _ (fun n hn => ?_) n hn).2
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n hn
  exact ⟨fun q hq => hrow q (List.mem_flatMap.mpr ⟨v, hv, hq⟩), turnsLabelled_substW _ fun t ht => hnodes v hv t ht⟩

end Final

section Deco

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- **The oracle values of the instrumented compiled expression of the decorated replay read letters with labels in a
set** (Lemmas 14.34 and 14.37), when the oracle values of its nodes (`nodeTurnsOf` at the tables
`routeTabVOf`) do and the
segments of the ports of its nodes carry such letters: `turnsLabelled_finalW` at `decoFinalW`. -/
theorem turnsLabelled_decoFinalW (p : MacroState) (Cov : ℕ × ℕ → Prop)
    (hrow : RowLabelled (Dd.prog p) Cov (Dd.segsOf p) (p.1.2.2.flatMap (·.2)))
    (hnodes : ∀ v ∈ p.1.2.2, ∀ t ∈ nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail p v,
      RefsLabelled (Dd.prog p) Cov t.2) :
    TurnsLabelled (Dd.prog p) Cov (decoFinalW X NT T Dd hpos transportLabel coreOf rail p) :=
  turnsLabelled_finalW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf _ _ _ p Cov hrow hnodes

end Deco

end SymPlGH.Record.Direct
