module

public import SymPlGH.Even.Direct.TrackElimTables
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.DerivedCuts

/-!
# The tables of the tracking elimination of the decorated replay from the replay of the starts

Lemmas 14.34 and 14.37. In the decorated replay of a recipe datum
(`derivedDeco`) the segments of a ribbon are the leaf occurrences of its word in the replay of the starts with its
wrappers (`derivedSegs_wrapperAddr`, `occs_compressDeco_wrapperAddr`), one letter each. So the runs of a port as the
tracking elimination reads them (`portRunsOf`) are read off these occurrences (`ribOccs`, `portOcc`): their number,
and at every run read at a start of a list (`portRunsW`; for the tracking elimination the representative starts whose
labels no node starts, `resetLabelStarts`, Lemma 14.34, `portRunsOf_derived`) its entering flag, its letter, the
occurrence read at the port, and the exposed end at its position. The tables of the tracking elimination (`tracksOf`)
are these runs with the length of the program, the
wrappers of the ribbons and the number of ribbons (`tracksW`, `tracksOf_derived`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace CutGraph

section Words

variable (p : MacroState)

/-- **The leaf occurrences of the word of a ribbon** in the replay of the starts with its wrappers. -/
def ribOccs (e : ℕ) : List (ℕ × Bool) := (ribbonShadow p).occs (wrapperAddr p e)

/-- The ribbon occurrences are the occurrences of the program at the wrapper address. -/
theorem ribOccs_eq (e : ℕ) : ribOccs p e = (ribbonProgram p).occs (wrapperAddr p e) := by
  unfold ribOccs
  rw [ribbonProgram_eq_map, occs_map_mapLetter]

/-- **The occurrence read at a port position**: the occurrence of the ribbon at the position, reflected and turned at
a dual port. -/
def portOcc (q : ℕ × Bool) (j : ℕ) : ℕ × Bool :=
  if q.2 then (((ribOccs p q.1).getD ((ribOccs p q.1).length - 1 - j) (0, false)).1,
      !((ribOccs p q.1).getD ((ribOccs p q.1).length - 1 - j) (0, false)).2)
  else (ribOccs p q.1).getD j (0, false)

/-- **The exposed end at a port position**, at the vertex reading the port. -/
def runEndW (q : ℕ × Bool) (j : ℕ) : CEnd :=
  match portVertex p q with
  | some vk => exposedEnd p vk.1 vk.2 j
  | none => .term 0 0 0

/-- **The runs of a port from the replay of the starts**: the number of occurrences of its ribbon, and at every run
read at a start of the list `S` its entering flag, its letter and the exposed end at its position. -/
def portRunsW (S : List StrandStart) (q : ℕ × Bool) : TrackRuns :=
  ((ribOccs p q.1).length,
    ((List.range (ribOccs p q.1).length).filter fun j =>
      decide ((q.1, if q.2 then (ribOccs p q.1).length - 1 - j else j) ∈ S)).map fun j =>
      (j, (!(portOcc p q j).2, (((portOcc p q j).1, 0, (portOcc p q j).2), runEndW p q j))))

end Words

section Derived

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (p : MacroState)

/-- The address of the derived decoration is the wrapper address. -/
theorem addrOf_derived (e : ℕ) : (derivedDeco NT dd).addrOf p e = wrapperAddr p e := rfl

/-- The segments of the derived decoration at a wrapper address are the ribbon occurrences of `e`,
    each carrying its ribbon rank. -/
theorem segsAt_derived_wrapper (e : ℕ) :
    (derivedDeco NT dd).segsAt p (wrapperAddr p e) =
      (ribOccs p e).mapIdx fun i x => (x.1, x.2, x.2, ribbonRank NT dd p (ribbonOf p (wrapperAddr p e), i)) := by
  show derivedSegs NT dd p (wrapperAddr p e) = _
  rw [derivedSegs_wrapperAddr, ribOccs_eq, ← occs_compressDeco_wrapperAddr dd p e]
  rfl

/-- The number of port segments of the derived decoration is the number of ribbon occurrences. -/
theorem portSegs_length_ribOccs (q : ℕ × Bool) :
    ((derivedDeco NT dd).portSegs p q).length = (ribOccs p q.1).length := by
  rw [ReplayDeco.length_portSegs, addrOf_derived, segsAt_derived_wrapper, List.length_mapIdx]

/-- The segments of the derived decoration are the ribbon occurrences. -/
theorem segsOf_derived (e : ℕ) : (derivedDeco NT dd).segsOf p e = ribOccs p e := by
  unfold ReplayDeco.segsOf
  rw [addrOf_derived, segsAt_derived_wrapper]
  unfold segPairs
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]

/-- The port segment of the derived decoration is the port occurrence. -/
theorem portSegsW_derived (q : ℕ × Bool) (j : ℕ) (hj : j < (ribOccs p q.1).length) :
    (portSegsW ((derivedDeco NT dd).segsOf p) q).getD j (0, false) = portOcc p q j := by
  unfold portSegsW portOcc
  rw [segsOf_derived]
  split_ifs with hb
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by omega)]
    simp [List.getElem_reverse]
  · rfl

/-- The entry flag of the derived decoration is the negated direction of the port occurrence. -/
theorem entOf_derived (q : ℕ × Bool) (j : ℕ) (hj : j < (ribOccs p q.1).length) :
    ((derivedDeco NT dd).entOf p q).getD j false = !(portOcc p q j).2 := by
  unfold ReplayDeco.entOf ReplayDeco.portSegs portSegsAt portOcc
  rw [addrOf_derived, segsAt_derived_wrapper]
  split_ifs with hb
  · rw [List.getD_eq_getElem _ _ (by simpa [dualSegs] using hj)]
    have hk : (ribOccs p q.1).length - 1 - j < (ribOccs p q.1).length := by omega
    simp [dualSegs, List.getElem_reverse, List.getElem?_eq_getElem hk]
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
    simp only [List.getElem_map, List.getElem_mapIdx]

open Classical in
/-- **The representative starts read anew by the tracking elimination** (Lemma 14.34, `ReplayDeco.resetRun`): those
whose labels no node of the decorated replay starts. -/
def resetLabelStarts : List StrandStart :=
  (labelStarts p).filter fun s => decide (∀ lab ∈ positionLabel p s, ¬ (derivedDeco NT dd).NodeStarted NT p lab)

open Classical in
/-- The reset flag of the derived decoration at an index `j` in range is set exactly when the
    ribbon position at `j`, mirrored for a flipped port, is a reset label start. -/
theorem resetFlags_getD_derived (q : ℕ × Bool) (j : ℕ) (hj : j < (ribOccs p q.1).length) :
    ((derivedDeco NT dd).resetFlags NT p q).getD j false =
      decide ((q.1, if q.2 then (ribOccs p q.1).length - 1 - j else j) ∈ resetLabelStarts NT dd p) := by
  have hlen : ((derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p q.1)).length = (ribOccs p q.1).length := by
    rw [addrOf_derived, segsAt_derived_wrapper, List.length_mapIdx]
  refine Bool.eq_iff_iff.mpr ?_
  rw [ReplayDeco.resetFlags_getD, decide_eq_true_iff]
  unfold ReplayDeco.resetRun ReplayDeco.readRun resetLabelStarts
  rw [hlen, List.mem_filter, decide_eq_true_iff, portSegs_length_ribOccs]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hj, h.1, h.2⟩⟩

/-- The segments of a port in the decorated replay are one letter each. -/
theorem len_portSegs_derived (q : ℕ × Bool) :
    ∀ s ∈ (derivedDeco NT dd).portSegs p q, ((derivedDeco NT dd).prog p).len s.1 = 1 := by
  intro s hs
  have hocc : s.1 ∈ ((ribOccs p q.1).map Prod.fst) := by
    unfold ReplayDeco.portSegs portSegsAt at hs
    rw [addrOf_derived, segsAt_derived_wrapper] at hs
    split_ifs at hs
    · simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
      exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hs
      exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
  obtain ⟨x, hx, hxs⟩ := List.mem_map.mp hocc
  rw [← hxs]
  rw [ribOccs_eq, ← occs_compressDeco_wrapperAddr dd p q.1] at hx
  obtain ⟨-, a, ha⟩ := DecoProgram.occs_letter _ _ x hx
  show DecoProgram.len (compressDeco (derivedProg dd) wrapperAddr p) x.1 = 1
  rw [DecoProgram.len_eq_node, ha]
  rfl

/-- The run start of the derived decoration is the index. -/
theorem runStart_derived (q : ℕ × Bool) (j : ℕ) (hj : j ≤ (ribOccs p q.1).length) :
    runStart (derivedDeco NT dd) p q j = j := by
  unfold runStart
  have hu := len_portSegs_derived NT dd p q
  have hl := portSegs_length_ribOccs NT dd p q
  have key : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (k : ℕ), (∀ s ∈ l, ((derivedDeco NT dd).prog p).len s.1 = 1) →
      k ≤ l.length → ((l.map fun s => ((derivedDeco NT dd).prog p).len s.1).take k).sum = k := by
    intro l
    induction l with
    | nil => intro k _ hk; simp at hk; subst hk; rfl
    | cons s l ih =>
      intro k h hk
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
        rw [h s List.mem_cons_self, ih k (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) (by simp at hk; omega)]
        omega
  exact key _ j hu (by rw [hl]; exact hj)

/-- The run end of the derived decoration is the run end of the replay. -/
theorem runEndOf_derived (q : ℕ × Bool) (j : ℕ) (hj : j ≤ (ribOccs p q.1).length) :
    runEndOf (derivedDeco NT dd) p q j = runEndW p q j := by
  unfold runEndOf runEndW
  cases portVertex p q with
  | none => rfl
  | some vk =>
    show exposedEnd p vk.1 vk.2 (runStart (derivedDeco NT dd) p q j) = exposedEnd p vk.1 vk.2 j
    rw [runStart_derived NT dd p q j hj]

/-- **The runs of a port of the decorated replay are read off the replay of the starts**, at the representative
starts whose labels no node starts. -/
theorem portRunsOf_derived (q : ℕ × Bool) :
    portRunsOf NT (derivedDeco NT dd) p q = portRunsW p (resetLabelStarts NT dd p) q := by
  unfold portRunsOf portRunsW
  rw [portSegs_length_ribOccs]
  congr 1
  rw [List.filter_congr fun j hj => by rw [resetFlags_getD_derived NT dd p q j (List.mem_range.mp hj)]]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  rw [entOf_derived NT dd p q j hj', runEndOf_derived NT dd p q j hj'.le]
  unfold runLetterW
  rw [portSegsW_derived NT dd p q j hj']

/-- **The tables of the tracking elimination of the decorated replay from the replay of the starts**, the runs read at
the starts of a list `S`. -/
def tracksW (S : List StrandStart) (p : MacroState) : TrackTables where
  e0 := (derivedProg dd p).length
  addr := (trackRibs p).map fun e => (e, wrapperAddr p e)
  steps := p.1.ribbonNames.length
  runs := (trackPorts p).map fun q => (q, portRunsW p S q)

/-- The tracking tables of the derived decoration are the tracking tables of the replay. -/
theorem tracksOf_derived : tracksOf NT (derivedDeco NT dd) p = tracksW dd (resetLabelStarts NT dd p) p := by
  unfold tracksOf tracksW
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [portRunsOf_derived]

end Derived

end CutGraph

end SymPlGH.Record.Direct
