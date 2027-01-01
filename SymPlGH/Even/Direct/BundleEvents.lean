module

public import SymPlGH.Even.Direct.RecordHistory
public import SymPlGH.Even.Direct.FreshBase
public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.ChainStep
public import SymPlGH.Even.Direct.Leaf.LeafLaw
public import SymPlGH.Even.Direct.CopyPassage

/-!
# The wiring events of a bundled wire

Section 14 (the history of the wiring: for every event, the intervals of ribbons it cuts,
joins, turns or subdivides; at a join the two lists are concatenated, at a turn reversed and dualized): a join `[in₁,
in₂, out]` writes `in₁ in₂` on `out` in path order, a turn `[in, out]` the letters of `in` reversed,
with duals. A clearing (Section 14) and a corner pass (Lemmas 14.9 and 14.11) write a
bundled wire whose word is the concatenation of the words of a list of crossed ribbons `ξ`, each read forwards or as its
dual (`crossWord`). Its events (`bundleEvents`) turn every crossed ribbon read as its dual onto an auxiliary ribbon and
join the pieces in order through auxiliary ribbons, the last accumulated piece copied onto the bundled wire by a
continuation; every output is fresh. The replay of these events writes the concatenated word on the bundled wire
(`replay_bundleEvents`) and changes no other ribbon than the auxiliary ribbons and the wire.

The events of a clearing (`clearEvents`) add continuations of the bundled wire onto the middles of the moved chain
and its output; those of a corner pass (`passEvents`) a continuation onto the second bundle and a continuation of
every old ribbon of a passed leaf onto its renamed copy; the event of a slide (`slideEvents`) is a continuation of the
copied stem wire onto the new middle wire. All replays assume that the fresh names carry the empty labelled word.

* `turnPart`, `crossPiece`, `crossSteps`, `bundleEvents`, `contEvents`, `crossLength`, `clearEvents`, `passEvents`,
  `slideEvents`.
* `replay_crossSteps`, `replay_bundleEvents`, `replay_contEvents`, `replay_copyEvents`, `replay_clearEvents`,
  `replay_passEvents`.
* `wiringWellFormed_single`, `wiringWellFormed_append_apart`, `wiringWellFormed_crossSteps`,
  `wiringWellFormed_bundleEvents`, `wiringWellFormed_contEvents`, `wiringWellFormed_copyEvents`,
  `wiringWellFormed_clearEvents`, `wiringWellFormed_passEvents`, `wiringWellFormed_slideEvents`; the outputs
  (`bundleEvents_outputs`, `clearEvents_outputs`, `passEvents_outputs`) for `wiringWellFormed_append_of_base`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The turn of the `i`-th crossed ribbon onto the auxiliary ribbon `tmp (2i)`, if it is read as its dual (a crossing
`(e, true)`). -/
def turnPart (len tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) : List WiringEvent :=
  if !p.2 then [] else [(WiringEvent.turn,[(p.1,0,len p.1),(tmp (2 * i),0,len p.1)])]

/-- The ribbon holding the piece of the `i`-th crossed ribbon: the ribbon itself, or its turned auxiliary ribbon. -/
def crossPiece (tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) : ℕ := if !p.2 then p.1 else tmp (2 * i)

/-- The events of the crossed ribbons from the `i`-th on, the pieces before them accumulated on `acc` (`c` letters):
each piece is joined to the accumulator into the auxiliary ribbon `tmp (2i + 1)`, and the last accumulator is copied onto
the bundled wire `B`. -/
def crossSteps (len tmp : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → ℕ → List (ℕ × Bool) → List WiringEvent
  | _, acc, c, [] => [(WiringEvent.continuation,[(acc,0,c),(B,0,c)])]
  | i, acc, c, p :: ξ => turnPart len tmp i p ++
      [(WiringEvent.join,[(acc,0,c),(crossPiece tmp i p,0,len p.1),(tmp (2 * i + 1),0,c + len p.1)])] ++
      crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ

/-- **The events of a bundled wire** `B` on the crossed ribbons `ξ` (for Lemma 14.13): none if `ξ` is empty. -/
def bundleEvents (len tmp : ℕ → ℕ) (B : ℕ) : List (ℕ × Bool) → List WiringEvent
  | [] => []
  | p :: ξ => turnPart len tmp 0 p ++ crossSteps len tmp B 1 (crossPiece tmp 0 p) (len p.1) ξ


/-- A turn event writes the reversed dual slice of its input into its output. -/
theorem applyEvent_turn (L : ℕ → LabelledWord) (a b : WiringInterval) :
    applyEvent L (WiringEvent.turn,[a,b]) = writeInto L b ((sliceOf L a).reverse.map dualLabelled) := by
  simp [applyEvent,WiringEvent.turn,WiringEvent.cut,WiringEvent.join]

/-- A join event writes the concatenated slices of its two inputs into its output. -/
theorem applyEvent_join (L : ℕ → LabelledWord) (a b c : WiringInterval) :
    applyEvent L (WiringEvent.join,[a,b,c]) = writeInto L c (sliceOf L a ++ sliceOf L b) := by
  simp [applyEvent,WiringEvent.join,WiringEvent.cut]

/-- A continuation event copies the slice of its input into its output. -/
theorem applyEvent_continuation (L : ℕ → LabelledWord) (a b : WiringInterval) :
    applyEvent L (WiringEvent.continuation,[a,b]) = writeInto L b (sliceOf L a) := by
  simp [applyEvent,WiringEvent.continuation,WiringEvent.cut,WiringEvent.join,WiringEvent.turn,
    WiringEvent.subdivide]

/-- Writing a whole piece into an empty ribbon gives the piece. -/
theorem writeInto_fresh (L : ℕ → LabelledWord) (t n : ℕ) (piece : LabelledWord) (h : L t = []) :
    writeInto L (t,0,n) piece t = piece := by
  simp [writeInto,h]

/-- Writing into a ribbon leaves the other ribbons unchanged. -/
theorem writeInto_other (L : ℕ → LabelledWord) (iv : WiringInterval) (piece : LabelledWord) (x : ℕ) (h : x ≠ iv.1) :
    writeInto L iv piece x = L x := by
  simp [writeInto,Function.update_of_ne h]

/-- A slice covering the whole ribbon is the ribbon word. -/
theorem sliceOf_whole (L : ℕ → LabelledWord) (e n : ℕ) (h : (L e).length ≤ n) : sliceOf L (e,0,n) = L e := by
  simp [sliceOf,List.take_of_length_le h]

/-- The labels of the reversed dual-labelled list are the dual word of the labels. -/
theorem map_fst_dualLabelled (l : LabelledWord) :
    (l.reverse.map dualLabelled).map Prod.fst = WordNode.dualWord (l.map Prod.fst) := by
  simp [WordNode.dualWord,dualLabelled,Function.comp_def]

/-- **The replay of the join chain** (Section 14): from the `i`-th crossed ribbon on, with the accumulator `acc`
holding `c` letters, the bundled wire receives the accumulated word followed by the concatenated word of the rest,
and no ribbon other than the auxiliary ribbons from `tmp (2i)` on and the wire changes. -/
theorem replay_crossSteps (len tmp : ℕ → ℕ) (B : ℕ) (word : ℕ → Word) (inj : Function.Injective tmp) :
    ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ) (L : ℕ → LabelledWord), (L acc).length = c →
      (∀ p ∈ ξ, (L p.1).map Prod.fst = word p.1 ∧ len p.1 = (word p.1).length) →
      (∀ j, 2 * i ≤ j → L (tmp j) = []) → L B = [] →
      (∀ j, 2 * i ≤ j → tmp j ≠ acc ∧ tmp j ≠ B ∧ ∀ p ∈ ξ, tmp j ≠ p.1) → B ≠ acc → (∀ p ∈ ξ, B ≠ p.1) →
      (replayRecord L (crossSteps len tmp B i acc c ξ) B).map Prod.fst = (L acc).map Prod.fst ++ crossWord word ξ ∧
      ∀ x, x ≠ B → (∀ j, 2 * i ≤ j → x ≠ tmp j) → replayRecord L (crossSteps len tmp B i acc c ξ) x = L x := by
  intro ξ
  induction ξ with
  | nil =>
      intro i acc c L hacc _ _ hB _ Bacc _
      simp only [crossSteps,replayRecord,List.foldl_cons,List.foldl_nil,applyEvent_continuation,crossWord,
        List.flatMap_nil,List.append_nil]
      refine ⟨?_,fun x hx _ => writeInto_other _ _ _ x hx⟩
      rw [writeInto_fresh _ _ _ _ hB,sliceOf_whole _ _ _ (le_of_eq hacc)]
  | cons p ξ ih =>
      intro i acc c L hacc words freshT hB tmpNe Bacc Bξ
      obtain ⟨wp,lp⟩ := words p List.mem_cons_self
      have lenp : (L p.1).length = len p.1 := by rw [lp,← wp,List.length_map]
      -- the turn
      obtain ⟨L₁,hL₁⟩ : ∃ L₁, L₁ = replayRecord L (turnPart len tmp i p) := ⟨_,rfl⟩
      have t₁ : ∀ x, x ≠ tmp (2 * i) → L₁ x = L x := by
        intro x hx
        rw [hL₁]
        unfold turnPart
        split_ifs
        · rfl
        · simp only [replayRecord,List.foldl_cons,List.foldl_nil,applyEvent_turn]
          exact writeInto_other _ _ _ x hx
      have piece : (L₁ (crossPiece tmp i p)).map Prod.fst = portWord word p ∧
          (L₁ (crossPiece tmp i p)).length = len p.1 := by
        rw [hL₁]
        unfold turnPart crossPiece
        by_cases hp : p.2
        · simp only [hp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          rw [show replayRecord L [(WiringEvent.turn,[(p.1,0,len p.1),(tmp (2 * i),0,len p.1)])] =
              applyEvent L (WiringEvent.turn,[(p.1,0,len p.1),(tmp (2 * i),0,len p.1)]) from rfl,applyEvent_turn,
            writeInto_fresh _ _ _ _ (freshT (2 * i) le_rfl),sliceOf_whole _ _ _ (le_of_eq lenp),map_fst_dualLabelled,wp]
          simp [portWord,lenp,hp]
        · simp only [hp,Bool.not_false,Bool.false_eq_true,↓reduceIte,replayRecord,List.foldl_nil,portWord]
          exact ⟨wp,lenp⟩
      -- the join
      have ne₁ : tmp (2 * i + 1) ≠ tmp (2 * i) := fun h => by have := inj h; omega
      set L₂ := applyEvent L₁ (WiringEvent.join,[(acc,0,c),(crossPiece tmp i p,0,len p.1),
        (tmp (2 * i + 1),0,c + len p.1)]) with hL₂
      have accL₁ : L₁ acc = L acc := t₁ acc (Ne.symm (tmpNe (2 * i) le_rfl).1)
      have j₁ : L₂ (tmp (2 * i + 1)) = L acc ++ L₁ (crossPiece tmp i p) := by
        rw [hL₂,applyEvent_join,writeInto_fresh _ _ _ _ (by rw [t₁ _ ne₁]; exact freshT _ (by omega)),
          sliceOf_whole _ _ _ (by rw [accL₁,hacc]),sliceOf_whole _ _ _ (le_of_eq piece.2),accL₁]
      have j₂ : ∀ x, x ≠ tmp (2 * i + 1) → L₂ x = L₁ x := fun x hx => by
        rw [hL₂,applyEvent_join]; exact writeInto_other _ _ _ x hx
      have frame₂ : ∀ x, x ≠ tmp (2 * i) → x ≠ tmp (2 * i + 1) → L₂ x = L x := fun x h₁ h₂ => by
        rw [j₂ x h₂,t₁ x h₁]
      have rest := ih (i+1) (tmp (2 * i + 1)) (c + len p.1) L₂ (by rw [j₁,List.length_append,hacc,piece.2])
        (fun q hq => by
          rw [frame₂ q.1 (fun h => (tmpNe (2 * i) le_rfl).2.2 q (List.mem_cons_of_mem _ hq) h.symm)
            (fun h => (tmpNe (2 * i + 1) (by omega)).2.2 q (List.mem_cons_of_mem _ hq) h.symm)]
          exact words q (List.mem_cons_of_mem _ hq))
        (fun j hj => by
          rw [frame₂ _ (fun h => by have := inj h; omega) (fun h => by have := inj h; omega)]
          exact freshT j (by omega))
        (by rw [frame₂ B (fun h => (tmpNe (2 * i) le_rfl).2.1 h.symm) (fun h => (tmpNe (2 * i + 1) (by omega)).2.1 h.symm)]
            exact hB)
        (fun j hj => ⟨fun h => by have := inj h; omega,(tmpNe j (by omega)).2.1,
          fun q hq => (tmpNe j (by omega)).2.2 q (List.mem_cons_of_mem _ hq)⟩)
        (fun h => (tmpNe (2 * i + 1) (by omega)).2.1 h.symm) (fun q hq => Bξ q (List.mem_cons_of_mem _ hq))
      have split : crossSteps len tmp B i acc c (p :: ξ) = turnPart len tmp i p ++
          [(WiringEvent.join,[(acc,0,c),(crossPiece tmp i p,0,len p.1),(tmp (2 * i + 1),0,c + len p.1)])] ++
          crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ := rfl
      have rr : replayRecord L (crossSteps len tmp B i acc c (p :: ξ)) =
          replayRecord L₂ (crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ) := by
        rw [split,replayRecord_append,replayRecord_append,← hL₁]
        rfl
      rw [rr]
      refine ⟨?_,fun x hx hj => ?_⟩
      · rw [rest.1,j₁,List.map_append,piece.1]
        simp [crossWord,List.append_assoc]
      · rw [rest.2 x hx (fun j hj' => hj j (by omega)),frame₂ x (hj _ le_rfl) (hj _ (by omega))]


/-- The replay of the turn of one crossed ribbon: the piece holds the word read at its port, and only the auxiliary ribbon
`tmp (2i)` changes. -/
theorem replay_turnPart (len tmp : ℕ → ℕ) (word : ℕ → Word) (i : ℕ) (p : ℕ × Bool) (L : ℕ → LabelledWord)
    (wp : (L p.1).map Prod.fst = word p.1) (lp : len p.1 = (word p.1).length) (fresh : L (tmp (2 * i)) = []) :
    ((replayRecord L (turnPart len tmp i p)) (crossPiece tmp i p)).map Prod.fst = portWord word p ∧
      ((replayRecord L (turnPart len tmp i p)) (crossPiece tmp i p)).length = len p.1 ∧
      ∀ x, x ≠ tmp (2 * i) → replayRecord L (turnPart len tmp i p) x = L x := by
  have lenp : (L p.1).length = len p.1 := by rw [lp,← wp,List.length_map]
  unfold turnPart crossPiece
  by_cases hp : p.2
  · simp only [hp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rw [show replayRecord L [(WiringEvent.turn,[(p.1,0,len p.1),(tmp (2 * i),0,len p.1)])] =
        applyEvent L (WiringEvent.turn,[(p.1,0,len p.1),(tmp (2 * i),0,len p.1)]) from rfl,applyEvent_turn]
    refine ⟨?_,?_,fun x hx => writeInto_other _ _ _ x hx⟩
    · rw [writeInto_fresh _ _ _ _ fresh,sliceOf_whole _ _ _ (le_of_eq lenp),map_fst_dualLabelled,wp]
      simp [portWord,hp]
    · rw [writeInto_fresh _ _ _ _ fresh,sliceOf_whole _ _ _ (le_of_eq lenp)]
      simp [lenp]
  · simp only [hp,Bool.not_false,Bool.false_eq_true,↓reduceIte,replayRecord,List.foldl_nil,portWord]
    exact ⟨wp,lenp,fun _ _ => trivial⟩

/-- **The replay of the events of a bundled wire** (Section 14): the wire receives the concatenated word of the crossed
ribbons, and no ribbon other than the auxiliary ribbons and the wire changes. -/
theorem replay_bundleEvents (len tmp : ℕ → ℕ) (B : ℕ) (word : ℕ → Word) (inj : Function.Injective tmp)
    (ξ : List (ℕ × Bool)) (L : ℕ → LabelledWord)
    (words : ∀ p ∈ ξ, (L p.1).map Prod.fst = word p.1 ∧ len p.1 = (word p.1).length)
    (freshT : ∀ j, L (tmp j) = []) (hB : L B = []) (tmpNe : ∀ j, tmp j ≠ B ∧ ∀ p ∈ ξ, tmp j ≠ p.1)
    (Bξ : ∀ p ∈ ξ, B ≠ p.1) :
    (replayRecord L (bundleEvents len tmp B ξ) B).map Prod.fst = crossWord word ξ ∧
      ∀ x, x ≠ B → (∀ j, x ≠ tmp j) → replayRecord L (bundleEvents len tmp B ξ) x = L x := by
  rcases ξ with _ | ⟨p,rest⟩
  · simp [bundleEvents,replayRecord,hB,crossWord]
  obtain ⟨wp,lp⟩ := words p List.mem_cons_self
  obtain ⟨pw,pl,frame⟩ := replay_turnPart len tmp word 0 p L wp lp (freshT 0)
  set L₁ := replayRecord L (turnPart len tmp 0 p) with hL₁
  have accNe : ∀ j, 2 * 1 ≤ j → tmp j ≠ crossPiece tmp 0 p := fun j hj h => by
    unfold crossPiece at h
    split_ifs at h
    · exact (tmpNe j).2 p List.mem_cons_self h
    · have := inj h; omega
  have rest' := replay_crossSteps len tmp B word inj rest 1 (crossPiece tmp 0 p) (len p.1) L₁ pl
    (fun q hq => by
      rw [frame q.1 (fun h => (tmpNe 0).2 q (List.mem_cons_of_mem _ hq) h.symm)]
      exact words q (List.mem_cons_of_mem _ hq))
    (fun j hj => by rw [frame _ (fun h => by have := inj h; omega)]; exact freshT j)
    (by rw [frame B (fun h => (tmpNe 0).1 h.symm)]; exact hB)
    (fun j hj => ⟨accNe j hj,(tmpNe j).1,fun q hq => (tmpNe j).2 q (List.mem_cons_of_mem _ hq)⟩)
    (fun h => by
      unfold crossPiece at h
      split_ifs at h
      · exact Bξ p List.mem_cons_self h
      · exact (tmpNe 0).1 h.symm)
    (fun q hq => Bξ q (List.mem_cons_of_mem _ hq))
  have rr : replayRecord L (bundleEvents len tmp B (p :: rest)) =
      replayRecord L₁ (crossSteps len tmp B 1 (crossPiece tmp 0 p) (len p.1) rest) := by
    simp only [bundleEvents,replayRecord_append,hL₁]
  rw [rr]
  refine ⟨?_,fun x hx hj => ?_⟩
  · rw [rest'.1,pw]
    simp [crossWord]
  · rw [rest'.2 x hx (fun j _ => hj j),frame x (hj _)]


/-- Continuations of the whole word of `src` (`n` letters) onto each of the ribbons `outs`. -/
def contEvents (src n : ℕ) (outs : List ℕ) : List WiringEvent :=
  outs.map fun w => (WiringEvent.continuation,[(src,0,n),(w,0,n)])

/-- **The replay of continuations onto fresh ribbons**: each of them receives the word of `src`; no other ribbon
changes. -/
theorem replay_contEvents (src n : ℕ) : ∀ (outs : List ℕ) (L : ℕ → LabelledWord), (L src).length ≤ n →
    src ∉ outs → outs.Nodup → (∀ w ∈ outs, L w = []) →
    (∀ w ∈ outs, replayRecord L (contEvents src n outs) w = L src) ∧
      ∀ x, x ∉ outs → replayRecord L (contEvents src n outs) x = L x
  | [], L, _, _, _, _ => ⟨fun w hw => absurd hw List.not_mem_nil,fun _ _ => rfl⟩
  | w :: outs, L, hn, hs, nd, fresh => by
      have sw : src ≠ w := fun h => hs (h ▸ List.mem_cons_self)
      set L₁ := applyEvent L (WiringEvent.continuation,[(src,0,n),(w,0,n)]) with hL₁
      have e₁ : L₁ w = L src := by
        rw [hL₁,applyEvent_continuation,writeInto_fresh _ _ _ _ (fresh w List.mem_cons_self),sliceOf_whole _ _ _ hn]
      have o₁ : ∀ x, x ≠ w → L₁ x = L x := fun x hx => by rw [hL₁,applyEvent_continuation]; exact writeInto_other _ _ _ x hx
      have nd' := List.nodup_cons.mp nd
      have rest := replay_contEvents src n outs L₁ (by rw [o₁ src sw]; exact hn) (fun h => hs (List.mem_cons_of_mem _ h))
        nd'.2 (fun v hv => by rw [o₁ v (fun h => nd'.1 (h ▸ hv))]; exact fresh v (List.mem_cons_of_mem _ hv))
      have rr : replayRecord L (contEvents src n (w :: outs)) = replayRecord L₁ (contEvents src n outs) := rfl
      rw [rr]
      refine ⟨fun v hv => ?_,fun x hx => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · rw [rest.2 v nd'.1,e₁]
        · rw [rest.1 v hv,o₁ src sw]
      · rw [rest.2 x (fun h => hx (List.mem_cons_of_mem _ h)),o₁ x (fun h => hx (h ▸ List.mem_cons_self))]

/-- The number of letters of the concatenated word of the crossed ribbons. -/
def crossLength (len : ℕ → ℕ) (ξ : List (ℕ × Bool)) : ℕ := (ξ.map fun p => len p.1).sum

/-- **The events of a clearing** (for Lemma 14.13): the bundled wire `B` on the crossings of the cleared chain, and
continuations of it onto the middles of the moved chain and its output `B'`. -/
def clearEvents (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) : List WiringEvent :=
  bundleEvents len tmp B (chainCross links) ++ contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B'])

/-- **The events of a corner pass** (for Lemma 14.13): the bundled wire `B` on the crossings of the
passed path, a continuation of it onto `B'`, and a continuation of every old ribbon of a passed leaf onto its renamed
copy. -/
def passEvents (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) : List WiringEvent :=
  bundleEvents len tmp B (pathCrossings fs) ++ contEvents B (crossLength len (pathCrossings fs)) [B'] ++
    (fs.flatMap leafOld).map fun e => (WiringEvent.continuation,[(e,0,len e),(σ e,0,len e)])

/-- **The event of a slide** (for Lemma 14.13): the new wire `ym` between the cut strip and the copied strip is a
continuation of the wire `y₂`. -/
def slideEvents (len : ℕ → ℕ) (y₂ ym : ℕ) : List WiringEvent :=
  [(WiringEvent.continuation,[(y₂,0,len y₂),(ym,0,len y₂)])]


/-- Continuations of whole words, each from its source onto its own fresh ribbon. -/
theorem replay_copyEvents (len : ℕ → ℕ) (f : ℕ → ℕ) : ∀ (srcs : List ℕ) (L : ℕ → LabelledWord),
    (∀ e ∈ srcs, (L e).length ≤ len e) → (srcs.map f).Nodup → (∀ e ∈ srcs, ∀ e' ∈ srcs, f e ≠ e') →
    (∀ e ∈ srcs, L (f e) = []) →
    (∀ e ∈ srcs, replayRecord L (srcs.map fun e => (WiringEvent.continuation,[(e,0,len e),(f e,0,len e)])) (f e) =
      L e) ∧
      ∀ x, x ∉ srcs.map f → replayRecord L (srcs.map fun e =>
        (WiringEvent.continuation,[(e,0,len e),(f e,0,len e)])) x = L x
  | [], L, _, _, _, _ => ⟨fun e he => absurd he List.not_mem_nil,fun _ _ => rfl⟩
  | e :: srcs, L, hn, nd, apart, fresh => by
      set L₁ := applyEvent L (WiringEvent.continuation,[(e,0,len e),(f e,0,len e)]) with hL₁
      have e₁ : L₁ (f e) = L e := by
        rw [hL₁,applyEvent_continuation,writeInto_fresh _ _ _ _ (fresh e List.mem_cons_self),
          sliceOf_whole _ _ _ (hn e List.mem_cons_self)]
      have o₁ : ∀ x, x ≠ f e → L₁ x = L x := fun x hx => by
        rw [hL₁,applyEvent_continuation]; exact writeInto_other _ _ _ x hx
      have nd' := List.nodup_cons.mp (by simpa using nd : (f e :: srcs.map f).Nodup)
      have rest := replay_copyEvents len f srcs L₁
        (fun e' he' => by
          rw [o₁ e' (fun h => apart e List.mem_cons_self e' (List.mem_cons_of_mem _ he') h.symm)]
          exact hn e' (List.mem_cons_of_mem _ he'))
        nd'.2 (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun e' he' => by
          rw [o₁ _ (fun h => nd'.1 (h ▸ List.mem_map_of_mem he'))]
          exact fresh e' (List.mem_cons_of_mem _ he'))
      have rr : replayRecord L ((e :: srcs).map fun e => (WiringEvent.continuation,[(e,0,len e),(f e,0,len e)])) =
          replayRecord L₁ (srcs.map fun e => (WiringEvent.continuation,[(e,0,len e),(f e,0,len e)])) := rfl
      rw [rr]
      refine ⟨fun v hv => ?_,fun x hx => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · rw [rest.2 (f v) nd'.1,e₁]
        · rw [rest.1 v hv,o₁ v (fun h => apart e List.mem_cons_self v (List.mem_cons_of_mem _ hv) h.symm)]
      · have hx' : x ∉ srcs.map f := fun h => hx (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h)
        rw [rest.2 x hx',o₁ x (fun h => hx (by simp [h]))]

/-- The crossing length is the length of the crossing word when the lengths are the word lengths. -/
theorem crossLength_eq (len : ℕ → ℕ) (word : ℕ → Word) (ξ : List (ℕ × Bool))
    (hl : ∀ p ∈ ξ, len p.1 = (word p.1).length) : crossLength len ξ = (crossWord word ξ).length := by
  induction ξ with
  | nil => rfl
  | cons p ξ ih =>
      simp only [crossLength,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)),hl p List.mem_cons_self]
      simp only [crossWord,List.flatMap_cons,List.length_append]
      by_cases hp : p.2 <;> simp [portWord,WordNode.dualWord,hp]

/-- **The replay of the events of a clearing** (Section 14): the bundled wire, the middles of the moved chain
and its output receive the concatenated word of the cleared chain; only these ribbons and the auxiliary ribbons change. -/
theorem replay_clearEvents (len tmp : ℕ → ℕ) (word : ℕ → Word) (inj : Function.Injective tmp)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) (L : ℕ → LabelledWord)
    (words : ∀ p ∈ chainCross links, (L p.1).map Prod.fst = word p.1 ∧ len p.1 = (word p.1).length)
    (freshT : ∀ j, L (tmp j) = []) (fresh : ∀ w ∈ B :: (chainMiddles ts ++ [B']), L w = [])
    (nd : (B :: (chainMiddles ts ++ [B'])).Nodup)
    (tmpNe : ∀ j, (∀ w ∈ B :: (chainMiddles ts ++ [B']), tmp j ≠ w) ∧ ∀ p ∈ chainCross links, tmp j ≠ p.1)
    (outNe : ∀ w ∈ B :: (chainMiddles ts ++ [B']), ∀ p ∈ chainCross links, w ≠ p.1) :
    (∀ w ∈ B :: (chainMiddles ts ++ [B']),
      (replayRecord L (clearEvents len tmp links ts B B') w).map Prod.fst = crossWord word (chainCross links)) ∧
    ∀ x, x ∉ B :: (chainMiddles ts ++ [B']) → (∀ j, x ≠ tmp j) →
      replayRecord L (clearEvents len tmp links ts B B') x = L x := by
  have nd' := List.nodup_cons.mp nd
  obtain ⟨bw,bo⟩ := replay_bundleEvents len tmp B word inj (chainCross links) L words freshT
    (fresh B List.mem_cons_self) (fun j => ⟨(tmpNe j).1 B List.mem_cons_self,(tmpNe j).2⟩)
    (outNe B List.mem_cons_self)
  set L₁ := replayRecord L (bundleEvents len tmp B (chainCross links)) with hL₁
  have lenB : (L₁ B).length ≤ crossLength len (chainCross links) := by
    rw [crossLength_eq len word _ (fun p hp => (words p hp).2),← bw,List.length_map]
  obtain ⟨cw,co⟩ := replay_contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B']) L₁ lenB nd'.1
    nd'.2 (fun w hw => by
      rw [bo w (fun h => nd'.1 (h ▸ hw)) (fun j h => (tmpNe j).1 w (List.mem_cons_of_mem _ hw) h.symm)]
      exact fresh w (List.mem_cons_of_mem _ hw))
  have rr : replayRecord L (clearEvents len tmp links ts B B') =
      replayRecord L₁ (contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B'])) := by
    simp only [clearEvents,replayRecord_append,hL₁]
  rw [rr]
  refine ⟨fun w hw => ?_,fun x hx hj => ?_⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · rw [co w nd'.1,bw]
    · rw [cw w hw,bw]
  · rw [co x (fun h => hx (List.mem_cons_of_mem _ h)),bo x (fun h => hx (h ▸ List.mem_cons_self)) hj]


/-- **The replay of the events of a corner pass** (Section 14): the bundled wire and its continuation `B'`
receive the concatenated word of the crossings of the passed path, and every renamed old ribbon of a passed leaf the
word of its original; only these ribbons and the auxiliary ribbons change. -/
theorem replay_passEvents (len tmp σ : ℕ → ℕ) (word : ℕ → Word) (inj : Function.Injective tmp)
    (fs : List FringeLeaf) (B B' : ℕ) (L : ℕ → LabelledWord)
    (words : ∀ e ∈ fs.flatMap leafOld, (L e).map Prod.fst = word e ∧ len e = (word e).length)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = []) (BB' : B ≠ B')
    (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ (∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e))
    (outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e') :
    (replayRecord L (passEvents len tmp σ fs B B') B).map Prod.fst = crossWord word (pathCrossings fs) ∧
    (replayRecord L (passEvents len tmp σ fs B B') B').map Prod.fst = crossWord word (pathCrossings fs) ∧
    (∀ e ∈ fs.flatMap leafOld, (replayRecord L (passEvents len tmp σ fs B B') (σ e)).map Prod.fst = word e) ∧
    ∀ x, x ≠ B → x ≠ B' → x ∉ (fs.flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
      replayRecord L (passEvents len tmp σ fs B B') x = L x := by
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  obtain ⟨bw,bo⟩ := replay_bundleEvents len tmp B word inj (pathCrossings fs) L
    (fun p hp => words p.1 (crossMem p hp)) freshT freshB
    (fun j => ⟨(tmpNe j).1,fun p hp => ((tmpNe j).2.2 p.1 (crossMem p hp)).1⟩)
    (fun p hp => (outNe p.1 (crossMem p hp)).1)
  set L₁ := replayRecord L (bundleEvents len tmp B (pathCrossings fs)) with hL₁
  have lenB : (L₁ B).length ≤ crossLength len (pathCrossings fs) := by
    rw [crossLength_eq len word _ (fun p hp => (words p.1 (crossMem p hp)).2),← bw,List.length_map]
  obtain ⟨cw,co⟩ := replay_contEvents B (crossLength len (pathCrossings fs)) [B'] L₁ lenB (by simpa using BB')
    (List.nodup_singleton _) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      rw [bo _ (Ne.symm BB') (fun j h => (tmpNe j).2.1 h.symm)]; exact freshB')
  set L₂ := replayRecord L₁ (contEvents B (crossLength len (pathCrossings fs)) [B']) with hL₂
  have keepOld : ∀ e ∈ fs.flatMap leafOld, L₂ e = L e := fun e he => by
    rw [co e (by simpa using (outNe e he).2.1.symm),bo e (outNe e he).1.symm
      (fun j h => ((tmpNe j).2.2 e he).1 h.symm)]
  obtain ⟨σw,σo⟩ := replay_copyEvents len σ (fs.flatMap leafOld) L₂
    (fun e he => by rw [keepOld e he,(words e he).2,← (words e he).1,List.length_map]) ndσ
    (fun a ha b hb => (outNe a ha).2.2.2.2 b hb)
    (fun e he => by
      rw [co (σ e) (by simpa using (outNe e he).2.2.2.1.symm),bo (σ e) (outNe e he).2.2.1.symm
        (fun j h => ((tmpNe j).2.2 e he).2 h.symm)]
      exact freshσ e he)
  have rr : replayRecord L (passEvents len tmp σ fs B B') =
      replayRecord L₂ ((fs.flatMap leafOld).map fun e => (WiringEvent.continuation,[(e,0,len e),(σ e,0,len e)])) := by
    simp only [passEvents,replayRecord_append,hL₁,hL₂]
  rw [rr]
  refine ⟨?_,?_,fun e he => ?_,fun x hx hx' hσ hj => ?_⟩
  · rw [σo B (fun h => by obtain ⟨e,he,h'⟩ := List.mem_map.mp h; exact (outNe e he).2.2.1 h'.symm),
      co B (by simpa using BB'),bw]
  · rw [σo B' (fun h => by obtain ⟨e,he,h'⟩ := List.mem_map.mp h; exact (outNe e he).2.2.2.1 h'.symm),
      cw B' List.mem_cons_self,bw]
  · rw [σw e he,keepOld e he]; exact (words e he).1
  · rw [σo x hσ,co x (by simpa using hx'),bo x hx hj]


/-- **One event is a well-formed record** when it has its shape and writes none of its own inputs (unless it is a
continuation onto itself). -/
theorem wiringWellFormed_single (ev : WiringEvent) (sh : ev.Shaped)
    (own : ∀ out ∈ ev.outputs, ∀ iv ∈ ev.inputs, iv.1 = out.1 → ev.IsIdentity) : WiringWellFormed [ev] := by
  refine ⟨fun e he => by rw [List.mem_singleton.mp he]; exact sh,fun i j hi hj => ?_,fun i j hi hj => ?_⟩
  · simp at hi; omega
  · simp only [List.length_singleton] at hi
    have i0 : i = 0 := by omega
    have j0 : j = 0 := by omega
    subst i0; subst j0
    exact own

/-- Appending a list of events whose outputs are not named by the earlier events keeps the record well formed. -/
theorem wiringWellFormed_append_apart (l₁ l₂ : List WiringEvent) (w₁ : WiringWellFormed l₁) (w₂ : WiringWellFormed l₂)
    (apart : ∀ ev ∈ l₂, ∀ out ∈ ev.outputs, ∀ ev' ∈ l₁, ∀ iv ∈ ev'.2, iv.1 ≠ out.1) :
    WiringWellFormed (l₁ ++ l₂) :=
  wiringWellFormed_append l₁ l₂ w₁ w₂ (fun ev hev _ out hout ev' hev' iv hiv => apart ev hev out hout ev' hev' iv hiv)
    (fun ev hev out hout ev' hev' iv hiv e => absurd e (apart ev hev out hout ev' hev' iv
      (WiringEvent.mem_of_mem_inputs hiv)))

/-- The ribbons named by the events of the join chain. -/
theorem crossSteps_names (len tmp : ℕ → ℕ) (B : ℕ) : ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ),
    ∀ ev ∈ crossSteps len tmp B i acc c ξ, ∀ iv ∈ ev.2,
      iv.1 = acc ∨ iv.1 = B ∨ (∃ p ∈ ξ, iv.1 = p.1) ∨ ∃ j, 2 * i ≤ j ∧ iv.1 = tmp j
  | [], i, acc, c, ev, hev, iv, hiv => by
      simp only [crossSteps,List.mem_singleton] at hev
      subst hev
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | p :: ξ, i, acc, c, ev, hev, iv, hiv => by
      simp only [crossSteps,List.mem_append,List.mem_singleton] at hev
      rcases hev with (hev | rfl) | hev
      · unfold turnPart at hev
        split_ifs at hev
        · exact absurd hev List.not_mem_nil
        · rw [List.mem_singleton] at hev; subst hev
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
          rcases hiv with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨p,List.mem_cons_self,rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨2 * i,le_rfl,rfl⟩))
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
        rcases hiv with rfl | rfl | rfl
        · exact Or.inl rfl
        · unfold crossPiece; split_ifs
          · exact Or.inr (Or.inr (Or.inl ⟨p,List.mem_cons_self,rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨2 * i,le_rfl,rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨2 * i + 1,by omega,rfl⟩))
      · rcases crossSteps_names len tmp B ξ (i+1) _ _ ev hev iv hiv with h | h | ⟨q,hq,h⟩ | ⟨j,hj,h⟩
        · exact Or.inr (Or.inr (Or.inr ⟨2 * i + 1,by omega,h⟩))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨q,List.mem_cons_of_mem _ hq,h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j,by omega,h⟩))

/-- The ribbons written by the events of the join chain: the wire and the auxiliary ribbons from `tmp (2i)` on. -/
theorem crossSteps_outputs (len tmp : ℕ → ℕ) (B : ℕ) : ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ),
    ∀ ev ∈ crossSteps len tmp B i acc c ξ, ∀ out ∈ ev.outputs, out.1 = B ∨ ∃ j, 2 * i ≤ j ∧ out.1 = tmp j
  | [], i, acc, c, ev, hev, out, hout => by
      simp only [crossSteps,List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
      subst hout; exact Or.inl rfl
  | p :: ξ, i, acc, c, ev, hev, out, hout => by
      simp only [crossSteps,List.mem_append,List.mem_singleton] at hev
      rcases hev with (hev | rfl) | hev
      · unfold turnPart at hev
        split_ifs at hev
        · exact absurd hev List.not_mem_nil
        · rw [List.mem_singleton] at hev; subst hev
          simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.turn,WiringEvent.join] at hout
          subst hout; exact Or.inr ⟨2 * i,le_rfl,rfl⟩
      · simp [WiringEvent.outputs,WiringEvent.inputCount] at hout
        subst hout; exact Or.inr ⟨2 * i + 1,by omega,rfl⟩
      · rcases crossSteps_outputs len tmp B ξ (i+1) _ _ ev hev out hout with h | ⟨j,hj,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,by omega,h⟩


/-- A turn event between intervals of equal length is well formed. -/
theorem wf_turn (a b : WiringInterval) (hl : a.2.2 = b.2.2) (ne : a.1 ≠ b.1) :
    WiringWellFormed [(WiringEvent.turn,[a,b])] :=
  wiringWellFormed_single _ (Or.inr (Or.inr (Or.inl ⟨rfl,a,b,rfl,hl⟩))) (fun out hout iv hiv e => by
    simp [WiringEvent.outputs,WiringEvent.inputs,WiringEvent.inputCount,WiringEvent.turn,WiringEvent.join] at hout hiv
    subst hout; subst hiv; exact absurd e ne)

/-- A join event whose output length is the sum of its input lengths is well formed. -/
theorem wf_join (a b c : WiringInterval) (hl : a.2.2 + b.2.2 = c.2.2) (ne₁ : a.1 ≠ c.1) (ne₂ : b.1 ≠ c.1) :
    WiringWellFormed [(WiringEvent.join,[a,b,c])] :=
  wiringWellFormed_single _ (Or.inr (Or.inl ⟨rfl,a,b,c,rfl,hl⟩)) (fun out hout iv hiv e => by
    simp [WiringEvent.outputs,WiringEvent.inputs,WiringEvent.inputCount] at hout hiv
    subst hout
    rcases hiv with rfl | rfl
    · exact absurd e ne₁
    · exact absurd e ne₂)

/-- A continuation event between intervals of equal length is well formed. -/
theorem wf_continuation (a b : WiringInterval) (hl : a.2.2 = b.2.2) (ne : a.1 ≠ b.1) :
    WiringWellFormed [(WiringEvent.continuation,[a,b])] :=
  wiringWellFormed_single _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,a,b,rfl,hl⟩)))) (fun out hout iv hiv e => by
    simp [WiringEvent.outputs,WiringEvent.inputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join]
      at hout hiv
    subst hout; subst hiv; exact absurd e ne)

/-- **The join chain is a well-formed record** (Section 14). -/
theorem wiringWellFormed_crossSteps (len tmp : ℕ → ℕ) (B : ℕ) (inj : Function.Injective tmp) :
    ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ),
      (∀ j, 2 * i ≤ j → tmp j ≠ acc ∧ tmp j ≠ B ∧ ∀ p ∈ ξ, tmp j ≠ p.1) → B ≠ acc → (∀ p ∈ ξ, B ≠ p.1) →
      WiringWellFormed (crossSteps len tmp B i acc c ξ)
  | [], i, acc, c, _, Bacc, _ => wf_continuation _ _ rfl (Ne.symm Bacc)
  | p :: ξ, i, acc, c, tmpNe, Bacc, Bξ => by
      have pieceNe : ∀ j, 2 * i + 1 ≤ j → tmp j ≠ crossPiece tmp i p := fun j hj h => by
        unfold crossPiece at h; split_ifs at h
        · exact (tmpNe j (by omega)).2.2 p List.mem_cons_self h
        · have := inj h; omega
      have wT : WiringWellFormed (turnPart len tmp i p) := by
        unfold turnPart; split_ifs
        · exact wiringWellFormed_nil
        · exact wf_turn _ _ rfl (fun h => (tmpNe (2 * i) le_rfl).2.2 p List.mem_cons_self h.symm)
      have wJ := wf_join (acc,0,c) (crossPiece tmp i p,0,len p.1) (tmp (2 * i + 1),0,c + len p.1) rfl
        (fun h => (tmpNe (2 * i + 1) (by omega)).1 h.symm) (fun h => pieceNe (2 * i + 1) le_rfl h.symm)
      have tNames : ∀ ev ∈ turnPart len tmp i p, ∀ iv ∈ ev.2, iv.1 = p.1 ∨ iv.1 = tmp (2 * i) := by
        intro ev hev iv hiv
        unfold turnPart at hev; split_ifs at hev
        · exact absurd hev List.not_mem_nil
        · rw [List.mem_singleton] at hev; subst hev
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
          rcases hiv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      have wTJ := wiringWellFormed_append_apart _ _ wT wJ (fun ev hev out hout ev' hev' iv hiv e => by
        rw [List.mem_singleton] at hev; subst hev
        simp [WiringEvent.outputs,WiringEvent.inputCount] at hout
        subst hout
        rcases tNames ev' hev' iv hiv with h | h <;> rw [h] at e
        · exact (tmpNe (2 * i + 1) (by omega)).2.2 p List.mem_cons_self e.symm
        · have := inj e; omega)
      have wR := wiringWellFormed_crossSteps len tmp B inj ξ (i+1) (tmp (2 * i + 1)) (c + len p.1)
        (fun j hj => ⟨fun h => by have := inj h; omega,(tmpNe j (by omega)).2.1,
          fun q hq => (tmpNe j (by omega)).2.2 q (List.mem_cons_of_mem _ hq)⟩)
        (fun h => (tmpNe (2 * i + 1) (by omega)).2.1 h.symm) (fun q hq => Bξ q (List.mem_cons_of_mem _ hq))
      have split : crossSteps len tmp B i acc c (p :: ξ) = (turnPart len tmp i p ++
          [(WiringEvent.join,[(acc,0,c),(crossPiece tmp i p,0,len p.1),(tmp (2 * i + 1),0,c + len p.1)])]) ++
          crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ := rfl
      rw [split]
      refine wiringWellFormed_append_apart _ _ wTJ wR (fun ev hev out hout ev' hev' iv hiv e => ?_)
      have hname : iv.1 = p.1 ∨ iv.1 = tmp (2 * i) ∨ iv.1 = acc ∨ iv.1 = crossPiece tmp i p ∨
          iv.1 = tmp (2 * i + 1) := by
        rcases List.mem_append.mp hev' with h | h
        · rcases tNames ev' h iv hiv with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · rw [List.mem_singleton] at h; subst h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
          rcases hiv with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases crossSteps_outputs len tmp B ξ (i+1) _ _ ev hev out hout with ho | ⟨j,hj,ho⟩ <;> rw [ho] at e
      · rcases hname with h | h | h | h | h <;> rw [h] at e
        · exact Bξ p List.mem_cons_self e.symm
        · exact (tmpNe (2 * i) le_rfl).2.1 e
        · exact Bacc e.symm
        · unfold crossPiece at e; split_ifs at e
          · exact Bξ p List.mem_cons_self e.symm
          · exact (tmpNe (2 * i) le_rfl).2.1 e
        · exact (tmpNe (2 * i + 1) (by omega)).2.1 e
      · rcases hname with h | h | h | h | h <;> rw [h] at e
        · exact (tmpNe j (by omega)).2.2 p List.mem_cons_self e.symm
        · have := inj e; omega
        · exact (tmpNe j (by omega)).1 e.symm
        · exact pieceNe j (by omega) e.symm
        · have := inj e; omega


/-- The ribbons named by the events of a bundled wire: the wire, the crossed ribbons and the auxiliary ribbons. -/
theorem bundleEvents_names (len tmp : ℕ → ℕ) (B : ℕ) (ξ : List (ℕ × Bool)) :
    ∀ ev ∈ bundleEvents len tmp B ξ, ∀ iv ∈ ev.2, iv.1 = B ∨ (∃ p ∈ ξ, iv.1 = p.1) ∨ ∃ j, iv.1 = tmp j := by
  intro ev hev iv hiv
  rcases ξ with _ | ⟨p,ξ⟩
  · exact absurd hev List.not_mem_nil
  rcases List.mem_append.mp hev with h | h
  · unfold turnPart at h; split_ifs at h
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton] at h; subst h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl
      · exact Or.inr (Or.inl ⟨p,List.mem_cons_self,rfl⟩)
      · exact Or.inr (Or.inr ⟨_,rfl⟩)
  · rcases crossSteps_names len tmp B ξ 1 _ _ ev h iv hiv with h' | h' | ⟨q,hq,h'⟩ | ⟨j,_,h'⟩
    · unfold crossPiece at h'; split_ifs at h'
      · exact Or.inr (Or.inl ⟨p,List.mem_cons_self,h'⟩)
      · exact Or.inr (Or.inr ⟨_,h'⟩)
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨q,List.mem_cons_of_mem _ hq,h'⟩)
    · exact Or.inr (Or.inr ⟨j,h'⟩)

/-- The ribbons written by the events of a bundled wire: the wire and the auxiliary ribbons. -/
theorem bundleEvents_outputs (len tmp : ℕ → ℕ) (B : ℕ) (ξ : List (ℕ × Bool)) :
    ∀ ev ∈ bundleEvents len tmp B ξ, ∀ out ∈ ev.outputs, out.1 = B ∨ ∃ j, out.1 = tmp j := by
  intro ev hev out hout
  rcases ξ with _ | ⟨p,ξ⟩
  · exact absurd hev List.not_mem_nil
  rcases List.mem_append.mp hev with h | h
  · unfold turnPart at h; split_ifs at h
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton] at h; subst h
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.turn,WiringEvent.join] at hout
      subst hout; exact Or.inr ⟨_,rfl⟩
  · rcases crossSteps_outputs len tmp B ξ 1 _ _ ev h out hout with h' | ⟨j,_,h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨j,h'⟩

/-- **The events of a bundled wire are a well-formed record** (Section 14). -/
theorem wiringWellFormed_bundleEvents (len tmp : ℕ → ℕ) (B : ℕ) (inj : Function.Injective tmp) (ξ : List (ℕ × Bool))
    (tmpNe : ∀ j, tmp j ≠ B ∧ ∀ p ∈ ξ, tmp j ≠ p.1) (Bξ : ∀ p ∈ ξ, B ≠ p.1) :
    WiringWellFormed (bundleEvents len tmp B ξ) := by
  rcases ξ with _ | ⟨p,ξ⟩
  · exact wiringWellFormed_nil
  have wT : WiringWellFormed (turnPart len tmp 0 p) := by
    unfold turnPart; split_ifs
    · exact wiringWellFormed_nil
    · exact wf_turn _ _ rfl (fun h => (tmpNe _).2 p List.mem_cons_self h.symm)
  have pieceNe : ∀ j, 2 * 1 ≤ j → tmp j ≠ crossPiece tmp 0 p := fun j hj h => by
    unfold crossPiece at h; split_ifs at h
    · exact (tmpNe j).2 p List.mem_cons_self h
    · have := inj h; omega
  have BPiece : B ≠ crossPiece tmp 0 p := by
    unfold crossPiece; split_ifs
    · exact Bξ p List.mem_cons_self
    · exact fun h => (tmpNe _).1 h.symm
  have wR := wiringWellFormed_crossSteps len tmp B inj ξ 1 (crossPiece tmp 0 p) (len p.1)
    (fun j hj => ⟨pieceNe j hj,(tmpNe j).1,fun q hq => (tmpNe j).2 q (List.mem_cons_of_mem _ hq)⟩) BPiece
    (fun q hq => Bξ q (List.mem_cons_of_mem _ hq))
  refine wiringWellFormed_append_apart _ _ wT wR (fun ev hev out hout ev' hev' iv hiv e => ?_)
  unfold turnPart at hev'; split_ifs at hev' with hp
  · exact absurd hev' List.not_mem_nil
  rw [List.mem_singleton] at hev'; subst hev'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
  rcases crossSteps_outputs len tmp B ξ 1 _ _ ev hev out hout with ho | ⟨j,hj,ho⟩ <;>
    rcases hiv with rfl | rfl <;> simp only at e <;> rw [ho] at e
  · exact Bξ p List.mem_cons_self e.symm
  · exact (tmpNe _).1 e
  · exact (tmpNe j).2 p List.mem_cons_self e.symm
  · have := inj e; omega

/-- **Continuations onto distinct fresh ribbons are a well-formed record.** -/
theorem wiringWellFormed_contEvents (src n : ℕ) : ∀ outs : List ℕ, src ∉ outs → outs.Nodup →
    WiringWellFormed (contEvents src n outs)
  | [], _, _ => wiringWellFormed_nil
  | w :: outs, hs, nd => by
      have nd' := List.nodup_cons.mp nd
      refine wiringWellFormed_append_apart [_] _ (wf_continuation _ _ rfl (fun h => hs (by simp only at h; rw [h]; exact List.mem_cons_self)))
        (wiringWellFormed_contEvents src n outs (fun h => hs (List.mem_cons_of_mem _ h)) nd'.2)
        (fun ev hev out hout ev' hev' iv hiv e => ?_)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hev
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
      subst hout
      rw [List.mem_singleton] at hev'; subst hev'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl <;> simp only at e
      · exact hs (e ▸ List.mem_cons_of_mem _ hv)
      · exact nd'.1 (e ▸ hv)

/-- **Copies of whole words onto distinct fresh ribbons are a well-formed record.** -/
theorem wiringWellFormed_copyEvents (len f : ℕ → ℕ) : ∀ srcs : List ℕ, (srcs.map f).Nodup →
    (∀ e ∈ srcs, ∀ e' ∈ srcs, f e ≠ e') →
    WiringWellFormed (srcs.map fun e => (WiringEvent.continuation,[(e,0,len e),(f e,0,len e)]))
  | [], _, _ => wiringWellFormed_nil
  | e :: srcs, nd, apart => by
      have nd' := List.nodup_cons.mp (by simpa using nd : (f e :: srcs.map f).Nodup)
      refine wiringWellFormed_append_apart [_] _
        (wf_continuation _ _ rfl (fun h => apart e List.mem_cons_self e List.mem_cons_self (by simp only at h; exact h.symm)))
        (wiringWellFormed_copyEvents len f srcs nd'.2 (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b
          (List.mem_cons_of_mem _ hb)))
        (fun ev hev out hout ev' hev' iv hiv e' => ?_)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hev
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
      subst hout
      rw [List.mem_singleton] at hev'; subst hev'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl <;> simp only at e'
      · exact apart v (List.mem_cons_of_mem _ hv) e List.mem_cons_self e'.symm
      · exact nd'.1 (e' ▸ List.mem_map_of_mem hv)

/-- **The events of a clearing are a well-formed record** (Section 14). -/
theorem wiringWellFormed_clearEvents (len tmp : ℕ → ℕ) (inj : Function.Injective tmp) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) (nd : (B :: (chainMiddles ts ++ [B'])).Nodup)
    (tmpNe : ∀ j, (∀ w ∈ B :: (chainMiddles ts ++ [B']), tmp j ≠ w) ∧ ∀ p ∈ chainCross links, tmp j ≠ p.1)
    (outNe : ∀ w ∈ B :: (chainMiddles ts ++ [B']), ∀ p ∈ chainCross links, w ≠ p.1) :
    WiringWellFormed (clearEvents len tmp links ts B B') := by
  have nd' := List.nodup_cons.mp nd
  refine wiringWellFormed_append_apart _ _
    (wiringWellFormed_bundleEvents len tmp B inj _ (fun j => ⟨(tmpNe j).1 B List.mem_cons_self,(tmpNe j).2⟩)
      (outNe B List.mem_cons_self))
    (wiringWellFormed_contEvents B _ _ nd'.1 nd'.2) (fun ev hev out hout ev' hev' iv hiv e => ?_)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hev
  simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
  subst hout
  simp only at e
  rcases bundleEvents_names len tmp B _ ev' hev' iv hiv with h | ⟨p,hp,h⟩ | ⟨j,h⟩ <;> rw [h] at e
  · exact nd'.1 (e ▸ hw)
  · exact outNe w (List.mem_cons_of_mem _ hw) p hp e.symm
  · exact (tmpNe j).1 w (List.mem_cons_of_mem _ hw) e

/-- **The events of a corner pass are a well-formed record** (Section 14). -/
theorem wiringWellFormed_passEvents (len tmp σ : ℕ → ℕ) (inj : Function.Injective tmp) (fs : List FringeLeaf)
    (B B' : ℕ) (BB' : B ≠ B') (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ (∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e))
    (outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e') :
    WiringWellFormed (passEvents len tmp σ fs B B') := by
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have wB := wiringWellFormed_bundleEvents len tmp B inj (pathCrossings fs)
    (fun j => ⟨(tmpNe j).1,fun p hp => ((tmpNe j).2.2 p.1 (crossMem p hp)).1⟩)
    (fun p hp => (outNe p.1 (crossMem p hp)).1)
  have wBC := wiringWellFormed_append_apart _ _ wB
    (wiringWellFormed_contEvents B (crossLength len (pathCrossings fs)) [B'] (by simpa using BB')
      (List.nodup_singleton _)) (fun ev hev out hout ev' hev' iv hiv e => by
      simp [contEvents] at hev; subst hev
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
      subst hout
      simp only at e
      rcases bundleEvents_names len tmp B _ ev' hev' iv hiv with h | ⟨p,hp,h⟩ | ⟨j,h⟩ <;> rw [h] at e
      · exact BB' e
      · exact (outNe p.1 (crossMem p hp)).2.1 e.symm
      · exact (tmpNe j).2.1 e)
  refine wiringWellFormed_append_apart _ _ wBC (wiringWellFormed_copyEvents len σ _ ndσ
    (fun a ha b hb => (outNe a ha).2.2.2.2 b hb)) (fun ev hev out hout ev' hev' iv hiv e => ?_)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hev
  simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
  subst hout
  simp only at e
  rcases List.mem_append.mp hev' with h | h
  · rcases bundleEvents_names len tmp B _ ev' h iv hiv with h' | ⟨p,hp,h'⟩ | ⟨j,h'⟩ <;> rw [h'] at e
    · exact (outNe v hv).2.2.1 e
    · exact (outNe v hv).2.2.2.2 p.1 (crossMem p hp) e.symm
    · exact ((tmpNe j).2.2 v hv).2 e
  · simp [contEvents] at h; subst h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl <;> simp only at e
    · exact (outNe v hv).2.2.1 e
    · exact (outNe v hv).2.2.2.1 e

/-- **The event of a slide is a well-formed record** (Section 14). -/
theorem wiringWellFormed_slideEvents (len : ℕ → ℕ) (y₂ ym : ℕ) (ne : y₂ ≠ ym) :
    WiringWellFormed (slideEvents len y₂ ym) :=
  wf_continuation _ _ rfl ne


/-- The ribbons written by the events of a clearing: the bundled wire, the middles, the output and the auxiliary ribbons. -/
theorem clearEvents_outputs (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) :
    ∀ ev ∈ clearEvents len tmp links ts B B', ∀ out ∈ ev.outputs,
      out.1 ∈ B :: (chainMiddles ts ++ [B']) ∨ ∃ j, out.1 = tmp j := by
  intro ev hev out hout
  rcases List.mem_append.mp hev with h | h
  · rcases bundleEvents_outputs len tmp B _ ev h out hout with h' | h'
    · exact Or.inl (h' ▸ List.mem_cons_self)
    · exact Or.inr h'
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
    subst hout
    exact Or.inl (List.mem_cons_of_mem _ hw)

/-- The ribbons written by the events of a corner pass: the two bundles, the renamed leaf olds and the auxiliary ribbons. -/
theorem passEvents_outputs (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) :
    ∀ ev ∈ passEvents len tmp σ fs B B', ∀ out ∈ ev.outputs,
      out.1 = B ∨ out.1 = B' ∨ out.1 ∈ (fs.flatMap leafOld).map σ ∨ ∃ j, out.1 = tmp j := by
  intro ev hev out hout
  rcases List.mem_append.mp hev with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases bundleEvents_outputs len tmp B _ ev h out hout with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inr h'))
    · simp [contEvents] at h; subst h
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
      subst hout; exact Or.inr (Or.inl rfl)
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
    subst hout; exact Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hv)))

end SymPlGH.Record.Direct
