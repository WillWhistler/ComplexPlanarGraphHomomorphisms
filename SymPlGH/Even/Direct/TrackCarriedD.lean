module

public import SymPlGH.Even.Direct.TrackCarriedW
public import SymPlGH.Even.Direct.TrackRunsW
public import SymPlGH.Even.Direct.ReadEndCuts
public import SymPlGH.Even.Direct.Compile.CompileProgram

/-!
# The read layers and the coupon nodes of the decorated replay, from the replay of the starts

See Lemmas 14.34 and 14.36. In the decorated replay of a recipe datum (`derivedDeco`) a strand start
`(e, j)` is cut out of
the word of the wrapper of its ribbon: the piece before it has `j` letters, the piece after it the rest, and its letter
piece is the leaf occurrence of the word at `j` (`startOcc`). So the reader of the start reads the ribbon at the port of
the orientation of that occurrence (`startPort`), at the place of the start there (`startPlace`), and the letter it
reads is the letter node of the occurrence, read forward (`portOcc_startPlace`, `startPieces_read`). The read layers of
a node carry these letters (`readsCarriedS_derived`) and read the exposed ends there (`startReads_derived`); the ports
of a coupon node carry the letters of the leaf occurrences of their ribbons (`unitRefs_portSegs_derived`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Starts

variable (p : MacroState)

/-- **The leaf occurrence of a strand start**: the occurrence of the word of its ribbon at its place. -/
def startOcc (s : StrandStart) : ℕ × Bool := (ribOccs p s.1).getD s.2 (0, false)

/-- **The port reading a strand start**: its ribbon, at the orientation of its occurrence. -/
def startPort (s : StrandStart) : ℕ × Bool := (s.1, (startOcc p s).2)

/-- **The place of a strand start at the port reading it.** -/
def startPlace (s : StrandStart) : ℕ := if (startOcc p s).2 then (ribOccs p s.1).length - 1 - s.2 else s.2

/-- **The letter read at a strand start is the letter node of its occurrence, read forward.** -/
theorem portOcc_startPlace {s : StrandStart} (hs : s.2 < (ribOccs p s.1).length) :
    portOcc p (startPort p s) (startPlace p s) = ((startOcc p s).1, false) := by
  unfold portOcc startPort startPlace
  cases hb : (startOcc p s).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    show startOcc p s = _
    rw [← hb]
  · simp only [↓reduceIte]
    rw [show (ribOccs p s.1).length - 1 - ((ribOccs p s.1).length - 1 - s.2) = s.2 by omega]
    show ((startOcc p s).1, !(startOcc p s).2) = _
    rw [hb]
    rfl

/-- The start place of a start is below the number of occurrences of its ribbon. -/
theorem startPlace_lt {s : StrandStart} (hs : s.2 < (ribOccs p s.1).length) :
    startPlace p s < (ribOccs p s.1).length := by
  unfold startPlace
  split_ifs <;> omega

end Starts

section Derived

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (p : MacroState)

/-- **The decorated letters of the segments of a port of the decorated replay** are the letter nodes of the leaf
occurrences of its ribbon, reflected and turned at a dual port. -/
theorem unitRefs_portSegs_derived (q : ℕ × Bool) :
    unitRefs (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q) =
      (List.range (ribOccs p q.1).length).map fun j => ((portOcc p q j).1, 0, (portOcc p q j).2) := by
  have hs := segsAt_derived_wrapper NT dd p q.1
  change derivedSegs NT dd p (wrapperAddr p q.1) = _ at hs
  unfold portSegsAt unitRefs portOcc
  apply List.ext_getElem
  · split_ifs <;> simp [hs, dualSegs]
  · intro j h1 h2
    have hj : j < (ribOccs p q.1).length := by simpa using h2
    split_ifs with hb
    · have hk : (ribOccs p q.1).length - 1 - j < (ribOccs p q.1).length := by omega
      simp [hs, dualSegs, List.getElem_reverse, List.getElem?_eq_getElem hk]
    · simp [hs, List.getElem?_eq_getElem hj]

/-- **The reader of a strand start reads its port at its place** in the decorated replay: its letter piece has one
letter, the leaf occurrence of the word of its ribbon at its place. -/
theorem startPieces_read (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length) :
    ∀ st ∈ startPieces (derivedProg dd) wrapperAddr p,
      readPort (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) st = startPort p st.1 ∧
        (portWordAt (compressWords (derivedProg dd) wrapperAddr p)
          (readPorts st.2 (readEnd (compressDeco (derivedProg dd) wrapperAddr p) st.2.2.1)).1).length =
          startPlace p st.1 := by
  intro st hst'
  have hstarts : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  obtain ⟨hext, hcut⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstarts
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst').1
  have hj := hst st.1 hs
  obtain ⟨-, -, -, w1, w2, w3⟩ := forall₂_zip_mem hcut st hst'
  have hlt : wrapperAddr p st.1.1 < (derivedProg dd p ++ [DecoNode.empty]).length := by
    have := wrapperAddr_lt_derivedProg dd p st.1.1
    simp only [List.length_append, List.length_singleton]
    omega
  have hW : (derivedProg dd p ++ [DecoNode.empty]).word (wrapperAddr p st.1.1) =
      (compressDeco (derivedProg dd) wrapperAddr p).word (wrapperAddr p st.1.1) := (word_extends hext hlt).symm
  have hlen : ((compressDeco (derivedProg dd) wrapperAddr p).word (wrapperAddr p st.1.1)).length =
      (ribOccs p st.1.1).length := by
    rw [← DecoProgram.length_occs, occs_compressDeco_wrapperAddr, ← ribOccs_eq]
  rw [hW] at w1 w2 w3
  have hone : ((compressDeco (derivedProg dd) wrapperAddr p).word st.2.2.1).length = 1 := by
    rw [w2]
    simp only [List.length_drop, List.length_take]
    omega
  obtain ⟨x, hx, he⟩ := readEnd_startPieces (derivedProg dd) wrapperAddr p hstarts st hst' hone
  have hocc : startOcc p st.1 = x := by
    unfold startOcc
    rw [ribOccs_eq, ← occs_compressDeco_wrapperAddr dd p st.1.1, List.getD_eq_getElem?_getD, hx]
    rfl
  have hws : ∀ a, (compressWords (derivedProg dd) wrapperAddr p).word a =
      ((compressDeco (derivedProg dd) wrapperAddr p).word a).map Prod.fst :=
    fun a => (word_eraseDecorated _ a).symm
  refine ⟨?_, ?_⟩
  · unfold readPort startPort
    rw [he, hocc]
  · rw [he]
    unfold startPlace
    rw [hocc]
    cases x.2
    · simp only [readPorts, Bool.false_eq_true, ↓reduceIte, portWordAt, hws, List.length_map, w1, List.length_take]
      omega
    · simp only [readPorts, ↓reduceIte, portWordAt, length_dualWord, hws, List.length_map, w3, List.length_drop]
      omega

/-- Filtering a zip and projecting is filtering the first list. -/
theorem map_filter_zip_fst {α β γ : Type} (f : α → Bool) (g : α → γ) :
    ∀ (l : List α) (m : List β), l.length ≤ m.length →
      ((l.zip m).filter fun x => f x.1).map (fun x => g x.1) = (l.filter f).map g
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
      have ih := map_filter_zip_fst f g l m (by simpa using h)
      by_cases hf : f a = true
      · simp [List.zip_cons_cons, hf, ih]
      · simp [List.zip_cons_cons, hf, ih]

/-- **The read layers of a node of the decorated replay read the exposed ends at the places of the strand starts at its
ports.** -/
theorem startReads_derived (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length) (v : ℕ)
    (row : List (ℕ × Bool)) :
    ((startPieces (derivedProg dd) wrapperAddr p).filter fun st =>
        decide (readPort (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) st ∈ row)).map (fun st =>
      MemberRead.at (exposedEnd p v (row.idxOf (readPort (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) st))
        (portWordAt (compressWords (derivedProg dd) wrapperAddr p)
          (readPorts st.2 (readEnd (compressDeco (derivedProg dd) wrapperAddr p) st.2.2.1)).1).length) .one) =
      ((labelStarts p).filter fun s => decide (startPort p s ∈ row)).map fun s =>
        MemberRead.at (exposedEnd p v (row.idxOf (startPort p s)) (startPlace p s)) .one := by
  have hR := startPieces_read dd p hst
  rw [List.filter_congr fun st hs => by rw [(hR st hs).1],
    List.map_congr_left fun st hs => by rw [(hR st (List.mem_filter.mp hs).1).1, (hR st (List.mem_filter.mp hs).1).2]]
  unfold startPieces
  exact map_filter_zip_fst (fun s => decide (startPort p s ∈ row))
    (fun s => MemberRead.at (exposedEnd p v (row.idxOf (startPort p s)) (startPlace p s)) .one) _ _
    (by rw [CompileProg.length_cutStarts])

/-- The positions carried by the read layers over a list of strand starts with their pieces. -/
theorem readsCarriedS_zip (row : List (ℕ × Bool))
    (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length) :
    ∀ (sts : List (StrandStart × (ℕ × ℕ × ℕ))) (base : ℕ),
      (∀ st ∈ sts, st ∈ startPieces (derivedProg dd) wrapperAddr p) →
      readsCarriedS (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) (compressWords (derivedProg dd) wrapperAddr p)
          (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) row sts base =
        ((sts.map Prod.fst).filter fun s => decide (startPort p s ∈ row)).mapIdx fun k s =>
          (((startOcc p s).1, 0, false), base + k)
  | [], _, _ => rfl
  | st :: rest, base, hm => by
      have hR := startPieces_read dd p hst st (hm st List.mem_cons_self)
      have ih := readsCarriedS_zip row hst rest
      have hs : st.1 ∈ labelStarts p := (List.of_mem_zip (hm st List.mem_cons_self)).1
      by_cases hr : startPort p st.1 ∈ row
      · simp only [readsCarriedS, hR.1, hr, ↓reduceIte, hR.2, List.map_cons, List.filter_cons, decide_true,
          List.mapIdx_cons]
        have hlt : startPlace p st.1 < (ribOccs p (startPort p st.1).1).length := startPlace_lt p (hst _ hs)
        rw [ih (base + 1) fun st' h => hm st' (List.mem_cons_of_mem _ h), unitRefs_portSegs_derived,
          List.getD_eq_getElem _ _ (by simpa using hlt)]
        simp only [List.getElem_map, List.getElem_range, Nat.add_zero]
        rw [portOcc_startPlace p (hst _ hs)]
        have e : (fun k (s : StrandStart) => (((startOcc p s).1, 0, false), base + 1 + k)) =
            fun k s => (((startOcc p s).1, 0, false), base + (k + 1)) := by
          funext k s
          rw [Nat.add_assoc, Nat.add_comm 1 k]
        rw [e]
      · simp only [readsCarriedS, hR.1, hr, ↓reduceIte, List.map_cons, List.filter_cons, decide_false,
          Bool.false_eq_true]
        exact ih base fun st' h => hm st' (List.mem_cons_of_mem _ h)

/-- **The read layers of a node of the decorated replay carry the letters of the strand starts at its ports**, read
forward, under consecutive variables from `base`. -/
theorem readsCarriedS_derived (row : List (ℕ × Bool)) (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length)
    (base : ℕ) :
    readsCarriedS (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) (compressWords (derivedProg dd) wrapperAddr p)
        (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) row (startPieces (derivedProg dd) wrapperAddr p)
        base =
      ((labelStarts p).filter fun s => decide (startPort p s ∈ row)).mapIdx fun k s =>
        (((startOcc p s).1, 0, false), base + k) := by
  rw [readsCarriedS_zip NT dd p row hst _ base fun st h => h]
  unfold startPieces
  rw [List.map_fst_zip (by rw [CompileProg.length_cutStarts])]

end Derived

end CutGraph

end SymPlGH.Record.Direct
