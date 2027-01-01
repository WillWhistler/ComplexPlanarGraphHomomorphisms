module

public import SymPlGH.Evaluation.Odd.Record.LetterWire
public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse

/-!
# The wire of Lemma 15.17 at the fused charged datum

Lemma 15.17 (the wire, with `S := eF_A(V)`; every edge is replaced by a word of pairs `V^v ⊗ V`), Lemma 15.17.

The letters of the fused leg-expanded charged datum are the pairs `V^v V = l(s, e) l(s, −e)` of the two shores
(`e = 1` on the shore `true`, `e = −1` on the shore `false`); the wire `V` of the shore `s` is the charged letter
`l(s, −e)` of the base datum (`chargedResolvedWire`, on a resolved frame). Bending the coupons, expanding the legs
with adjoints and fusing keep the reference, so wire letters of a datum are wire letters of each of these, with the
same coordinates and the same laws (`RecordDatum.WireLetters.toBend`, `toExpandAdj`, `toFuse` and their laws).

* `chargedResolvedLift_cup_genuine`, `chargedResolvedLift_cap_genuine`, `chargedResolvedLift_standardBends`: the cups
  and caps of the charged datum on a resolved frame read in `L` are the coordinate pairings, so its bends are standard;
* `ResolvedChargedData.fusedWire`, `ResolvedChargedData.fusedWire_laws`: the wire `l(s, −e)` of the shore `s` and its
  dual `l(s, e)`, as wire letters of the fused datum `X.fused srt reader`, with their laws; on a slot resolution of a
  code family (`ChargedInputData.fusedWire`) the wire at the data on its resolved frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WireLetters

section Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hdual : ∀ a, R.dual (R.dual a) = a)

/-- Wire letters of a datum, read as wire letters of the datum with its bent coupons (same reference). -/
def toBend (W : R.WireLetters) : (R.bendDatum hdual).WireLetters where
  dim := W.dim
  sort := W.sort
  sortDual := W.sortDual
  readerSys := W.readerSys
  readerSysDual := W.readerSysDual
  pass := W.pass
  passDual := W.passDual
  reader := W.reader
  readerDual := W.readerDual
  cup := W.cup
  cupDual := W.cupDual
  cap := W.cap
  capDual := W.capDual

/-- The laws of the wire letters carry over to the datum with its bent coupons. -/
theorem Laws.toBend {W : R.WireLetters} (hW : W.Laws) : (W.toBend hdual).Laws := by
  have hw : (wire : Fin (R.letters + 2)) ∈ [wire, wireDual] := by simp
  have hd : (wireDual : Fin (R.letters + 2)) ∈ [wire, wireDual] := by simp
  exact
  { passage_unitary_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unitary_left _ hw
      · exact hW.passage_unitary_left _ hd
    passage_unitary_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unitary_right _ hw
      · exact hW.passage_unitary_right _ hd
    passage_mul := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_mul _ hw
      · exact hW.passage_mul _ hd
    passage_unit := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unit _ hw
      · exact hW.passage_unit _ hd
    passage_slotAction := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_slotAction _ hw
      · exact hW.passage_slotAction _ hd
    reader_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_left _ hw
      · exact hW.reader_left _ hd
    reader_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_right _ hw
      · exact hW.reader_right _ hd
    reader_herm := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_herm _ hw
      · exact hW.reader_herm _ hd
    reader_orth := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_orth _ hw
      · exact hW.reader_orth _ hd
    reader_sum := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_sum _ hw
      · exact hW.reader_sum _ hd
    reader_slotAction := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_slotAction _ hw
      · exact hW.reader_slotAction _ hd
    cup_natural := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.cup_natural _ hw
      · exact hW.cup_natural _ hd
    cap_natural := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.cap_natural _ hw
      · exact hW.cap_natural _ hd
    snake_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.snake_left _ hw
      · exact hW.snake_left _ hd
    snake_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.snake_right _ hw
      · exact hW.snake_right _ hd
    standard := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.standard _ hw
      · exact hW.standard _ hd }

end Bend

section ExpandAdj

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : R.LegExpansion)

/-- Wire letters of a datum, read as wire letters of its leg expansion with adjoints (same reference). -/
def toExpandAdj (W : R.WireLetters) : (R.expandAdj X).WireLetters where
  dim := W.dim
  sort := W.sort
  sortDual := W.sortDual
  readerSys := W.readerSys
  readerSysDual := W.readerSysDual
  pass := W.pass
  passDual := W.passDual
  reader := W.reader
  readerDual := W.readerDual
  cup := W.cup
  cupDual := W.cupDual
  cap := W.cap
  capDual := W.capDual

/-- The laws of the wire letters carry over to the leg expansion with adjoints. -/
theorem Laws.toExpandAdj {W : R.WireLetters} (hW : W.Laws) : (W.toExpandAdj X).Laws := by
  have hw : (wire : Fin (R.letters + 2)) ∈ [wire, wireDual] := by simp
  have hd : (wireDual : Fin (R.letters + 2)) ∈ [wire, wireDual] := by simp
  exact
  { passage_unitary_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unitary_left _ hw
      · exact hW.passage_unitary_left _ hd
    passage_unitary_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unitary_right _ hw
      · exact hW.passage_unitary_right _ hd
    passage_mul := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_mul _ hw
      · exact hW.passage_mul _ hd
    passage_unit := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unit _ hw
      · exact hW.passage_unit _ hd
    passage_slotAction := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_slotAction _ hw
      · exact hW.passage_slotAction _ hd
    reader_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_left _ hw
      · exact hW.reader_left _ hd
    reader_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_right _ hw
      · exact hW.reader_right _ hd
    reader_herm := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_herm _ hw
      · exact hW.reader_herm _ hd
    reader_orth := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_orth _ hw
      · exact hW.reader_orth _ hd
    reader_sum := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_sum _ hw
      · exact hW.reader_sum _ hd
    reader_slotAction := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_slotAction _ hw
      · exact hW.reader_slotAction _ hd
    cup_natural := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.cup_natural _ hw
      · exact hW.cup_natural _ hd
    cap_natural := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.cap_natural _ hw
      · exact hW.cap_natural _ hd
    snake_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.snake_left _ hw
      · exact hW.snake_left _ hd
    snake_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.snake_right _ hw
      · exact hW.snake_right _ hd
    standard := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.standard _ hw
      · exact hW.standard _ hd }

end ExpandAdj

section Fuse

variable {L : ExactFieldPresentation} {R : RecordDatum L} (F : R.FuseData)

/-- Wire letters of a datum, read as wire letters of its fusion (same reference). -/
def toFuse (W : R.WireLetters) : (R.fuse F).WireLetters where
  dim := W.dim
  sort := W.sort
  sortDual := W.sortDual
  readerSys := W.readerSys
  readerSysDual := W.readerSysDual
  pass := W.pass
  passDual := W.passDual
  reader := W.reader
  readerDual := W.readerDual
  cup := W.cup
  cupDual := W.cupDual
  cap := W.cap
  capDual := W.capDual

/-- The laws of the wire letters carry over to the fusion. -/
theorem Laws.toFuse {W : R.WireLetters} (hW : W.Laws) : (W.toFuse F).Laws := by
  have hw : (wire : Fin (R.letters + 2)) ∈ [wire, wireDual] := by simp
  have hd : (wireDual : Fin (R.letters + 2)) ∈ [wire, wireDual] := by simp
  exact
  { passage_unitary_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unitary_left _ hw
      · exact hW.passage_unitary_left _ hd
    passage_unitary_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unitary_right _ hw
      · exact hW.passage_unitary_right _ hd
    passage_mul := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_mul _ hw
      · exact hW.passage_mul _ hd
    passage_unit := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_unit _ hw
      · exact hW.passage_unit _ hd
    passage_slotAction := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.passage_slotAction _ hw
      · exact hW.passage_slotAction _ hd
    reader_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_left _ hw
      · exact hW.reader_left _ hd
    reader_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_right _ hw
      · exact hW.reader_right _ hd
    reader_herm := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_herm _ hw
      · exact hW.reader_herm _ hd
    reader_orth := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_orth _ hw
      · exact hW.reader_orth _ hd
    reader_sum := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_sum _ hw
      · exact hW.reader_sum _ hd
    reader_slotAction := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.reader_slotAction _ hw
      · exact hW.reader_slotAction _ hd
    cup_natural := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.cup_natural _ hw
      · exact hW.cup_natural _ hd
    cap_natural := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.cap_natural _ hw
      · exact hW.cap_natural _ hd
    snake_left := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.snake_left _ hw
      · exact hW.snake_left _ hd
    snake_right := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.snake_right _ hw
      · exact hW.snake_right _ hd
    standard := fun a ha => by
      rcases wire_mem_cases ha with rfl | rfl
      · exact hW.standard _ hw
      · exact hW.standard _ hd }

end Fuse

section Letters

variable {L : ExactFieldPresentation} (R : RecordDatum L) (n : ℕ) (dim : Fin n → ℕ) (dual : Fin n → Fin n)
  (lsort : Fin n → R.sorts) (pass : ∀ a, Matrix (Fin (dim a) × Fin R.rdim) (Fin R.rdim × Fin (dim a)) L.K)
  (rdr : ∀ a, Fin (R.slots (lsort a)) → Matrix (Fin R.rdim × Fin (dim a)) (Fin R.rdim × Fin (dim a)) L.K)
  (cup : ∀ a, Matrix (WordIdx dim [a, dual a]) (WordIdx dim []) L.K)
  (cap : ∀ a, Matrix (WordIdx dim []) (WordIdx dim [dual a, a]) L.K)

/-- **A datum with the reference of `R` on other letters**: the given letters, passages, readers, cups and caps, and
no coupons. -/
abbrev _root_.SymPlGH.Evaluation.Odd.Record.RecordDatum.withLetters : RecordDatum L :=
  { R with
    letters := n
    letterDim := dim
    dual := dual
    letterSort := lsort
    readerSys := fun a => ReaderSystem.ofSort R.slots (lsort a)
    passage := pass
    reader := rdr
    coupons := 0
    couponIn := fun c => c.elim0
    couponOut := fun c => c.elim0
    coupon := fun c => c.elim0
    cup := cup
    cap := cap }

variable {R n dim dual lsort pass rdr cup cap}

/-- Wire letters of a datum on other letters with the reference of `R`, read as wire letters of `R`. -/
def ofWithLetters (W : (R.withLetters n dim dual lsort pass rdr cup cap).WireLetters) : R.WireLetters where
  dim := W.dim
  sort := W.sort
  sortDual := W.sortDual
  readerSys := W.readerSys
  readerSysDual := W.readerSysDual
  pass := W.pass
  passDual := W.passDual
  reader := W.reader
  readerDual := W.readerDual
  cup := W.cup
  cupDual := W.cupDual
  cap := W.cap
  capDual := W.capDual

theorem mem_wires {L' : ExactFieldPresentation} {R' : RecordDatum L'} {a : Fin (R'.letters + 2)}
    (ha : a ∈ [(RecordDatum.wire : Fin (R'.letters + 2)), RecordDatum.wireDual]) :
    a = RecordDatum.wire ∨ a = RecordDatum.wireDual := by
  simpa using ha

/-- **The laws of wire letters do not depend on the other letters of the datum**: only on its reference. -/
theorem ofWithLetters_laws (W : (R.withLetters n dim dual lsort pass rdr cup cap).WireLetters) (hW : W.Laws) :
    (ofWithLetters W).Laws := by
  have m0 : ∀ {R' : RecordDatum L},
      (RecordDatum.wire : Fin (R'.letters + 2)) ∈ [(RecordDatum.wire : Fin (R'.letters + 2)), RecordDatum.wireDual] :=
    List.mem_cons_self
  have m1 : ∀ {R' : RecordDatum L}, (RecordDatum.wireDual : Fin (R'.letters + 2)) ∈
      [(RecordDatum.wire : Fin (R'.letters + 2)), RecordDatum.wireDual] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  exact
  { passage_unitary_left := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.passage_unitary_left _ m0, hW.passage_unitary_left _ m1]
    passage_unitary_right := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.passage_unitary_right _ m0, hW.passage_unitary_right _ m1]
    passage_mul := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.passage_mul _ m0, hW.passage_mul _ m1]
    passage_unit := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.passage_unit _ m0, hW.passage_unit _ m1]
    passage_slotAction := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.passage_slotAction _ m0, hW.passage_slotAction _ m1]
    reader_left := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.reader_left _ m0, hW.reader_left _ m1]
    reader_right := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.reader_right _ m0, hW.reader_right _ m1]
    reader_herm := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.reader_herm _ m0, hW.reader_herm _ m1]
    reader_orth := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.reader_orth _ m0, hW.reader_orth _ m1]
    reader_sum := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.reader_sum _ m0, hW.reader_sum _ m1]
    reader_slotAction := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.reader_slotAction _ m0, hW.reader_slotAction _ m1]
    cup_natural := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.cup_natural _ m0, hW.cup_natural _ m1]
    cap_natural := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.cap_natural _ m0, hW.cap_natural _ m1]
    snake_left := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.snake_left _ m0, hW.snake_left _ m1]
    snake_right := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.snake_right _ m0, hW.snake_right _ m1]
    standard := fun a ha => by
      rcases mem_wires ha with rfl | rfl
      exacts [hW.standard _ m0, hW.standard _ m1] }

end Letters

end RecordDatum.WireLetters

section Lift

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {k : ℕ}
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)
  {slots : σ → ℕ} (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
  (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
  (h e : Fin k → ℂ) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The cups of the charged datum on a resolved frame read in `L` are the coordinate pairings.** -/
theorem chargedResolvedLift_cup_genuine
    (hf : ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
      L.complexEmbedding (f z) = z) (a : Fin (Charged.dLetters N)) (x y : Fin q) :
    ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).cup a
      (x, (y, ())) () = if Fin.cast rfl y = x then 1 else 0 := by
  set C := chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
  have hm := C.cup_mem a (x, (y, ())) ()
  have hc : C.cup a (x, (y, ())) () =
      @ite _ ((x : Fin q) = (y : Fin q)) (Classical.propDecidable _) 1 0 := rfl
  change f (C.cup a (x, (y, ())) ()) = _
  refine L.complexEmbedding.injective ((hf _ hm).trans ?_)
  rw [apply_ite L.complexEmbedding, map_one, map_zero, hc]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
  · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
  · rfl

/-- **The caps of the charged datum on a resolved frame read in `L` are the coordinate pairings.** -/
theorem chargedResolvedLift_cap_genuine
    (hf : ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
      L.complexEmbedding (f z) = z) (a : Fin (Charged.dLetters N)) (y x : Fin q) :
    ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).cap a ()
      (y, (x, ())) = if Fin.cast rfl y = x then 1 else 0 := by
  set C := chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
  have hm := C.cap_mem a () (y, (x, ()))
  have hc : C.cap a () (y, (x, ())) =
      @ite _ ((y : Fin q) = (x : Fin q)) (Classical.propDecidable _) 1 0 := rfl
  change f (C.cap a () (y, (x, ()))) = _
  refine L.complexEmbedding.injective ((hf _ hm).trans ?_)
  rw [apply_ite L.complexEmbedding, map_one, map_zero, hc]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (congrArg Fin.val h1)) h2
  · exact absurd (Fin.ext (congrArg Fin.val h2)) h1
  · rfl

/-- **The charged datum on a resolved frame read in `L` has standard physical bends** (Section 15): its cups and
caps are the coordinate pairings. -/
theorem chargedResolvedLift_standardBends
    (hf : ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
      L.complexEmbedding (f z) = z) :
    ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f
      conj).StandardBends :=
  RecordDatum.standardBends_of_genuine _ (fun _ => rfl)
    (chargedResolvedLift_cup_genuine N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj hf)
    (chargedResolvedLift_cap_genuine N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj hf)

/-- **The wire letters of Lemma 15.17 at the charged datum on a resolved frame**: the wire `V` is the letter `l(s, −e)`
and `V^v` is its dual `l(s, e)`. -/
abbrev chargedResolvedWire (s : Bool) :
    ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).WireLetters :=
  RecordDatum.letterWire _ (Charged.dletter N s (ExpansionTable.pairDegV N s)) rfl
    (chargedResolvedLift_dual_dual N Pr Res fields block invRoot seed letterSort Fr Lt reader h e L f conj _)

end Lift

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **The charged datum read in the record field has standard bends** (for Lemma 15.23). -/
theorem base_standardBends : X.base.StandardBends :=
  chargedResolvedLift_standardBends period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf

/-! ### The wire at the letters of charge `±1` -/

/-- **A datum on two letters with the reference of the charged datum**: the passages, readers and sorts of the letters
`b`, `b'` of the charged datum, the given cups and caps, the dual exchanging the two letters, and no coupons. -/
abbrev twoLetter (b b' : Fin (Charged.dLetters period)) (cup0 cup1 : Matrix (Fin qP × Fin qP × Unit) Unit X.L.K)
    (cap0 cap1 : Matrix Unit (Fin qP × Fin qP × Unit) X.L.K) : RecordDatum X.L :=
  X.base.withLetters 2 (fun _ => qP) Fin.rev (fun i => X.base.letterSort (![b, b'] i))
    (fun i => X.base.passage (![b, b'] i)) (fun i => X.base.reader (![b, b'] i)) (fun i => ![cup0, cup1] i)
    (fun i => ![cap0, cap1] i)

variable {X} in
theorem wordC_baseK_ddual (x : Fin (Charged.dLetters period)) :
    wordC X.baseK.passage [Charged.ddual period x, X.baseK.dual (Charged.ddual period x)] =
      wordC X.baseK.passage [Charged.ddual period x, x] := by
  rw [show X.baseK.dual (Charged.ddual period x) = x from Charged.ddual_ddual period x]

variable {X} in
theorem wordC_baseK_ddual' (x : Fin (Charged.dLetters period)) :
    wordC X.baseK.passage [X.baseK.dual (Charged.ddual period x), Charged.ddual period x] =
      wordC X.baseK.passage [x, Charged.ddual period x] := by
  rw [show X.baseK.dual (Charged.ddual period x) = x from Charged.ddual_ddual period x]

/-- **The laws of the datum on a letter of charge `±1` and its dual**, read at the kept letters: those of the charged
datum read at the kept letters at the two letters. -/
theorem twoLetter_laws_kept (x : Fin (Charged.dLetters period)) :
    (X.twoLetter (Charged.keptProxy period x) (Charged.keptProxy period (Charged.ddual period x)) (X.baseK.cup x)
      (X.baseK.cup (Charged.ddual period x)) (X.baseK.cap x) (X.baseK.cap (Charged.ddual period x))).Laws := by
  have hl := X.baseK_laws
  exact
  { conj_embedding := hl.conj_embedding
    mul_assoc := hl.mul_assoc
    unit_mul := hl.unit_mul
    mul_unit := hl.mul_unit
    special := hl.special
    frobenius := hl.frobenius
    slotAction_one := hl.slotAction_one
    slotAction_mul := hl.slotAction_mul
    slotAction_unitary := hl.slotAction_unitary
    slotAction_mul_hom := hl.slotAction_mul_hom
    slotAction_unit := hl.slotAction_unit
    pi_orth := hl.pi_orth
    pi_complete := hl.pi_complete
    passage_unitary_left := fun a => by
      fin_cases a
      exacts [hl.passage_unitary_left x, hl.passage_unitary_left (Charged.ddual period x)]
    passage_unitary_right := fun a => by
      fin_cases a
      exacts [hl.passage_unitary_right x, hl.passage_unitary_right (Charged.ddual period x)]
    passage_mul := fun a => by
      fin_cases a
      exacts [hl.passage_mul x, hl.passage_mul (Charged.ddual period x)]
    passage_unit := fun a => by
      fin_cases a
      exacts [hl.passage_unit x, hl.passage_unit (Charged.ddual period x)]
    passage_slotAction := fun a => by
      fin_cases a
      exacts [hl.passage_slotAction x, hl.passage_slotAction (Charged.ddual period x)]
    reader_left := fun a => by
      fin_cases a
      exacts [hl.reader_left x, hl.reader_left (Charged.ddual period x)]
    reader_right := fun a => by
      fin_cases a
      exacts [hl.reader_right x, hl.reader_right (Charged.ddual period x)]
    reader_herm := fun a => by
      fin_cases a
      exacts [hl.reader_herm x, hl.reader_herm (Charged.ddual period x)]
    reader_orth := fun a => by
      fin_cases a
      exacts [hl.reader_orth x, hl.reader_orth (Charged.ddual period x)]
    reader_sum := fun a => by
      fin_cases a
      exacts [hl.reader_sum x, hl.reader_sum (Charged.ddual period x)]
    reader_slotAction := fun a => by
      fin_cases a
      exacts [hl.reader_slotAction x, hl.reader_slotAction (Charged.ddual period x)]
    cup_natural := fun a p q => by
      fin_cases a
      · exact hl.cup_natural x p q
      · have h := hl.cup_natural (Charged.ddual period x) p q
        rw [wordC_baseK_ddual x] at h
        exact h
    cap_natural := fun a p q => by
      fin_cases a
      · exact hl.cap_natural x p q
      · have h := hl.cap_natural (Charged.ddual period x) p q
        rw [wordC_baseK_ddual' x] at h
        exact h
    root_central := hl.root_central
    root_idem := hl.root_idem
    reading_mul := hl.reading_mul
    reading_unit := hl.reading_unit
    reading_star := hl.reading_star
    reading_root := hl.reading_root }

/-- **The laws of the datum on a letter of charge `±1` and its dual** with the passages, readers, cups and caps of the
charged datum. -/
theorem twoLetter_laws {x : Fin (Charged.dLetters period)} (hx : Charged.IsKeptD period x) :
    (X.twoLetter x (Charged.ddual period x) (X.base.cup x) (X.base.cup (Charged.ddual period x)) (X.base.cap x)
      (X.base.cap (Charged.ddual period x))).Laws := by
  have hdx := Charged.isKeptD_ddual hx
  have h := X.twoLetter_laws_kept x
  rw [Charged.keptProxy_of_kept period hx, Charged.keptProxy_of_kept period hdx, X.baseK_cup hx, X.baseK_cup hdx,
    X.baseK_cap hx, X.baseK_cap hdx] at h
  exact h

/-- The snake identities of the datum on a letter and its dual with the cups and caps of the charged datum. -/
theorem twoLetter_snake (x : Fin (Charged.dLetters period)) :
    (X.twoLetter x (Charged.ddual period x) (X.base.cup x) (X.base.cup (Charged.ddual period x)) (X.base.cap x)
      (X.base.cap (Charged.ddual period x))).Snake := by
  have hs := chargedResolvedLift_snake period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf
  constructor
  · intro a
    fin_cases a
    exacts [hs.snake_left x, hs.snake_left (Charged.ddual period x)]
  · intro a
    fin_cases a
    exacts [hs.snake_right x, hs.snake_right (Charged.ddual period x)]

/-- The bends of the datum on a letter and its dual with the cups and caps of the charged datum are standard. -/
theorem twoLetter_standardBends (x : Fin (Charged.dLetters period)) :
    (X.twoLetter x (Charged.ddual period x) (X.base.cup x) (X.base.cup (Charged.ddual period x)) (X.base.cap x)
      (X.base.cap (Charged.ddual period x))).StandardBends := by
  intro a
  fin_cases a
  exacts [X.base_standardBends x, X.base_standardBends (Charged.ddual period x)]

/-- **The laws of the wire letters at the charged datum** (for Lemma 15.23): the wire `l(s, −e)` and
its dual have charge
`±1`, so their laws are those of the datum on the two letters. -/
theorem baseWire_laws (s : Bool) :
    (chargedResolvedWire period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block X.invRoot
      X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj s).Laws := by
  have hk : Charged.IsKeptD period (Charged.dletter period s (ExpansionTable.pairDegV period s)) := by
    cases s
    · exact Charged.isKeptD_one period false
    · exact Charged.isKeptD_negOne period true
  have hW := RecordDatum.letterWire_laws _ (0 : Fin 2) rfl rfl (X.twoLetter_laws hk)
    (X.twoLetter_snake _) (X.twoLetter_standardBends _)
  have h := RecordDatum.WireLetters.ofWithLetters_laws _ hW
  exact h

variable (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The wire of Lemma 15.17 at the fused charged datum**: the charged letter `l(s, −e)` of the base datum (the leg `V`
of the shore `s`) and its dual `l(s, e)`, read as wire letters of the fused datum. -/
def fusedWire (s : Bool) : (X.fused srt reader).WireLetters :=
  (((chargedResolvedWire period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block X.invRoot
    X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj s).toBend X.base_dual_dual).toExpandAdj
      (X.bendExpansion X.legExpansion)).toFuse (X.pairGrouping srt reader).fuseData

/-- **The laws of the wire at the fused charged datum**, from those of the wire at the charged datum. -/
theorem fusedWire_laws (s : Bool) : (X.fusedWire srt reader s).Laws :=
  (((X.baseWire_laws s).toBend X.base_dual_dual).toExpandAdj (X.bendExpansion X.legExpansion)).toFuse
    (X.pairGrouping srt reader).fuseData

/-- **The wire of Lemma 15.17 at the fused datum with a reader system**: the charged letter `l(s, −e)` of the base datum
and its dual `l(s, e)`, read as wire letters of the fused datum. -/
def fusedWireSys (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
    (reader : ∀ k, Fin (rs k).n →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K) (s : Bool) :
    (X.fusedSys srt rs reader).WireLetters :=
  (((chargedResolvedWire period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block X.invRoot
    X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj s).toBend X.base_dual_dual).toExpandAdj
      (X.bendExpansion X.legExpansion)).toFuse (X.pairGroupingSys srt rs reader).fuseData

/-- **The laws of the wire at the fused datum with a reader system.** -/
theorem fusedWire_lawsSys (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
    (reader : ∀ k, Fin (rs k).n →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K) (s : Bool) :
    (X.fusedWireSys srt rs reader s).Laws :=
  (((X.baseWire_laws s).toBend X.base_dual_dual).toExpandAdj (X.bendExpansion X.legExpansion)).toFuse
    (X.pairGroupingSys srt rs reader).fuseData

end ResolvedChargedData

namespace ChargedInputData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The wire of Lemma 15.17 at the fused charged datum**: the charged letter `l(s, −e)` of the base datum (the leg `V`
of the shore `s`) and its dual `l(s, e)`, read as wire letters of the fused datum. -/
abbrev fusedWire (s : Bool) : (X.fused srt reader).WireLetters := X.toResolved.fusedWire srt reader s

/-- **The laws of the wire at the fused charged datum**, from the laws, snake identities and standard bends of the
charged datum. -/
theorem fusedWire_laws (s : Bool) : (X.fusedWire srt reader s).Laws := X.toResolved.fusedWire_laws srt reader s

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
