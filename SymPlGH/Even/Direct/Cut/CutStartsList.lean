module

public import SymPlGH.Even.Direct.Cut.CutFinal
public import SymPlGH.Even.Direct.TerminalCutFresh
public import SymPlGH.Even.Direct.Cut.CutGraphStarts

/-!
# The starting ends and the read positions of the cut graph from their sources

Lemma 14.23 (the program has polynomial size and is computed in polynomial time;
a start reader is applied after the stored state, directly on the indicated letter; every strand has a chosen
start, at an end or at a cut of a circle) and Lemma 14.37 (no word is expanded).

The starting ends of the cut graph (`CutStart`) and the read positions of its ports (`readAt`) are listed from their
sources, never by scanning the ends or the positions of the state:

* **the reads** (`readList`, `portReadsOf`): the representative starts (`labelStarts`) at the ribbon of the port, each
 one position, reflected at a dual port; the reset reads among them (`portReset`, `portResetsOf`): those whose label no
 node starts (Lemma 14.34: the read of a label that a node starts continues its strand);
* **the starts at the coupon nodes** (`couponPortStarts`): the positions of the ports of the coupon nodes whose letter
  leaves the node or is a reset read (`portDir`: the direction read off the replay of the starts; `portReset`);
* **the reads at the owners** (`readStarts`): the exposed end at a reset read position of a port of an owner at which
  the strand enters the owner;
* **the cuts of the circles** (`cutStartsOf`): the first end of every cut letter;
* **the free legs of the coupons inside the owners** (`LegStart`): an end of a letter of an owner recipe without a
  partner through a join, not at the target, off the rails, at which the strand enters its letter.

When the segments of the ports are single letters, one per letter, the reset reads are listed exactly
(`resetList_spec`).
When moreover the direction of every run is that of the replay and the facts of the drawing hold (`StartsFacts`), the
four lists hold every starting end off the rails and nothing else (`startsList_spec`): off the rails an owner is cut
only at the cuts of its circles; a cut circle is anchored at the first end of its cut letter, whose other end is on
the same cut strand; an uncut strand with an end without a partner has a second such end of the other direction, so
it is anchored at the end at which it enters, and that end is a start unless it is an unread entering end of the
target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record (RecordDatum)
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The sources -/

/-- **The labelled word of a ribbon in the replay of the starts** (Lemma 14.23, the forward calculation): the starts of
the state written letter by letter and replayed along its record. -/
def replayWord (p : MacroState) (e : ℕ) : List (Letter × StrandStart) :=
  replayRecord (startsLabelled p.strands) p.wiring e

/-- **The direction of a port position from the replay** (Lemma 14.34): at a forward port the letter
leaves the node when
the replayed letter of its position is not dualized; at a dual port the reflected position, with the other
orientation. -/
def portDir (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool :=
  if q.2 then ((replayWord p q.1).getD (portLen p q - 1 - i) ((0, false), (0, 0))).1.2
  else !((replayWord p q.1).getD i ((0, false), (0, 0))).1.2

/-- **A read position of a port** (Lemma 14.34): its position on the ribbon, reflected at a dual port, is a
representative start. -/
def portRead (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool :=
  decide ((q.1, if q.2 then portLen p q - 1 - i else i) ∈ labelStarts p)

/-- **The read positions of a port from the representative starts** (Lemma 14.34): every representative start on the
ribbon of the port is one position, reflected at a dual port. -/
def readList (p : MacroState) (q : ℕ × Bool) : List (ℕ × ℕ) :=
  (labelStarts p).filterMap fun s =>
    if s.1 = q.1 ∧ s.2 < portLen p q then some (if q.2 then portLen p q - 1 - s.2 else s.2, 1) else none

/-- The read positions of the port `k` of the node `v`. -/
def portReadsOf (p : MacroState) (v k : ℕ) : List (ℕ × ℕ) := readList p (portOf p v k)

open Classical in
/-- **A reset position of a port** (Lemma 14.34): a read position whose label no node starts; the read of a
label that a node starts continues its strand. -/
def portReset {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
    (Dd : ReplayDeco) (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool :=
  portRead p q i && decide (∀ lab ∈ positionLabel p (q.1, if q.2 then portLen p q - 1 - i else i),
    ¬ Dd.NodeStarted NT p lab)

/-- **The reset positions of the port `k` of the node `v`**: its read positions whose labels no node starts. -/
def portResetsOf {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
    (Dd : ReplayDeco) (p : MacroState) (v k : ℕ) : List (ℕ × ℕ) :=
  (portReadsOf p v k).filter fun iv => portReset NT Dd p (portOf p v k) iv.1

/-- **The starts at the coupon nodes** (Lemma 14.34): every position of a port of a coupon node whose letter leaves the
node or is a reset read. -/
def couponPortStarts {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
    (Dd : ReplayDeco) (p : MacroState) : List CEnd :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inl _ => (List.range (vertexAt p v).2.length).flatMap fun k =>
        ((List.range (portLen p (portOf p v k))).filter fun i =>
          portDir p (portOf p v k) i || portReset NT Dd p (portOf p v k) i).map fun i => .term v k i
    | .inr _ => []

/-- **The reads at the owners** (Lemma 14.23: a start reader is applied after the stored state, directly on
the indicated letter): the exposed end at every reset read position of a port of an owner at which the strand enters
the owner. -/
def readStarts {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
    (Dd : ReplayDeco) (p : MacroState) : List CEnd :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr _ => (List.range (vertexAt p v).2.length).flatMap fun k =>
        ((portResetsOf NT Dd p v k).filter fun iv => !portDir p (portOf p v k) iv.1).map fun iv =>
          exposedEnd p v k iv.1
    | .inl _ => []

/-- **The starts at the cuts of the circles** (Lemma 14.36: every circle returns to the position of its cut): the
first end of every cut letter. -/
def cutStartsOf (cuts : List (ℕ × ℕ)) : List CEnd := cuts.map fun x => .own x false

/-- **A free leg of a coupon inside an owner at which its strand starts** (Lemma 14.34: a strand ends at a leg of a
bounded coupon or at a current argument of a transport): an end of a letter off the rails of an owner recipe without a
partner through a join, not an end of the target, at which the strand enters its letter. -/
def LegStart (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)
    (s : CEnd) : Prop :=
  ∃ v r x b, v < p.1.2.2.length ∧ (vertexAt p v).1 = .inr r ∧ s = .own x b ∧ x ∈ Expr.positions p.1.1 r ∧
    rail (Expr.letterOf p.1.1 x) = false ∧ Expr.joinPartner p.1.1 listOne tsrc r (x, b) = none ∧
    (x, b) ∉ Expr.tgtEnds p.1.1 r ∧ Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (x, b) = false

/-- **The starting ends from their sources** (Lemma 14.34): the starts at the coupon nodes, the reads at the owners, the
cuts of the circles and the free legs at which strands start. -/
def startsList {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
    (Dd : ReplayDeco) (p : MacroState) (cuts : List (ℕ × ℕ)) (legs : List CEnd) : List CEnd :=
  couponPortStarts NT Dd p ++ readStarts NT Dd p ++ cutStartsOf cuts ++ legs

/-! ## The reads -/

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {Dd : ReplayDeco} {p :
    MacroState}

open Classical in
/-- **A read position of a port is a reset position** when the segments of the port are single letters, one per
letter: a representative start at its position whose label no node starts. -/
theorem readAt_eq_portReset {q : ℕ × Bool} (hunit : ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1)
    (hlen : (Dd.portSegs p q).length = portLen p q) {i : ℕ} (hi : i < portLen p q) :
    readAt NT Dd p q i = portReset NT Dd p q i := by
  have hi' : i < (Dd.portSegs p q).length := by rw [hlen]; exact hi
  rw [readAt_of_unit NT Dd p hunit hi']
  have hseg : (Dd.segsAt p (Dd.addrOf p q.1)).length = portLen p q := by
    rw [← Dd.length_portSegs p q, hlen]
  have key := Dd.resetFlags_getD NT p q i
  unfold ReplayDeco.resetRun ReplayDeco.readRun at key
  rw [hseg] at key
  unfold portReset portRead
  rw [Bool.eq_iff_iff, key]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hi', h⟩⟩

/-- **The read positions of a port listed from the representative starts are its read positions.** -/
theorem mem_readList {q : ℕ × Bool} {i : ℕ} (hi : i < portLen p q) :
    (∃ iv ∈ readList p q, iv.1 ≤ i ∧ i < iv.1 + iv.2) ↔ portRead p q i = true := by
  unfold portRead readList
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨iv, hiv, h1, h2⟩
    obtain ⟨s, hs, hsv⟩ := List.mem_filterMap.mp hiv
    by_cases hc : s.1 = q.1 ∧ s.2 < portLen p q
    · rw [ite_eq_left hc, Option.some.injEq] at hsv
      subst hsv
      have hs2 : (if q.2 = true then portLen p q - 1 - i else i) = s.2 := by
        by_cases hq : q.2 = true
        · simp only [hq, ↓reduceIte] at h1 h2 ⊢
          omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          omega
      rw [hs2, ← hc.1]
      exact hs
    · rw [ite_eq_right hc] at hsv
      exact absurd hsv (by simp)
  · intro h
    have hlt : (if q.2 = true then portLen p q - 1 - i else i) < portLen p q := by split_ifs <;> omega
    refine ⟨((if q.2 = true then portLen p q - 1 - (if q.2 = true then portLen p q - 1 - i else i)
      else (if q.2 = true then portLen p q - 1 - i else i)), 1), ?_, ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨_, h, ?_⟩
      rw [ite_eq_left ⟨rfl, hlt⟩]
    · simp only
      split_ifs <;> omega
    · simp only
      split_ifs <;> omega

end Reads

/-! ## The walks of the cut strands of an owner -/

section Walks

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}
  {r : Recipe}

/-- **A walk of a cut strand stays on the letters of the recipe.** -/
theorem cutWalk_positions {s : ((ℕ × ℕ) × Bool) × Bool} (hs : s.1.1 ∈ Expr.positions ws r) :
    ∀ (k : ℕ) {t : ((ℕ × ℕ) × Bool) × Bool}, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) k s = some t →
      t.1.1 ∈ Expr.positions ws r
  | 0, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [← h]
      exact hs
  | k + 1, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred _ h
      have ih := cutWalk_positions hs k ht'
      obtain ⟨⟨y, c⟩, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨z, hz, rfl⟩ := hst
      cases u
      · simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hz
        exact (Expr.joinPartner_mem ws listOne tsrc r hz).2
      · simp only [Expr.cutPartner, ↓reduceIte] at hz
        split_ifs at hz
        obtain rfl := (Option.some.inj hz)
        exact ih

/-- **The ends of a walk of a cut strand are ends of that strand.** -/
theorem cutWalk_linked : ∀ (k : ℕ) {s t : ((ℕ × ℕ) × Bool) × Bool},
    pairSeq (Expr.cutPartner ws listOne tsrc Cut r) k s = some t → Expr.CutLinked ws listOne tsrc Cut r s.1 t.1
  | 0, s, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [h]
      exact Relation.EqvGen.refl _
  | k + 1, s, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred _ h
      have ih := cutWalk_linked k ht'
      obtain ⟨⟨y, c⟩, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨z, hz, rfl⟩ := hst
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨u, hz⟩)

/-- **A walk of a cut strand from an end without a partner of the other kind ends**, at an end without a partner of
the kind it would follow next, on the same strand. -/
theorem cutWalk_last (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc) {s : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ Expr.positions ws r) (hstart : Expr.cutPartner ws listOne tsrc Cut r (!s.2) s.1 = none) :
    ∃ L z u, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) L s = some (z, u) ∧
      Expr.cutPartner ws listOne tsrc Cut r u z = none ∧ Expr.CutLinked ws listOne tsrc Cut r s.1 z := by
  have hinv := Expr.cutPartner_inv (Cut := Cut) hnd hT
  have hF : ∀ j t, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) j s = some t →
      t ∈ (((Expr.positions ws r).toFinset ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool)) := by
    intro j t ht
    have := cutWalk_positions hs j ht
    simp [Finset.mem_product, this]
  obtain ⟨L, ⟨z, u⟩, ht, htn⟩ := pairSeq_last hinv hstart _ hF
  refine ⟨L, z, u, ht, ?_, cutWalk_linked L ht⟩
  simpa [pairStep] using htn

end Walks

/-! ## The starting ends -/

/-- **The facts of a state the listed starts read** (Lemma 14.34): the facts of the drawing and of the rails; the ports
off the rails; every owner recipe typed by its labelling and continuing its letters at its tables; the direction at a
target end of an owner is the direction of its run; every segment of a port is one letter and a port has one segment
per letter; and the direction of a run is the direction read off the replay of the starts. -/
structure StartsFacts (Dd : ReplayDeco) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (rail : Letter → Bool) (p : MacroState) : Prop where
  ports : PortFacts listOne tsrc p
  rails : RailFacts listOne tsrc rail p
  off : PortsOff rail p
  typed : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
    r.LabelTyped (ownerLab listOne tsrc p (vertexAt p v)) p.1.1 listOne tsrc ∧ r.Typed p.1.1 ∧
      Expr.TablesContinue p.1.1 listOne tsrc r
  outOwner : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ k < (vertexAt p v).2.length,
    ∀ i < portLen p (portOf p v k), ∀ h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length,
      Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] =
        leavesAt Dd p (portOf p v k) i
  unit : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ s ∈ Dd.portSegs p (portOf p v k),
    (Dd.prog p).len s.1 = 1
  len : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
    (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k)
  dir : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
    leavesAt Dd p (portOf p v k) i = portDir p (portOf p v k) i

section Starts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {Dd : ReplayDeco} {listOne : ℕ
    → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- The coupon port starts are the terminal ends at coupon vertices that are starts. -/
theorem mem_couponPortStarts {s : CEnd} :
    s ∈ couponPortStarts NT Dd p ↔ ∃ v k i, s = .term v k i ∧ v < p.1.2.2.length ∧ (∃ l, (vertexAt p v).1 = .inl l) ∧
      k < (vertexAt p v).2.length ∧ i < portLen p (portOf p v k) ∧
      (portDir p (portOf p v k) i || portReset NT Dd p (portOf p v k) i) = true := by
  unfold couponPortStarts
  constructor
  · intro h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · rename_i l hl
      obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hi1, hi2⟩ := List.mem_filter.mp hi
      exact ⟨v, k, i, rfl, List.mem_range.mp hv, ⟨l, hl⟩, List.mem_range.mp hk, List.mem_range.mp hi1, hi2⟩
    · simp at hm
  · rintro ⟨v, k, i, rfl, hv, ⟨l, hl⟩, hk, hi, hd⟩
    refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
    rw [hl]
    exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hd⟩, rfl⟩⟩

/-- The entries of the read list of a port are single positions. -/
theorem readList_snd {q : ℕ × Bool} {iv : ℕ × ℕ} (h : iv ∈ readList p q) : iv.2 = 1 := by
  obtain ⟨s, -, hsv⟩ := List.mem_filterMap.mp h
  by_cases hc : s.1 = q.1 ∧ s.2 < portLen p q
  · rw [ite_eq_left hc, Option.some.injEq] at hsv
    rw [← hsv]
  · rw [ite_eq_right hc] at hsv
    exact absurd hsv (by simp)

/-- The entries of the read list of a port are its read positions, one at a time. -/
theorem mem_readList_iff {q : ℕ × Bool} {iv : ℕ × ℕ} :
    iv ∈ readList p q ↔ iv.2 = 1 ∧ iv.1 < portLen p q ∧ portRead p q iv.1 = true := by
  constructor
  · intro h
    obtain ⟨s, hs, hsv⟩ := List.mem_filterMap.mp h
    by_cases hc : s.1 = q.1 ∧ s.2 < portLen p q
    · rw [ite_eq_left hc, Option.some.injEq] at hsv
      subst hsv
      have hlt : (if q.2 = true then portLen p q - 1 - s.2 else s.2) < portLen p q := by split_ifs <;> omega
      exact ⟨rfl, hlt, (mem_readList (p := p) (q := q) hlt).mp ⟨_, h, le_rfl, by simp⟩⟩
    · rw [ite_eq_right hc] at hsv
      exact absurd hsv (by simp)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨iv', hiv', hle, hlt⟩ := (mem_readList h2).mpr h3
    have e1 := readList_snd hiv'
    obtain ⟨a, b⟩ := iv
    obtain ⟨a', b'⟩ := iv'
    simp only at h1 e1 hle hlt
    subst h1 e1
    obtain rfl : a' = a := by omega
    exact hiv'

/-- **The reset lists of the ports** (Lemma 14.34): when the segments of every port are single letters, one
per letter, an interval of the reset list of a port holds a position exactly when it is a read position of the cut
graph. -/
theorem resetList_spec (hunit : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      ∀ s ∈ Dd.portSegs p (portOf p v k), (Dd.prog p).len s.1 = 1)
    (hlen : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k)) :
    ReadsList NT Dd p (portResetsOf NT Dd p) := by
  intro v hv k hk i hi
  rw [readAt_eq_portReset (hunit v hv k hk) (hlen v hv k hk) hi]
  unfold portResetsOf portReadsOf
  constructor
  · rintro ⟨iv, hiv, h1, h2⟩
    obtain ⟨hivr, hres⟩ := List.mem_filter.mp hiv
    have e1 := readList_snd hivr
    obtain ⟨a, b⟩ := iv
    simp only at e1 h1 h2 hres
    subst e1
    obtain rfl : a = i := by omega
    exact hres
  · intro h
    have hrd : portRead p (portOf p v k) i = true := ((Bool.and_eq_true _ _).mp h).1
    exact ⟨(i, 1), List.mem_filter.mpr ⟨mem_readList_iff.mpr ⟨rfl, hi, hrd⟩, h⟩, le_rfl, by simp⟩

/-- The read starts are the terminal ends at ports of recipe vertices that are read. -/
theorem mem_readStarts {s : CEnd} :
    s ∈ readStarts NT Dd p ↔ ∃ v r k i, v < p.1.2.2.length ∧ (vertexAt p v).1 = .inr r ∧
      k < (vertexAt p v).2.length ∧ i < portLen p (portOf p v k) ∧ portReset NT Dd p (portOf p v k) i = true ∧
      portDir p (portOf p v k) i = false ∧ s = exposedEnd p v k i := by
  unfold readStarts portResetsOf portReadsOf
  constructor
  · intro h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · rename_i r hr
      obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hiv1, hiv2⟩ := List.mem_filter.mp hiv
      obtain ⟨hiv1, hres⟩ := List.mem_filter.mp hiv1
      obtain ⟨-, hlt, -⟩ := mem_readList_iff.mp hiv1
      exact ⟨v, r, k, iv.1, List.mem_range.mp hv, hr, List.mem_range.mp hk, hlt, hres, by simpa using hiv2, rfl⟩
    · simp at hm
  · rintro ⟨v, r, k, i, hv, hr, hk, hi, hres, hd, rfl⟩
    have hrd : portRead p (portOf p v k) i = true := ((Bool.and_eq_true _ _).mp hres).1
    refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
    rw [hr]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨(i, 1), List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨mem_readList_iff.mpr ⟨rfl, hi, hrd⟩, hres⟩, by simpa using hd⟩, rfl⟩⟩

/-- **A position of the target of an owner is a position of one of its ports.** -/
theorem exists_port_of_tgt (hF : PortFacts listOne tsrc p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {n : ℕ} (hn : n < (Expr.tgtEnds p.1.1 r).length) :
    ∃ k i, k < (vertexAt p v).2.length ∧ i < portLen p (portOf p v k) ∧ n = portOffset p v k + i := by
  have hlen := hF.tgt _ (vertexAt_mem p hv) r hr
  rw [hlen] at hn
  have key : ∀ (l : List (ℕ × Bool)) (n : ℕ), n < (l.map (portLen p)).sum →
      ∃ k i, k < l.length ∧ i < portLen p (l.getD k (0, false)) ∧
        n = ((l.take k).map (portLen p)).sum + i := by
    intro l
    induction l with
    | nil => intro n h; simp at h
    | cons q l ih =>
        intro n h
        simp only [List.map_cons, List.sum_cons] at h
        by_cases hq : n < portLen p q
        · exact ⟨0, n, by simp, by simpa using hq, by simp⟩
        · obtain ⟨k, i, hk, hi, he⟩ := ih (n - portLen p q) (by omega)
          refine ⟨k + 1, i, by simpa using hk, by simpa using hi, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
  obtain ⟨k, i, hk, hi, he⟩ := key _ n hn
  exact ⟨k, i, hk, hi, he⟩

/-- **The ends of the letter of a cut of a circle are on one cut strand**: the walk from the second end goes around the
circle and ends at the first end, since the directions change at every step. -/
theorem cutLinked_cutEnds {r : Recipe} (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce p.1.1 listOne tsrc)
    {lab : ℕ → List LabelSeg} (hL : r.LabelTyped lab p.1.1 listOne tsrc) (hTy : r.Typed p.1.1)
    (hC : Expr.TablesContinue p.1.1 listOne tsrc r) {x : ℕ × ℕ}
    (hxc : x ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r)
    (hrailL : ∀ y, Expr.Linked p.1.1 listOne tsrc r x y → rail (Expr.letterOf p.1.1 y) = false) :
    Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, true) (x, false) := by
  obtain ⟨hcap, hinner, -⟩ := (Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hxc
  obtain ⟨hca, hxl, -⟩ := (Expr.mem_capLetters p.1.1 rail).mp hcap
  have hcx : Expr.ownerCut p.1.1 listOne tsrc rail r x := ⟨hca, Or.inl hxc⟩
  have hxpos : x ∈ Expr.positions p.1.1 r :=
    List.mem_flatMap.mpr ⟨x.1, Expr.capAddrs_sub r _ hca, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hxl⟩⟩
  obtain ⟨L, z, u, hw, hzn, hzl⟩ := cutWalk_last (Cut := Expr.ownerCut p.1.1 listOne tsrc rail r) hnd hOnce
    (s := ((x, true), false)) hxpos (by simp [Expr.cutPartner, hcx])
  have hflip := pairSeq_flip (Expr.cutPartner_out (Cut := Expr.ownerCut p.1.1 listOne tsrc rail r) hL hTy hC) L hw
  have hlx : Expr.Linked p.1.1 listOne tsrc r x z.1 := Expr.linked_of_cutLinked hzl
  cases u
  · exact absurd (by simpa [Expr.cutPartner] using hzn) (hinner z.1 hlx z.2)
  · have hzc : Expr.ownerCut p.1.1 listOne tsrc rail r z.1 := by
      by_contra h
      simp [Expr.cutPartner, h] at hzn
    have hzcc : z.1 ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r := by
      rcases hzc.2 with h | h
      · exact h
      · rw [hrailL z.1 hlx] at h
        exact absurd h (by simp)
    have hz1 : z.1 = x := (Expr.eq_of_circleCuts_linked p.1.1 listOne tsrc rail hxc hzcc hlx).symm
    obtain ⟨z1, z2⟩ := z
    simp only at hz1
    subst hz1
    cases z2
    · exact hzl
    · simp only at hflip
      cases h : Expr.endOut lab (z1, true) <;> simp [h] at hflip

variable (hS : StartsFacts Dd listOne tsrc rail p)
include hS

/-- **A listed start at a coupon node is a starting end off the rails.** -/
theorem couponStart_cutStart {s : CEnd} (hs : s ∈ couponPortStarts NT Dd p) :
    s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s := by
  obtain ⟨v, k, i, rfl, hv, ⟨l, hl⟩, hk, hi, hd⟩ := mem_couponPortStarts.mp hs
  refine ⟨mem_endsOf_term.mpr ⟨hv, ⟨l, hl⟩, hk, hi, hS.off v hv k hk i hi⟩, ?_⟩
  show leavesAt Dd p (portOf p v k) i = true ∨ readAt NT Dd p (portOf p v k) i = true
  rw [hS.dir v hv k hk i hi, readAt_eq_portReset (hS.unit v hv k hk) (hS.len v hv k hk) hi]
  simpa [Bool.or_eq_true] using hd

/-- **A listed read at an owner is a starting end off the rails**: an entering end of the target is its own anchor,
and it is a reset read. -/
theorem readStart_cutStart {s : CEnd} (hs : s ∈ readStarts NT Dd p) :
    s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s := by
  obtain ⟨v, r, k, i, hv, hr, hk, hi, hrd, hd, rfl⟩ := mem_readStarts.mp hs
  have hF := hS.ports
  refine ⟨exposedEnd_mem hF hS.rails hv hk hi (hS.off v hv k hk i hi), ?_⟩
  obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hr hk hi
  rw [he]
  have hmem : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hlt
  have hnd := addresses_nodup_of_owner hF hv hr
  have hOnce := hF.once _ (vertexAt_mem p hv) r hr
  obtain ⟨hL, hTy, hC⟩ := hS.typed v hv r hr
  have hown : ownerOf p (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1.1 = some (v, r) :=
    ownerOf_vertex hF.addrs hv hr (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem))
  have hout : Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] =
      false := by
    rw [hS.outOwner v hv r hr k hk i hi hlt, hS.dir v hv k hk i hi, hd]
  have hcut : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1 := by
    intro h
    obtain ⟨xb, hxb, hxe⟩ := List.mem_map.mp hmem
    rw [← hxe] at h
    exact Expr.tgtPos_not_capAddrs p.1.1 r hnd xb hxb h.1
  have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
      (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] := by
    left
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
    exact Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd _ (Or.inr hmem)
  have hanc := Expr.anchorOf_startEnd (lab := ownerLab listOne tsrc p (vertexAt p v)) hnd hOnce hL hTy hC hcf
    ⟨hcut, hout⟩
  have hrec := recPort_tgt hF hv hr hk hi hlt
  simp only [CutStart, hown, Prod.mk.eta]
  refine ⟨hanc, ?_⟩
  rintro ⟨vki, hvki, -, hread⟩
  rw [hrec] at hvki
  obtain rfl := Option.some.inj hvki
  rw [readAt_eq_portReset (hS.unit v hv k hk) (hS.len v hv k hk) hi, hrd] at hread
  exact absurd hread (by simp)

/-- **The first end of the letter of a cut of a circle is a starting end off the rails.** -/
theorem cutStartOf_cutStart {cuts : List (ℕ × ℕ)} (hcuts : ∀ x, x ∈ cuts ↔ x ∈ circleCuts listOne tsrc rail p)
    {s : CEnd} (hs : s ∈ cutStartsOf cuts) : s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  have hF := hS.ports
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp ((hcuts x).mp hx)
  obtain ⟨v, hv, rfl⟩ := exists_index_of_mem p hw
  cases hvt : (vertexAt p v).1 with
  | inl l => simp [nodeCircleCuts, hvt] at hxw
  | inr r =>
      have hxr : x ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r := by simpa [nodeCircleCuts, hvt] using hxw
      obtain ⟨hcap, -, -⟩ := (Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hxr
      obtain ⟨hca, hxl, hrl⟩ := (Expr.mem_capLetters p.1.1 rail).mp hcap
      have hxpos : x ∈ Expr.positions p.1.1 r :=
        List.mem_flatMap.mpr ⟨x.1, Expr.capAddrs_sub r _ hca, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hxl⟩⟩
      refine ⟨mem_endsOf_own.mpr ⟨v, r, hv, hvt, hxpos, hrl⟩, ?_⟩
      have hnd := addresses_nodup_of_owner hF hv hvt
      obtain ⟨hL, hTy, hC⟩ := hS.typed v hv r hvt
      have hown : ownerOf p x.1 = some (v, r) := ownerOf_vertex hF.addrs hv hvt (Expr.capAddrs_sub r _ hca)
      have hrail : ∀ y, Expr.Linked p.1.1 listOne tsrc r x y → rail (Expr.letterOf p.1.1 y) = false :=
        fun y hy => rail_linked_circleCut rail hL hTy hC hS.rails.dual hxr hy
      have hanc := anchorOf_circleCut rail (lab := ownerLab listOne tsrc p (vertexAt p v)) hxr hrail
      have hnt : (x, false) ∉ Expr.tgtEnds p.1.1 r := by
        intro hm
        obtain ⟨xb, hxb, hxe⟩ := List.mem_map.mp hm
        have := Expr.tgtPos_not_capAddrs p.1.1 r hnd xb hxb
        rw [show xb.1 = x from congrArg Prod.fst hxe] at this
        exact this hca
      simp only [CutStart, hown]
      refine ⟨hanc, ?_⟩
      rintro ⟨vki, hvki, -⟩
      unfold recPort at hvki
      rw [hown] at hvki
      simp [hnt] at hvki

/-- **A free leg of a coupon inside an owner at which its strand starts is a starting end off the rails.** -/
theorem legStart_cutStart {s : CEnd} (hs : LegStart listOne tsrc rail p s) :
    s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s := by
  obtain ⟨v, r, x, b, hv, hr, rfl, hx, hrl, hjp, hnt, hout⟩ := hs
  have hF := hS.ports
  refine ⟨mem_endsOf_own.mpr ⟨v, r, hv, hr, hx, hrl⟩, ?_⟩
  have hnd := addresses_nodup_of_owner hF hv hr
  have hOnce := hF.once _ (vertexAt_mem p hv) r hr
  obtain ⟨hL, hTy, hC⟩ := hS.typed v hv r hr
  have hown : ownerOf p x.1 = some (v, r) := ownerOf_vertex hF.addrs hv hr (Expr.addr_of_mem_positions p.1.1 hx)
  have hcut : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := by
    rintro ⟨-, hc | hc⟩
    · exact ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hc).2.1 x (Relation.EqvGen.refl _) b hjp
    · rw [hrl] at hc
      exact absurd hc (by simp)
  have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, b) :=
    Or.inl (by simpa [Expr.cutPartner] using hjp)
  have hanc := Expr.anchorOf_startEnd (lab := ownerLab listOne tsrc p (vertexAt p v)) hnd hOnce hL hTy hC hcf
    ⟨hcut, hout⟩
  simp only [CutStart, hown]
  refine ⟨hanc, ?_⟩
  rintro ⟨vki, hvki, -⟩
  unfold recPort at hvki
  rw [hown] at hvki
  simp [hnt] at hvki

/-- **A starting end of an owner off the rails is listed**: at a cut letter it is the first end of the cut of a
circle; at an uncut letter it is the end at which its strand enters, which no walk can avoid, so it is a read of the
target or a free leg. -/
theorem own_mem_lists {cuts : List (ℕ × ℕ)} (hcuts : ∀ x, x ∈ cuts ↔ x ∈ circleCuts listOne tsrc rail p)
    {legs : List CEnd} (hlegs : ∀ s, s ∈ legs ↔ LegStart listOne tsrc rail p s) {x : ℕ × ℕ} {b : Bool}
    (he : CEnd.own x b ∈ endsOf rail p) (hst : CutStart NT Dd rail listOne tsrc p (.own x b)) :
    CEnd.own x b ∈ readStarts NT Dd p ∨ CEnd.own x b ∈ cutStartsOf cuts ∨ CEnd.own x b ∈ legs := by
  have hF := hS.ports
  obtain ⟨v, r, hv, hr, hx, hrl⟩ := mem_endsOf_own.mp he
  have hnd := addresses_nodup_of_owner hF hv hr
  have hOnce := hF.once _ (vertexAt_mem p hv) r hr
  obtain ⟨hL, hTy, hC⟩ := hS.typed v hv r hr
  have hown : ownerOf p x.1 = some (v, r) := ownerOf_vertex hF.addrs hv hr (Expr.addr_of_mem_positions p.1.1 hx)
  simp only [CutStart, hown] at hst
  obtain ⟨ha, hnot⟩ := hst
  have hex := Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hOnce (x, b)
  obtain ⟨hcf, -, hch⟩ := Expr.anchorOf_choice (lab := ownerLab listOne tsrc p (vertexAt p v)) hex
  rw [ha] at hcf hch
  have hrailL : ∀ y, Expr.Linked p.1.1 listOne tsrc r x y → rail (Expr.letterOf p.1.1 y) = false := fun y hy => by
    rw [hS.rails.linked v hv r hr x y hy]
    exact hrl
  have hcutC : ∀ y, Expr.Linked p.1.1 listOne tsrc r x y → Expr.ownerCut p.1.1 listOne tsrc rail r y →
      y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r := fun y hy hc => by
    rcases hc.2 with h | h
    · exact h
    · rw [hrailL y hy] at h
      exact absurd h (by simp)
  by_cases hcx : Expr.ownerCut p.1.1 listOne tsrc rail r x
  · -- the first end of the cut of a circle
    have hxc := hcutC x (Relation.EqvGen.refl _) hcx
    have hb : b = false := by
      by_contra hb'
      have hbt : b = true := by simpa using hb'
      subst hbt
      have hlink := cutLinked_cutEnds hnd hOnce hL hTy hC hxc hrailL
      have hcon := Expr.anchorOf_congr (lab := ownerLab listOne tsrc p (vertexAt p v)) hlink
      rw [ha, anchorOf_circleCut rail hxc hrailL] at hcon
      simp at hcon
    subst hb
    refine Or.inr (Or.inl (List.mem_map.mpr ⟨x, (hcuts x).mpr ?_, rfl⟩))
    exact List.mem_flatMap.mpr ⟨vertexAt p v, vertexAt_mem p hv, by simpa [nodeCircleCuts, hr] using hxc⟩
  · have hjp : Expr.joinPartner p.1.1 listOne tsrc r (x, b) = none := by
      rcases hcf with h | h
      · simpa [Expr.cutPartner] using h
      · simp [Expr.cutPartner, hcx] at h
    -- no letter on the strand is cut
    have hninner : ∀ y, Expr.Linked p.1.1 listOne tsrc r x y → ¬ Expr.ownerCut p.1.1 listOne tsrc rail r y :=
      fun y hy hc => ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp (hcutC y hy hc)).2.1 x
        (Relation.EqvGen.symm _ _ hy) b hjp
    -- the anchor is the end at which the strand starts
    have hstart : Expr.StartEnd (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p (vertexAt p v))
        (x, b) := by
      rcases hch with h | ⟨hns, -⟩
      · exact h
      · exfalso
        have hout : Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (x, b) = true := by
          by_contra h'
          exact hns ⟨(x, b), hcf, Relation.EqvGen.refl _, hcx, by simpa using h'⟩
        obtain ⟨L, z, u, hw, hzn, hzl⟩ := cutWalk_last (Cut := Expr.ownerCut p.1.1 listOne tsrc rail r) hnd hOnce
          (s := ((x, b), true)) hx (by simpa [Expr.cutPartner] using hjp)
        have hflip := pairSeq_flip (Expr.cutPartner_out (Cut := Expr.ownerCut p.1.1 listOne tsrc rail r) hL hTy hC)
          L hw
        have hzc := hninner z.1 (Expr.linked_of_cutLinked hzl)
        simp only [hout] at hflip
        cases u
        · exact hns ⟨z, Or.inl hzn, hzl, hzc, by simpa using hflip⟩
        · simp [Expr.cutPartner, hzc] at hzn
    by_cases ht : (x, b) ∈ Expr.tgtEnds p.1.1 r
    · -- a read at a port of the owner
      left
      obtain ⟨n, hn, hne⟩ := List.mem_iff_getElem.mp ht
      obtain ⟨k, i, hk, hi, rfl⟩ := exists_port_of_tgt hF hv hr hn
      have hrec := recPort_tgt hF hv hr hk hi hn
      rw [hne] at hrec
      have hdir : portDir p (portOf p v k) i = false := by
        rw [← hS.dir v hv k hk i hi, ← hS.outOwner v hv r hr k hk i hi hn, hne]
        exact hstart.2
      have hrd : portReset NT Dd p (portOf p v k) i = true := by
        rw [← readAt_eq_portReset (hS.unit v hv k hk) (hS.len v hv k hk) hi]
        by_contra h'
        exact hnot ⟨(v, k, i), hrec, hstart.2, by simpa using h'⟩
      obtain ⟨hlt2, hee⟩ := exposedEnd_owner hF hv hr hk hi
      refine mem_readStarts.mpr ⟨v, r, k, i, hv, hr, hk, hi, hrd, hdir, ?_⟩
      rw [hee]
      simp only [hne]
    · -- a free leg of a coupon of the recipe
      exact Or.inr (Or.inr ((hlegs _).mpr ⟨v, r, x, b, hv, hr, rfl, hx, hrl, hjp, ht, hstart.2⟩))

omit hS in
/-- **The starting ends from their sources are the starting ends of the state off the rails** (Lemma 14.34): with the
facts of the state, the cuts of its circles and its free legs at which strands start, the list holds every starting end
off the rails and nothing else, in some order and with some repetitions (the form `StartsList` of the band system of
the cut graph). -/
theorem startsList_spec (hS : StartsFacts Dd listOne tsrc rail p) {cuts : List (ℕ × ℕ)}
    (hcuts : ∀ x, x ∈ cuts ↔ x ∈ circleCuts listOne tsrc rail p) {legs : List CEnd}
    (hlegs : ∀ s, s ∈ legs ↔ LegStart listOne tsrc rail p s) :
    StartsList NT Dd rail listOne tsrc p (startsList NT Dd p cuts legs) := by
  intro s
  constructor
  · intro hs
    simp only [startsList, List.mem_append] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact couponStart_cutStart hS hs
    · exact readStart_cutStart hS hs
    · exact cutStartOf_cutStart hS hcuts hs
    · exact legStart_cutStart hS ((hlegs s).mp hs)
  · rintro ⟨he, hst⟩
    simp only [startsList, List.mem_append]
    cases s with
    | term v k i =>
        obtain ⟨hv, ⟨l, hl⟩, hk, hi, -⟩ := mem_endsOf_term.mp he
        have hst' : leavesAt Dd p (portOf p v k) i = true ∨ readAt NT Dd p (portOf p v k) i = true := hst
        rw [hS.dir v hv k hk i hi, readAt_eq_portReset (hS.unit v hv k hk) (hS.len v hv k hk) hi] at hst'
        exact Or.inl (Or.inl (Or.inl (mem_couponPortStarts.mpr ⟨v, k, i, rfl, hv, ⟨l, hl⟩, hk, hi,
          by simpa [Bool.or_eq_true] using hst'⟩)))
    | own x b =>
        rcases own_mem_lists hS hcuts hlegs he hst with h | h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

end Starts

end CutGraph

end SymPlGH.Record.Direct
