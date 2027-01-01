module

public import SymPlGH.Even.Direct.Cut.CutGraphPartners
public import SymPlGH.Even.Direct.TerminalPassages

/-!
# Every end of the cut graph is linked to exactly one starting end

Lemma 14.23 (the run lists of the reverse calculation, where each strand is
traced with its accumulated words, its start variable is put at its entrance section, and a circle gets its return
condition) and Lemma 14.34 (a strand has one start; a read starts it anew; a circle is cut at its read).

The cut graph is split into **pieces**: a piece of an owner is a cut strand of its recipe, a piece of a coupon node is a
single end. Every cut strand has one anchor (`Expr.anchorOf`), and a piece is **entered** when its anchor is an entering
target end at an unread position of a ribbon, or the end of a coupon node is an entering unread end. An entered piece
continues the piece across the ribbon (`upstream`). Read in the direction of the strands, the two ends of an unread
ribbon letter are one leaving and one entering end (`CutStartFacts.outOwner`, `CutStartFacts.leavesDual`); the rank of
the entering run of a piece is larger than that of the entering run of the piece it continues (`CutStartFacts.rkStep`,
Section 14: the rank counts the passages of the strand through owners and increases on the ribbons). So the pieces
continued from any piece end at a piece that is not entered, whose start is a starting end (`exists_cutStart`), and the
start reached from an end (`rootEnd`) is the same at the two ends of every partner pair (`rootEnd_partner`) and is the
end itself at a starting end (`rootEnd_cutStart`): two starting ends linked to one end are equal.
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

/-! ## The facts read by the starts -/

/-- **The facts of a state the starts of its cut graph read** (Lemma 14.34): the facts of the drawing, of
the rails and of the reads; every owner recipe is typed by its labelling and continues its letters at its tables; at
every position of every port the direction of the strand at the exposed end is the direction of its run, and the runs
at the two ends of a ribbon letter have opposite directions; and the ranks `rk` of the runs are equal at the two ends
of a ribbon letter and increase from the entering run of the anchor of a cut strand of an owner to every leaving run
of the strand. -/
structure CutStartFacts {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (rk : ℕ × Bool → ℕ → ℕ)
    (p : MacroState) : Prop where
  ports : PortFacts listOne tsrc p
  reads : ReadSymm NT Dd p
  typed : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
    r.LabelTyped (ownerLab listOne tsrc p (vertexAt p v)) p.1.1 listOne tsrc ∧ r.Typed p.1.1 ∧
      Expr.TablesContinue p.1.1 listOne tsrc r
  outOwner : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ k < (vertexAt p v).2.length,
    ∀ i < portLen p (portOf p v k), ∀ h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length,
      Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] =
        leavesAt Dd p (portOf p v k) i
  leavesDual : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
    leavesAt Dd p ((portOf p v k).1, !(portOf p v k).2) (portLen p (portOf p v k) - 1 - i) =
      !leavesAt Dd p (portOf p v k) i
  rkDual : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
    rk ((portOf p v k).1, !(portOf p v k).2) (portLen p (portOf p v k) - 1 - i) = rk (portOf p v k) i
  rkStep : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ k < (vertexAt p v).2.length,
    ∀ i < portLen p (portOf p v k), ∀ h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length,
      Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] = true →
      ∀ v' k' i', recPort p (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
          (ownerLab listOne tsrc p (vertexAt p v)) r (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]).1
          (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
          (ownerLab listOne tsrc p (vertexAt p v)) r (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]).2 =
          some (v', k', i') →
        Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.anchorOf p.1.1 listOne tsrc
          (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p (vertexAt p v)) r
          (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]) = false →
        readAt NT Dd p (portOf p v' k') i' = false → rk (portOf p v' k') i' < rk (portOf p v k) i

/-! ## The pieces and their continuation across the ribbons -/

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) (listOne : ℕ
    → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (rk : ℕ × Bool → ℕ → ℕ) (p : MacroState)

/-- The anchor of the cut strand of an end of the owner `v` with the recipe `r`. -/
abbrev anc (v : ℕ) (r : Recipe) (e : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p (vertexAt p v))
    r e

/-- **An entering end of an owner at an unread position**: a target end at which the strand enters its letter, at a
position of a port whose run is not read. -/
def EnterEnd (v : ℕ) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ vki, recPort p e.1 e.2 = some vki ∧ Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) e = false ∧
    readAt NT Dd p (portOf p vki.1 vki.2.1) vki.2.2 = false

open Classical in
/-- **The continuation of a piece across a ribbon**: at an entered piece, the exposed end across the ribbon of its
entering end. -/
def upstream : CEnd → Option CEnd
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) => if EnterEnd NT Dd listOne tsrc p v (anc listOne tsrc rail p v r (x, b)) then
          bPartner NT Dd listOne tsrc p
            (.own (anc listOne tsrc rail p v r (x, b)).1 (anc listOne tsrc rail p v r (x, b)).2)
          else none
      | none => none
  | .term v k i => if leavesAt Dd p (portOf p v k) i = false ∧ readAt NT Dd p (portOf p v k) i = false then
      crossPartner NT Dd p v k i else none

/-- **The start of the piece of an end**: the anchor of its cut strand, or the end of a coupon node itself. -/
def pieceStart : CEnd → CEnd
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) => .own (anc listOne tsrc rail p v r (x, b)).1 (anc listOne tsrc rail p v r (x, b)).2
      | none => .own x b
  | .term v k i => .term v k i

/-- **The rank of the entering run of a piece** (shifted by one). -/
def rankIn : CEnd → ℕ
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) =>
          match recPort p (anc listOne tsrc rail p v r (x, b)).1 (anc listOne tsrc rail p v r (x, b)).2 with
          | some vki => rk (portOf p vki.1 vki.2.1) vki.2.2 + 1
          | none => 0
      | none => 0
  | .term v k i => rk (portOf p v k) i + 1

/-- The measure of a piece: the rank of its entering run when it is entered. -/
def pieceMeasure (e : CEnd) : ℕ :=
  if (upstream NT Dd listOne tsrc rail p e).isSome then rankIn listOne tsrc rail rk p e else 0

/-- **The start reached from an end** by continuing its pieces across the ribbons while the measure decreases. -/
def rootEnd (e : CEnd) : CEnd :=
  match upstream NT Dd listOne tsrc rail p e with
  | some e' =>
      if pieceMeasure NT Dd listOne tsrc rail rk p e' < pieceMeasure NT Dd listOne tsrc rail rk p e then rootEnd e'
      else pieceStart listOne tsrc rail p e
  | none => pieceStart listOne tsrc rail p e
termination_by pieceMeasure NT Dd listOne tsrc rail rk p e
decreasing_by assumption

/-- The root end of an end is read off its upstream end. -/
theorem rootEnd_eq (e : CEnd) :
    rootEnd NT Dd listOne tsrc rail rk p e =
      match upstream NT Dd listOne tsrc rail p e with
      | some e' =>
          if pieceMeasure NT Dd listOne tsrc rail rk p e' < pieceMeasure NT Dd listOne tsrc rail rk p e then
            rootEnd NT Dd listOne tsrc rail rk p e'
          else pieceStart listOne tsrc rail p e
      | none => pieceStart listOne tsrc rail p e := by
  rw [rootEnd]

/-- The start reached from an end depends on its continuation, its measure and the start of its piece only. -/
theorem rootEnd_congr {e e' : CEnd} (hu : upstream NT Dd listOne tsrc rail p e = upstream NT Dd listOne tsrc rail p e')
    (hm : pieceMeasure NT Dd listOne tsrc rail rk p e = pieceMeasure NT Dd listOne tsrc rail rk p e')
    (hs : pieceStart listOne tsrc rail p e = pieceStart listOne tsrc rail p e') :
    rootEnd NT Dd listOne tsrc rail rk p e = rootEnd NT Dd listOne tsrc rail rk p e' := by
  rw [rootEnd_eq, rootEnd_eq, hu, hm, hs]

end Pieces

/-! ## The pieces of an owner -/

section OwnerPieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {Dd : ReplayDeco} {listOne : ℕ
    → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {rk : ℕ × Bool → ℕ → ℕ} {p : MacroState}

/-- The ends of a cut strand of an owner recipe lie on its letters together. -/
theorem cutLinked_real {r : Recipe} {e e' : (ℕ × ℕ) × Bool}
    (h : Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e e')
    (he : e.1 ∈ Expr.positions p.1.1 r) : e'.1 ∈ Expr.positions p.1.1 r :=
  Expr.positions_of_linked p.1.1 listOne tsrc (Expr.linked_of_cutLinked h) he

/-- **A step of a cut strand of an owner is a step of the cut graph.** -/
theorem partner_of_cutPartner (hF : PortFacts listOne tsrc p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {u : Bool} {e e' : (ℕ × ℕ) × Bool} (he : e.1 ∈ Expr.positions p.1.1 r)
    (h : Expr.cutPartner p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r u e = some e') :
    aPartner listOne tsrc rail p (.own e.1 e.2) = some (.own e'.1 e'.2) ∨
      bPartner NT Dd listOne tsrc p (.own e.1 e.2) = some (.own e'.1 e'.2) := by
  have hown : ownerOf p e.1.1 = some (v, r) := ownerOf_vertex hF.addrs hv hr (Expr.addr_of_mem_positions p.1.1 he)
  cases u
  · right
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at h
    simp only [bPartner, hown, h]
  · left
    simp only [Expr.cutPartner, ↓reduceIte] at h
    split_ifs at h with hc
    cases h
    simp only [aPartner, hown, hc, ↓reduceIte]

/-- **Two ends of one cut strand of an owner are linked in the cut graph.** -/
theorem linked_of_cutLinked (hF : PortFacts listOne tsrc p) {v : ℕ}
    (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {e e' : (ℕ × ℕ) × Bool}
    (h : Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e e')
    (he : e.1 ∈ Expr.positions p.1.1 r) :
    Linked NT Dd rail listOne tsrc p (.own e.1 e.2) (.own e'.1 e'.2) := by
  induction h with
  | rel a b hab =>
      obtain ⟨u, hu⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨mem_endsOf_own.mpr ⟨v, r, hv, hr, he, rfl⟩,
        partner_of_cutPartner hF hv hr he hu⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b hab ih =>
      exact Relation.EqvGen.symm _ _ (ih (cutLinked_real (Relation.EqvGen.symm _ _ hab) he))
  | trans a b c hab hbc ih1 ih2 =>
      exact Relation.EqvGen.trans _ _ _ (ih1 he) (ih2 (cutLinked_real hab he))

/-- **The anchor of a cut strand of an owner is an end of the strand without a partner**, at which it starts when
it starts at one of its ends. -/
theorem anc_spec (hF : PortFacts listOne tsrc p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) (e : (ℕ × ℕ) × Bool) :
    Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (anc listOne tsrc rail p v r e) ∧
      Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e (anc listOne tsrc rail p v r e) ∧
        anc listOne tsrc rail p v r (anc listOne tsrc rail p v r e) = anc listOne tsrc rail p v r e := by
  have hnd := addresses_nodup_of_owner hF hv hr
  have hOnce := hF.once _ (vertexAt_mem p hv) r hr
  obtain ⟨h1, h2, -⟩ := Expr.anchorOf_spec (lab := ownerLab listOne tsrc p (vertexAt p v))
    (Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hOnce e)
  exact ⟨h1, h2, (Expr.anchorOf_congr h2).symm⟩

/-- **An entering target end is the anchor of its cut strand.** -/
theorem anc_of_enter (hS : CutStartFacts NT Dd listOne tsrc rail rk p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {e : (ℕ × ℕ) × Bool} (he : e ∈ Expr.tgtEnds p.1.1 r)
    (hout : Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) e = false) : anc listOne tsrc rail p v r e = e := by
  have hnd := addresses_nodup_of_owner hS.ports hv hr
  have hOnce := hS.ports.once _ (vertexAt_mem p hv) r hr
  obtain ⟨hL, hTy, hC⟩ := hS.typed v hv r hr
  have hcut : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r e.1 := by
    intro h
    obtain ⟨xb, hxb, rfl⟩ := List.mem_map.mp he
    exact Expr.tgtPos_not_capAddrs p.1.1 r hnd xb hxb h.1
  have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e := by
    left
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
    exact Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd e (Or.inr he)
  exact Expr.anchorOf_startEnd hnd hOnce hL hTy hC hcf ⟨hcut, hout⟩

end OwnerPieces

/-! ## The continuation of the pieces -/

section Root

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {Dd : ReplayDeco} {listOne : ℕ
    → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {rk : ℕ × Bool → ℕ → ℕ} {p : MacroState}

open Classical in
/-- The upstream end of an owned end, in terms of its ancestor in the owner recipe. -/
theorem upstream_own {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r)) :
    upstream NT Dd listOne tsrc rail p (.own x b) =
      if EnterEnd NT Dd listOne tsrc p v (anc listOne tsrc rail p v r (x, b)) then
        bPartner NT Dd listOne tsrc p (.own (anc listOne tsrc rail p v r (x, b)).1 (anc listOne tsrc rail p v r (x,
            b)).2)
      else none := by
  simp only [upstream, hown]

/-- The piece start of an owned end is the owned end of its ancestor. -/
theorem pieceStart_own {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r)) :
    pieceStart listOne tsrc rail p (.own x b) =
      .own (anc listOne tsrc rail p v r (x, b)).1 (anc listOne tsrc rail p v r (x, b)).2 := by
  simp only [pieceStart, hown]

/-- The rank of an owned end is read off the port of its ancestor. -/
theorem rankIn_own {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r)) :
    rankIn listOne tsrc rail rk p (.own x b) =
      match recPort p (anc listOne tsrc rail p v r (x, b)).1 (anc listOne tsrc rail p v r (x, b)).2 with
      | some vki => rk (portOf p vki.1 vki.2.1) vki.2.2 + 1
      | none => 0 := by
  simp only [rankIn, hown]

/-- **Two ends of one owner with one anchor reach one start.** -/
theorem rootEnd_of_anc {x y : ℕ × ℕ} {b c : Bool} {v : ℕ} {r : Recipe} (hx : ownerOf p x.1 = some (v, r))
    (hy : ownerOf p y.1 = some (v, r))
    (h : anc listOne tsrc rail p v r (x, b) = anc listOne tsrc rail p v r (y, c)) :
    rootEnd NT Dd listOne tsrc rail rk p (.own x b) = rootEnd NT Dd listOne tsrc rail rk p (.own y c) := by
  have hu : upstream NT Dd listOne tsrc rail p (.own x b) = upstream NT Dd listOne tsrc rail p (.own y c) := by
    rw [upstream_own hx, upstream_own hy, h]
  refine rootEnd_congr NT Dd listOne tsrc rail rk p hu ?_ ?_
  · unfold pieceMeasure
    rw [hu, rankIn_own hx, rankIn_own hy, h]
  · rw [pieceStart_own hx, pieceStart_own hy, h]

/-- The anchor of an end is that of the ends linked to it in its cut strand. -/
theorem anc_eq_of_cutPartner {v : ℕ} {r : Recipe} {u : Bool} {e e' : (ℕ × ℕ) × Bool}
    (h : Expr.cutPartner p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r u e = some e') :
    anc listOne tsrc rail p v r e = anc listOne tsrc rail p v r e' :=
  Expr.anchorOf_congr (Relation.EqvGen.rel _ _ ⟨u, h⟩)

/-- At an entering exposed end at an unread position the piece is entered: it continues across the ribbon, and the
measure of the piece it continues is smaller. -/
theorem upstream_cross (hS : CutStartFacts NT Dd listOne tsrc rail rk p) {v k i : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hl : leavesAt Dd p (portOf p v k) i = false) (hread : readAt NT Dd p (portOf p v k) i = false) {y : CEnd}
    (hc : crossPartner NT Dd p v k i = some y) :
    upstream NT Dd listOne tsrc rail p (exposedEnd p v k i) = some y ∧
      pieceMeasure NT Dd listOne tsrc rail rk p y < pieceMeasure NT Dd listOne tsrc rail rk p (exposedEnd p v k i) := by
  have hF := hS.ports
  -- the continuation and the rank of the entering end
  have hup : upstream NT Dd listOne tsrc rail p (exposedEnd p v k i) = some y ∧
      rankIn listOne tsrc rail rk p (exposedEnd p v k i) = rk (portOf p v k) i + 1 := by
    cases hvt : (vertexAt p v).1 with
    | inl l =>
        rw [exposedEnd_inl hvt]
        refine ⟨?_, rfl⟩
        simp only [upstream, hl, hread, and_self, ↓reduceIte, hc]
    | inr r =>
        obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk hi
        have hmem : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hlt
        have hout := hS.outOwner v hv r hvt k hk i hi hlt
        rw [hl] at hout
        have hanc := anc_of_enter (rail := rail) hS hv hvt hmem hout
        have hrp := recPort_tgt hF hv hvt hk hi hlt
        have hown : ownerOf p (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1.1 = some (v, r) :=
          ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem))
        have henter : EnterEnd NT Dd listOne tsrc p v (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] :=
          ⟨(v, k, i), hrp, hout, hread⟩
        have hbp := bPartner_exposed (listOne := listOne) (tsrc := tsrc) NT Dd hF hv hk hi
        rw [he] at hbp ⊢
        refine ⟨?_, ?_⟩
        · rw [upstream_own hown, hanc]
          simp only [henter, ↓reduceIte, hbp, hc]
        · rw [rankIn_own hown, hanc]
          simp only [hrp]
  refine ⟨hup.1, ?_⟩
  have hmx : pieceMeasure NT Dd listOne tsrc rail rk p (exposedEnd p v k i) = rk (portOf p v k) i + 1 := by
    unfold pieceMeasure
    rw [hup.1, hup.2]
    rfl
  rw [hmx]
  -- the end across the ribbon leaves its node
  obtain ⟨u, k', hpv, hu, hk', hq, hcp⟩ := crossPartner_eq NT Dd hF hv hk i
  rw [hcp] at hc
  simp only [hread, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
  subst hc
  have hi' : portLen p (portOf p v k) - 1 - i < portLen p (portOf p u k') := by
    rw [hq, portLen_dual]
    omega
  have hleave : leavesAt Dd p (portOf p u k') (portLen p (portOf p v k) - 1 - i) = true := by
    rw [hq, hS.leavesDual v hv k hk i hi, hl]
    rfl
  unfold pieceMeasure
  split_ifs with hsome
  swap
  · omega
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
  cases hut : (vertexAt p u).1 with
  | inl l =>
      rw [exposedEnd_inl hut] at hz ⊢
      simp [upstream, hleave] at hz
  | inr r' =>
      obtain ⟨hlt', he'⟩ := exposedEnd_owner hF hu hut hk' hi'
      rw [he'] at hz ⊢
      have hmem' : (Expr.tgtEnds p.1.1 r')[portOffset p u k' + (portLen p (portOf p v k) - 1 - i)] ∈
          Expr.tgtEnds p.1.1 r' := List.getElem_mem hlt'
      have hown' : ownerOf p (Expr.tgtEnds p.1.1 r')[portOffset p u k' +
          (portLen p (portOf p v k) - 1 - i)].1.1 = some (u, r') :=
        ownerOf_vertex hF.addrs hu hut (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem'))
      rw [upstream_own hown'] at hz
      split_ifs at hz with hent
      obtain ⟨⟨v'', k'', i''⟩, hrp', hout', hread'⟩ := hent
      rw [rankIn_own hown']
      simp only [Prod.mk.eta] at hrp' ⊢
      rw [hrp']
      have hout2 := hS.outOwner u hu r' hut k' hk' _ hi' hlt'
      rw [hleave] at hout2
      have hlt2 := hS.rkStep u hu r' hut k' hk' _ hi' hlt' hout2 v'' k'' i'' hrp' hout' hread'
      have hd := hS.rkDual v hv k hk i hi
      rw [← hq] at hd
      simp only
      omega

/-- **The partners of an end reach one start.** -/
theorem rootEnd_partner (hS : CutStartFacts NT Dd listOne tsrc rail rk p) {e e' : CEnd}
    (he : e ∈ endsOf (fun _ => false) p)
    (h : aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e') :
    rootEnd NT Dd listOne tsrc rail rk p e = rootEnd NT Dd listOne tsrc rail rk p e' := by
  have hF := hS.ports
  -- an edge across a ribbon
  have hcross : ∀ {v k i : ℕ} {y : CEnd}, v < p.1.2.2.length → k < (vertexAt p v).2.length →
      i < portLen p (portOf p v k) → crossPartner NT Dd p v k i = some y →
      rootEnd NT Dd listOne tsrc rail rk p (exposedEnd p v k i) = rootEnd NT Dd listOne tsrc rail rk p y := by
    intro v k i y hv hk hi hc
    obtain ⟨u, k', hpv, hu, hk', hq, hcp⟩ := crossPartner_eq NT Dd hF hv hk i
    have hread : readAt NT Dd p (portOf p v k) i = false := by
      rw [hcp] at hc
      cases h' : readAt NT Dd p (portOf p v k) i
      · rfl
      · simp [h'] at hc
    cases hl : leavesAt Dd p (portOf p v k) i
    · obtain ⟨hu1, hm⟩ := upstream_cross hS hv hk hi hl hread hc
      rw [rootEnd_eq, hu1]
      simp only [hm, ↓reduceIte]
    · -- the end across enters
      rw [hcp] at hc
      simp only [hread, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hi' : portLen p (portOf p v k) - 1 - i < portLen p (portOf p u k') := by
        rw [hq, portLen_dual]
        omega
      have hl' : leavesAt Dd p (portOf p u k') (portLen p (portOf p v k) - 1 - i) = false := by
        rw [hq, hS.leavesDual v hv k hk i hi, hl]
        rfl
      have hread' : readAt NT Dd p (portOf p u k') (portLen p (portOf p v k) - 1 - i) = false := by
        rw [hq, hS.reads v hv k hk i hi, hread]
      have hback := (crossPartner_inv NT Dd hF (railFacts_false listOne tsrc p) hS.reads hv hk hi rfl
        (e' := exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) (by rw [hcp]; simp [hread])).2
      rw [bPartner_exposed NT Dd hF hu hk' hi'] at hback
      obtain ⟨hu1, hm⟩ := upstream_cross hS hu hk' hi' hl' hread' hback
      symm
      rw [rootEnd_eq, hu1]
      simp only [hm, ↓reduceIte]
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hvt, hx, hrl⟩ := mem_endsOf_own.mp he
      have hown : ownerOf p x.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 hx)
      rcases h with h | h
      · simp only [aPartner, hown] at h
        split_ifs at h with hcut
        cases h
        have hcp : Expr.cutPartner p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r true (x, b) =
            some (x, !b) := by
          simp [Expr.cutPartner, hcut]
        exact rootEnd_of_anc hown hown (anc_eq_of_cutPartner hcp)
      · simp only [bPartner, hown] at h
        split at h
        · rename_i e'' hj
          cases h
          have hcp : Expr.cutPartner p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r false (x, b) =
              some e'' := by
            simpa [Expr.cutPartner] using hj
          have hown'' : ownerOf p e''.1.1 = some (v, r) :=
            ownerOf_vertex hF.addrs hv hvt
              (Expr.addr_of_mem_positions p.1.1 (Expr.joinPartner_mem p.1.1 listOne tsrc r hj).2)
          exact rootEnd_of_anc hown hown'' (anc_eq_of_cutPartner hcp)
        · obtain ⟨⟨v', k, i⟩, hrp, hc⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨r', hown', hk, hi, hget⟩ := recPort_spec hrp
          rw [hown] at hown'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
          obtain ⟨hlt, hexp⟩ := exposedEnd_owner hF hv hvt hk hi
          rw [List.getElem?_eq_getElem hlt] at hget
          have hxb : exposedEnd p v k i = .own x b := by
            rw [hexp, Option.some.inj hget]
          rw [← hxb]
          exact hcross hv hk hi hc
  | term v k i =>
      obtain ⟨hv, ⟨l, hl⟩, hk, hi, hrl⟩ := mem_endsOf_term.mp he
      rcases h with h | h
      · simp [aPartner] at h
      · have hx : exposedEnd p v k i = .term v k i := exposedEnd_inl hl
        rw [← hx]
        exact hcross hv hk hi h

/-- **At a starting end the start reached is the end itself.** -/
theorem rootEnd_cutStart {s : CEnd} (hs : CutStart NT Dd rail listOne tsrc p s) :
    rootEnd NT Dd listOne tsrc rail rk p s = s := by
  cases s with
  | own x b =>
      cases hown : ownerOf p x.1 with
      | none => simp [CutStart, hown] at hs
      | some vr =>
          obtain ⟨v, r⟩ := vr
          simp only [CutStart, hown] at hs
          obtain ⟨hanc, hnot⟩ := hs
          have hnot' : ¬ EnterEnd NT Dd listOne tsrc p v (anc listOne tsrc rail p v r (x, b)) := by
            simp only [anc, hanc]
            exact hnot
          have hu : upstream NT Dd listOne tsrc rail p (.own x b) = none := by
            rw [upstream_own hown]
            simp only [hnot', ↓reduceIte]
          rw [rootEnd_eq, hu, pieceStart_own hown]
          simp only [anc, hanc]
  | term v k i =>
      have hnot : ¬ (leavesAt Dd p (portOf p v k) i = false ∧ readAt NT Dd p (portOf p v k) i = false) := by
        rintro ⟨h1, h2⟩
        simp only [CutStart, h1, h2, Bool.false_eq_true, or_self] at hs
      have hu : upstream NT Dd listOne tsrc rail p (.term v k i) = none := by
        simp only [upstream, hnot, ↓reduceIte]
      rw [rootEnd_eq, hu]
      rfl

/-- **Linked ends reach one start.** -/
theorem rootEnd_linked (hS : CutStartFacts NT Dd listOne tsrc rail rk p) {e e' : CEnd}
    (h : Linked NT Dd rail listOne tsrc p e e') :
    rootEnd NT Dd listOne tsrc rail rk p e = rootEnd NT Dd listOne tsrc rail rk p e' := by
  induction h with
  | rel a b hab => exact rootEnd_partner hS hab.1 hab.2
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two ends of one owner with one anchor have one measure. -/
theorem pieceMeasure_of_anc {x y : ℕ × ℕ} {b c : Bool} {v : ℕ} {r : Recipe} (hx : ownerOf p x.1 = some (v, r))
    (hy : ownerOf p y.1 = some (v, r))
    (h : anc listOne tsrc rail p v r (x, b) = anc listOne tsrc rail p v r (y, c)) :
    upstream NT Dd listOne tsrc rail p (.own x b) = upstream NT Dd listOne tsrc rail p (.own y c) ∧
      pieceMeasure NT Dd listOne tsrc rail rk p (.own x b) = pieceMeasure NT Dd listOne tsrc rail rk p (.own y c) := by
  have hu : upstream NT Dd listOne tsrc rail p (.own x b) = upstream NT Dd listOne tsrc rail p (.own y c) := by
    rw [upstream_own hx, upstream_own hy, h]
  refine ⟨hu, ?_⟩
  unfold pieceMeasure
  rw [hu, rankIn_own hx, rankIn_own hy, h]

/-- **Every end of the state is linked to a starting end of the state**: continuing its pieces across the ribbons,
the measure decreases until a piece that is not entered, whose start is a starting end. -/
theorem exists_cutStart (hS : CutStartFacts NT Dd listOne tsrc rail rk p) :
    ∀ n e, e ∈ endsOf (fun _ => false) p → pieceMeasure NT Dd listOne tsrc rail rk p e ≤ n →
      ∃ s ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p s ∧ Linked NT Dd rail listOne tsrc p e s := by
  have hF := hS.ports
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e he hn
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hvt, hx, hrl⟩ := mem_endsOf_own.mp he
      have hown : ownerOf p x.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 hx)
      obtain ⟨-, hlink, hfix⟩ := anc_spec (rail := rail) hF hv hvt (x, b)
      set a := anc listOne tsrc rail p v r (x, b) with ha
      have hreal := cutLinked_real hlink hx
      have ha_mem : CEnd.own a.1 a.2 ∈ endsOf (fun _ => false) p := mem_endsOf_own.mpr ⟨v, r, hv, hvt, hreal, rfl⟩
      have hla : Linked NT Dd rail listOne tsrc p (.own x b) (.own a.1 a.2) :=
        linked_of_cutLinked hF hv hvt hlink hx
      have hown_a : ownerOf p a.1.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 hreal)
      by_cases hent : EnterEnd NT Dd listOne tsrc p v a
      · -- the piece is entered: continue across the ribbon
        obtain ⟨⟨v', k, i⟩, hrp, hout, hread⟩ := hent
        obtain ⟨r', hown', hk, hi, hget⟩ := recPort_spec hrp
        rw [hown_a] at hown'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
        obtain ⟨hlt, hexp⟩ := exposedEnd_owner hF hv hvt hk hi
        rw [List.getElem?_eq_getElem hlt] at hget
        have hxa : exposedEnd p v k i = .own a.1 a.2 := by
          rw [hexp, Option.some.inj hget]
        have hl : leavesAt Dd p (portOf p v k) i = false := by
          have h := hS.outOwner v hv r hvt k hk i hi hlt
          rw [Option.some.inj hget] at h
          rw [← h]
          exact hout
        obtain ⟨u, k', -, -, -, -, hcp⟩ := crossPartner_eq NT Dd hF hv hk i
        have hc : crossPartner NT Dd p v k i = some (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
          rw [hcp]
          simp [hread]
        obtain ⟨hup, hm⟩ := upstream_cross hS hv hk hi hl hread hc
        rw [hxa] at hup hm
        have hy := (crossPartner_inv NT Dd hF (railFacts_false listOne tsrc p) hS.reads hv hk hi rfl hc).1
        have hbp : bPartner NT Dd listOne tsrc p (.own a.1 a.2) =
            some (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
          rw [← hxa, bPartner_exposed NT Dd hF hv hk hi, hc]
        have hsame := pieceMeasure_of_anc (NT := NT) (Dd := Dd) (rk := rk) hown hown_a (x := x) (b := b) (c := a.2)
          (by rw [← ha]; simp only [Prod.mk.eta]; exact hfix.symm)
        obtain ⟨s, hs, hcs, hls⟩ := ih _ (lt_of_lt_of_le (hsame.2 ▸ hm) hn) _ hy le_rfl
        refine ⟨s, hs, hcs, Relation.EqvGen.trans _ _ _ hla (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ ⟨ha_mem, Or.inr hbp⟩) hls)⟩
      · -- the piece is not entered: its anchor is a starting end
        refine ⟨.own a.1 a.2, ha_mem, ?_, hla⟩
        simp only [CutStart, hown_a]
        refine ⟨?_, ?_⟩
        · simp only [Prod.mk.eta]
          exact hfix
        · simpa only [EnterEnd, Prod.mk.eta] using hent
  | term v k i =>
      obtain ⟨hv, ⟨l, hl⟩, hk, hi, hrl⟩ := mem_endsOf_term.mp he
      have hx : exposedEnd p v k i = .term v k i := exposedEnd_inl hl
      by_cases hcond : leavesAt Dd p (portOf p v k) i = false ∧ readAt NT Dd p (portOf p v k) i = false
      · obtain ⟨hlv, hread⟩ := hcond
        obtain ⟨u, k', -, -, -, -, hcp⟩ := crossPartner_eq NT Dd hF hv hk i
        have hc : crossPartner NT Dd p v k i = some (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
          rw [hcp]
          simp [hread]
        obtain ⟨-, hm⟩ := upstream_cross hS hv hk hi hlv hread hc
        rw [hx] at hm
        have hy := (crossPartner_inv NT Dd hF (railFacts_false listOne tsrc p) hS.reads hv hk hi hrl hc).1
        obtain ⟨s, hs, hcs, hls⟩ := ih _ (lt_of_lt_of_le hm hn) _ hy le_rfl
        exact ⟨s, hs, hcs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨he, Or.inr hc⟩) hls⟩
      · refine ⟨.term v k i, he, ?_, Relation.EqvGen.refl _⟩
        simp only [CutStart]
        cases h1 : leavesAt Dd p (portOf p v k) i
        · cases h2 : readAt NT Dd p (portOf p v k) i
          · exact absurd ⟨h1, h2⟩ hcond
          · exact Or.inr rfl
        · exact Or.inl rfl

/-- **(The starts of the cut graph) Every end of the state is linked to exactly one starting end of the state**
(Lemma 14.34). -/
theorem cutStart_existsUnique (hS : CutStartFacts NT Dd listOne tsrc rail rk p) :
    ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p s ∧
      Linked NT Dd rail listOne tsrc p e s ∧ ∀ s' ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p s' →
        Linked NT Dd rail listOne tsrc p e s' → s' = s := by
  intro e he
  obtain ⟨s, hs, hcs, hl⟩ := exists_cutStart hS _ e he le_rfl
  refine ⟨s, hs, hcs, hl, fun s' _ hcs' hl' => ?_⟩
  have h1 := rootEnd_linked (rk := rk) hS hl
  have h2 := rootEnd_linked (rk := rk) hS hl'
  rw [rootEnd_cutStart hcs] at h1
  rw [rootEnd_cutStart hcs'] at h2
  exact h2.symm.trans h1

end Root

end CutGraph

end SymPlGH.Record.Direct
