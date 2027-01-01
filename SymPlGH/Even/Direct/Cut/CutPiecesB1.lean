module

public import SymPlGH.Even.Direct.Cut.CutPiecesA
public import SymPlGH.Even.Direct.Cut.CutJoinCodes
public import SymPlGH.Even.Direct.EndBands

/-!
# The steps through the joins of the owners

See Lemma 14.34. Inside a recipe the step of kind `true` follows the join partner, and the end bits, the
direction signs and the endpoint offsets are constant on the pairs of a piece. On the states of kind `true` (coordinates
`endPos e`) of the ends of an owner joined inside it, the step goes to the state of kind `false` of the partner (`N +
endPos`). The pieces are the normalized pieces of the joins of the recipe (`Expr.joinPieces`, `normalize`), cut at the
first numbers of the blocks of the ends of each word with each end bit (`Expr.endBounds`, `refineAll`), placed at the
block of the owner, each with the code of the step at its first end (`joinCodeAt`): on a cut piece the two ends of every
pair lie in one block each (`Expr.endAt_block`), so the end bits and the factor of the join are those of the first pair
(`joinFactor_sameWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

variable (ws : WordProgram) (rail : Letter → Bool)

/-- **The first numbers of the blocks of the ends of a recipe off the rails**: of the ends `true`, and of the ends
`false` and `true` of the letters of every word. -/
def endBounds (r : Recipe) : List ℕ :=
  (retained ws rail r).length :: r.addresses.flatMap fun w =>
    [retBefore ws rail r w 0, (retained ws rail r).length + retBefore ws rail r w 0]

variable {ws rail}

/-- **Numbers of ends with no first number of a block between them are ends of one word with one end bit.** -/
theorem endAt_block {r : Recipe} (hnd : r.addresses.Nodup) {x y : ℕ} (hxy : x ≤ y)
    (hy : y < 2 * (retained ws rail r).length) (hz : ∀ z ∈ endBounds ws rail r, ¬ (x < z ∧ z ≤ y)) :
    (endAt ws rail r x).1.1 = (endAt ws rail r y).1.1 ∧ (endAt ws rail r x).2 = (endAt ws rail r y).2 := by
  set n := (retained ws rail r).length with hn
  have hnb : n ∈ endBounds ws rail r := List.mem_cons_self
  have hbits : (x < n ↔ y < n) := by
    constructor
    · intro hx
      by_contra hy'
      exact hz n hnb ⟨hx, by omega⟩
    · intro hy'
      omega
  obtain ⟨hey, hcy⟩ := endAt_spec (ws := ws) (rail := rail) hnd hy
  rcases hEq : endAt ws rail r y with ⟨⟨w, j⟩, b⟩
  rw [hEq] at hey hcy
  simp only at hey hcy
  obtain ⟨hpos, hrj⟩ := mem_retained.mp hey
  have hw : w ∈ r.addresses := addr_of_mem_positions ws hpos
  have hj : j < (ws.word w).length := by
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hpos
    obtain ⟨h1, h2⟩ := (mem_posWord ws).mp ha
    simp only at h1 h2
    rw [← h1] at h2
    exact h2
  have hidx := idxOf_retained (ws := ws) (rail := rail) hw hj hrj
  have hmono := retBefore_mono (ws := ws) (rail := rail) r w (Nat.zero_le j)
  have hjs := retBefore_succ (ws := ws) (rail := rail) r hj hrj
  -- the block of the word `w` with the bit `b` starts at offset `o`
  have key : ∀ o, (o = 0 ∨ o = n) → o + retBefore ws rail r w 0 ∈ endBounds ws rail r →
      o + retBefore ws rail r w j = y → (∀ j', (w, j') ∈ retained ws rail r → endCoord ws rail r ((w, j'), b) =
        o + (retained ws rail r).idxOf (w, j')) →
      (endAt ws rail r x).1.1 = w ∧ (endAt ws rail r x).2 = b := by
    intro o ho hsb hcy' hcoord
    have hsx : o + retBefore ws rail r w 0 ≤ x := by
      by_contra h
      exact hz _ hsb ⟨by omega, by omega⟩
    obtain ⟨j', -, hj'b, hj'l, hr', hmem', hidx'⟩ := exists_retained_of_retBefore (ws := ws) (rail := rail)
      (a := 0) (b := j + 1) (c := x - o) hw (by omega) (by omega)
    have hcx : endCoord ws rail r ((w, j'), b) = x := by
      rw [hcoord j' hmem', hidx']
      omega
    rw [← hcx, endAt_endCoord hmem']
    exact ⟨rfl, rfl⟩
  have hres : (endAt ws rail r x).1.1 = w ∧ (endAt ws rail r x).2 = b := by
    cases b
    · refine key 0 (Or.inl rfl) ?_ ?_ ?_
      · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w, hw, ?_⟩)
        simp
      · unfold endCoord at hcy
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hcy
        rw [hidx] at hcy
        omega
      · intro j' _
        unfold endCoord
        simp
    · refine key n (Or.inr rfl) ?_ ?_ ?_
      · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w, hw, ?_⟩)
        simp [hn]
      · unfold endCoord at hcy
        simp only [↓reduceIte] at hcy
        rw [hidx] at hcy
        omega
      · intro j' _
        unfold endCoord
        simp [hn]
  exact hres

end Expr

namespace CutGraph

/-- A piece placed after `a` coordinates in its domain and `b` in its image. -/
theorem pieceAt_shift (a b x : ℕ) (q : Piece) :
    pieceAt (a + x) (a + q.1, b + q.2.1, q.2.2.1, q.2.2.2) = (pieceAt x q).map (b + ·) := by
  obtain ⟨d, i, l, r⟩ := q
  unfold pieceAt
  simp only
  by_cases h : d ≤ x ∧ x < d + l
  · rw [ite_eq_left (by omega), ite_eq_left h]
    simp only [Option.map_some, Option.some.injEq]
    cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right h]
    rfl

/-- **The local pieces of the joins of a recipe are a piece set**: they cover the numbers of the ends off the rails
with a partner through a join, and send each to the number of the partner. -/
theorem pieceSet_joinPieces {ws : WordProgram} {rail : Letter → Bool} {listOne : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc) {r : Recipe} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hrp : Expr.RailPres ws listOne tsrc rail r) :
    PieceSet (fun x => x < 2 * (Expr.retained ws rail r).length ∧
        (Expr.partnerOnCoords ws listOne tsrc rail r x).isSome)
      (fun x => (Expr.partnerOnCoords ws listOne tsrc rail r x).getD 0)
      ((normalize (Expr.joinPieces ws rail TP r r)).map fun q => (q, ())) := by
  obtain ⟨hlaws, hmap⟩ := normalize_spec (Expr.consistent_joinPieces (TP := TP) hnd hT hrp)
    (Expr.partialInvol_partnerOnCoords hnd hT hrp)
  set ps := normalize (Expr.joinPieces ws rail TP r r) with hps
  have hagree : ∀ q ∈ ps, ∀ x, InIv x (q.1, q.2.2.1) →
      pieceAt x q = Expr.partnerOnCoords ws listOne tsrc rail r x ∧ x < 2 * (Expr.retained ws rail r).length := by
    intro q hq x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have hxn : x < 2 * (Expr.retained ws rail r).length := by
      have := hlaws.dom_in _ hq; simp only [InIv] at hx; omega
    exact ⟨(pieceMap_eq hlaws.dom_disj hk hx).symm.trans (hmap x hxn), hxn⟩
  refine ⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq x hx => ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact hlaws.pos q₀ hq₀
  · rw [List.pairwise_map]
    exact hlaws.dom_disj.imp fun h y hy => h y hy
  · constructor
    · rintro ⟨q, hq, hxq⟩
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      obtain ⟨h1, h2⟩ := hagree q₀ hq₀ x hxq
      obtain ⟨y, hy⟩ := pieceAt_isSome (p := q₀) hxq
      rw [h1] at hy
      exact ⟨h2, by rw [hy]; rfl⟩
    · rintro ⟨hxn, hsome⟩
      by_contra hno
      have hnone : pieceMap ps x = none := pieceMap_eq_none fun ⟨q₀, hq₀, hxq⟩ =>
        hno ⟨(q₀, ()), List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, hxq⟩
      rw [hmap x hxn] at hnone
      rw [hnone] at hsome
      exact absurd hsome (by simp)
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, -⟩ := hagree q₀ hq₀ x hx
    rw [h1]
    obtain ⟨y, hy⟩ := pieceAt_isSome (p := q₀) hx
    rw [h1] at hy
    rw [hy]
    rfl

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)

/-- **The code of the step through the join of an end**: the transition of the join to its partner, the identity at a
missing partner. -/
def joinCodeAt (e : CEnd) : CutCode :=
  match bPartner NT Dd listOne tsrc p e with
  | some e' => .act (endBit e == endBit e') (joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e)
  | none => idCode

variable (TP : TablePieces listOne tsrc)

/-- The pieces of the joins of an owner recipe on the numbers of its ends, cut at the blocks of its words. -/
def ownerJoinLocal (r : Recipe) : List (CPiece Unit) :=
  refineAll (Expr.endBounds p.1.1 rail r) ((normalize (Expr.joinPieces p.1.1 rail TP r r)).map fun q => (q, ()))

/-- **The pieces of the joins of an owner**, at the block of the owner, each with the code of the step at its first
end. -/
def ownerJoinAt (v : ℕ) (r : Recipe) : List (CPiece CutCode) :=
  (ownerJoinLocal rail listOne tsrc p TP r).map fun q =>
    ((vertexOff rail p v + q.1.1, endTotal rail p + vertexOff rail p v + q.1.2.1, q.1.2.2.1, q.1.2.2.2),
      joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p
        (.own (Expr.endAt p.1.1 rail r q.1.1).1 (Expr.endAt p.1.1 rail r q.1.1).2))

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP}

/-- The partner through a join of an owner end, the owner reading distinct addresses. -/
theorem bPartner_own_join (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {e e' : (ℕ × ℕ) × Bool} (hy : e.1.1 ∈ r.addresses)
    (hj : Expr.joinPartner p.1.1 listOne tsrc r e = some e') :
    bPartner NT Dd listOne tsrc p (.own e.1 e.2) = some (.own e'.1 e'.2) := by
  simp only [bPartner, ownerOf_vertex hnd hv hr hy, hj]

/-- The weight of a join of an owner end: its factor at the variables of the owner. -/
theorem joinWeight_own_join (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {e e' : (ℕ × ℕ) × Bool} (hy : e.1.1 ∈ r.addresses)
    (hj : Expr.joinPartner p.1.1 listOne tsrc r e = some e') :
    joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (.own e.1 e.2) =
      AccTerm.shift (varOffset X NT T Dd hpos transportLabel coreOf rail p v)
        (joinFactor NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 listOne tsrc r 0 e) := by
  simp only [joinWeight, ownerOf_vertex hnd hv hr hy, hj, Option.isSome_some, ↓reduceIte, ownerFac,
    Bool.false_eq_true]

/-- **The pieces of the joins of an owner** cover the states of kind `true` of its ends with a partner through a
join, send each to the state of kind `false` of the partner, and carry at every coordinate the code of the step at its
end. -/
theorem ownerJoinAt_spec (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) (hT : r.TablesOnce p.1.1 listOne tsrc)
    (hrp : Expr.RailPres p.1.1 listOne tsrc rail r)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) :
    PieceSet (fun x => ∃ y ∈ Expr.retained p.1.1 rail r, ∃ b, x = endPos rail p (.own y b) ∧
        (Expr.joinPartner p.1.1 listOne tsrc r (y, b)).isSome) (cutStep NT Dd rail listOne tsrc p)
      (ownerJoinAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v r) ∧
      ∀ q ∈ ownerJoinAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v r, ∀ x, InIv x (cdom q) →
        q.2 = joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (endOfPos rail p x) := by
  have hrn := nodup_addresses hnd hv hr
  set n := (Expr.retained p.1.1 rail r).length with hn
  set off := vertexOff rail p v with hoff
  have h0 := pieceSet_joinPieces (ws := p.1.1) (rail := rail) TP hrn hT hrp
  obtain ⟨h1, h1'⟩ := pieceSet_refineAll (Expr.endBounds p.1.1 rail r) h0
  -- the end at a number of the block of the owner
  have hend : ∀ c < 2 * n, (Expr.endAt p.1.1 rail r c).1 ∈ Expr.retained p.1.1 rail r ∧
      endPos rail p (.own (Expr.endAt p.1.1 rail r c).1 (Expr.endAt p.1.1 rail r c).2) = off + c := by
    intro c hc
    obtain ⟨hm, hco⟩ := Expr.endAt_spec (ws := p.1.1) (rail := rail) hrn hc
    refine ⟨hm, ?_⟩
    rw [(endPos_own_block hnd hv hr hm _).1]
    exact congrArg (off + ·) hco
  -- the partner on the numbers
  have hpart : ∀ c < 2 * n, ∀ c', Expr.partnerOnCoords p.1.1 listOne tsrc rail r c = some c' →
      ∃ e', Expr.joinPartner p.1.1 listOne tsrc r (Expr.endAt p.1.1 rail r c) = some e' ∧
        e'.1 ∈ Expr.retained p.1.1 rail r ∧ Expr.endCoord p.1.1 rail r e' = c' ∧ c' < 2 * n := by
    intro c hc c' hc'
    unfold Expr.partnerOnCoords at hc'
    rw [ite_eq_left hc] at hc'
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hc'
    have hm := (Expr.endAt_spec (ws := p.1.1) (rail := rail) hrn hc).1
    have hpos' := (Expr.joinPartner_mem p.1.1 listOne tsrc r he').2
    have hrail := hrp _ _ he'
    have hm' : e'.1 ∈ Expr.retained p.1.1 rail r :=
      Expr.mem_retained.mpr ⟨hpos', by rw [← hrail]; exact (Expr.mem_retained.mp hm).2⟩
    exact ⟨e', he', hm', rfl, Expr.endCoord_lt hm'⟩
  -- the step on the coordinates of an end with a partner through a join
  have hstep : ∀ c < 2 * n, ∀ e', Expr.joinPartner p.1.1 listOne tsrc r (Expr.endAt p.1.1 rail r c) = some e' →
      e'.1 ∈ Expr.retained p.1.1 rail r →
      cutStep NT Dd rail listOne tsrc p (off + c) = endTotal rail p + (off + Expr.endCoord p.1.1 rail r e') := by
    intro c hc e' he' hm'
    obtain ⟨hm, hpc⟩ := hend c hc
    have hmemE : CEnd.own (Expr.endAt p.1.1 rail r c).1 (Expr.endAt p.1.1 rail r c).2 ∈ endsOf rail p :=
      mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hr, _, _, rfl, hm⟩⟩
    rw [← hpc, cutStep_lo hnd hmemE, bPartner_own_join hnd hv hr (addr_of_retained hm) he', Option.getD_some,
      (endPos_own_block hnd hv hr hm' _).1]
  refine ⟨⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq x hx => ?_⟩, fun q hq x hx => ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact h1.pos q₀ hq₀
  · unfold ownerJoinAt
    rw [List.pairwise_map]
    refine h1.dom_disj.imp fun hab y hy => ?_
    simp only [inIv_cdom] at hy
    exact hab (y - off) ⟨inIv_cdom.mpr (by omega), inIv_cdom.mpr (by omega)⟩
  · constructor
    · rintro ⟨q, hq, hxq⟩
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      have hxq' := inIv_cdom.mp hxq
      simp only at hxq'
      obtain ⟨hcn, hsome⟩ := (h1.cover (x - off)).mp ⟨q₀, hq₀, inIv_cdom.mpr (by omega)⟩
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨e', he', -, -, -⟩ := hpart _ hcn c' hc'
      obtain ⟨hm, hpc⟩ := hend _ hcn
      exact ⟨_, hm, _, by rw [hpc]; omega, by rw [he']; rfl⟩
    · rintro ⟨y, hy, b, rfl, hjs⟩
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hjs
      have hc := Expr.endCoord_lt (ws := p.1.1) (rail := rail) (e := (y, b)) hy
      have hsome : (Expr.partnerOnCoords p.1.1 listOne tsrc rail r (Expr.endCoord p.1.1 rail r (y, b))).isSome := by
        unfold Expr.partnerOnCoords
        rw [ite_eq_left hc, Expr.endAt_endCoord hy, he']
        rfl
      obtain ⟨q₀, hq₀, hxq₀⟩ := (h1.cover _).mpr ⟨hc, hsome⟩
      refine ⟨_, List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, ?_⟩
      rw [(endPos_own_block hnd hv hr hy b).1]
      have := inIv_cdom.mp hxq₀
      exact inIv_cdom.mpr (by simp only; omega)
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    have hxq' := inIv_cdom.mp hx
    simp only at hxq'
    have hx₀ : InIv (x - off) (cdom q₀) := inIv_cdom.mpr (by omega)
    obtain ⟨hcn, hsome⟩ := (h1.cover (x - off)).mp ⟨q₀, hq₀, hx₀⟩
    have hag := h1.agree q₀ hq₀ _ hx₀
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨e', he', hm', hco', -⟩ := hpart _ hcn c' hc'
    have hxe : x = off + (x - off) := by omega
    rw [hxe, pieceAt_shift, hag, hc', hstep _ hcn e' he' hm', hco']
    simp only [Option.getD_some, Option.map_some, Option.some.injEq]
    omega
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    have hxq' := inIv_cdom.mp hx
    simp only at hxq'
    set s := q₀.1.1 with hs
    set c := x - off with hcdef
    have hx₀ : InIv c (cdom q₀) := inIv_cdom.mpr (by omega)
    have hs₀ : InIv s (cdom q₀) := inIv_cdom.mpr (by have := h1.pos q₀ hq₀; omega)
    obtain ⟨hcn, hsomec⟩ := (h1.cover c).mp ⟨q₀, hq₀, hx₀⟩
    obtain ⟨hsn, hsomes⟩ := (h1.cover s).mp ⟨q₀, hq₀, hs₀⟩
    obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp hsomec
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hsomes
    obtain ⟨ec, hec, hmc, hcoc, hccn⟩ := hpart _ hcn cc hcc
    obtain ⟨es, hes, hms, hcos, hcsn⟩ := hpart _ hsn cs hcs
    obtain ⟨-, -, -, hzq₀⟩ := h1' q₀ hq₀
    -- the two first ends lie in one block, and so do their partners
    have hblock : (Expr.endAt p.1.1 rail r s).1.1 = (Expr.endAt p.1.1 rail r c).1.1 ∧
        (Expr.endAt p.1.1 rail r s).2 = (Expr.endAt p.1.1 rail r c).2 :=
      Expr.endAt_block hrn (by omega) hcn fun z hz ⟨h1z, h2z⟩ => (hzq₀ z hz).1 ⟨by omega, by omega⟩
    have hagc := h1.agree q₀ hq₀ c hx₀
    have hags := h1.agree q₀ hq₀ s hs₀
    rw [hcc] at hagc
    rw [hcs] at hags
    have himg : ∀ y, InIv y (cdom q₀) → q₀.1.2.1 ≤ (pieceAt y q₀.1).getD 0 ∧
        (pieceAt y q₀.1).getD 0 < q₀.1.2.1 + q₀.1.2.2.1 := by
      intro y hy
      obtain ⟨w, hw⟩ := pieceAt_isSome hy
      rw [hw]
      exact mem_img_of_pieceAt hw
    have hic := himg c hx₀
    have his := himg s hs₀
    rw [hagc] at hic
    rw [hags] at his
    simp only [Option.getD_some] at hic his
    have hpblock : (Expr.endAt p.1.1 rail r cs).1.1 = (Expr.endAt p.1.1 rail r cc).1.1 ∧
        (Expr.endAt p.1.1 rail r cs).2 = (Expr.endAt p.1.1 rail r cc).2 := by
      rcases Nat.le_total cs cc with hle | hle
      · exact Expr.endAt_block hrn hle hccn fun z hz ⟨h1z, h2z⟩ => (hzq₀ z hz).2 ⟨by omega, by omega⟩
      · obtain ⟨a1, a2⟩ := Expr.endAt_block (ws := p.1.1) (rail := rail) hrn hle hcsn
          fun z hz ⟨h1z, h2z⟩ => (hzq₀ z hz).2 ⟨by omega, by omega⟩
        exact ⟨a1.symm, a2.symm⟩
    rw [← hcoc, Expr.endAt_endCoord hmc] at hpblock
    rw [← hcos, Expr.endAt_endCoord hms] at hpblock
    -- the code at the end of the coordinate
    obtain ⟨hmx, hpx⟩ := hend c hcn
    have hmemx : CEnd.own (Expr.endAt p.1.1 rail r c).1 (Expr.endAt p.1.1 rail r c).2 ∈ endsOf rail p :=
      mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hr, _, _, rfl, hmx⟩⟩
    have hxe : x = endPos rail p (.own (Expr.endAt p.1.1 rail r c).1 (Expr.endAt p.1.1 rail r c).2) := by
      rw [hpx]; omega
    simp only
    rw [hxe, endOfPos_endPos hnd hmemx]
    obtain ⟨hmsx, -⟩ := hend s hsn
    unfold joinCodeAt
    rw [bPartner_own_join hnd hv hr (addr_of_retained hmsx) hes,
      bPartner_own_join hnd hv hr (addr_of_retained hmx) hec,
      joinWeight_own_join hnd hv hr (addr_of_retained hmsx) hes,
      joinWeight_own_join hnd hv hr (addr_of_retained hmx) hec]
    simp only [endBit]
    rw [hblock.2, hpblock.2, joinFactor_sameWord NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 listOne
      tsrc r 0 hrn hseg hes hec hblock.1 hblock.2 hpblock.1]

end State

end CutGraph

end SymPlGH.Record.Direct
