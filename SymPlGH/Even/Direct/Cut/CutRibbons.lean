module

public import SymPlGH.Even.Direct.Cut.CutPiecesB2
public import SymPlGH.Even.Direct.Cut.CutOwnerJoins

/-!
# The codes of the pieces across the ribbons from numbers

Lemma 14.23 (the positions are never expanded). The code of a piece across the ribbon of a port is
read off the numbers of the piece: the end bit of an end is read off its coordinate in the block of its vertex, of
kind `true` in the second half of the block of an owner and always at a coupon node (`bitAtC`, `endBit_exposed`), and
the weight is the prefix ratio of the port, the prefixes at the caps of the ribbons read off the keys of the tracking
elimination (`capPrefixC`). So the pieces across a ribbon are its cut pieces with the codes from the numbers of their
first ends and of the images (`ribCodeC`, `ribbonCoded_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Defs

variable (rail : Letter → Bool) (p : MacroState)

/-- **The end bit at a coordinate of the block of a vertex**: of kind `true` in the second half of the block of an
owner, always at a coupon node. -/
def bitAtC (v y : ℕ) : Bool :=
  match (vertexAt p v).1 with
  | .inr r => decide ((ctxOf rail p.1.1 r).nret ≤ y - voffC rail p v)
  | .inl _ => true

/-- **The prefix of a port at the cap of its ribbon** from the keys of the tracking elimination. -/
def capPrefixC (keys : List (ℕ × KeyOrigin)) (q : ℕ × Bool) : AccTerm :=
  ((keys.filterMap fun t =>
    match t.2 with
    | .ribCap q₀ P₀ q₁ P₁ => if q₀ = q then some P₀ else if q₁ = q then some P₁ else none
    | _ => none).head?).getD .one

/-- **The code of a piece across the ribbon of a port from its numbers**: toggled when the end bits of the first end
and of its partner at the vertex `u` differ, the prefix ratio of the port. -/
def ribCodeC (keys : List (ℕ × KeyOrigin)) (v u : ℕ) (q : ℕ × Bool) (pc : Piece) : CutCode :=
  .act (bitAtC rail p v pc.1 == bitAtC rail p u (firstImg pc - totalC rail p))
    (.mul (.inv (capPrefixC keys (q.1, !q.2))) (capPrefixC keys q))

end Defs

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- **The end bit of an exposed end is read off its coordinate.** -/
theorem endBit_exposed (hrail : ∀ a, rail (dualLetter a) = rail a) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {w kk i : ℕ} (hw : w < p.1.2.2.length)
    (hkk : kk < (vertexAt p w).2.length) (hi : i < portLen p (portOf p w kk)) :
    endBit (exposedEnd p w kk i) = bitAtC rail p w (endPos rail p (exposedEnd p w kk i)) := by
  cases hwt : (vertexAt p w).1 with
  | inl c =>
      rw [exposedEnd_inl hwt]
      simp only [bitAtC, hwt]
      rfl
  | inr r =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hw hwt hkk hi
      have hret : (Expr.tgtEnds p.1.1 r)[portOffset p w kk + i].1 ∈ Expr.retained p.1.1 rail r :=
        Expr.mem_retained.mpr ⟨Expr.mem_positions_of_tgtEnds p.1.1 (List.getElem_mem hlt),
          by rw [tgtEnds_offRail hF hRl hpr hw hwt _ (List.getElem_mem hlt)]⟩
      have hown : ownerOf p (Expr.tgtEnds p.1.1 r)[portOffset p w kk + i].1.1 = some (w, r) :=
        ownerOf_vertex hF.addrs hw hwt (addr_of_retained hret)
      rw [he, endPos_own hown]
      simp only [endBit, bitAtC, hwt]
      rw [vertexOff_eq hrail hpr hw.le, ctx_nret (r0 := r) hrail]
      have hidx := Expr.idxOf_lt_of_mem hret
      unfold Expr.endCoord
      cases (Expr.tgtEnds p.1.1 r)[portOffset p w kk + i].2
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact (decide_eq_false (by omega)).symm
      · simp only [↓reduceIte]
        exact (decide_eq_true (by omega)).symm

/-- **The pieces across the ribbon of a port are its cut pieces with the codes from their numbers.** -/
theorem ribbonCoded_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hrd : ReadsList NT Dd p rd) {v k : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    ribbonCoded X NT T Dd hpos transportLabel coreOf rail listOne tsrc p rd v k =
      (refineAll (blockBounds rail p) (ribbonPortPieces rail p rd v k)).map fun q =>
        (q.1, ribCodeC rail p (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1 v
          ((portVertex p ((portOf p v k).1, !(portOf p v k).2)).getD (0, 0)).1 (portOf p v k) q.1) := by
  obtain ⟨h1, -⟩ := ribbonPortPieces_spec (Dd := Dd) (listOne := listOne) (tsrc := tsrc) hF hRl hpr hrd hv hk
  obtain ⟨h2, -⟩ := pieceSet_refineAll (blockBounds rail p) h1
  unfold ribbonCoded
  refine List.map_congr_left fun q hq => ?_
  congr 1
  have hqp := h2.pos q hq
  have hx0 : InIv q.1.1 (cdom q) := by simp only [InIv]; omega
  obtain ⟨i0, hi0, hr0, he0⟩ := (h2.cover _).mp ⟨q, hq, hx0⟩
  have hmem : exposedEnd p v k i0 ∈ endsOf rail p := exposedEnd_mem hF hRl hv hk hi0 (hpr v hv k hk i0 hi0)
  obtain ⟨u, k', hpv, hu, hk', hq', hs0, hc0⟩ := exposed_step (X := X) (NT := NT) (T := T) (hpos := hpos)
    (transportLabel := transportLabel) (coreOf := coreOf) hF hRl hpr hv hk hi0 hr0
  have hy0 := h2.agree q hq _ hx0
  rw [pieceAt_first hqp, he0, hs0, Option.some.injEq] at hy0
  have hlen : portLen p (portOf p u k') = portLen p (portOf p v k) := by rw [hq', portLen_dual]
  have hj0 : portLen p (portOf p v k) - 1 - i0 < portLen p (portOf p u k') := by omega
  unfold ribCodeC
  rw [hpv, Option.getD_some, hy0, he0, endOfPos_endPos hF.addrs hmem, hc0, endTotal_eq hrail hpr,
    Nat.add_sub_cancel_left]
  dsimp only
  rw [← endBit_exposed hrail hF hRl hpr hu hk' hj0, ← endBit_exposed hrail hF hRl hpr hv hk hi0]
  rfl

end State

end CutGraph

end SymPlGH.Record.Direct
