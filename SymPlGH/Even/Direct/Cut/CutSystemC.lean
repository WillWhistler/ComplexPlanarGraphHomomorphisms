module

public import SymPlGH.Even.Direct.Cut.CutFinal
public import SymPlGH.Even.Direct.Cut.CutRibbons

/-!
# The band system of the cut graph from numbers

Lemma 14.23 (the positions are never expanded; the interval calculation). The band system of the cut
graph is written from numbers only (`cutSystemC`, `cutSystemOf_eqC`):

* the coordinates from the counts and the lengths of the words (`voffC`, `totalC`, `endPosC`), the runs of the ports
  and their partners (`portRunsC`, `partnerRunsC`), the read intervals and the first numbers of the blocks of the
  owners (`readIvsC`, `blockBoundsC`);
* the pieces of the joins of the owners with the codes from their numbers (`ownerJoinsC`), the pieces across the
  ribbons with the codes from their numbers (`ribbonC`), the gaps (`bPiecesC`);
* the letter swaps with the circle cuts removed (`swapPiecesC`, `cutIvsC`, `aPiecesC`);
* the codes at the steps arriving at the starting ends, at the coordinates read off the two tilings by the piece
  containing the coordinate (`mapAt`, `mapAt_eq`, `startOverridesC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The image of a coordinate under a tiling -/

section Maps

variable {B : Type}

/-- **The image of a coordinate under the first coded piece containing it.** -/
def mapAt (ps : List (CPiece B)) (x : ℕ) : ℕ :=
  ((ps.find? fun q => decide (InIv x (cdom q))).bind fun q => pieceAt x q.1).getD 0

/-- **On a tiling the image of a coordinate is the map of the tiling.** -/
theorem mapAt_eq {lo hi : ℕ} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : TilingOn lo hi F ps) {x : ℕ} (h1 : lo ≤ x)
    (h2 : x < hi) : mapAt ps x = F x := by
  obtain ⟨q, hq, hxq⟩ := h.cover x h1 h2
  have hs : (ps.find? fun q => decide (InIv x (cdom q))).isSome := by
    rw [List.find?_isSome]
    exact ⟨q, hq, by simpa using hxq⟩
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hs
  have hm := List.mem_of_find?_eq_some hq'
  have hx' : InIv x (cdom q') := by simpa using List.find?_some hq'
  unfold mapAt
  rw [hq', Option.bind_some, h.agree q' hm x hx', Option.getD_some]

end Maps

/-! ## The system from numbers -/

section Defs

variable (rail : Letter → Bool) (p : MacroState)

/-- **The runs of the exposed ends of a port** from the counts and the lengths. -/
def portRunsC (v k : ℕ) : List Run :=
  match (vertexAt p v).1 with
  | .inl _ => [(voffC rail p v + portOffset p v k, portLen p (portOf p v k), false)]
  | .inr r => (sliceRuns (portOffset p v k) (portLen p (portOf p v k)) (Expr.tgtRuns p.1.1 rail r r)).map
      (shiftRun (voffC rail p v))

/-- **The coordinates of the partners across the ribbon of a port** from the counts and the lengths. -/
def partnerRunsC (v k : ℕ) : List Run :=
  match portVertex p ((portOf p v k).1, !(portOf p v k).2) with
  | some uk => (revRuns (portRunsC rail p uk.1 uk.2)).map (shiftRun (totalC rail p))
  | none => []

/-- The read positions of a port as intervals of coordinates, from the counts and the lengths. -/
def readIvsC (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : List (ℕ × ℕ) :=
  (rd v k).flatMap fun iv => (sliceRuns iv.1 iv.2 (portRunsC rail p v k)).map fun r => (r.1, r.2.1)

/-- The pieces across the ribbon of a port from the counts and the lengths. -/
def ribbonPortPiecesC (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : List (CPiece Unit) :=
  cutAllIv (readIvsC rail p rd v k)
    ((normalize (pairRuns (portRunsC rail p v k) (partnerRunsC rail p v k))).map fun q => (q, ()))

/-- The first numbers of the blocks of the ends of every owner from the counts and the lengths. -/
def blockBoundsC : List ℕ :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr r => (Expr.endBounds p.1.1 rail r).flatMap fun z =>
        [voffC rail p v + z, totalC rail p + voffC rail p v + z]
    | .inl _ => []

/-- **The coded pieces across the ribbon of a port from numbers.** -/
def ribbonC (keys : List (ℕ × KeyOrigin)) (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : List (CPiece CutCode) :=
  (refineAll (blockBoundsC rail p) (ribbonPortPiecesC rail p rd v k)).map fun q =>
    (q.1, ribCodeC rail p keys v ((portVertex p ((portOf p v k).1, !(portOf p v k).2)).getD (0, 0)).1 (portOf p v k)
      q.1)

/-- **The coded pieces of the joins of a node from numbers.** -/
def ownerJoinsC {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (lt : List (ℕ × (ℕ × AccTerm))) (voff : List (ℕ × ℕ)) (v : ℕ) : List (CPiece CutCode) :=
  match (vertexAt p v).1 with
  | .inr r => ownerJoinC lt ((voff.lookup v).getD 0) (voffC rail p v) (totalC rail p) (ctxOf rail p.1.1 r) r
      (ownerJoinLocal rail listOne tsrc p TP r)
  | .inl _ => []

/-- **The coded pieces of the states of kind `true` from numbers.** -/
def bPiecesC {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (lt : List (ℕ × (ℕ × AccTerm))) (voff : List (ℕ × ℕ)) (keys : List (ℕ × KeyOrigin))
    (rd : ℕ → ℕ → List (ℕ × ℕ)) : List (CPiece CutCode) :=
  withGapsOn 0 (totalC rail p) (· + totalC rail p) idCode
    ((List.range p.1.2.2.length).flatMap (ownerJoinsC rail p TP lt voff) ++
      (List.range p.1.2.2.length).flatMap fun v =>
        (List.range (vertexAt p v).2.length).flatMap (ribbonC rail p keys rd v))

/-- **The letter swap pieces of the owners from numbers.** -/
def swapPiecesC : List (CPiece CutCode) :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr r =>
        if 0 < (ctxOf rail p.1.1 r).nret then
          [((totalC rail p + voffC rail p v, voffC rail p v + (ctxOf rail p.1.1 r).nret, (ctxOf rail p.1.1 r).nret,
              false), idCode),
            ((totalC rail p + voffC rail p v + (ctxOf rail p.1.1 r).nret, voffC rail p v, (ctxOf rail p.1.1 r).nret,
              false), idCode)]
        else []
    | .inl _ => []

/-- **The states of kind `false` of the ends of the circle cuts from numbers.** -/
def cutIvsC (cs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cs.flatMap fun y =>
    [(totalC rail p + endPosC rail p (.own y false), 1), (totalC rail p + endPosC rail p (.own y true), 1)]

/-- **The pieces of the steps across the letters from numbers.** -/
def aPiecesC (cs : List (ℕ × ℕ)) : List (CPiece CutCode) :=
  withGapsOn (totalC rail p) (2 * totalC rail p) (fun x => x - totalC rail p) idCode
    (cutAllIv (cutIvsC rail p cs) (swapPiecesC rail p))

/-- **The codes at the steps arriving at the starting ends from numbers**, the coordinates read off the pieces. -/
def startOverridesC (bps aps : List (CPiece CutCode)) (ss : List CEnd) (sls : List (Letter × (ℕ × ℕ))) :
    List (ℕ × CutCode) :=
  (ss.zip sls).flatMap fun sl =>
    [(mapAt bps (endPosC rail p sl.1) - totalC rail p, .const sl.2.1 sl.2.2),
      (totalC rail p + mapAt aps (totalC rail p + endPosC rail p sl.1), .const sl.2.1 sl.2.2)]

/-- **The band system of the cut graph from numbers.** -/
def cutSystemC {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (lt : List (ℕ × (ℕ × AccTerm))) (voff : List (ℕ × ℕ)) (keys : List (ℕ × KeyOrigin)) (cs : List (ℕ × ℕ))
    (ss : List CEnd) (sls : List (Letter × (ℕ × ℕ))) (rd : ℕ → ℕ → List (ℕ × ℕ)) : System CutCode :=
  ofCoded (overrideAll (startOverridesC rail p (bPiecesC rail p TP lt voff keys rd) (aPiecesC rail p cs) ss sls)
    (bPiecesC rail p TP lt voff keys rd ++ aPiecesC rail p cs))

end Defs

/-! ## The system from numbers is the system -/

variable {rail : Letter → Bool} {p : MacroState}

/-- The port runs are their numeric form, when all ports are off the rails. -/
theorem portRuns_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) (v k : ℕ) :
    portRuns rail p v k = portRunsC rail p v k := by
  unfold portRuns portRunsC
  rw [vertexOff_eq' hrail hpr]
  rfl

/-- The partner runs are their numeric form, when all ports are off the rails. -/
theorem partnerRuns_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) (v k : ℕ) :
    partnerRuns rail p v k = partnerRunsC rail p v k := by
  unfold partnerRuns partnerRunsC
  cases portVertex p ((portOf p v k).1, !(portOf p v k).2) with
  | none => rfl
  | some uk =>
      dsimp only
      rw [portRuns_eqC hrail hpr, endTotal_eq hrail hpr]

/-- The read intervals are their numeric form, when all ports are off the rails. -/
theorem readIvs_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : readIvs rail p rd v k = readIvsC rail p rd v k := by
  unfold readIvs readIvsC
  rw [portRuns_eqC hrail hpr]

/-- The ribbon port pieces are their numeric form, when all ports are off the rails. -/
theorem ribbonPortPieces_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : ribbonPortPieces rail p rd v k = ribbonPortPiecesC rail p rd v k := by
  unfold ribbonPortPieces ribbonPortPiecesC
  rw [readIvs_eqC hrail hpr, portRuns_eqC hrail hpr, partnerRuns_eqC hrail hpr]

/-- The block bounds are their numeric form, when all ports are off the rails. -/
theorem blockBounds_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) :
    blockBounds rail p = blockBoundsC rail p := by
  unfold blockBounds blockBoundsC
  refine List.flatMap_congr fun v _ => ?_
  rw [vertexOff_eq' hrail hpr, endTotal_eq hrail hpr]
  rfl

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {TP : TablePieces listOne tsrc}

/-- **The coded pieces of the states of kind `true` from numbers**, the data of the tracking elimination and of the
leaves agreeing with the state. -/
theorem bPieces_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) {lt : List (ℕ × (ℕ × AccTerm))}
    (hleaf : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ e ∈ leavesOf r, leafL lt e =
      (nVC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e, rtC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e))
    {voff : List (ℕ × ℕ)} (hvoff : voff = (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2)
    {keys : List (ℕ × KeyOrigin)} (hkeys : keys = (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1) :
    bPieces X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP rd = bPiecesC rail p TP lt voff keys rd := by
  unfold bPieces bPiecesC
  rw [endTotal_eq hrail hpr]
  congr 1
  congr 1
  · refine List.flatMap_congr fun v hv => ?_
    have hv' := List.mem_range.mp hv
    unfold ownerJoinsOf ownerJoinsC
    cases hvt : (vertexAt p v).1 with
    | inl c => rfl
    | inr r =>
        simp only
        rw [ownerJoinAt_eq hrail hpr hF.addrs hv' hvt (hF.once _ (vertexAt_mem p hv') r hvt)
          (railPres_of_facts hRl hv' hvt) (hseg v hv' r hvt) (hleaf v hv' r hvt), hvoff]
        rfl
  · refine List.flatMap_congr fun v hv => ?_
    have hv' := List.mem_range.mp hv
    unfold ribbonsOf
    refine List.flatMap_congr fun k hk => ?_
    rw [ribbonCoded_eq hrail hF hRl hpr hrd hv' (List.mem_range.mp hk), ← hkeys]
    unfold ribbonC
    rw [blockBounds_eqC hrail hpr, ribbonPortPieces_eqC hrail hpr]

/-- **The letter swap pieces from numbers.** -/
theorem swapPieces_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) :
    swapPieces rail p = swapPiecesC rail p := by
  unfold swapPieces swapPiecesC
  refine List.flatMap_congr fun v _ => ?_
  unfold swapOf
  cases hvt : (vertexAt p v).1 with
  | inl c => rfl
  | inr r =>
      simp only
      unfold swapAt
      rw [vertexOff_eq' hrail hpr, endTotal_eq hrail hpr, ← ctx_nret (r0 := r) hrail]

/-- **The states of kind `false` of the ends of the circle cuts from numbers.** -/
theorem cutIvs_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) {cs : List (ℕ × ℕ)}
    (hcs : cs = circleCuts listOne tsrc rail p) : cutIvs rail listOne tsrc p = cutIvsC rail p cs := by
  rw [hcs]
  unfold cutIvs cutIvsC circleCuts
  have hl : p.1.2.2 = (List.range p.1.2.2.length).map fun v => p.1.2.2.getD v (.inl 0, []) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_rhs => rw [hl]
  rw [List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have hva : p.1.2.2.getD v (.inl 0, []) = vertexAt p v := rfl
  rw [hva]
  unfold nodeCircleCuts
  cases hvt : (vertexAt p v).1 with
  | inl c => rfl
  | inr r =>
      simp only
      refine List.flatMap_congr fun y hy => ?_
      have hret := retained_of_circleCut hy
      have hm : ∀ b, CEnd.own y b ∈ endsOf rail p := fun b =>
        mem_endsOf.mpr ⟨v, hv', Or.inl ⟨r, hvt, y, b, rfl, hret⟩⟩
      rw [endPos_eq hrail hpr (hm false), endPos_eq hrail hpr (hm true), endTotal_eq hrail hpr]

/-- **The pieces of the steps across the letters from numbers.** -/
theorem aPieces_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) {cs : List (ℕ × ℕ)}
    (hcs : cs = circleCuts listOne tsrc rail p) : aPieces rail listOne tsrc p = aPiecesC rail p cs := by
  unfold aPieces aPiecesC
  rw [endTotal_eq hrail hpr, cutIvs_eqC hrail hpr hcs, swapPieces_eqC hrail hpr]

/-- Zipping a list with its image pairs each entry with its value. -/
theorem zip_map_right {α β : Type} (g : α → β) : ∀ l : List α, l.zip (l.map g) = l.map fun a => (a, g a)
  | [] => rfl
  | a :: l => by simp [zip_map_right g l]

/-- **The codes at the steps arriving at the starting ends from numbers**, the coordinates read off the tilings. -/
theorem startOverrides_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) {ss : List CEnd}
    (hss : StartsList NT Dd rail listOne tsrc p ss) {sls : List (Letter × (ℕ × ℕ))}
    (hsls : sls = ss.map fun s => ((endLetter Dd p s).1, (endLetter Dd p s).2.1)) :
    startOverrides NT Dd rail listOne tsrc p ss =
      startOverridesC rail p (bPieces X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP rd)
        (aPieces rail listOne tsrc p) ss sls := by
  obtain ⟨hB, -⟩ := tilingOn_bPieces (X := X) (NT := NT) (T := T) (hpos := hpos) (transportLabel := transportLabel)
    (coreOf := coreOf) (TP := TP) hseg hF hRl hpr hrd
  obtain ⟨hA, -⟩ := tilingOn_aPieces (rail := rail) (listOne := listOne) (tsrc := tsrc) hF.addrs NT Dd
  unfold startOverrides startOverridesC
  rw [hsls, zip_map_right, List.flatMap_map]
  refine List.flatMap_congr fun s hs => ?_
  have hse := ((hss s).mp hs).1
  have hlt := endPos_lt hF.addrs hse
  have hb := mapAt_eq hB (Nat.zero_le _) hlt
  have ha := mapAt_eq hA (by omega : endTotal rail p ≤ endTotal rail p + endPos rail p s) (by omega)
  have hcb : cutStep NT Dd rail listOne tsrc p (endPos rail p s) =
      endTotal rail p + endPos rail p ((bPartner NT Dd listOne tsrc p s).getD s) := by
    unfold cutStep
    rw [ite_eq_left hlt, endOfPos_endPos hF.addrs hse]
  have hca : cutStep NT Dd rail listOne tsrc p (endTotal rail p + endPos rail p s) =
      endPos rail p ((aPartner listOne tsrc rail p s).getD s) := by
    unfold cutStep
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, endOfPos_endPos hF.addrs hse]
  rw [← endPos_eq hrail hpr hse, ← endTotal_eq hrail hpr, hb, ha, hcb, hca, Nat.add_sub_cancel_left]
  rfl

/-- **The band system of the cut graph from a starts list and read lists is the system from numbers**, the data of
the tracking elimination, of the circle cuts, of the leaves and of the start letters agreeing with the state. -/
theorem cutSystemOf_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) {ss : List CEnd}
    (hss : StartsList NT Dd rail listOne tsrc p ss) {sls : List (Letter × (ℕ × ℕ))}
    (hsls : sls = ss.map fun s => ((endLetter Dd p s).1, (endLetter Dd p s).2.1))
    {lt : List (ℕ × (ℕ × AccTerm))}
    (hleaf : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ e ∈ leavesOf r, leafL lt e =
      (nVC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e, rtC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e))
    {voff : List (ℕ × ℕ)} (hvoff : voff = (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2)
    {keys : List (ℕ × KeyOrigin)} (hkeys : keys = (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1)
    {cs : List (ℕ × ℕ)} (hcs : cs = circleCuts listOne tsrc rail p) :
    cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd =
      cutSystemC rail p TP lt voff keys cs ss sls rd := by
  unfold cutSystemOf cutSystemC cutPieces
  rw [startOverrides_eqC (X := X) (NT := NT) (T := T) (hpos := hpos) (transportLabel := transportLabel)
    (coreOf := coreOf) (TP := TP) hrail hF hRl hpr hseg hrd hss hsls,
    bPieces_eqC hrail hF hRl hpr hseg hrd hleaf hvoff hkeys, aPieces_eqC hrail hpr hcs]

end State

end CutGraph

end SymPlGH.Record.Direct
