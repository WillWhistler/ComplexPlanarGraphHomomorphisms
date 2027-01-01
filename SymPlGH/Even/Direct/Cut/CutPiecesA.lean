module

public import SymPlGH.Even.Direct.Cut.CutRealize

/-!
# The steps across the letters

See Lemmas 14.34 and 14.36. The step of kind `false` joins the opposite ends of the same letter, except at the ends
of the selected circle cuts. On the states of kind `false` (coordinates `N + endPos e`) the step goes across the letter:
the ends `false` of the letters off the rails of an owner to their ends `true` and back, two pieces per owner
(`swapPieces`), with the ends of the circle cuts removed (`cutIvs`, `cutAllIv`); every other state of kind `false` (a
cut end, an end of a coupon node) goes back to the state of kind `true` of its end, `N` lower (`aPieces`, the gaps of
`withGapsOn`). All codes are the identity (`idCode`). The pieces tile the step of the cut graph on `[N, 2N)`
(`tilingOn_aPieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- The identity code. -/
abbrev idCode : CutCode := .act false .one

/-- The identity code evaluates to its argument. -/
theorem eval_idCode {G : Type} [Group G] (leaf : ℕ → G) (w : CutValG G) :
    idCode.eval leaf w = w := by
  simp [CutCode.eval, AccTerm.eval]

/-- The other end of the letter of an owner end. -/
def flipEnd : CEnd → CEnd
  | .own x b => .own x (!b)
  | .term v k i => .term v k i

section Pieces

variable (rail : Letter → Bool) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)

/-- The two letter swap pieces of an owner, on the states of kind `false`. -/
def swapAt (v : ℕ) (r : SymPlGH.Record.Direct.Expr) : List (CPiece CutCode) :=
  if 0 < (Expr.retained p.1.1 rail r).length then
    [((endTotal rail p + vertexOff rail p v, vertexOff rail p v + (Expr.retained p.1.1 rail r).length,
        (Expr.retained p.1.1 rail r).length, false), idCode),
      ((endTotal rail p + vertexOff rail p v + (Expr.retained p.1.1 rail r).length, vertexOff rail p v,
        (Expr.retained p.1.1 rail r).length, false), idCode)]
  else []

/-- The letter swap pieces of a vertex: those of its recipe at an owner, none at a coupon node. -/
def swapOf (v : ℕ) : List (CPiece CutCode) :=
  match (vertexAt p v).1 with
  | .inr r => swapAt rail p v r
  | .inl _ => []

/-- **The letter swap pieces of the owners.** -/
def swapPieces : List (CPiece CutCode) := (List.range p.1.2.2.length).flatMap (swapOf rail p)

/-- **The states of kind `false` of the ends of the circle cuts**, one coordinate each. -/
def cutIvs : List (ℕ × ℕ) :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr r => (Expr.circleCutsOf p.1.1 listOne tsrc rail r).flatMap fun y =>
        [(endTotal rail p + endPos rail p (.own y false), 1), (endTotal rail p + endPos rail p (.own y true), 1)]
    | .inl _ => []

/-- **The pieces of the steps across the letters**: the swaps with the cut ends removed, the gaps back to the states
of kind `true`. -/
def aPieces : List (CPiece CutCode) :=
  withGapsOn (endTotal rail p) (2 * endTotal rail p) (fun x => x - endTotal rail p) idCode
    (cutAllIv (cutIvs rail listOne tsrc p) (swapPieces rail p))

variable {rail listOne tsrc p}

/-! ## The swap pieces -/

/-- A swap of a recipe vertex is one of the two swaps of its block, when it has retained letters. -/
theorem mem_swapAt {v : ℕ} {r : SymPlGH.Record.Direct.Expr} {q : CPiece CutCode} :
    q ∈ swapAt rail p v r ↔ 0 < (Expr.retained p.1.1 rail r).length ∧
      (q = ((endTotal rail p + vertexOff rail p v, vertexOff rail p v + (Expr.retained p.1.1 rail r).length,
        (Expr.retained p.1.1 rail r).length, false), idCode) ∨
       q = ((endTotal rail p + vertexOff rail p v + (Expr.retained p.1.1 rail r).length, vertexOff rail p v,
        (Expr.retained p.1.1 rail r).length, false), idCode)) := by
  unfold swapAt
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The swaps of a recipe vertex are the swaps `swapAt` of the vertex at its recipe. -/
theorem swapOf_inr {v : ℕ} {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p v).1 = .inr r) :
    swapOf rail p v = swapAt rail p v r := by
  simp only [swapOf, hr]

/-- A coupon vertex has no swaps. -/
theorem swapOf_inl {v c : ℕ} (hc : (vertexAt p v).1 = .inl c) : swapOf rail p v = [] := by
  simp only [swapOf, hc]

/-- A swap piece is a swap of some recipe vertex. -/
theorem mem_swapPieces {q : CPiece CutCode} :
    q ∈ swapPieces rail p ↔ ∃ v < p.1.2.2.length, ∃ r, (vertexAt p v).1 = .inr r ∧ q ∈ swapAt rail p v r := by
  unfold swapPieces
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hq⟩
    cases hvx : (vertexAt p v).1 with
    | inr r => rw [swapOf_inr hvx] at hq; exact ⟨v, List.mem_range.mp hv, r, hvx, hq⟩
    | inl c => rw [swapOf_inl hvx] at hq; exact absurd hq List.not_mem_nil
  · rintro ⟨v, hv, r, hr, hq⟩
    exact ⟨v, List.mem_range.mpr hv, by rw [swapOf_inr hr]; exact hq⟩

variable (hnd : (recipeAddrsOf p.1.2.2).Nodup)

include hnd in
/-- The coordinate of an owner end: the block of the owner, the ends `true` a block of letters later. -/
theorem endPos_own_idx {v : ℕ} (hv : v < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p v).1 = .inr r) {y : ℕ × ℕ} (hy : y ∈ Expr.retained p.1.1 rail r) (b : Bool) :
    endPos rail p (.own y b) = vertexOff rail p v + (if b then (Expr.retained p.1.1 rail r).length else 0) +
      (Expr.retained p.1.1 rail r).idxOf y := by
  rw [(endPos_own_block hnd hv hr hy b).1]
  unfold Expr.endCoord
  simp only
  omega

include hnd in
/-- **The swap pieces cover the states of kind `false` of the owner ends**, sending each to the state of kind `true` of
the other end of its letter. -/
theorem pieceSet_swapPieces :
    PieceSet (fun x => ∃ v < p.1.2.2.length, ∃ r, (vertexAt p v).1 = .inr r ∧
        ∃ y ∈ Expr.retained p.1.1 rail r, ∃ b, x = endTotal rail p + endPos rail p (.own y b))
      (fun x => endPos rail p (flipEnd (endOfPos rail p (x - endTotal rail p)))) (swapPieces rail p) := by
  refine ⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq x hx => ?_⟩
  · obtain ⟨v, hv, r, hr, hq⟩ := mem_swapPieces.mp hq
    obtain ⟨hn, rfl | rfl⟩ := mem_swapAt.mp hq <;> exact hn
  · unfold swapPieces
    refine List.pairwise_flatMap.mpr ⟨fun v hv => ?_, ?_⟩
    · cases hvx : (vertexAt p v).1 with
      | inl c => rw [swapOf_inl hvx]; exact List.Pairwise.nil
      | inr r =>
          rw [swapOf_inr hvx]
          unfold swapAt
          split_ifs with h
          · refine List.pairwise_pair.mpr fun y hy => ?_
            simp only [inIv_cdom] at hy
            omega
          · exact List.Pairwise.nil
    · refine List.pairwise_lt_range.imp_of_mem fun {v₁ v₂} hv₁ hv₂ hlt => ?_
      intro q₁ hq₁ q₂ hq₂ y hy
      have hle := vertexOff_add_le (rail := rail) (p := p) hlt
      cases hv1 : (vertexAt p v₁).1 with
      | inl c => rw [swapOf_inl hv1] at hq₁; exact absurd hq₁ List.not_mem_nil
      | inr r₁ =>
          cases hv2 : (vertexAt p v₂).1 with
          | inl c => rw [swapOf_inl hv2] at hq₂; exact absurd hq₂ List.not_mem_nil
          | inr r₂ =>
              rw [swapOf_inr hv1] at hq₁
              rw [swapOf_inr hv2] at hq₂
              rw [vertexSize_inr hv1] at hle
              simp only [inIv_cdom] at hy
              obtain ⟨-, rfl | rfl⟩ := mem_swapAt.mp hq₁ <;> obtain ⟨-, rfl | rfl⟩ := mem_swapAt.mp hq₂ <;>
                simp only at hy <;> omega
  · constructor
    · rintro ⟨q, hq, hxq⟩
      obtain ⟨v, hv, r, hr, hq⟩ := mem_swapPieces.mp hq
      have hret := Expr.nodup_retained (ws := p.1.1) (rail := rail) (nodup_addresses hnd hv hr)
      obtain ⟨hn, rfl | rfl⟩ := mem_swapAt.mp hq
      · simp only [inIv_cdom] at hxq
        set k := x - (endTotal rail p + vertexOff rail p v) with hk
        have hkl : k < (Expr.retained p.1.1 rail r).length := by omega
        refine ⟨v, hv, r, hr, (Expr.retained p.1.1 rail r)[k], List.getElem_mem hkl, false, ?_⟩
        rw [endPos_own_idx hnd hv hr (List.getElem_mem hkl), idxOf_getElem_of_nodup hret hkl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [inIv_cdom] at hxq
        set k := x - (endTotal rail p + vertexOff rail p v + (Expr.retained p.1.1 rail r).length) with hk
        have hkl : k < (Expr.retained p.1.1 rail r).length := by omega
        refine ⟨v, hv, r, hr, (Expr.retained p.1.1 rail r)[k], List.getElem_mem hkl, true, ?_⟩
        rw [endPos_own_idx hnd hv hr (List.getElem_mem hkl), idxOf_getElem_of_nodup hret hkl]
        simp only [↓reduceIte]
        omega
    · rintro ⟨v, hv, r, hr, y, hy, b, rfl⟩
      have hn : 0 < (Expr.retained p.1.1 rail r).length := List.length_pos_of_mem hy
      have hidx := Expr.idxOf_lt_of_mem hy
      rw [endPos_own_idx hnd hv hr hy]
      cases b
      · refine ⟨_, mem_swapPieces.mpr ⟨v, hv, r, hr, mem_swapAt.mpr ⟨hn, Or.inl rfl⟩⟩, ?_⟩
        simp only [inIv_cdom, Bool.false_eq_true, ↓reduceIte]
        omega
      · refine ⟨_, mem_swapPieces.mpr ⟨v, hv, r, hr, mem_swapAt.mpr ⟨hn, Or.inr rfl⟩⟩, ?_⟩
        simp only [inIv_cdom, ↓reduceIte]
        omega
  · obtain ⟨v, hv, r, hr, hq⟩ := mem_swapPieces.mp hq
    have hret := Expr.nodup_retained (ws := p.1.1) (rail := rail) (nodup_addresses hnd hv hr)
    obtain ⟨hn, rfl | rfl⟩ := mem_swapAt.mp hq
    · have hx' := inIv_cdom.mp hx
      simp only at hx'
      set k := x - (endTotal rail p + vertexOff rail p v) with hk
      have hkl : k < (Expr.retained p.1.1 rail r).length := by omega
      have hmem := List.getElem_mem hkl
      have hpos : x - endTotal rail p = endPos rail p (.own (Expr.retained p.1.1 rail r)[k] false) := by
        rw [endPos_own_idx hnd hv hr hmem, idxOf_getElem_of_nodup hret hkl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      have hmemE : CEnd.own (Expr.retained p.1.1 rail r)[k] false ∈ endsOf rail p :=
        mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hr, _, false, rfl, hmem⟩⟩
      rw [hpos, endOfPos_endPos hnd hmemE, pieceAt_eq_of_inIv (by simp only; omega)]
      simp only [flipEnd, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      rw [endPos_own_idx hnd hv hr hmem, idxOf_getElem_of_nodup hret hkl]
      simp only [↓reduceIte]
      omega
    · have hx' := inIv_cdom.mp hx
      simp only at hx'
      set k := x - (endTotal rail p + vertexOff rail p v + (Expr.retained p.1.1 rail r).length) with hk
      have hkl : k < (Expr.retained p.1.1 rail r).length := by omega
      have hmem := List.getElem_mem hkl
      have hpos : x - endTotal rail p = endPos rail p (.own (Expr.retained p.1.1 rail r)[k] true) := by
        rw [endPos_own_idx hnd hv hr hmem, idxOf_getElem_of_nodup hret hkl]
        simp only [↓reduceIte]
        omega
      have hmemE : CEnd.own (Expr.retained p.1.1 rail r)[k] true ∈ endsOf rail p :=
        mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hr, _, true, rfl, hmem⟩⟩
      rw [hpos, endOfPos_endPos hnd hmemE, pieceAt_eq_of_inIv (by simp only; omega)]
      simp only [flipEnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      rw [endPos_own_idx hnd hv hr hmem, idxOf_getElem_of_nodup hret hkl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## The steps across the letters -/

/-- A circle cut of an owner is a letter of it off the rails. -/
theorem retained_of_circleCut {r : SymPlGH.Record.Direct.Expr} {y : ℕ × ℕ}
    (hy : y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r) : y ∈ Expr.retained p.1.1 rail r := by
  unfold Expr.circleCutsOf at hy
  obtain ⟨h1, h2, h3⟩ := (Expr.mem_capLetters p.1.1 rail).mp (List.mem_filter.mp hy).1
  refine Expr.mem_retained.mpr ⟨?_, h3⟩
  unfold Expr.positions
  exact List.mem_flatMap.mpr ⟨y.1, Expr.capAddrs_sub r y.1 h1, (Expr.mem_posWord _).mpr ⟨rfl, h2⟩⟩

/-- A circle cut is a cut of its owner. -/
theorem ownerCut_of_circleCut {r : SymPlGH.Record.Direct.Expr} {y : ℕ × ℕ}
    (hy : y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r) : Expr.ownerCut p.1.1 listOne tsrc rail r y := by
  have hy' := hy
  unfold Expr.circleCutsOf at hy'
  obtain ⟨h1, -, -⟩ := (Expr.mem_capLetters p.1.1 rail).mp (List.mem_filter.mp hy').1
  exact ⟨h1, Or.inl hy⟩

/-- A letter off the rails cut in its owner is a circle cut. -/
theorem circleCut_of_ownerCut {r : SymPlGH.Record.Direct.Expr} {y : ℕ × ℕ} (hy : y ∈ Expr.retained p.1.1 rail r)
    (hc : Expr.ownerCut p.1.1 listOne tsrc rail r y) : y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r := by
  rcases hc.2 with h | h
  · exact h
  · have := (Expr.mem_retained.mp hy).2
    rw [this] at h
    exact absurd h (by simp)

include hnd in
/-- The partner across the letter of an owner end off the rails. -/
theorem aPartner_own {v : ℕ} (hv : v < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p v).1 = .inr r) {y : ℕ × ℕ} (hy : y ∈ Expr.retained p.1.1 rail r) (b : Bool) :
    aPartner listOne tsrc rail p (.own y b) =
      if y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r then none else some (.own y (!b)) := by
  simp only [aPartner, ownerOf_vertex hnd hv hr (addr_of_retained hy)]
  by_cases hc : y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r
  · rw [ite_eq_left (ownerCut_of_circleCut hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (circleCut_of_ownerCut hy h)), ite_eq_right hc]

/-- A cut interval is one of a recipe vertex at a circle cut. -/
theorem mem_cutIvs {dv : ℕ × ℕ} : dv ∈ cutIvs rail listOne tsrc p ↔ ∃ v < p.1.2.2.length, ∃ r,
    (vertexAt p v).1 = .inr r ∧ ∃ y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r, ∃ b,
      dv = (endTotal rail p + endPos rail p (.own y b), 1) := by
  unfold cutIvs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hd⟩
    cases hvx : (vertexAt p v).1 with
    | inl c => simp [hvx] at hd
    | inr r =>
        simp only [hvx, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hd
        obtain ⟨y, hy, rfl | rfl⟩ := hd
        · exact ⟨v, List.mem_range.mp hv, r, hvx, y, hy, false, rfl⟩
        · exact ⟨v, List.mem_range.mp hv, r, hvx, y, hy, true, rfl⟩
  · rintro ⟨v, hv, r, hr, y, hy, b, rfl⟩
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    simp only [hr, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨y, hy, by cases b <;> simp⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)

include hnd in
/-- **The pieces of the steps across the letters tile the step of the cut graph on `[N, 2N)`**, all with the
identity code. -/
theorem tilingOn_aPieces :
    TilingOn (endTotal rail p) (2 * endTotal rail p) (cutStep NT Dd rail listOne tsrc p) (aPieces rail listOne tsrc p) ∧
      ∀ q ∈ aPieces rail listOne tsrc p, q.2 = idCode := by
  have h1 := pieceSet_swapPieces (rail := rail) hnd
  obtain ⟨h2, h2'⟩ := pieceSet_cutAllIv (cutIvs rail listOne tsrc p) h1
  -- the swap pieces lie in the upper half
  have hswapIn : ∀ q ∈ swapPieces rail p, endTotal rail p ≤ q.1.1 ∧ q.1.1 + q.1.2.2.1 ≤ 2 * endTotal rail p ∧
      q.2 = idCode := by
    intro q hq
    obtain ⟨v, hv, r, hr, hq⟩ := mem_swapPieces.mp hq
    have hle := vertexOff_add_le_total (rail := rail) (p := p) hv
    rw [vertexSize_inr hr] at hle
    obtain ⟨-, rfl | rfl⟩ := mem_swapAt.mp hq <;> refine ⟨by simp only; omega, by simp only; omega, rfl⟩
  have hin : ∀ q ∈ cutAllIv (cutIvs rail listOne tsrc p) (swapPieces rail p),
      endTotal rail p ≤ q.1.1 ∧ q.1.1 + q.1.2.2.1 ≤ 2 * endTotal rail p := by
    intro q hq
    obtain ⟨q₀, hq₀, a1, a2, -⟩ := h2' q hq
    obtain ⟨b1, b2, -⟩ := hswapIn q₀ hq₀
    exact ⟨by omega, by omega⟩
  -- on the remaining domain the swap is the step
  have hagree : ∀ q ∈ cutAllIv (cutIvs rail listOne tsrc p) (swapPieces rail p), ∀ x, InIv x (cdom q) →
      pieceAt x q.1 = some (cutStep NT Dd rail listOne tsrc p x) := by
    intro q hq x hx
    rw [h2.agree q hq x hx]
    obtain ⟨⟨v, hv, r, hr, y, hy, b, rfl⟩, hcut⟩ := (h2.cover _).mp ⟨q, hq, hx⟩
    have hmem : CEnd.own y b ∈ endsOf rail p := mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hr, y, b, rfl, hy⟩⟩
    have hnc : y ∉ Expr.circleCutsOf p.1.1 listOne tsrc rail r := by
      intro hc
      exact hcut _ (mem_cutIvs.mpr ⟨v, hv, r, hr, y, hc, b, rfl⟩) ⟨le_rfl, by omega⟩
    rw [Nat.add_sub_cancel_left, endOfPos_endPos hnd hmem, cutStep_hi hnd hmem, aPartner_own hnd hv hr hy,
      ite_eq_right hnc]
    rfl
  -- the gaps go back to the states of kind `true`
  have hgap : ∀ x, endTotal rail p ≤ x → x < 2 * endTotal rail p →
      (¬ ∃ q ∈ cutAllIv (cutIvs rail listOne tsrc p) (swapPieces rail p), InIv x (cdom q)) →
      cutStep NT Dd rail listOne tsrc p x = x - endTotal rail p := by
    intro x hx1 hx2 hnot
    obtain ⟨hmem, hpos⟩ := endOfPos_mem (rail := rail) hnd (y := x - endTotal rail p) (by omega)
    have hx : x = endTotal rail p + endPos rail p (endOfPos rail p (x - endTotal rail p)) := by omega
    rw [hx, cutStep_hi hnd hmem]
    suffices h : aPartner listOne tsrc rail p (endOfPos rail p (x - endTotal rail p)) = none by
      rw [h, Option.getD_none]; omega
    obtain ⟨v, hv, ⟨r, hr, y, b, he, hy⟩ | ⟨c, hc, k, hk, i, hi, he⟩⟩ := mem_endsOf.mp hmem
    · rw [he, aPartner_own hnd hv hr hy]
      by_cases hcy : y ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r
      · rw [ite_eq_left hcy]
      · exfalso
        refine hnot ((h2.cover x).mpr ⟨⟨v, hv, r, hr, y, hy, b, by rw [← he]; exact hx⟩, fun dv hdv hxd => ?_⟩)
        obtain ⟨v', hv', r', hr', y', hy', b', rfl⟩ := mem_cutIvs.mp hdv
        have hmem' : CEnd.own y' b' ∈ endsOf rail p :=
          mem_endsOf.mpr ⟨v', hv', Or.inl ⟨r', hr', y', b', rfl, retained_of_circleCut hy'⟩⟩
        have hxd' : x = endTotal rail p + endPos rail p (.own y' b') := by simp only [InIv] at hxd; omega
        have heq : endPos rail p (.own y b) = endPos rail p (.own y' b') := by rw [← he]; omega
        have hyy := endPos_inj hnd (by rw [← he]; exact hmem) hmem' heq
        cases hyy
        have hvv : v = v' := by
          have e1 := ownerOf_vertex hnd hv hr (addr_of_retained hy)
          rw [ownerOf_vertex hnd hv' hr' (addr_of_retained (retained_of_circleCut hy'))] at e1
          exact (Prod.ext_iff.mp (Option.some.inj e1)).1.symm
        subst hvv
        rw [hr] at hr'
        cases hr'
        exact hcy hy'
    · rw [he]; rfl
  refine ⟨tilingOn_withGapsOn h2.pos hin h2.dom_disj hagree hgap (fun x y hx hxy => by omega), fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q₀, hq₀, -, -, hc⟩ := h2' q hq
    exact hc.trans (hswapIn q₀ hq₀).2.2
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hq
    rfl

end Pieces

end CutGraph

end SymPlGH.Record.Direct
