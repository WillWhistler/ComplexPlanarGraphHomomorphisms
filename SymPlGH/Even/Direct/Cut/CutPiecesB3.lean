module

public import SymPlGH.Even.Direct.Cut.CutPiecesB2

/-!
# The coded pieces of the states of kind `true`

See Lemma 14.34. A state `(e, u)` steps to `(P_u(e), 1 - u)`, with `P_u(e) = e` at a missing partner, and
the bands with the identity on the remaining gaps give a two-line interval description. The pieces of the joins of the
owners (`ownerJoinAt`) and the pieces across the ribbons of the ports (`ribbonCoded`) cover disjoint sets of
coordinates, since an exposed end of an owner is a target end, joined to nothing inside its recipe. Every other
coordinate below `N` is the state of an end with no partner through a join, sent to its own state of kind `false` with
the identity code (`withGapsOn`). Together the pieces tile the states of kind `true`, each with the code of the step at
each of its coordinates (`tilingOn_bPieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-- **Two piece sets with disjoint covered sets together.** -/
theorem pieceSet_append {D₁ D₂ : ℕ → Prop} {F : ℕ → ℕ} {ps₁ ps₂ : List (CPiece B)} (h₁ : PieceSet D₁ F ps₁)
    (h₂ : PieceSet D₂ F ps₂) (hd : ∀ x, ¬ (D₁ x ∧ D₂ x)) : PieceSet (fun x => D₁ x ∨ D₂ x) F (ps₁ ++ ps₂) := by
  refine ⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h₁.pos q hq
    · exact h₂.pos q hq
  · exact List.pairwise_append.mpr ⟨h₁.dom_disj, h₂.dom_disj, fun q hq q' hq' y ⟨hy, hy'⟩ =>
      hd y ⟨(h₁.cover y).mp ⟨q, hq, hy⟩, (h₂.cover y).mp ⟨q', hq', hy'⟩⟩⟩
  · constructor
    · rintro ⟨q, hq, hx⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ((h₁.cover x).mp ⟨q, hq, hx⟩)
      · exact Or.inr ((h₂.cover x).mp ⟨q, hq, hx⟩)
    · rintro (hx | hx)
      · obtain ⟨q, hq, hxq⟩ := (h₁.cover x).mpr hx
        exact ⟨q, List.mem_append_left _ hq, hxq⟩
      · obtain ⟨q, hq, hxq⟩ := (h₂.cover x).mpr hx
        exact ⟨q, List.mem_append_right _ hq, hxq⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h₁.agree q hq
    · exact h₂.agree q hq

/-- **A piece set completed by the gaps of a range** tiles the range, when the covered set lies in the range and the map
is the slope-one map `tgt` off it. A piece of the completion is a piece of the set, or a gap with the code `c` on
coordinates of the range off the covered set. -/
theorem tilingOn_withGapsOn_of_pieceSet {lo hi : ℕ} {D : ℕ → Prop} {F tgt : ℕ → ℕ} {c : B} {ps : List (CPiece B)}
    (h : PieceSet D F ps) (hD : ∀ x, D x → lo ≤ x ∧ x < hi) (hgap : ∀ x, lo ≤ x → x < hi → ¬ D x → F x = tgt x)
    (htgt : ∀ x y, lo ≤ x → x ≤ y → tgt y = tgt x + (y - x)) :
    TilingOn lo hi F (withGapsOn lo hi tgt c ps) ∧
      ∀ q ∈ withGapsOn lo hi tgt c ps, ∀ x, InIv x (cdom q) → q ∈ ps ∨ (q.2 = c ∧ lo ≤ x ∧ x < hi ∧ ¬ D x) := by
  have hin : ∀ q ∈ ps, lo ≤ q.1.1 ∧ q.1.1 + q.1.2.2.1 ≤ hi := by
    intro q hq
    have hp := h.pos q hq
    have h1 := hD _ ((h.cover q.1.1).mp ⟨q, hq, inIv_cdom.mpr ⟨le_rfl, by omega⟩⟩)
    have h2 := hD _ ((h.cover (q.1.1 + q.1.2.2.1 - 1)).mp ⟨q, hq, inIv_cdom.mpr ⟨by omega, by omega⟩⟩)
    omega
  refine ⟨tilingOn_withGapsOn h.pos hin h.dom_disj h.agree
    (fun x h1 h2 hn => hgap x h1 h2 fun hx => hn ((h.cover x).mpr hx)) htgt, fun q hq x hx => ?_⟩
  obtain ⟨g1, -, g3⟩ := gapPiecesOn_spec (tgt := tgt) (c := c) h.pos hin h.dom_disj
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl hq
  · obtain ⟨-, glo, ghi, -, -, gc⟩ := g1 q hq
    have hx' := inIv_cdom.mp hx
    exact Or.inr ⟨gc, by omega, by omega, fun hDx =>
      (g3 x (by omega) (by omega)).mp ⟨q, hq, hx⟩ ((h.cover x).mpr hDx)⟩

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- The coordinates of the joins of a node: the states of kind `true` of the ends of its recipe joined inside it. -/
abbrev JoinCov (rail : Letter → Bool) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)
    (v x : ℕ) : Prop :=
  ∃ r, (vertexAt p v).1 = .inr r ∧ ∃ y ∈ Expr.retained p.1.1 rail r, ∃ b, x = endPos rail p (.own y b) ∧
    (Expr.joinPartner p.1.1 listOne tsrc r (y, b)).isSome

/-- The coordinates across the ribbon of a port: the states of kind `true` of its exposed ends at the positions not
read. -/
abbrev RibCov {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) (rail :
    Letter → Bool)
    (p : MacroState) (v k x : ℕ) : Prop :=
  ∃ i < portLen p (portOf p v k), readAt NT Dd p (portOf p v k) i = false ∧ x = endPos rail p (exposedEnd p v k i)

/-- The letters joined inside an owner have equal rail flags. -/
theorem railPres_of_facts {rail : Letter → Bool} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {p : MacroState} (hRl : RailFacts listOne tsrc rail p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) : Expr.RailPres p.1.1 listOne tsrc rail r := fun e e' hj =>
  (hRl.linked v hv r hr e.1 e'.1 (Expr.linked_of_joinPartner hj)).symm

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (TP : TablePieces listOne tsrc)

/-- The coded pieces of the joins of a node: those of its recipe at an owner, none at a coupon. -/
def ownerJoinsOf (v : ℕ) : List (CPiece CutCode) :=
  match (vertexAt p v).1 with
  | .inr r => ownerJoinAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v r
  | .inl _ => []

/-- The coded pieces across the ribbons at the ports of a node. -/
def ribbonsOf (rd : ℕ → ℕ → List (ℕ × ℕ)) (v : ℕ) : List (CPiece CutCode) :=
  (List.range (vertexAt p v).2.length).flatMap
    (ribbonCoded X NT T Dd hpos transportLabel coreOf rail listOne tsrc p rd v)

/-- **The coded pieces of the states of kind `true`**: the joins of the owners and the steps across the ribbons, the
remaining coordinates sent to their own states of kind `false` with the identity code. -/
def bPieces (rd : ℕ → ℕ → List (ℕ × ℕ)) : List (CPiece CutCode) :=
  withGapsOn 0 (endTotal rail p) (· + endTotal rail p) idCode
    ((List.range p.1.2.2.length).flatMap (ownerJoinsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP) ++
      (List.range p.1.2.2.length).flatMap (ribbonsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p rd))

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP}

/-- The owner joins of a recipe vertex are its owner join pieces. -/
theorem ownerJoinsOf_inr {v : ℕ} {r : Recipe} (hr : (vertexAt p v).1 = .inr r) :
    ownerJoinsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v =
      ownerJoinAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v r := by
  simp only [ownerJoinsOf, hr]

/-- A coupon vertex has no owner joins. -/
theorem ownerJoinsOf_inl {v c : ℕ} (hc : (vertexAt p v).1 = .inl c) :
    ownerJoinsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v = [] := by
  simp only [ownerJoinsOf, hc]

variable (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
  ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)

include hseg in
/-- **The pieces of the joins of all owners**: a piece set for the step on the states of kind `true` of the ends joined
inside their recipes. -/
theorem pieceSet_ownerJoins (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) :
    PieceSet (fun x => ∃ v ∈ List.range p.1.2.2.length, JoinCov rail listOne tsrc p v x)
      (cutStep NT Dd rail listOne tsrc p)
      ((List.range p.1.2.2.length).flatMap
        (ownerJoinsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP)) := by
  refine pieceSet_flatMap _ (fun v hv => ?_) ?_
  · have hv' := List.mem_range.mp hv
    have hcase : (∃ r, (vertexAt p v).1 = .inr r) ∨ ∃ c, (vertexAt p v).1 = .inl c := by
      cases (vertexAt p v).1 with
      | inl c => exact Or.inr ⟨c, rfl⟩
      | inr r => exact Or.inl ⟨r, rfl⟩
    rcases hcase with ⟨r, hvt⟩ | ⟨c, hvt⟩
    · obtain ⟨h1, -⟩ := ownerJoinAt_spec (X := X) (NT := NT) (T := T) (hpos := hpos)
        (transportLabel := transportLabel) (coreOf := coreOf) (TP := TP) hF.addrs hv' hvt
        (hF.once _ (vertexAt_mem p hv') r hvt) (railPres_of_facts hRl hv' hvt) (hseg v hv' r hvt)
      rw [ownerJoinsOf_inr hvt]
      refine h1.mono_cover fun x => ?_
      constructor
      · rintro ⟨y, hy, b, hx, hs⟩
        exact ⟨r, hvt, y, hy, b, hx, hs⟩
      · rintro ⟨r', hr', y, hy, b, hx, hs⟩
        rw [hvt] at hr'
        cases hr'
        exact ⟨y, hy, b, hx, hs⟩
    · rw [ownerJoinsOf_inl hvt]
      refine ⟨fun q hq => absurd hq List.not_mem_nil, List.Pairwise.nil, fun x => ?_,
        fun q hq => absurd hq List.not_mem_nil⟩
      constructor
      · rintro ⟨q, hq, -⟩
        exact absurd hq List.not_mem_nil
      · rintro ⟨r, hr, -⟩
        rw [hvt] at hr
        cases hr
  · refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_
    rintro x ⟨⟨r, hr, y, hy, c, hx, -⟩, ⟨r', hr', y', hy', c', hx', -⟩⟩
    obtain ⟨e1, l1⟩ := endPos_own_block hF.addrs (List.mem_range.mp ha) hr hy c
    obtain ⟨e2, l2⟩ := endPos_own_block hF.addrs (List.mem_range.mp hb) hr' hy' c'
    have := vertex_eq_of_block (rail := rail) (p := p) (v₁ := a) (v₂ := b) (x := x) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩
    omega

/-- **The pieces across the ribbons of all ports**: a piece set for the step on the states of kind `true` of the
exposed ends at the positions not read. -/
theorem pieceSet_ribbons (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) :
    PieceSet (fun x => ∃ v ∈ List.range p.1.2.2.length, ∃ k ∈ List.range (vertexAt p v).2.length,
        RibCov NT Dd rail p v k x) (cutStep NT Dd rail listOne tsrc p)
      ((List.range p.1.2.2.length).flatMap (ribbonsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p rd)) :=
    by
  have hinj : ∀ {v k i v' k' i' : ℕ}, v < p.1.2.2.length → k < (vertexAt p v).2.length →
      i < portLen p (portOf p v k) → v' < p.1.2.2.length → k' < (vertexAt p v').2.length →
      i' < portLen p (portOf p v' k') → endPos rail p (exposedEnd p v k i) = endPos rail p (exposedEnd p v' k' i') →
      v = v' ∧ k = k' ∧ i = i' := fun hv hk hi hv' hk' hi' h =>
    exposedEnd_inj hF hv hk hi hv' hk' hi' (endPos_inj hF.addrs (exposedEnd_mem hF hRl hv hk hi (hpr _ hv _ hk _ hi))
      (exposedEnd_mem hF hRl hv' hk' hi' (hpr _ hv' _ hk' _ hi')) h)
  refine pieceSet_flatMap _ (fun v hv => ?_) ?_
  · have hv' := List.mem_range.mp hv
    refine pieceSet_flatMap _ (fun k hk => (ribbonCoded_spec (X := X) (NT := NT) (T := T) (Dd := Dd) (hpos := hpos)
      (transportLabel := transportLabel) (coreOf := coreOf) hF hRl hpr hrd hv' (List.mem_range.mp hk)).1) ?_
    refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_
    rintro x ⟨⟨i, hi, -, hx⟩, ⟨j, hj, -, hx'⟩⟩
    have := hinj hv' (List.mem_range.mp ha) hi hv' (List.mem_range.mp hb) hj (hx.symm.trans hx')
    omega
  · refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_
    rintro x ⟨⟨k, hk, i, hi, -, hx⟩, ⟨k', hk', j, hj, -, hx'⟩⟩
    have := hinj (List.mem_range.mp ha) (List.mem_range.mp hk) hi (List.mem_range.mp hb) (List.mem_range.mp hk') hj
      (hx.symm.trans hx')
    omega

/-- **The joins and the ribbons cover disjoint coordinates**: an exposed end of an owner is a target end of its recipe,
with no partner through a join. -/
theorem joinCov_ribCov (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {v v' k x : ℕ} (hv : v < p.1.2.2.length) (hv' : v' < p.1.2.2.length) (hk : k < (vertexAt p v').2.length)
    (h₁ : JoinCov rail listOne tsrc p v x) (h₂ : RibCov NT Dd rail p v' k x) : False := by
  obtain ⟨r, hr, y, hy, b, hx, hs⟩ := h₁
  obtain ⟨i, hi, -, hx'⟩ := h₂
  have hmem : CEnd.own y b ∈ endsOf rail p := mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hr, y, b, rfl, hy⟩⟩
  have heq := endPos_inj hF.addrs hmem (exposedEnd_mem hF hRl hv' hk hi (hpr _ hv' _ hk _ hi)) (hx.symm.trans hx')
  cases hvt : (vertexAt p v').1 with
  | inl c =>
      rw [exposedEnd_inl hvt] at heq
      cases heq
  | inr r' =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv' hvt hk hi
      rw [he, CEnd.own.injEq] at heq
      have htg : (y, b) ∈ Expr.tgtEnds p.1.1 r' := by
        rw [heq.1, heq.2]
        exact List.getElem_mem hlt
      have hown := ownerOf_vertex hF.addrs hv' hvt
        (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 htg))
      rw [ownerOf_vertex hF.addrs hv hr (addr_of_retained hy)] at hown
      simp only [Option.some.injEq, Prod.mk.injEq] at hown
      obtain ⟨-, rfl⟩ := hown
      rw [Expr.joinPartner_boundary p.1.1 listOne tsrc _ (nodup_addresses hF.addrs hv hr) _ (Or.inr htg)] at hs
      simp at hs

/-- **An end at a coordinate covered neither by the joins nor by the ribbons has no partner through a join.** -/
theorem bPartner_none_of_uncov (hF : PortFacts listOne tsrc p) {x : ℕ} (hx : x < endTotal rail p)
    (hn : ¬ ((∃ v ∈ List.range p.1.2.2.length, JoinCov rail listOne tsrc p v x) ∨
      ∃ v ∈ List.range p.1.2.2.length, ∃ k ∈ List.range (vertexAt p v).2.length, RibCov NT Dd rail p v k x)) :
    bPartner NT Dd listOne tsrc p (endOfPos rail p x) = none := by
  obtain ⟨hmem, hpos'⟩ := endOfPos_mem (rail := rail) hF.addrs hx
  generalize endOfPos rail p x = e at hmem hpos'
  -- at an exposed end: none at a read position, and a coordinate of the ribbons otherwise
  have hexp : ∀ {v k i : ℕ}, v < p.1.2.2.length → k < (vertexAt p v).2.length → i < portLen p (portOf p v k) →
      e = exposedEnd p v k i → bPartner NT Dd listOne tsrc p e = none := by
    intro v k i hv hk hi he
    obtain ⟨u, k', -, -, -, -, hc⟩ := crossPartner_eq NT Dd hF hv hk i
    rw [he, bPartner_exposed NT Dd hF hv hk hi, hc]
    cases hread : readAt NT Dd p (portOf p v k) i with
    | true => rfl
    | false =>
        exact absurd (Or.inr ⟨v, List.mem_range.mpr hv, k, List.mem_range.mpr hk, i, hi, hread,
          by rw [← he, hpos']⟩) hn
  obtain ⟨v, hv, ⟨r, hr, y, b, rfl, hy⟩ | ⟨c, hc, k, hk, i, hi, rfl⟩⟩ := mem_endsOf.mp hmem
  · have hown := ownerOf_vertex hF.addrs hv hr (addr_of_retained hy)
    cases hj : Expr.joinPartner p.1.1 listOne tsrc r (y, b) with
    | some e' =>
        exact absurd (Or.inl ⟨v, List.mem_range.mpr hv, r, hr, y, hy, b, hpos'.symm,
          by simp only [hj, Option.isSome_some]⟩) hn
    | none =>
        cases hrp : recPort p y b with
        | none => simp only [bPartner, hown, hj, hrp, Option.bind_none]
        | some vki =>
            obtain ⟨v', k, i⟩ := vki
            obtain ⟨r', hown', hk, hi, hget⟩ := recPort_spec hrp
            rw [hown] at hown'
            simp only [Option.some.injEq, Prod.mk.injEq] at hown'
            obtain ⟨rfl, rfl⟩ := hown'
            exact hexp hv hk hi (by simp only [exposedEnd, hr, hget])
  · exact hexp hv hk (mem_portOff.mp hi).1 (exposedEnd_inl hc).symm

include hseg in
/-- **The coded pieces of the states of kind `true`** tile the coordinates below `N` for the step of the cut
graph, each piece with the code of the step at each of its coordinates. -/
theorem tilingOn_bPieces (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) :
    TilingOn 0 (endTotal rail p) (cutStep NT Dd rail listOne tsrc p)
        (bPieces X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP rd) ∧
      ∀ q ∈ bPieces X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP rd, ∀ x, InIv x (cdom q) →
        q.2 = joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (endOfPos rail p x) := by
  have hJ := pieceSet_ownerJoins (X := X) (NT := NT) (T := T) (hpos := hpos) (transportLabel := transportLabel)
    (coreOf := coreOf) (TP := TP) hseg hF hRl
  have hR := pieceSet_ribbons (X := X) (NT := NT) (T := T) (Dd := Dd) (hpos := hpos)
    (transportLabel := transportLabel) (coreOf := coreOf) hF hRl hpr hrd
  have hU := pieceSet_append hJ hR fun x ⟨⟨v, hv, h₁⟩, ⟨v', hv', k, hk, h₂⟩⟩ =>
    joinCov_ribCov hF hRl hpr (List.mem_range.mp hv) (List.mem_range.mp hv') (List.mem_range.mp hk) h₁ h₂
  have hD : ∀ x, ((∃ v ∈ List.range p.1.2.2.length, JoinCov rail listOne tsrc p v x) ∨
      ∃ v ∈ List.range p.1.2.2.length, ∃ k ∈ List.range (vertexAt p v).2.length, RibCov NT Dd rail p v k x) →
      0 ≤ x ∧ x < endTotal rail p := by
    rintro x (⟨v, hv, r, hr, y, hy, b, rfl, -⟩ | ⟨v, hv, k, hk, i, hi, -, rfl⟩)
    · exact ⟨Nat.zero_le _, endPos_lt hF.addrs (mem_endsOf.mpr ⟨v, List.mem_range.mp hv,
        Or.inl ⟨r, hr, y, b, rfl, hy⟩⟩)⟩
    · exact ⟨Nat.zero_le _, endPos_lt hF.addrs (exposedEnd_mem hF hRl (List.mem_range.mp hv) (List.mem_range.mp hk)
        hi (hpr _ (List.mem_range.mp hv) _ (List.mem_range.mp hk) _ hi))⟩
  have hgap : ∀ x, 0 ≤ x → x < endTotal rail p → ¬ ((∃ v ∈ List.range p.1.2.2.length,
      JoinCov rail listOne tsrc p v x) ∨ ∃ v ∈ List.range p.1.2.2.length, ∃ k ∈ List.range (vertexAt p v).2.length,
        RibCov NT Dd rail p v k x) → cutStep NT Dd rail listOne tsrc p x = x + endTotal rail p := by
    intro x _ hx hn
    obtain ⟨-, hpos'⟩ := endOfPos_mem (rail := rail) hF.addrs hx
    unfold cutStep
    rw [ite_eq_left hx, bPartner_none_of_uncov hF hx hn, Option.getD_none, hpos']
    omega
  obtain ⟨hT, hq⟩ := tilingOn_withGapsOn_of_pieceSet (tgt := (· + endTotal rail p)) (c := idCode) hU hD hgap
    (fun x y _ _ => by omega)
  refine ⟨hT, fun q hq' x hx => ?_⟩
  rcases hq q hq' x hx with hm | ⟨hc, -, hxN, hn⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hm
      have hv' := List.mem_range.mp hv
      cases hvt : (vertexAt p v).1 with
      | inr r =>
          rw [ownerJoinsOf_inr hvt] at hqv
          exact (ownerJoinAt_spec hF.addrs hv' hvt (hF.once _ (vertexAt_mem p hv') r hvt)
            (railPres_of_facts hRl hv' hvt) (hseg v hv' r hvt)).2 q hqv x hx
      | inl c =>
          rw [ownerJoinsOf_inl hvt] at hqv
          exact absurd hqv List.not_mem_nil
    · obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hm
      obtain ⟨k, hk, hqk⟩ := List.mem_flatMap.mp hqv
      exact (ribbonCoded_spec hF hRl hpr hrd (List.mem_range.mp hv) (List.mem_range.mp hk)).2 q hqk x hx
  · rw [hc]
    simp only [joinCodeAt, bPartner_none_of_uncov hF hxN hn]

end State

end CutGraph

end SymPlGH.Record.Direct
