module

public import SymPlGH.Even.Direct.Cut.CutGraphPorts

/-!
# The partners of the cut graph are involutions on the ends of the state

Lemma 14.23 (the two ends of each ribbon are oppositely oriented; at a join the
two lists are concatenated, at a turn reversed and dualized) and Lemma 14.34 (the continuations
are two-legged on each letter, so the letters with these identifications form disjoint paths and circles).

The ends of a state off a set of letters (`endsOf`) are both ends of every letter off the set of an owner recipe and the
end at every position off the set of every port of a coupon node; the cut graph lives on all ends (the empty set,
`railFacts_false`). When the set is kept by the dual, the joins and the ports (`RailFacts`), the partners of these ends
are ends of the state (`partner_mem_endsOf`): the other end of a letter is a letter of the same recipe, a join of a
recipe joins two of its ends whose letters are equal or dual, and across a ribbon the exposed end at the reflected
position of the other end of the ribbon lies at a port of a node of the state, on the same letter of the ribbon. Both
partner maps are involutions on the ends (`aPartner_inv`, `bPartner_inv`): across a ribbon because the exposed end of a
port position has that position as its port position (`bPartner_exposed`), the reflection is an involution and the
reads at the two ends of a ribbon are at reflected positions (`ReadSymm`); inside an owner because its joins are
mutual.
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

/-! ## The ends of the state -/

section Ends

variable {rail : Letter → Bool} {p : MacroState}

/-- **An end of a letter off the rails of an owner recipe is an end of the state.** -/
theorem mem_endsOf_own {x : ℕ × ℕ} {b : Bool} :
    CEnd.own x b ∈ endsOf rail p ↔
      ∃ v r, v < p.1.2.2.length ∧ (vertexAt p v).1 = .inr r ∧ x ∈ Expr.positions p.1.1 r ∧
        rail (Expr.letterOf p.1.1 x) = false := by
  unfold endsOf
  constructor
  · intro h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · rename_i r hr
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hm
      have hxy' : x = y := by
        simp only [List.mem_cons, CEnd.own.injEq, List.not_mem_nil, or_false] at hxy
        rcases hxy with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
      subst hxy'
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      exact ⟨v, r, List.mem_range.mp hv, hr, hy1, by simpa using hy2⟩
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
      cases hi
  · rintro ⟨v, r, hv, hr, hx, hrl⟩
    refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
    simp only [hr]
    refine List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hrl]⟩, ?_⟩
    cases b <;> simp

/-- **An end of a coupon node is an end of the state** exactly at the positions off the rails of its ports. -/
theorem mem_endsOf_term {v k i : ℕ} :
    CEnd.term v k i ∈ endsOf rail p ↔
      v < p.1.2.2.length ∧ (∃ l, (vertexAt p v).1 = .inl l) ∧ k < (vertexAt p v).2.length ∧
        i < portLen p (portOf p v k) ∧ rail (portLetter p (portOf p v k) i) = false := by
  unfold endsOf
  constructor
  · intro h
    obtain ⟨v', hv', hm⟩ := List.mem_flatMap.mp h
    split at hm
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hm
      simp at hy
    · rename_i l hl
      obtain ⟨k', hk', hm'⟩ := List.mem_flatMap.mp hm
      obtain ⟨i', hi', e⟩ := List.mem_map.mp hm'
      simp only [CEnd.term.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨hi1, hi2⟩ := List.mem_filter.mp hi'
      exact ⟨List.mem_range.mp hv', ⟨l, hl⟩, List.mem_range.mp hk', List.mem_range.mp hi1, by simpa using hi2⟩
  · rintro ⟨hv, ⟨l, hl⟩, hk, hi, hrl⟩
    refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
    simp only [hl]
    exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr
      ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [hrl]⟩, rfl⟩⟩

end Ends

/-! ## The rails along the partners -/

/-- **The rails along the partners** (Lemma 14.23: at a join the two lists are concatenated, at a turn reversed and
dualized, so joined letters are equal or dual; Lemma 14.24: the physical rails are auxiliary letters, named apart): the
rails are kept by the dual; the letters of one strand of an owner recipe are equal or dual; the letter of a target end
of an owner is the stored letter of the ribbon at its port position, or its dual. -/
structure RailFacts (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) :
    Prop where
  dual : ∀ a, rail (dualLetter a) = rail a
  linked : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ x y, Expr.Linked p.1.1 listOne tsrc r x y →
    rail (Expr.letterOf p.1.1 y) = rail (Expr.letterOf p.1.1 x)
  tgt : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ k < (vertexAt p v).2.length,
    ∀ i < portLen p (portOf p v k), ∀ h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length,
      rail (Expr.letterOf p.1.1 (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1) = rail (portLetter p (portOf p v k) i)

/-- With no letter set apart the facts of the set hold trivially. -/
theorem railFacts_false (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) :
    RailFacts listOne tsrc (fun _ => false) p :=
  ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- **The two ends of a ribbon letter carry one stored letter.** -/
theorem portLetter_dual (p : MacroState) (q : ℕ × Bool) {i : ℕ} (hi : i < portLen p q) :
    portLetter p (q.1, !q.2) (portLen p q - 1 - i) = portLetter p q i := by
  obtain ⟨e, b⟩ := q
  unfold portLetter ribbonPos
  unfold portLen at hi ⊢
  dsimp only at hi ⊢
  cases b
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [show (macroWord p.1 e).length - 1 - ((macroWord p.1 e).length - 1 - i) = i by omega]
  · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]

/-- **A join of an owner recipe keeps the rails.** -/
theorem rail_joinPartner {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {p : MacroState} (hR : RailFacts listOne tsrc rail p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {e e' : (ℕ × ℕ) × Bool} (h : Expr.joinPartner p.1.1 listOne tsrc r e = some e') :
    rail (Expr.letterOf p.1.1 e'.1) = rail (Expr.letterOf p.1.1 e.1) := by
  obtain ⟨φ, hJ, -⟩ := Expr.joinPartner_joins p.1.1 listOne tsrc r h
  refine hR.linked v hv r hr _ _ ?_
  rcases hJ with hJ | hJ
  · exact Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩)

/-! ## The reads at the two ends of a ribbon -/

/-- **The reads at the two ends of a ribbon are at reflected positions** (Lemma 14.23: a strand is read once, at a
letter of a ribbon, from either end): at every position of every port, the reflected position of the other end of the
ribbon is read exactly when it is. -/
def ReadSymm {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
    (p : MacroState) : Prop :=
  ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
    readAt NT Dd p ((portOf p v k).1, !(portOf p v k).2) (portLen p (portOf p v k) - 1 - i) =
      readAt NT Dd p (portOf p v k) i

/-! ## The partners -/

section Partners

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) {listOne : ℕ
    → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail keep : Letter → Bool} {p : MacroState}

/-- **The exposed end of a port position off the rails is an end of the state.** -/
theorem exposedEnd_mem (hF : PortFacts listOne tsrc p) (hR : RailFacts listOne tsrc keep p) {v k i : ℕ}
    (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hrl : keep (portLetter p (portOf p v k) i) = false) : exposedEnd p v k i ∈ endsOf keep p := by
  cases hvt : (vertexAt p v).1 with
  | inl l =>
      rw [exposedEnd_inl hvt]
      exact mem_endsOf_term.mpr ⟨hv, ⟨l, hvt⟩, hk, hi, hrl⟩
  | inr r =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk hi
      rw [he]
      exact mem_endsOf_own.mpr ⟨v, r, hv, hvt, Expr.mem_positions_of_tgtEnds p.1.1 (List.getElem_mem hlt),
        (hR.tgt v hv r hvt k hk i hi hlt).trans hrl⟩

/-- **The partner through a join of the exposed end of a port position is its partner across the ribbon**: a target
end of an owner has no join inside its recipe, and its port position is that position. -/
theorem bPartner_exposed (hF : PortFacts listOne tsrc p) {v k i : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    bPartner NT Dd listOne tsrc p (exposedEnd p v k i) = crossPartner NT Dd p v k i := by
  cases hvt : (vertexAt p v).1 with
  | inl l =>
      rw [exposedEnd_inl hvt]
      rfl
  | inr r =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk hi
      have hnd := addresses_nodup_of_owner hF hv hvt
      have hmem : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hlt
      have hrp := recPort_tgt hF hv hvt hk hi hlt
      rw [he]
      generalize (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] = e at hmem hrp
      have hown : ownerOf p e.1.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem))
      have hj : Expr.joinPartner p.1.1 listOne tsrc r (e.1, e.2) = none :=
        Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd e (Or.inr hmem)
      simp only [bPartner, hown, hj, hrp, Option.bind_some]

/-- **The partner across a ribbon of a position off the rails is an end of the state, and its own partner is the end
it came from.** -/
theorem crossPartner_inv (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc keep p) (hR : ReadSymm NT Dd p)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hrl : keep (portLetter p (portOf p v k) i) = false) {e' : CEnd} (h : crossPartner NT Dd p v k i = some e') :
    e' ∈ endsOf keep p ∧ bPartner NT Dd listOne tsrc p e' = some (exposedEnd p v k i) := by
  obtain ⟨u, k', hpv, hu, hk', hq, hc⟩ := crossPartner_eq NT Dd hF hv hk i
  rw [hc] at h
  split_ifs at h with hread
  have he' := (Option.some.inj h).symm
  subst he'
  have hi' : portLen p (portOf p v k) - 1 - i < portLen p (portOf p u k') := by
    rw [hq, portLen_dual]
    omega
  have hrl' : keep (portLetter p (portOf p u k') (portLen p (portOf p v k) - 1 - i)) = false := by
    rw [hq, portLetter_dual p _ hi]
    exact hrl
  refine ⟨exposedEnd_mem hF hRl hu hk' hi' hrl', ?_⟩
  rw [bPartner_exposed NT Dd hF hu hk' hi']
  obtain ⟨u'', k'', hpv', -, -, hq', hc'⟩ := crossPartner_eq NT Dd hF hu hk' (portLen p (portOf p v k) - 1 - i)
  rw [hc']
  have hrs := hR v hv k hk i hi
  have hread' : readAt NT Dd p (portOf p u k') (portLen p (portOf p v k) - 1 - i) = false := by
    rw [hq, hrs]
    simpa using hread
  simp only [hread', Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have hpq : ((portOf p u k').1, !(portOf p u k').2) = portOf p v k := by
    rw [hq]
    simp
  rw [hpq, portVertex_eq hF.ports hv hk] at hpv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpv').symm
  rw [hq, portLen_dual]
  congr 1
  omega

/-- The stored ribbon letter at the port position of a target end of an owner is off the rails with its letter. -/
theorem rail_portLetter_of_recPort (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc keep p) {x : ℕ × ℕ}
    {b : Bool} {v k i : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r))
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hget : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]? = some (x, b)) :
    keep (portLetter p (portOf p v k) i) = keep (Expr.letterOf p.1.1 x) := by
  obtain ⟨hv, hvt, -⟩ := ownerOf_spec hown
  obtain ⟨hlt, -⟩ := exposedEnd_owner hF hv hvt hk hi
  rw [List.getElem?_eq_getElem hlt] at hget
  have h := hRl.tgt v hv r hvt k hk i hi hlt
  rw [Option.some.inj hget] at h
  exact h.symm

/-- **The partners of an end of the state are ends of the state.** -/
theorem partner_mem_endsOf (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc keep p)
    (hR : ReadSymm NT Dd p) {e e' : CEnd} (he : e ∈ endsOf keep p)
    (h : aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e') :
    e' ∈ endsOf keep p := by
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hvt, hx, hrl⟩ := mem_endsOf_own.mp he
      have hown : ownerOf p x.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 hx)
      rcases h with h | h
      · simp only [aPartner, hown] at h
        split_ifs at h
        cases h
        exact mem_endsOf_own.mpr ⟨v, r, hv, hvt, hx, hrl⟩
      · simp only [bPartner, hown] at h
        split at h
        · rename_i e'' hj
          cases h
          exact mem_endsOf_own.mpr ⟨v, r, hv, hvt, (Expr.joinPartner_mem p.1.1 listOne tsrc r hj).2,
            (rail_joinPartner hRl hv hvt hj).trans hrl⟩
        · obtain ⟨⟨v', k, i⟩, hrp, hc⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨r', hown', hk, hi, hget⟩ := recPort_spec hrp
          rw [hown] at hown'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
          exact (crossPartner_inv NT Dd hF hRl hR hv hk hi
            ((rail_portLetter_of_recPort hF hRl hown hk hi hget).trans hrl) hc).1
  | term v k i =>
      obtain ⟨hv, -, hk, hi, hrl⟩ := mem_endsOf_term.mp he
      rcases h with h | h
      · simp [aPartner] at h
      · exact (crossPartner_inv NT Dd hF hRl hR hv hk hi hrl h).1

/-- **The other end of a letter is a mutual partner.** -/
theorem aPartner_inv {e e' : CEnd} (h : aPartner listOne tsrc rail p e = some e') :
    aPartner listOne tsrc rail p e' = some e := by
  cases e with
  | own x b =>
      simp only [aPartner] at h
      split at h
      · rename_i v r hown
        split_ifs at h with hcut
        cases h
        simp only [aPartner, hown, hcut, ↓reduceIte, Bool.not_not]
      · exact absurd h (by simp)
  | term v k i => simp [aPartner] at h

/-- **The partner through a join is a mutual partner** on the ends of the state. -/
theorem bPartner_inv (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc keep p) (hR : ReadSymm NT Dd p)
    {e e' : CEnd} (he : e ∈ endsOf keep p) (h : bPartner NT Dd listOne tsrc p e = some e') :
    bPartner NT Dd listOne tsrc p e' = some e := by
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hvt, hx, hrl⟩ := mem_endsOf_own.mp he
      have hown : ownerOf p x.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 hx)
      have hnd := addresses_nodup_of_owner hF hv hvt
      have hOnce := hF.once _ (vertexAt_mem p hv) r hvt
      simp only [bPartner, hown] at h
      split at h
      · rename_i e'' hj
        cases h
        have hown'' : ownerOf p e''.1.1 = some (v, r) :=
          ownerOf_vertex hF.addrs hv hvt
            (Expr.addr_of_mem_positions p.1.1 (Expr.joinPartner_mem p.1.1 listOne tsrc r hj).2)
        have hj' := Expr.joinPartner_inv p.1.1 listOne tsrc r hnd hOnce hj
        simp only [bPartner, hown'', hj']
      · obtain ⟨⟨v', k, i⟩, hrp, hc⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨r', hown', hk, hi, hget⟩ := recPort_spec hrp
        rw [hown] at hown'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
        have hback := (crossPartner_inv NT Dd hF hRl hR hv hk hi
          ((rail_portLetter_of_recPort hF hRl hown hk hi hget).trans hrl) hc).2
        obtain ⟨hlt, hexp⟩ := exposedEnd_owner hF hv hvt hk hi
        rw [List.getElem?_eq_getElem hlt] at hget
        rw [hexp, Option.some.inj hget] at hback
        exact hback
  | term v k i =>
      obtain ⟨hv, ⟨l, hl⟩, hk, hi, hrl⟩ := mem_endsOf_term.mp he
      have hback := (crossPartner_inv NT Dd hF hRl hR hv hk hi hrl h).2
      rw [exposedEnd_inl hl] at hback
      exact hback

end Partners

end CutGraph

end SymPlGH.Record.Direct
