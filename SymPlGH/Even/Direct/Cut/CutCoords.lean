module

public import SymPlGH.Even.Direct.Cut.CutGraphValues
public import SymPlGH.Even.Direct.Cut.CutGraphPorts
public import SymPlGH.Even.Direct.EndCoords

/-!
# The coordinates of the ends of a state

See Lemma 14.34. Every retained recipe position has two states, and each block of like ends is stored in
increasing position order. The ends of a state, the rails deleted, get the coordinates `0, …, N − 1` one to one
(`endPos`), vertex by vertex (`vertexOff`):

* at an owner, the block of the ends of its letters off the rails (`Expr.endCoord`): first the ends `false`, then the
  ends `true`, in the order of its words and of the letters in each word;
* at a coupon node, the positions off the rails of its ports (`portOff`), port by port.

The coordinates are below the number of ends (`endPos_lt`), one to one on the ends of the state (`endPos_inj`), and
every coordinate below the number of ends is the coordinate of an end (`exists_endPos`), when the owners read distinct
addresses (`recipeAddrsOf`; the owner of an address is then the owner reading it, `ownerOf_vertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace CutGraph

/-! ## Blocks of sums -/

/-- The sum over the range of `n + 1` adds the value at `n`. -/
theorem sum_range_succ' (f : ℕ → ℕ) (n : ℕ) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

/-- The sum over a range is monotone in its length. -/
theorem sum_range_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with hlt | hge
      · rw [sum_range_succ']
        exact (ih (by omega)).trans (Nat.le_add_right _ _)
      · rw [show a = b + 1 by omega]

/-- The block of an index ends before the block of a later index. -/
theorem sum_range_add_le (f : ℕ → ℕ) {a b : ℕ} (h : a < b) :
    ((List.range a).map f).sum + f a ≤ ((List.range b).map f).sum := by
  rw [← sum_range_succ']
  exact sum_range_mono f h

/-- **A number below the total lies in the block of one index.** -/
theorem exists_block (f : ℕ → ℕ) : ∀ (n x : ℕ), x < ((List.range n).map f).sum →
    ∃ i < n, ((List.range i).map f).sum ≤ x ∧ x < ((List.range i).map f).sum + f i
  | 0, x, hx => by simp at hx
  | n + 1, x, hx => by
      rw [sum_range_succ'] at hx
      by_cases hlt : x < ((List.range n).map f).sum
      · obtain ⟨i, hi, h1, h2⟩ := exists_block f n x hlt
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨n, by omega, by omega, hx⟩

section Coords

variable (rail : Letter → Bool) (p : MacroState)

/-- **The positions off the rails of a port**, in order. -/
def portOff (q : ℕ × Bool) : List ℕ := (List.range (portLen p q)).filter fun i => !rail (portLetter p q i)

/-- **The number of ends of the state at a vertex**: twice the letters off the rails of an owner, the positions off the
rails of the ports of a coupon node. -/
def vertexSize (v : ℕ) : ℕ :=
  match (vertexAt p v).1 with
  | .inr r => 2 * (Expr.retained p.1.1 rail r).length
  | .inl _ => ((List.range (vertexAt p v).2.length).map fun k => (portOff rail p (portOf p v k)).length).sum

/-- The first coordinate of the block of a vertex. -/
def vertexOff (v : ℕ) : ℕ := ((List.range v).map (vertexSize rail p)).sum

/-- **The number of ends of the state.** -/
def endTotal : ℕ := vertexOff rail p p.1.2.2.length

/-- The coordinate of a port position in the block of its coupon node. -/
def portCoord (v k i : ℕ) : ℕ :=
  ((List.range k).map fun k' => (portOff rail p (portOf p v k')).length).sum + (portOff rail p (portOf p v k)).idxOf i

/-- **The coordinate of an end**: in the block of its vertex, the number of the end of an owner letter off the rails,
or the number of the position off the rails of a port. -/
def endPos : CEnd → ℕ
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) => vertexOff rail p v + Expr.endCoord p.1.1 rail r (x, b)
      | none => 0
  | .term v k i => vertexOff rail p v + portCoord rail p v k i

/-- The ends of the state at a vertex. -/
def vertexEnds (v : ℕ) : List CEnd :=
  match (vertexAt p v).1 with
  | .inr r => ((Expr.positions p.1.1 r).filter fun x => !rail (Expr.letterOf p.1.1 x)).flatMap fun x =>
      [.own x false, .own x true]
  | .inl _ => (List.range (vertexAt p v).2.length).flatMap fun k =>
      ((List.range (portLen p (portOf p v k))).filter fun i => !rail (portLetter p (portOf p v k) i)).map
        fun i => .term v k i

variable {rail p}

/-- The ends of a state are the ends of its vertices, in order. -/
theorem endsOf_eq : endsOf rail p = (List.range p.1.2.2.length).flatMap (vertexEnds rail p) := rfl

/-- The size of a recipe vertex is twice the number of its retained letters. -/
theorem vertexSize_inr {v : ℕ} {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p v).1 = .inr r) :
    vertexSize rail p v = 2 * (Expr.retained p.1.1 rail r).length := by
  simp only [vertexSize, hr]

/-- The size of a coupon vertex is the total number of off-rail letters of its ports. -/
theorem vertexSize_inl {v : ℕ} {c : ℕ} (hc : (vertexAt p v).1 = .inl c) :
    vertexSize rail p v =
      ((List.range (vertexAt p v).2.length).map fun k => (portOff rail p (portOf p v k)).length).sum := by
  simp only [vertexSize, hc]

/-- The coordinate of an owned end is the offset of its owner plus its coordinate in the recipe. -/
theorem endPos_own {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : SymPlGH.Record.Direct.Expr} (h : ownerOf p x.1 = some (v, r)) :
    endPos rail p (.own x b) = vertexOff rail p v + Expr.endCoord p.1.1 rail r (x, b) := by
  simp only [endPos, h]

/-- The coordinate of a terminal end is the offset of its vertex plus its port coordinate. -/
theorem endPos_term (v k i : ℕ) : endPos rail p (.term v k i) = vertexOff rail p v + portCoord rail p v k i := rfl

/-- The offset of the next vertex adds the size of this vertex. -/
theorem vertexOff_succ (v : ℕ) : vertexOff rail p (v + 1) = vertexOff rail p v + vertexSize rail p v :=
  sum_range_succ' _ v

/-- The block of an earlier vertex ends before the offset of a later vertex. -/
theorem vertexOff_add_le {v₁ v₂ : ℕ} (h : v₁ < v₂) :
    vertexOff rail p v₁ + vertexSize rail p v₁ ≤ vertexOff rail p v₂ := sum_range_add_le _ h

/-- The block of every vertex ends before the total. -/
theorem vertexOff_add_le_total {v : ℕ} (hv : v < p.1.2.2.length) :
    vertexOff rail p v + vertexSize rail p v ≤ endTotal rail p := vertexOff_add_le hv

/-- The off-rail offsets of a port have no repeats. -/
theorem nodup_portOff (q : ℕ × Bool) : (portOff rail p q).Nodup := List.nodup_range.filter _

/-- The off-rail offsets of a port are the indices below its length whose letter is off the rails. -/
theorem mem_portOff {q : ℕ × Bool} {i : ℕ} :
    i ∈ portOff rail p q ↔ i < portLen p q ∧ rail (portLetter p q i) = false := by
  unfold portOff
  rw [List.mem_filter, List.mem_range]
  simp

/-- A letter off the rails of a recipe is at an address of the recipe. -/
theorem addr_of_retained {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ Expr.retained p.1.1 rail r) :
    x.1 ∈ r.addresses := by
  have hp := (Expr.mem_retained.mp hx).1
  unfold Expr.positions at hp
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hp
  rw [((Expr.mem_posWord _).mp hxw).1]
  exact hw

/-! ## The ends of the state -/

/-- The ends of a recipe vertex are the owned ends of its retained letters. -/
theorem mem_vertexEnds_inr {v : ℕ} {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p v).1 = .inr r) {e : CEnd} :
    e ∈ vertexEnds rail p v ↔ ∃ x b, e = .own x b ∧ x ∈ Expr.retained p.1.1 rail r := by
  simp only [vertexEnds, hr, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact ⟨x, false, rfl, hx⟩
    · exact ⟨x, true, rfl, hx⟩
  · rintro ⟨x, b, rfl, hx⟩
    exact ⟨x, hx, by cases b <;> simp⟩

/-- The ends of a coupon vertex are the terminal ends at the off-rail offsets of its ports. -/
theorem mem_vertexEnds_inl {v : ℕ} {c : ℕ} (hc : (vertexAt p v).1 = .inl c) {e : CEnd} :
    e ∈ vertexEnds rail p v ↔ ∃ k < (vertexAt p v).2.length, ∃ i ∈ portOff rail p (portOf p v k), e = .term v k i := by
  simp only [vertexEnds, hc, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    exact ⟨k, hk, i, hi, rfl⟩
  · rintro ⟨k, hk, i, hi, rfl⟩
    exact ⟨k, hk, i, hi, rfl⟩

/-- **The ends of the state**, vertex by vertex. -/
theorem mem_endsOf {e : CEnd} :
    e ∈ endsOf rail p ↔ ∃ v < p.1.2.2.length,
      (∃ r, (vertexAt p v).1 = .inr r ∧ ∃ x b, e = .own x b ∧ x ∈ Expr.retained p.1.1 rail r) ∨
      (∃ c, (vertexAt p v).1 = .inl c ∧ ∃ k < (vertexAt p v).2.length, ∃ i ∈ portOff rail p (portOf p v k),
        e = .term v k i) := by
  rw [endsOf_eq, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨v, List.mem_range.mp hv, ?_⟩
    cases hvx : (vertexAt p v).1 with
    | inr r => exact Or.inl ⟨r, rfl, (mem_vertexEnds_inr hvx).mp he⟩
    | inl c => exact Or.inr ⟨c, rfl, (mem_vertexEnds_inl hvx).mp he⟩
  · rintro ⟨v, hv, ⟨r, hr, he⟩ | ⟨c, hc, he⟩⟩
    · exact ⟨v, List.mem_range.mpr hv, (mem_vertexEnds_inr hr).mpr he⟩
    · exact ⟨v, List.mem_range.mpr hv, (mem_vertexEnds_inl hc).mpr he⟩

/-- The addresses of an owner recipe are read once, when the owners read distinct addresses. -/
theorem nodup_addresses (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length)
    {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p v).1 = .inr r) : r.addresses.Nodup := by
  have h := (List.nodup_flatMap.mp hnd).1 _ (List.getElem_mem hv)
  rw [← vertexAt_eq p hv] at h
  simpa [ownerAddrs, hr] using h

/-- The port coordinate of an off-rail offset is below the size of the vertex. -/
theorem portCoord_lt {v k i : ℕ} (hk : k < (vertexAt p v).2.length) (hi : i ∈ portOff rail p (portOf p v k)) :
    portCoord rail p v k i <
      ((List.range (vertexAt p v).2.length).map fun k => (portOff rail p (portOf p v k)).length).sum := by
  unfold portCoord
  have h1 := List.idxOf_lt_length_iff.mpr hi
  have h2 := sum_range_add_le (fun k => (portOff rail p (portOf p v k)).length) hk
  omega

/-- The coordinate of an end of an owner in the block of its vertex. -/
theorem endPos_own_block (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length)
    {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p v).1 = .inr r) {x : ℕ × ℕ} (hx : x ∈ Expr.retained p.1.1 rail r) (b : Bool) :
    endPos rail p (.own x b) = vertexOff rail p v + Expr.endCoord p.1.1 rail r (x, b) ∧
      Expr.endCoord p.1.1 rail r (x, b) < vertexSize rail p v := by
  refine ⟨endPos_own (ownerOf_vertex hnd hv hr (addr_of_retained hx)), ?_⟩
  rw [vertexSize_inr hr]
  exact Expr.endCoord_lt hx

/-- The coordinate of a port position in the block of its coupon node. -/
theorem endPos_term_block {v c : ℕ} (hc : (vertexAt p v).1 = .inl c) {k i : ℕ} (hk : k < (vertexAt p v).2.length)
    (hi : i ∈ portOff rail p (portOf p v k)) : portCoord rail p v k i < vertexSize rail p v := by
  rw [vertexSize_inl hc]
  exact portCoord_lt hk hi

/-- The end of a vertex has its coordinate in the block of the vertex. -/
theorem endPos_block (hnd : (recipeAddrsOf p.1.2.2).Nodup) {e : CEnd} (he : e ∈ endsOf rail p) :
    ∃ v < p.1.2.2.length, vertexOff rail p v ≤ endPos rail p e ∧
      endPos rail p e < vertexOff rail p v + vertexSize rail p v := by
  obtain ⟨v, hv, ⟨r, hr, x, b, rfl, hx⟩ | ⟨c, hc, k, hk, i, hi, rfl⟩⟩ := mem_endsOf.mp he
  · obtain ⟨h1, h2⟩ := endPos_own_block hnd hv hr hx b
    exact ⟨v, hv, by omega, by omega⟩
  · have := endPos_term_block hc hk hi
    rw [endPos_term]
    exact ⟨v, hv, by omega, by omega⟩

/-- **The coordinates of the ends are below the number of ends.** -/
theorem endPos_lt (hnd : (recipeAddrsOf p.1.2.2).Nodup) {e : CEnd} (he : e ∈ endsOf rail p) :
    endPos rail p e < endTotal rail p := by
  obtain ⟨v, hv, -, h2⟩ := endPos_block hnd he
  exact lt_of_lt_of_le h2 (vertexOff_add_le_total hv)

/-- Two vertices whose blocks share a coordinate are equal. -/
theorem vertex_eq_of_block {v₁ v₂ x : ℕ} (h₁ : vertexOff rail p v₁ ≤ x ∧ x < vertexOff rail p v₁ + vertexSize rail p v₁)
    (h₂ : vertexOff rail p v₂ ≤ x ∧ x < vertexOff rail p v₂ + vertexSize rail p v₂) : v₁ = v₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := vertexOff_add_le (rail := rail) (p := p) h; omega
  · have := vertexOff_add_le (rail := rail) (p := p) h; omega

/-- **The coordinates of the ends of the state are one to one.** -/
theorem endPos_inj (hnd : (recipeAddrsOf p.1.2.2).Nodup) {e e' : CEnd} (he : e ∈ endsOf rail p)
    (he' : e' ∈ endsOf rail p)
    (h : endPos rail p e = endPos rail p e') : e = e' := by
  obtain ⟨v, hv, ⟨r, hr, x, b, rfl, hx⟩ | ⟨c, hc, k, hk, i, hi, rfl⟩⟩ := mem_endsOf.mp he <;>
    obtain ⟨v', hv', ⟨r', hr', x', b', rfl, hx'⟩ | ⟨c', hc', k', hk', i', hi', rfl⟩⟩ := mem_endsOf.mp he'
  · obtain ⟨e1, l1⟩ := endPos_own_block hnd hv hr hx b
    obtain ⟨e2, l2⟩ := endPos_own_block hnd hv' hr' hx' b'
    rw [e1, e2] at h
    have hvv : v = v' := vertex_eq_of_block (rail := rail) (p := p)
      (x := vertexOff rail p v + Expr.endCoord p.1.1 rail r (x, b))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst hvv
    rw [hr] at hr'
    cases hr'
    have := Expr.endCoord_inj (e := (x, b)) (e' := (x', b')) hx hx' (by omega)
    cases this
    rfl
  · exfalso
    obtain ⟨e1, l1⟩ := endPos_own_block hnd hv hr hx b
    have l2 := endPos_term_block hc' hk' hi'
    rw [e1, endPos_term] at h
    have hvv : v = v' := vertex_eq_of_block (rail := rail) (p := p)
      (x := vertexOff rail p v + Expr.endCoord p.1.1 rail r (x, b))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst hvv
    rw [hr] at hc'
    exact absurd hc' (by simp)
  · exfalso
    have l1 := endPos_term_block hc hk hi
    obtain ⟨e2, l2⟩ := endPos_own_block hnd hv' hr' hx' b'
    rw [e2, endPos_term] at h
    have hvv : v = v' := vertex_eq_of_block (rail := rail) (p := p) (x := vertexOff rail p v + portCoord rail p v k i)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst hvv
    rw [hc] at hr'
    exact absurd hr' (by simp)
  · have l1 := endPos_term_block hc hk hi
    have l2 := endPos_term_block hc' hk' hi'
    rw [endPos_term, endPos_term] at h
    have hvv : v = v' := vertex_eq_of_block (rail := rail) (p := p) (x := vertexOff rail p v + portCoord rail p v k i)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst hvv
    have hpc : portCoord rail p v k i = portCoord rail p v k' i' := by omega
    unfold portCoord at hpc
    have hlt := List.idxOf_lt_length_iff.mpr hi
    have hlt' := List.idxOf_lt_length_iff.mpr hi'
    have hkk : k = k' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := sum_range_add_le (fun k => (portOff rail p (portOf p v k)).length) hl
        omega
      · have := sum_range_add_le (fun k => (portOff rail p (portOf p v k)).length) hl
        omega
    subst hkk
    have hidx : (portOff rail p (portOf p v k)).idxOf i = (portOff rail p (portOf p v k)).idxOf i' := by omega
    have hii : i = i' := by
      rw [← List.getElem_idxOf hlt, ← List.getElem_idxOf hlt']
      simp only [hidx]
    subst hii
    rfl

/-- **Every coordinate below the number of ends is the coordinate of an end of the state.** -/
theorem exists_endPos (hnd : (recipeAddrsOf p.1.2.2).Nodup) {y : ℕ} (hy : y < endTotal rail p) :
    ∃ e ∈ endsOf rail p, endPos rail p e = y := by
  obtain ⟨v, hv, h1, h2⟩ := exists_block (vertexSize rail p) p.1.2.2.length y hy
  have h1' : vertexOff rail p v ≤ y := h1
  have h2' : y < vertexOff rail p v + vertexSize rail p v := h2
  cases hvx : (vertexAt p v).1 with
  | inr r =>
      rw [vertexSize_inr hvx] at h2'
      obtain ⟨e, he, hec⟩ := Expr.exists_endCoord (ws := p.1.1) (rail := rail) (nodup_addresses hnd hv hvx)
        (c := y - vertexOff rail p v) (by omega)
      refine ⟨.own e.1 e.2, mem_endsOf.mpr ⟨v, hv, Or.inl ⟨r, hvx, e.1, e.2, rfl, he⟩⟩, ?_⟩
      rw [(endPos_own_block hnd hv hvx he e.2).1]
      have : (e.1, e.2) = e := rfl
      rw [this, hec]
      omega
  | inl c =>
      rw [vertexSize_inl hvx] at h2'
      obtain ⟨k, hk, k1, k2⟩ := exists_block (fun k => (portOff rail p (portOf p v k)).length)
        (vertexAt p v).2.length (y - vertexOff rail p v) (by omega)
      have hjl : y - vertexOff rail p v - ((List.range k).map fun k => (portOff rail p (portOf p v k)).length).sum <
          (portOff rail p (portOf p v k)).length := by omega
      have hmem := List.getElem_mem hjl
      refine ⟨.term v k _, mem_endsOf.mpr ⟨v, hv, Or.inr ⟨c, hvx, k, hk, _, hmem, rfl⟩⟩, ?_⟩
      rw [endPos_term]
      unfold portCoord
      rw [idxOf_getElem_of_nodup (nodup_portOff _) hjl]
      omega

end Coords

end CutGraph

end SymPlGH.Record.Direct
