module

public import SymPlGH.Even.Direct.Cut.CutCoords
public import SymPlGH.Even.Direct.Cut.CutPortRuns
public import SymPlGH.Even.Direct.EndPiecesFold

/-!
# The coordinates of the cut graph from counts and lengths

Lemma 14.23 (the positions are never expanded: the coordinates are numbers read off the lengths of
the words). The blocks of the vertices are read off the counts of the letters off the rails of the words of the state
and the lengths of its words (`vsizeC`, `sizesC`): an owner has twice the letters off the rails of its words, a coupon
node the letters of the words of its ports, which are off the rails (`vertexSize_eq`, `vertexOff_eq`, `endTotal_eq`).
The coordinate of an end follows (`endPosC`, `endPos_eq`): an end of a letter of an owner from the context of its
recipe, its number of letters off the rails before it (`JCtx.rb`); a port position from the lengths of the earlier
ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace CutGraph

section Defs

variable (rail : Letter → Bool) (p : MacroState)

/-- The counts of the letters off the rails of the words of the state. -/
abbrev cntsS : List ℕ := countsOf (railDeco rail p.1.1)

/-- The lengths of the words of the state. -/
abbrev lensS : List ℕ := CoreProg.wordLens p.1.1

/-- The address of the word of a ribbon. -/
abbrev ribAddr (e : ℕ) : ℕ := (p.1.2.1.lookup e).getD 0

/-- **The size of the block of a vertex from the counts and the lengths**: twice the letters off the rails of the
words of an owner, the lengths of the words of the ports of a coupon node. -/
def vsizeC (v : MacroVertex) : ℕ :=
  match v.1 with
  | .inr r => 2 * (r.addresses.map fun a => (cntsS rail p).getD a 0).sum
  | .inl _ => (v.2.map fun q => (lensS p).getD (ribAddr p q.1) 0).sum

/-- The sizes of the blocks of the vertices. -/
def sizesC : List ℕ := p.1.2.2.map (vsizeC rail p)

/-- The first coordinate of the block of a vertex. -/
def voffC (v : ℕ) : ℕ := ((sizesC rail p).take v).sum

/-- The number of ends. -/
def totalC : ℕ := (sizesC rail p).sum

/-- **The coordinate of an end from the counts and the lengths**: an end of a letter of an owner by its number of
letters off the rails before it in the context of the recipe, a port position by the lengths of the earlier ports. -/
def endPosC : CEnd → ℕ
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) => voffC rail p v + (if b then (ctxOf rail p.1.1 r).nret else 0) + (ctxOf rail p.1.1 r).rb x.1 x.2
      | none => 0
  | .term v k i => voffC rail p v + portOffset p v k + i

end Defs

variable {rail : Letter → Bool} {p : MacroState}

/-- The length of a port is the length of its ribbon address. -/
theorem portLen_eq (q : ℕ × Bool) : portLen p q = (lensS p).getD (ribAddr p q.1) 0 := by
  unfold portLen macroWord
  exact CoreProg.word_length _ _

/-- Summing a function over the entries read along the range of the length is summing over the list. -/
theorem sum_range_getD {α : Type} (l : List α) (d : α) (f : α → ℕ) :
    ((List.range l.length).map fun k => f (l.getD k d)).sum = (l.map f).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- **The ports off the rails**: every position of a port of a vertex is off the rails. -/
alias portOff_of_portsOff := SymPlGH.Record.Direct.CutGraph.portOff_eq_range

/-- **The size of the block of a vertex** from the counts and the lengths. -/
theorem vertexSize_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) {v : ℕ}
    (hv : v < p.1.2.2.length) : vertexSize rail p v = vsizeC rail p (vertexAt p v) := by
  cases hk : (vertexAt p v).1 with
  | inr r =>
      rw [vertexSize_inr hk]
      simp only [vsizeC, hk]
      rw [← ctx_nret (r0 := r) hrail]
      rfl
  | inl c =>
      rw [vertexSize_inl hk]
      simp only [vsizeC, hk]
      have h1 : ((List.range (vertexAt p v).2.length).map fun k => (portOff rail p (portOf p v k)).length) =
          (List.range (vertexAt p v).2.length).map fun k => portLen p ((vertexAt p v).2.getD k (0, false)) := by
        refine List.map_congr_left fun k hk' => ?_
        rw [portOff_of_portsOff hpr hv (List.mem_range.mp hk'), List.length_range]
        rfl
      rw [h1, sum_range_getD (vertexAt p v).2 (0, false) (portLen p)]
      congr 1
      exact List.map_congr_left fun q _ => portLen_eq q

/-- **The first coordinate of the block of a vertex** from the counts and the lengths. -/
theorem vertexOff_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) {v : ℕ}
    (hv : v ≤ p.1.2.2.length) : vertexOff rail p v = voffC rail p v := by
  unfold vertexOff voffC sizesC
  congr 1
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_map,
    vertexSize_eq hrail hpr (by omega), vertexAt_eq p (by omega)]

/-- **The first coordinate of the block of any number** from the counts and the lengths: past the vertices the
blocks are empty. -/
theorem vertexOff_eq' (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) (v : ℕ) :
    vertexOff rail p v = voffC rail p v := by
  by_cases hv : v ≤ p.1.2.2.length
  · exact vertexOff_eq hrail hpr hv
  · obtain ⟨d, rfl⟩ : ∃ d, v = p.1.2.2.length + d := ⟨v - p.1.2.2.length, by omega⟩
    induction d with
    | zero => exact vertexOff_eq hrail hpr le_rfl
    | succ d ih =>
        have h0 : vertexAt p (p.1.2.2.length + d) = (.inl 0, []) := by
          unfold vertexAt
          rw [List.getD_eq_default _ _ (by omega)]
        have hs : vertexSize rail p (p.1.2.2.length + d) = 0 := by
          rw [vertexSize_inl (c := 0) (by rw [h0])]
          simp [h0]
        have hd : vertexOff rail p (p.1.2.2.length + d) = voffC rail p (p.1.2.2.length + d) := by
          by_cases hd0 : d = 0
          · subst hd0
            exact vertexOff_eq hrail hpr (by omega)
          · exact ih (by omega)
        rw [← Nat.add_assoc, vertexOff_succ, hs, Nat.add_zero, hd]
        unfold voffC sizesC
        rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]

/-- **The number of ends** from the counts and the lengths. -/
theorem endTotal_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) :
    endTotal rail p = totalC rail p := by
  unfold endTotal totalC
  rw [vertexOff_eq hrail hpr le_rfl, voffC, sizesC, List.take_of_length_le (by simp)]

/-- An address read by the recipe of an owner has an owner. -/
theorem ownerOf_isSome {w v : ℕ} {r : SymPlGH.Record.Direct.Expr} (hv : v < p.1.2.2.length)
    (hr : (vertexAt p v).1 = .inr r) (hw : w ∈ r.addresses) : (ownerOf p w).isSome := by
  unfold ownerOf
  rw [List.isSome_head?]
  apply List.ne_nil_of_mem (a := (v, r))
  exact List.mem_filterMap.mpr ⟨v, List.mem_range.mpr hv, by simp [hr, hw]⟩

/-- **The coordinate of an end of the state** from the counts and the lengths. -/
theorem endPos_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) {e : CEnd}
    (he : e ∈ endsOf rail p) : endPos rail p e = endPosC rail p e := by
  obtain ⟨v, hv, ⟨r, hr, x, b, rfl, hx⟩ | ⟨c, hc, k, hk, i, hi, rfl⟩⟩ := mem_endsOf.mp he
  · -- an end of a letter of an owner
    have hx' := Expr.mem_retained.mp hx
    obtain ⟨w, -, hxw⟩ := List.mem_flatMap.mp hx'.1
    obtain ⟨hw1, hj0⟩ := (Expr.mem_posWord p.1.1).mp hxw
    have hsome : (ownerOf p x.1).isSome := ownerOf_isSome hv hr (addr_of_retained hx)
    obtain ⟨⟨u, r'⟩, hu⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hu1, hu2, hu3⟩ := ownerOf_spec hu
    have hj : x.2 < (p.1.1.word x.1).length := by rw [hw1]; exact hj0
    have hrl : rail (Expr.letterOf p.1.1 (x.1, x.2)) = false := hx'.2
    rw [endPos_own hu]
    simp only [endPosC, hu]
    rw [vertexOff_eq hrail hpr hu1.le, Expr.endCoord, ctx_nret (r0 := r') hrail, ctx_rb (r0 := r') hrail,
      show x = (x.1, x.2) from rfl, Expr.idxOf_retained hu3 hj hrl]
    dsimp only
    omega
  · -- a port position of a coupon node
    rw [endPos_term]
    simp only [endPosC]
    rw [vertexOff_eq hrail hpr hv.le]
    unfold portCoord
    have hil : i < portLen p (portOf p v k) := by
      rw [portOff_of_portsOff hpr hv hk] at hi
      exact List.mem_range.mp hi
    have hidx : (List.range (portLen p (portOf p v k))).idxOf i = i := by
      have := idxOf_getElem_of_nodup List.nodup_range (i := i) (by simpa using hil)
      rwa [List.getElem_range] at this
    have hA : ((List.range k).map fun k' => (portOff rail p (portOf p v k')).length).sum = portOffset p v k := by
      unfold portOffset
      have h1 : ((List.range k).map fun k' => (portOff rail p (portOf p v k')).length) =
          (List.range k).map fun k' => portLen p ((vertexAt p v).2.getD k' (0, false)) := by
        refine List.map_congr_left fun k' hk' => ?_
        rw [portOff_of_portsOff hpr hv (by have := List.mem_range.mp hk'; omega), List.length_range]
        rfl
      rw [h1]
      congr 1
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (vertexAt p v).2.length),
        List.getElem_take]
    rw [portOff_of_portsOff hpr hv hk, hidx, hA]
    omega

end CutGraph

end SymPlGH.Record.Direct
