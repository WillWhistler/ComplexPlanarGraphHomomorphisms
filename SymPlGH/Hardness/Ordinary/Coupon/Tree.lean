module

public import SymPlGH.Hardness.Ordinary.Coupon.Loop
public import SymPlGH.Hardness.Ordinary.Coupon.Bouquet
public import SymPlGH.Source.Map.MapMoves
public import SymPlGH.FiniteType.Neutral

/-!
# Contracting a spanning tree of the gadget graph into one blob

Lemmas 38.3 and 17.22. The blob of
the two terminals grows one vertex at a time along an edge to a vertex outside it: the star of
the new vertex is placed beside the blob and the edge is closed by a cap of two adjacent free
ends (`Realized.cap_adj`). Each step is the contraction of the edge in a combinatorial map of
the plane gadget graph (`MapCode.contractEdge`), whose rows are tracked by
`contractEdge_vertexRows`: the free ends of the blob are, up to rotation, the row of the
contracted vertex (`TreeInv`). When every vertex is in the blob the map has one vertex, its row
is noncrossing (`bouquet_noncrossing`), and the loops are closed innermost first
(`close_loops`), leaving the two terminals and readers (`TreeInv.finish`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows
open scoped BigOperators List

/-! ### Rotations and noncrossing words -/

section Words

variable {α β : Type}

/-- A duplicate-free word rotated to start at one of its letters is determined by it. -/
theorem rotated_cons_unique [DecidableEq α] {x : α} {C D : List α} (hnd : (x :: C).Nodup)
    (h : (x :: C) ~r (x :: D)) : C = D := by
  obtain ⟨n, hn, hrot⟩ := List.isRotated_iff_mod.mp h
  rcases Nat.lt_or_ge n (x :: C).length with hlt | hge
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using hrot
    · exfalso
      have h0 := congrArg (fun l => l[0]?) hrot
      simp only [List.getElem?_cons_zero] at h0
      rw [List.getElem?_rotate (by simp)] at h0
      have hidx : (0 + n) % (x :: C).length = n := by
        rw [zero_add, Nat.mod_eq_of_lt hlt]
      rw [hidx] at h0
      have hx : (x :: C)[n]'hlt = x := by
        rw [List.getElem?_eq_getElem hlt] at h0
        exact Option.some.inj h0
      have := (List.nodup_iff_injective_get.mp hnd)
      have h1 : (x :: C).get ⟨n, hlt⟩ = (x :: C).get ⟨0, by simp⟩ := by simpa using hx
      have := this h1
      simp [Fin.ext_iff] at this
      omega
  · have hn' : n = (x :: C).length := le_antisymm hn hge
    rw [hn', List.rotate_length] at hrot
    simpa using hrot

/-- A duplicate-free word split at a letter, rotated to start there. -/
theorem rotated_split [DecidableEq α] {x : α} {A B C : List α} (hnd : (A ++ x :: B).Nodup)
    (h : (A ++ x :: B) ~r (x :: C)) : C = B ++ A := by
  have h1 : (A ++ x :: B) ~r (x :: (B ++ A)) := by
    have := List.isRotated_append (l := A) (l' := x :: B)
    simpa using this
  have hnd' : (x :: C).Nodup := h.nodup_iff.mp hnd
  exact rotated_cons_unique hnd' (h.symm.trans h1)

/-- A closed noncrossing word stays noncrossing when its first letter moves to the end. -/
theorem noncrossing_rotate_one [DecidableEq α] {mate : α → α} (hinv : Function.Involutive mate) :
    ∀ {w : List α}, w.Nodup → ChordWordNoncrossing mate w → ChordWordNoncrossing mate (w.rotate 1)
  | [], _, h => h
  | a :: t, hnd, h => by
    rw [List.rotate_cons_succ, List.rotate_zero]
    intro p q hsub
    rw [List.sublist_append_iff] at hsub
    obtain ⟨l1, l2, heq, h1, h2⟩ := hsub
    rcases List.sublist_singleton.mp h2 with rfl | rfl
    · rw [List.append_nil] at heq
      subst heq
      exact h p q (h1.trans (List.sublist_cons_self a t))
    · have hl : l1 = [p, q, mate p] ∧ mate q = a := by
        have hlen := congrArg List.length heq
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen
        have h3 : l1.length = 3 := by omega
        match l1, h3 with
        | [x1, x2, x3], _ =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          obtain ⟨e1, e2, e3, e4, -⟩ := heq
          subst e1 e2 e3
          exact ⟨rfl, e4⟩
      obtain ⟨rfl, hq⟩ := hl
      have hqa : q = mate a := by rw [← hq, hinv q]
      apply h a p
      rw [hqa] at h1
      exact h1.cons_cons a

/-- A noncrossing chord word stays noncrossing under rotation. -/
theorem noncrossing_rotate [DecidableEq α] {mate : α → α} (hinv : Function.Involutive mate)
    {w : List α} (hnd : w.Nodup) (h : ChordWordNoncrossing mate w) :
    ∀ n, ChordWordNoncrossing mate (w.rotate n)
  | 0 => by simpa using h
  | n + 1 => by
    rw [← List.rotate_rotate]
    exact noncrossing_rotate_one hinv (List.nodup_rotate.mpr hnd) (noncrossing_rotate hinv hnd h n)

/-- A rotation of a noncrossing chord word is noncrossing. -/
theorem noncrossing_of_isRotated [DecidableEq α] {mate : α → α} (hinv : Function.Involutive mate)
    {w w' : List α} (hnd : w.Nodup) (h : ChordWordNoncrossing mate w) (hr : w ~r w') :
    ChordWordNoncrossing mate w' := by
  obtain ⟨n, rfl⟩ := hr
  exact noncrossing_rotate hinv hnd h n

/-- Noncrossing words are carried along an injective labelling compatible with the mates. -/
theorem noncrossing_map {mate : α → α} {mate' : β → β} {f : α → β} (hf : Function.Injective f)
    (hm : ∀ x, f (mate x) = mate' (f x)) {w : List α} (h : ChordWordNoncrossing mate w) :
    ChordWordNoncrossing mate' (w.map f) := by
  intro p q hsub
  obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp hsub
  rcases l' with _ | ⟨p', _ | ⟨q', _ | ⟨r', _ | ⟨s', _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at heq
  obtain ⟨rfl, rfl, hr, hs⟩ := heq
  have hr' : r' = mate p' := hf (by rw [hm, hr])
  have hs' : s' = mate q' := hf (by rw [hm, hs])
  subst hr' hs'
  exact h p' q' hl'

end Words

/-! ### The invariant of the growing blob -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

/-- The vertex at a free end: the source at `b = true`, the target otherwise. -/
def hostOf (d : E × Bool) : Fin 2 ⊕ V := if d.2 then G.src d.1 else G.dst d.1

/-- **The invariant of the growing blob.** The map `code` is planar; the blob contains both
terminals and the inner vertices outside `rem`; it is realized with the layout
`[term 0, term 1] ++ body` and its readers determine the outer labels of its vertices; the darts
of `code` are labelled injectively by free ends, compatibly with the pairing; a free end is a
dart of `code` unless its edge is closed; the first row of `code` is the word of free ends of the
body up to rotation, and the other rows are the rows `orow w` of the vertices `w ∈ rem`. -/
def TreeInv (orow : V → List (E × Bool)) (code : MapCode) (S : Finset (Fin 2 ⊕ V)) (I : Finset E)
    (body : List (Slot V E C.h)) (rem : List V) : Prop :=
  code.IsPlanar ∧ rem.Nodup ∧ (∀ w, Sum.inr w ∈ S ↔ w ∉ rem) ∧ (∀ i, Sum.inl i ∈ S) ∧
    Realized C G S I (Slot.term 0 :: Slot.term 1 :: body) ∧
    TagSep (Slot.term 0 :: Slot.term 1 :: body) S ∧ (∀ i, Slot.term i ∉ body) ∧
    ∃ lbl : Fin code.dartCount → E × Bool, Function.Injective lbl ∧
      (∀ x, lbl (code.pairing x) = mateEnd (lbl x)) ∧ (∀ d : E × Bool, d.1 ∈ I ∨ ∃ x, lbl x = d) ∧
      (∀ x, (lbl x).1 ∉ I) ∧
      ∃ brow rest, VertexRows code.rotation (brow :: rest) ∧ legs body ~r brow.map lbl ∧
        rest.map (List.map lbl) = rem.map orow

/-- **The end of the tree phase**: when every vertex is in the blob, the remaining edges are
loops of one plane vertex and are closed innermost first. -/
theorem TreeInv.finish (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {orow : V → List (E × Bool)} {code : MapCode} {S : Finset (Fin 2 ⊕ V)} {I : Finset E}
    {body : List (Slot V E C.h)} (h : TreeInv C G orow code S I body []) :
    ∃ φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
      Realized C G Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) ∧
      TagSep (E := E) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) Finset.univ := by
  obtain ⟨plane, -, hS, hSl, hR, hT, hterm, lbl, hinj, hpair, hcov, hnI, brow, rest, hrows, hrot,
    hrest⟩ := h
  have hrest0 : rest = [] := by simpa using hrest
  subst hrest0
  have hndb : brow.Nodup := by simpa using hrows.nodup
  have hcovb : ∀ x, x ∈ brow := fun x => by simpa using hrows.covers x
  have hnc1 := noncrossing_map hinj hpair (bouquet_noncrossing code plane brow hrows)
  have hnd1 : (brow.map lbl).Nodup := hndb.map hinj
  have hnc := noncrossing_of_isRotated mateEnd_involutive hnd1 hnc1 hrot.symm
  have hnd : (legs body).Nodup := hrot.nodup_iff.mpr hnd1
  have hmem : ∀ d, d ∈ legs body ↔ ∃ x, lbl x = d := fun d => by
    rw [hrot.perm.mem_iff, List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hcovb x, hx⟩⟩
  have hcl : ChordWordClosed mateEnd (legs body) := fun d hd => by
    obtain ⟨x, rfl⟩ := (hmem d).mp hd
    exact (hmem _).mpr ⟨code.pairing x, hpair x⟩
  have hI : ∀ d ∈ legs body, d.1 ∉ I := fun d hd => by
    obtain ⟨x, rfl⟩ := (hmem d).mp hd
    exact hnI x
  have hSu : S = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    rcases v with i | w
    · exact hSl i
    · exact (hS w).mpr (List.not_mem_nil)
  have hIu : I ∪ endEdges (legs body) = Finset.univ := by
    ext e
    simp only [Finset.mem_univ, iff_true, Finset.mem_union]
    rcases hcov (e, true) with h | ⟨x, hx⟩
    · exact Or.inl h
    · right
      simp only [endEdges, List.mem_toFinset, List.mem_map]
      exact ⟨(e, true), (hmem _).mpr ⟨x, hx⟩, rfl⟩
  obtain ⟨φs, hR', hT'⟩ := close_loops C G hdiag hO (A := S) _ body I rfl hterm hR hT hnd hcl hnc hI
  rw [hIu, hSu] at hR'
  rw [hSu] at hT'
  exact ⟨φs, hR', hT'⟩


/-! ### One step: a vertex joins the blob -/

/-- The legs of a layout of leg slots are the original legs. -/
theorem legs_map_leg {h : ℕ} (l : List (E × Bool)) : legs ((l.map Slot.leg : List (Slot V E h))) = l := by
  induction l with
  | nil => rfl
  | cons d l ih => exact congrArg (d :: ·) ih

/-- The centre exponents of a layout of leg slots sum to the number of legs. -/
theorem centerExp_sum_legs (l : List (E × Bool)) :
    (((l.map Slot.leg : List (Slot V E C.h))).map (Slot.centerExp C)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, Slot.centerExp, ih, List.length_cons]
    omega

/-- A leg of a layout splits the layout around its slot. -/
theorem mem_legs_split {h : ℕ} {body : List (Slot V E h)} {d : E × Bool} (hd : d ∈ legs body) :
    ∃ B1 B2, body = B1 ++ Slot.leg d :: B2 := by
  obtain ⟨s, hs, hsd⟩ := List.mem_filterMap.mp hd
  rcases s with d' | φ | i <;> simp [Slot.legOf] at hsd
  subst hsd
  exact List.append_of_mem hs

/-- Every leg of a realized blob is hosted in the blob. -/
theorem Realized.host_mem {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {lay : List (Slot V E C.h)}
    (hR : Realized C G S I lay) {d : E × Bool} (hd : Slot.leg d ∈ lay) : hostOf G d ∈ S := by
  have := hR.1 _ hd
  rcases d with ⟨e, _ | _⟩ <;> simpa [hostOf, Slot.Supp] using this

/-- A leg of a layout comes from a leg slot. -/
theorem leg_mem_of_mem_legs {h : ℕ} {lay : List (Slot V E h)} {d : E × Bool} (hd : d ∈ legs lay) :
    Slot.leg d ∈ lay := by
  obtain ⟨B1, B2, rfl⟩ := mem_legs_split hd
  simp

/-- A row of vertex rows is closed under the rotation. -/
theorem mem_row_of_sameCycle {code : MapCode} (hwell : code.WellFormed) {rows : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation rows) {row : List (Fin code.dartCount)} (hrow : row ∈ rows)
    {a b : Fin code.dartCount} (ha : a ∈ row) (hab : (code.rotationPermutation hwell).SameCycle a b) :
    b ∈ row := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, code.rotationPermutation_apply hwell, ← hr.follows row hrow _ ih]
    exact List.formPerm_apply_mem_of_mem ih

/-- **One step of the tree phase**: a vertex `w ∈ rem` joined to the blob by an edge `e` (its end
`(e, b)` at a vertex of the blob, its end `(e, !b)` at `w`) joins the blob. -/
theorem TreeInv.step (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {orow : V → List (E × Bool)} (horow : ∀ w d, d ∈ orow w ↔ hostOf G d = Sum.inr w)
    (hornd : ∀ w, (orow w).Nodup) (horlen : ∀ w, (orow w).length = G.degree (Sum.inr w))
    {code : MapCode} {S : Finset (Fin 2 ⊕ V)} {I : Finset E} {body : List (Slot V E C.h)} {rem : List V}
    (h : TreeInv C G orow code S I body rem) (e : E) (b : Bool) (w : V) (hw : w ∈ rem)
    (hin : hostOf G (e, b) ∈ S) (hout : hostOf G (e, !b) = Sum.inr w) :
    ∃ (code' : MapCode) (S' : Finset (Fin 2 ⊕ V)) (I' : Finset E) (body' : List (Slot V E C.h))
      (rem' : List V), rem'.length < rem.length ∧ TreeInv C G orow code' S' I' body' rem' := by
  obtain ⟨plane, hremnd, hS, hSl, hR, hT, hterm, lbl, hinj, hpair, hcov, hnI, brow, rest, hrows, hrot,
    hrest⟩ := h
  have hwS : Sum.inr w ∉ S := fun h' => (hS w).mp h' hw
  -- the edge is open
  have he : e ∉ I := fun heI => by
    obtain ⟨h1, h2⟩ := hR.2.1 e heI
    apply hwS
    rw [← hout]
    cases b <;> simp [hostOf, h1, h2]
  -- rows of the vertices outside the blob
  have hrestrow : ∀ r ∈ rest, ∃ w' ∈ rem, r.map lbl = orow w' := fun r hr' => by
    have : r.map lbl ∈ rem.map orow := hrest ▸ List.mem_map_of_mem hr'
    obtain ⟨w', hw', hw'e⟩ := List.mem_map.mp this
    exact ⟨w', hw', hw'e.symm⟩
  have hhost_rest : ∀ r ∈ rest, ∀ z ∈ r, hostOf G (lbl z) ∉ S := fun r hr' z hz => by
    obtain ⟨w', hw', hr'e⟩ := hrestrow r hr'
    have : lbl z ∈ orow w' := hr'e ▸ List.mem_map_of_mem hz
    rw [(horow w' _).mp this]
    exact fun h' => (hS w').mp h' hw'
  have hlegsS : ∀ d ∈ legs body, hostOf G d ∈ S := fun d hd =>
    Realized.host_mem C G hR (by simp [leg_mem_of_mem_legs hd])
  have hmemb : ∀ z, z ∈ brow ↔ lbl z ∈ legs body := fun z => by
    rw [hrot.perm.mem_iff, List.mem_map]
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨z', hz', hzz⟩ => hinj hzz ▸ hz'⟩
  -- the two darts of `e`
  obtain ⟨x, hx⟩ : ∃ x, lbl x = (e, b) := (hcov (e, b)).resolve_left he
  have hxb : x ∈ brow := by
    rcases List.mem_cons.mp ((List.mem_flatten.mp (hrows.covers x)).choose_spec.1) with hr' | hr'
    · have hm := (List.mem_flatten.mp (hrows.covers x)).choose_spec.2
      rwa [hr'] at hm
    · exfalso
      exact hhost_rest _ hr' x (List.mem_flatten.mp (hrows.covers x)).choose_spec.2 (hx ▸ hin)
  set y := code.pairing x with hy
  have hly : lbl y = (e, !b) := by rw [hy, hpair, hx]; rfl
  have hyb : y ∉ brow := fun hyb' => hwS (hout ▸ hly ▸ hlegsS _ ((hmemb y).mp hyb'))
  obtain ⟨rw, hrw, hyrw⟩ : ∃ rw ∈ rest, y ∈ rw := by
    obtain ⟨r, hr', hyr⟩ := List.mem_flatten.mp (hrows.covers y)
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact absurd hyr hyb
    · exact ⟨r, hr', hyr⟩
  obtain ⟨rest1, rest2, rfl⟩ := List.append_of_mem hrw
  rw [List.map_append, List.map_cons] at hrest
  obtain ⟨rem1, rem2', hremeq, hrem1, hrem2'⟩ := List.map_eq_append_iff.mp hrest.symm
  obtain ⟨w', rem2, rfl, hw'e, hrem2⟩ := List.map_eq_cons_iff.mp hrem2'
  have hww' : w' = w := by
    have hm' : lbl y ∈ orow w' := hw'e ▸ List.mem_map_of_mem hyrw
    have h1 := (horow w' _).mp hm'
    rw [hly] at h1
    exact Sum.inr_injective (h1.symm.trans hout)
  subst w'
  -- distinct vertices
  have hdist : ¬(code.rotationPermutation plane.1).SameCycle x (code.pairing x) := fun hc =>
    hyb (mem_row_of_sameCycle plane.1 hrows List.mem_cons_self hxb hc)
  -- rows in the shape of `contractEdge_vertexRows`
  have hrows1 : VertexRows code.rotation (brow :: rw :: (rest1 ++ rest2)) :=
    hrows.perm (List.perm_middle.cons brow)
  obtain ⟨left, hleft⟩ := VertexRows.rotate_to_first hxb
  obtain ⟨right, hright⟩ := VertexRows.rotate_to_first hyrw
  have hrows2 := (hrows1.rotate_head hleft).rotate_second hright
  obtain ⟨rows', hmap, hvr⟩ := contractEdge_vertexRows code plane.1 x hrows2
  -- the layout of the blob at the end `(e, b)`
  obtain ⟨B1, B2, hB⟩ := mem_legs_split (d := (e, b)) (hx ▸ (hmemb x).mp hxb)
  have hlegsB : legs body = legs B1 ++ (e, b) :: legs B2 := by
    rw [hB, legs_append]; rfl
  have hndb : brow.Nodup := (List.nodup_append.mp (by simpa only [List.flatten_cons] using hrows.nodup)).1
  have hndl : (legs body).Nodup := hrot.nodup_iff.mpr (hndb.map hinj)
  have hleftL : left.map lbl = legs B2 ++ legs B1 := by
    have hr1 : legs body ~r ((e, b) :: left.map lbl) := hrot.trans (by
      have := hleft.map lbl
      simpa [hx] using this)
    rw [hlegsB] at hr1
    exact rotated_split (by rw [← hlegsB]; exact hndl) hr1
  -- the star of `w`, cut at the end `(e, !b)`
  have hlyw : (e, !b) ∈ orow w := (horow w _).mpr hout
  obtain ⟨O1, O2, hO12⟩ := List.append_of_mem hlyw
  have hrightL : right.map lbl = O2 ++ O1 := by
    have hr2 : orow w ~r ((e, !b) :: right.map lbl) := by
      rw [hw'e]
      have := hright.map lbl
      simpa [hly] using this
    rw [hO12] at hr2
    exact rotated_split (by rw [← hO12]; exact hornd w) hr2
  set rd : Slot V E C.h := Slot.tag (fun ω => ω (Sum.inr w)) with hrd
  set items : List (Slot V E C.h) := (orow w).map Slot.leg ++ [rd] with hitemsdef
  have hitems : ∀ s ∈ items, StarItem C G (.inr w) s := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
      have hh := (horow w d).mp hd
      rcases d with ⟨e', _ | _⟩
      · exact Or.inr (Or.inl ⟨e', rfl, by simpa [hostOf] using hh⟩)
      · exact Or.inl ⟨e', rfl, by simpa [hostOf] using hh⟩
    · rw [List.mem_singleton.mp hs]
      exact Or.inr (Or.inr rfl)
  have hdeg : (items.map (Slot.centerExp C)).sum = G.degree (.inr w) := by
    rw [hitemsdef, List.map_append, List.sum_append, centerExp_sum_legs, horlen]
    simp [hrd, Slot.centerExp]
  have hstar := vertex_realized C G hO w items hitems hdeg
  set W1 : List (Slot V E C.h) := O1.map Slot.leg with hW1
  set W2 : List (Slot V E C.h) := O2.map Slot.leg ++ [rd] with hW2
  have hitems_eq : items = W1 ++ Slot.leg (e, !b) :: W2 := by
    rw [hitemsdef, hO12, hW1, hW2]; simp
  have hst1 : Realized C G {Sum.inr w} ∅ (Slot.leg (e, !b) :: W2 ++ W1) := by
    have := Realized.rotate C G hstar W1.length
    rwa [hitems_eq, List.rotate_append_length_eq] at this
  have hR1 : Realized C G S I (B2 ++ (Slot.term 0 :: Slot.term 1 :: B1 ++ [Slot.leg (e, b)])) := by
    have := Realized.rotate C G hR (Slot.term 0 :: Slot.term 1 :: B1 ++ [Slot.leg (e, b)]).length
    have e1 : Slot.term 0 :: Slot.term 1 :: body =
        (Slot.term 0 :: Slot.term 1 :: B1 ++ [Slot.leg (e, b)]) ++ B2 := by rw [hB]; simp
    rwa [e1, List.rotate_append_length_eq] at this
  have hJ := Realized.juxt C G hR1 hst1 (Finset.disjoint_singleton_right.mpr hwS)
  have e2 : B2 ++ (Slot.term 0 :: Slot.term 1 :: B1 ++ [Slot.leg (e, b)]) ++ (Slot.leg (e, !b) :: W2 ++ W1) =
      (B2 ++ Slot.term 0 :: Slot.term 1 :: B1) ++ [Slot.leg (e, b), Slot.leg (e, !b)] ++ (W2 ++ W1) := by
    simp
  rw [e2, Finset.union_empty] at hJ
  have hC := Realized.cap_adj C G hJ he
  have hR2 : Realized C G (S ∪ {Sum.inr w}) (insert e I)
      (Slot.term 0 :: Slot.term 1 :: (B1 ++ (W2 ++ W1) ++ B2)) := by
    have := Realized.rotate C G hC B2.length
    have e3 : B2 ++ Slot.term 0 :: Slot.term 1 :: B1 ++ (W2 ++ W1) =
        B2 ++ (Slot.term 0 :: Slot.term 1 :: (B1 ++ (W2 ++ W1))) := by simp
    rw [e3, List.rotate_append_length_eq] at this
    simpa using this
  -- the contracted map
  set embed := code.contractEdgeDart plane.1 x with hembed
  rcases rows' with _ | ⟨brow', rest'⟩
  · simp at hmap
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hb', hr'⟩ := hmap
  have hlegs' : legs (B1 ++ (W2 ++ W1) ++ B2) = legs B1 ++ (O2 ++ O1) ++ legs B2 := by
    rw [legs_append, legs_append, legs_append, hW1, hW2, legs_append, legs_map_leg, legs_map_leg]
    simp [hrd, legs, Slot.legOf]
  refine ⟨code.contractEdge plane.1 x, S ∪ {Sum.inr w}, insert e I, B1 ++ (W2 ++ W1) ++ B2, rem1 ++ rem2,
    by rw [hremeq]; simp, (code.contractEdge_isPlanar_iff plane.1 x hdist).mpr plane,
    (hremeq ▸ hremnd).sublist (by simp), ?_, fun i => Finset.mem_union_left _ (hSl i), hR2, ?_, ?_,
    lbl ∘ embed, hinj.comp embed.injective, ?_, ?_, ?_, brow', rest', hvr, ?_, ?_⟩
  · intro v
    have hndm := List.nodup_middle.mp (hremeq ▸ hremnd)
    by_cases hv : v = w
    · subst hv
      simp only [Finset.mem_union, Finset.mem_singleton, or_true, true_iff]
      exact (List.nodup_cons.mp hndm).1
    · have := hS v
      rw [hremeq] at this
      simp only [Finset.mem_union, Finset.mem_singleton, Sum.inr.injEq, hv, or_false]
      rw [this]
      simp [hv]
  · refine TagSep.union (hT.mono fun φ hφ => ?_) ?_
    · rw [hB] at hφ
      simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or] at hφ ⊢
      (first | (clear * -; tauto) | tauto)
    · intro ω ω' hω v hv
      rw [Finset.mem_singleton.mp hv]
      exact hω (fun ω => ω (Sum.inr w)) (by simp [hW2, hrd])
  · intro i hi
    simp only [List.mem_append, hW1, hW2, List.mem_map, List.mem_singleton, hrd, reduceCtorEq,
      and_false, exists_false, or_false] at hi
    rcases hi with hi | hi <;> exact hterm i (by rw [hB]; simp [hi])
  · intro d
    simp only [Function.comp_apply]
    rw [code.contractEdge_pairing plane.1 x d, hpair]
  · intro d
    rcases hcov d with hd | ⟨x0, hx0⟩
    · exact Or.inl (Finset.mem_insert_of_mem hd)
    · by_cases hde : d.1 = e
      · exact Or.inl (by rw [hde]; exact Finset.mem_insert_self e I)
      · right
        have hne1 : x0 ≠ x := fun h' => hde (by rw [← hx0, h', hx])
        have hne2 : x0 ≠ code.pairing x := fun h' => hde (by rw [← hx0, h', ← hy, hly])
        obtain ⟨x', hx'⟩ := (code.mem_range_contractEdgeDart plane.1 x x0).mpr ⟨hne1, hne2⟩
        exact ⟨x', by simp only [Function.comp_apply]; rw [hx', hx0]⟩
  · intro x'
    have hr := (code.mem_range_contractEdgeDart plane.1 x (embed x')).mp ⟨x', rfl⟩
    simp only [Function.comp_apply, Finset.mem_insert, not_or]
    refine ⟨fun hde => ?_, hnI _⟩
    rcases hlb : lbl (embed x') with ⟨e', b'⟩
    rw [hlb] at hde
    simp only at hde
    subst hde
    rcases Bool.eq_or_eq_not b' b with hbb | hbb
    · exact hr.1 (hinj (by rw [hlb, hx, hbb]))
    · exact hr.2 (hinj (by rw [hlb, ← hy, hly, hbb]))
  · rw [hlegs', ← List.map_map, hb', List.map_append, hleftL, hrightL]
    have := List.isRotated_append (l := legs B1 ++ (O2 ++ O1)) (l' := legs B2)
    simpa [List.append_assoc] using this
  · rw [List.map_append]
    have h1 : rest'.map (List.map (lbl ∘ embed)) = (rest1 ++ rest2).map (List.map lbl) := by
      rw [← hr']
      simp [List.map_map]
    rw [h1, List.map_append, ← hrem1, ← hrem2]



/-- A connected graph has an edge leaving every set of vertices that contains the terminals and
misses an inner vertex. -/
theorem exists_leaving_edge (hconn : SymPlGH.FiniteType.GraphConnected G) (S : Finset (Fin 2 ⊕ V))
    (hSl : ∀ i, Sum.inl i ∈ S) (w : V) (hw : Sum.inr w ∉ S) :
    ∃ (e : E) (b : Bool) (w' : V), Sum.inr w' ∉ S ∧ hostOf G (e, b) ∈ S ∧
      hostOf G (e, !b) = Sum.inr w' := by
  by_contra hno
  push Not at hno
  have hout : ∀ v, v ∉ S → ∃ w', v = Sum.inr w' := fun v hv => by
    rcases v with i | w'
    · exact absurd (hSl i) hv
    · exact ⟨w', rfl⟩
  have key : ∀ u v, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) u v →
      (u ∈ S ↔ v ∈ S) := by
    intro u v huv
    induction huv with
    | rel u v hst =>
      obtain ⟨e, rfl, rfl⟩ := hst
      constructor
      · intro hu
        by_contra hv
        obtain ⟨w', hw'⟩ := hout _ hv
        exact hno e true w' (hw' ▸ hv) (by simpa [hostOf] using hu) (by simpa [hostOf] using hw')
      · intro hv
        by_contra hu
        obtain ⟨w', hw'⟩ := hout _ hu
        exact hno e false w' (hw' ▸ hu) (by simpa [hostOf] using hv) (by simpa [hostOf] using hw')
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hw ((key _ _ (hconn (Sum.inl 0) (Sum.inr w))).mp (hSl 0))

/-- **The tree phase and the loops**: from any state of the growing blob, all vertices join it
and all edges are closed. -/
theorem TreeInv.run (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (hconn : SymPlGH.FiniteType.GraphConnected G)
    {orow : V → List (E × Bool)} (horow : ∀ w d, d ∈ orow w ↔ hostOf G d = Sum.inr w)
    (hornd : ∀ w, (orow w).Nodup) (horlen : ∀ w, (orow w).length = G.degree (Sum.inr w)) :
    ∀ (n : ℕ) (code : MapCode) (S : Finset (Fin 2 ⊕ V)) (I : Finset E) (body : List (Slot V E C.h))
      (rem : List V), rem.length = n → TreeInv C G orow code S I body rem →
      ∃ φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
        Realized C G Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) ∧
        TagSep (E := E) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro code S I body rem hlen h
  rcases rem with _ | ⟨w, rem⟩
  · exact TreeInv.finish C G hdiag hO h
  · have hwS : Sum.inr w ∉ S := fun h' => (h.2.2.1 w).mp h' List.mem_cons_self
    obtain ⟨e, b, w', hw'S, hin, hout⟩ := exists_leaving_edge G hconn S h.2.2.2.1 w hwS
    have hw' : w' ∈ w :: rem := by
      by_contra hn
      exact hw'S ((h.2.2.1 w').mpr hn)
    obtain ⟨code', S', I', body', rem', hlt, h'⟩ :=
      TreeInv.step C G hO horow hornd horlen h e b w' hw' hin hout
    exact ih _ (hlen ▸ hlt) code' S' I' body' rem' rfl h'


end SymPlGH.Hardness.Ordinary.Coupon
