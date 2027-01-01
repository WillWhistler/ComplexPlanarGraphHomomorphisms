module

public import SymPlGH.Decision.Compile.Bal.OddPal.Code
public import SymPlGH.Decision.Compile.Bal.OddPal.Shore

/-!
# The drawn tables over the literal palette of a cyclic datum

See Sections 41 and 44. The literal palette of a cyclic datum
`cc = (t, g, n, cExp, rows, columns, unit)` (`oddPal`, `OddPal/Code`), on the replica of `d = 4` digits read
with the digit exponents `(1, 1, 1, 3)`, with `h = 2^{t+1}` and colours `Fin d → Fin n`, is read as literal
generators (`OddBase`): the replicated
primitive state of every generator, on the charge objects of its sorts (`OGen.zsorts`, the natural-number
charges of `OGen.sorts` cast to `ℤ/h`). Its slots are the literal columns of `oddPal` at any point where
`zetaN t` is `ζ` (`oddPalState_lit`).

* `zsorts_cup`, `zsorts_unit`, `zsorts_prod`, `zsorts_coupon`, `zsorts_edgeLR`, `zsorts_edgeLRd`,
  `zsorts_edgeRLd`: the sorts of the generators are `[s, s^∨]`, `[V_{L,0}]`, `[s^∨, r^∨, r s]`, `[t^∨]`,
  `[V_{L,1}, V_{R,1}]`, `[V_{R,-1}, V_{L,-1}]` and `[V_{L,-1}, V_{R,-1}]`.
* `OddLegal`: a coupon `u` is legal on the charge `t` of shore `s` when `u = f` for a listed pair `(j, f)`
  of shore `s` with `t ≡ j` modulo `g`; its state lies on `t^∨` (D.6.3: a field of residue `r` is a coupon
  on `V_{s,-u}` at `u ≡ r`).
* `odd_hWc`: the conjugate edge is the edge state of the palette on `V_{L,-1} V_{R,-1}`.
* `oddDrawn_lit` (Section 44: in the effect convention the conjugate edge and the conjugate fields are taken
  together, and the table is the adjoint of that effect): the two-mark table of every drawn graph with edges
  from the row shore to the column shore, whose ends carry the reversed charges `V_{L,-1}` and `V_{R,-1}`,
  terminals of charge `0`, legs of one shore at every vertex and at every vertex a conjugate weight that is a
  legal coupon on its merged charge, is a literal state on `V_{L,0} V_{L,0}` over the palette, with the edge
  `ζ^{cExp}` replicated.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile.Bal.OrdPal (instColNumRep)

/-! ### Charges -/

/-- The sorts of a generator as charge objects. -/
def OGen.zsorts (h : ℕ) (g : OGen) : List (OddSort h) := (g.sorts h).map fun p => (p.1, (p.2 : ZMod h))

/-- The sort list of an odd generator has its length. -/
theorem OGen.length_zsorts (h : ℕ) (g : OGen) : (g.zsorts h).length = g.len := by
  simp [OGen.zsorts, OGen.length_sorts]

variable {h : ℕ}

/-- Reducing a natural number modulo `h` does not change its class in `ZMod h`. -/
theorem cast_mod (u : ℕ) : ((u % h : ℕ) : ZMod h) = (u : ZMod h) := ZMod.natCast_mod u h

variable [NeZero h]

/-- The residue `(h - u mod h) mod h` is `-u` in `ZMod h`. -/
theorem cast_neg_mod (u : ℕ) : (((h - u % h) % h : ℕ) : ZMod h) = -(u : ZMod h) := by
  have hpos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hpos).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

/-- The class of `h - (u mod h)` in `ZMod h` is `-u`. -/
theorem cast_neg_sub (u : ℕ) : ((h - u % h : ℕ) : ZMod h) = -(u : ZMod h) := by
  rw [← ZMod.natCast_mod (h - u % h), cast_neg_mod]

/-- The sorts of a cup generator are its sort and the dual sort. -/
theorem zsorts_cup (s : OddSort h) : (OGen.cup s.1 s.2.val).zsorts h = [s, dlS s] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, cast_mod, cast_neg_sub,
    ZMod.natCast_zmod_val, dlS]

/-- The sorts of the unit generator are the empty sort. -/
theorem zsorts_unit : (OGen.unit).zsorts h = [eS] := by
  simp [OGen.zsorts, OGen.sorts, eS]

/-- The sorts of a product generator are the two dual sorts and the opposite product sort. -/
theorem zsorts_prod (r s : OddSort h) (hrs : r.1 = s.1) :
    (OGen.prod r.1 r.2.val s.2.val).zsorts h = [dlS s, dlS r, opS r s] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, cast_mod, cast_neg_sub,
    ZMod.natCast_zmod_val, dlS, opS, hrs, Nat.cast_add]

/-- The sorts of a coupon generator are the dual of its sort. -/
theorem zsorts_coupon (t : OddSort h) (f : Pat) : (OGen.coupon t.1 t.2.val f).zsorts h = [dlS t] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, cast_neg_mod, ZMod.natCast_zmod_val, dlS]

/-- The sorts of the right-left edge generator are `(false, -1)` and `(true, -1)`. -/
theorem zsorts_edgeRLd : (OGen.edgeRLd).zsorts h = [((false, -1) : OddSort h), (true, -1)] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, cast_neg_mod, Nat.cast_one]

/-! ### Membership in the generators -/

/-- The cup at every odd sort is an odd generator. -/
theorem cup_mem (cc : CycCode) (s : OddSort (2 ^ (cc.1 + 1))) : OGen.cup s.1 s.2.val ∈ oddGens cc := by
  have := s.2.val_lt
  cases s.1 <;> simp [oddGens, this]

/-- The unit is an odd generator. -/
theorem unit_mem (cc : CycCode) : OGen.unit ∈ oddGens cc := by
  simp [oddGens]

/-- The product at every shore and pair of residues is an odd generator. -/
theorem prod_mem (cc : CycCode) (b : Bool) (u u' : ZMod (2 ^ (cc.1 + 1))) :
    OGen.prod b u.val u'.val ∈ oddGens cc := by
  have := u.val_lt; have := u'.val_lt
  cases b <;> simp [oddGens, *]

/-- Every pair of a shore gives a coupon at each residue matching its class. -/
theorem mem_shoreCoupons {s : Bool} {g h : ℕ} {L : List (ℕ × Pat)} {p : ℕ × Pat} (hp : p ∈ L) {u : ℕ}
    (hu : u < h) (hj : u % g = p.1 % g) : OGen.coupon s u p.2 ∈ shoreCoupons s g h L := by
  simp only [shoreCoupons, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨p, hp, u, ⟨hu, hj⟩, rfl⟩

/-- Every coupon at a sort whose residue matches a listed moment pair is an odd generator. -/
theorem coupon_mem (cc : CycCode) (t : OddSort (2 ^ (cc.1 + 1))) (p : ℕ × Pat)
    (hp : p ∈ (if t.1 then cc.2.2.2.2.2.1 else cc.2.2.2.2.1)) (hj : t.2.val % cc.2.1 = p.1 % cc.2.1) :
    OGen.coupon t.1 t.2.val p.2 ∈ oddGens cc := by
  have hl := t.2.val_lt
  unfold oddGens
  cases ht : t.1 <;> simp only [ht, Bool.false_eq_true, ite_false, ite_true] at hp
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_shoreCoupons hp hl hj)))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_shoreCoupons hp hl hj))

/-- The right-left edge generator is an odd generator. -/
theorem edgeRLd_mem (cc : CycCode) : OGen.edgeRLd ∈ oddGens cc := by simp [oddGens]

/-! ### The literal generators -/

variable {κ Λ : Type} {nL : Λ ⊕ κ → ℕ}

/-- **The literal generators of the palette of a cyclic datum**: the replicated primitive state of every
generator on the charge objects of its sorts. -/
def OddBase (cc : CycCode) [NeZero cc.2.2.1] (lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ) :
    Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop :=
  fun X Y t => X = .empty ∧ ∃ g ∈ oddGens cc, Y = wT lt (g.zsorts (2 ^ (cc.1 + 1))) ∧
    t = flat (C := Fin (repDeg cc) → Fin cc.2.2.1) g.len 0 fun ys _ => ogState cc (repDeg cc) g ys

/-- **A legal coupon** on the charge `t` (D.6.3): `u = f` for a listed pair `(j, f)` of the shore of `t` with
`t ≡ j` mod `g`, the replicated field `f`; the coupon is the state `f` on `t^∨`. -/
def OddLegal (cc : CycCode) (t : OddSort (2 ^ (cc.1 + 1))) (u : (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ) :
    Prop :=
  ∃ p ∈ (if t.1 then cc.2.2.2.2.2.1 else cc.2.2.2.2.1), t.2.val % cc.2.1 = p.1 % cc.2.1 ∧
    u = repPat cc (repDeg cc) p.2

variable (cc : CycCode) [hn : NeZero cc.2.2.1] {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
  (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))

include hn

include hlt in
/-- Every generator of the palette is a literal state over `OddBase`. -/
theorem gen_litF {g : OGen} (hg : g ∈ oddGens cc) :
    LitF nL (OddBase cc lt) .empty (wT lt (g.zsorts (2 ^ (cc.1 + 1)))) 0 g.len
      fun ys _ => ogState cc (repDeg cc) g ys :=
  ⟨(pow_zero _).symm, by rw [wsize_wT hlt, OGen.length_zsorts],
    LitGen.base ⟨rfl, g, hg, rfl, rfl⟩⟩

include hlt in
/-- The cup of a sort is a literal table with constant weight one. -/
theorem odd_hcup (s : OddSort (2 ^ (cc.1 + 1))) :
    LitF nL (OddBase cc lt) .empty (wT lt [s, dlS s]) 0 2
      fun y _ => pairD (fun _ : Fin (repDeg cc) → Fin cc.2.2.1 => (1 : ℂ)) y := by
  have H := gen_litF cc hlt (cup_mem cc s)
  rw [zsorts_cup] at H
  refine H.congr fun y _ hy _ => ?_
  match y, hy with
  | [a, b], _ => exact ogState_cup cc _ _ _ a b

include hlt in
/-- The unit is a literal table with constant weight one. -/
theorem odd_hη :
    LitF nL (OddBase cc lt) .empty (wT lt [eS]) 0 1
      fun y _ => single (fun _ : Fin (repDeg cc) → Fin cc.2.2.1 => (1 : ℂ)) y := by
  have H := gen_litF cc hlt (unit_mem cc)
  rw [zsorts_unit] at H
  refine H.congr fun y _ hy _ => ?_
  match y, hy with
  | [a], _ => exact ogState_unit cc _ a

include hlt in
/-- The product of two sorts of the same shore is a literal table with constant weight one. -/
theorem odd_hμ (r s : OddSort (2 ^ (cc.1 + 1))) (hrs : r.1 = s.1) :
    LitF nL (OddBase cc lt) .empty (wT lt [dlS s, dlS r, opS r s]) 0 3
      fun y _ => prodT (fun _ : Fin (repDeg cc) → Fin cc.2.2.1 => (1 : ℂ)) (y.drop 2) (y.take 2).reverse := by
  have H := gen_litF cc hlt (prod_mem cc r.1 r.2 s.2)
  rw [zsorts_prod r s hrs] at H
  refine H.congr fun y _ hy _ => ?_
  match y, hy with
  | [a, b, c], _ => exact ogState_prod cc _ _ _ _ a b c

include hlt in
/-- A legal field on a sort is a literal table. -/
theorem odd_hfield (t : OddSort (2 ^ (cc.1 + 1))) (u : (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ)
    (hu : OddLegal cc t u) :
    LitF nL (OddBase cc lt) .empty (wT lt [dlS t]) 0 1 fun y _ => single u y := by
  obtain ⟨p, hp, hj, rfl⟩ := hu
  have H := gen_litF cc hlt (coupon_mem cc t p hp hj)
  rw [zsorts_coupon] at H
  refine H.congr fun y _ hy _ => ?_
  match y, hy with
  | [a], _ => exact ogState_coupon cc _ _ _ _ a

include hlt in
/-- **The conjugate replicated edge is the edge state of the palette on `V_{L,-1} V_{R,-1}`** (Section 44; in the
effect convention the conjugate edge is taken, and conjugation reverses every charge): the state of the edge on the
dual charges. -/
theorem odd_hWc :
    (Matrix.of (repEdge cc (repDeg cc))).map star ∈
      edgeWs nL (OddBase cc lt) lt ((false, -1) : OddSort (2 ^ (cc.1 + 1))) (true, -1) := by
  have H := gen_litF cc hlt (edgeRLd_mem cc)
  rw [zsorts_edgeRLd] at H
  refine H.congr fun y _ hy _ => ?_
  match y, hy with
  | [a, b], _ => rw [ogState_edgeRLd]; rfl

include hlt in
/-- **The drawn two-mark tables over the literal palette** (Section 44 and Lemma 41.2): the table is the
adjoint of the effect of the conjugate data, the conjugate edge and the conjugate fields being taken
together. For a drawn graph whose edges run from the row shore to
the column shore with ends of the reversed charges `V_{L,-1}` and `V_{R,-1}`, with terminals of charge
`V_{L,0}`, legs of one shore at every vertex and at every vertex a conjugate weight that is a legal coupon on
the merged charge of its legs, the two-mark table with the replicated edge `ζ^{cExp}` is a literal state on
`V_{L,0} V_{L,0}` over the palette. -/
theorem oddDrawn_lit {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0) (Dr : SymPlGH.OrderedBoundaryDrawing Gr)
    (wt : V → (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ) (srt : Port E0 → OddSort (2 ^ (cc.1 + 1)))
    (hA : ∀ i b, srt (.inr i, b) = eS)
    (hsrc : ∀ e, srt (.inl e, true) = (false, -1)) (hdst : ∀ e, srt (.inl e, false) = (true, -1))
    (hAdm : ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup →
      (∀ p, p ∈ w ↔ portAt Gr p = some u) →
        (∃ b, ∀ s ∈ psorts srt w, s.1 = b) ∧
          OddLegal cc (foldS opS eS (psorts srt w)) (markWeight (fun v c => star (wt v c)) u)) :
    LitF nL (OddBase cc lt) .empty (wT lt [eS, eS]) 0 2
      fun y _ => twoMarkTab Gr (Matrix.of (repEdge cc (repDeg cc))) wt y :=
  oddTwoMark_state_shore hlt (odd_hcup cc hlt) (odd_hη cc hlt) (odd_hμ cc hlt) (OddLegal cc)
    (odd_hfield cc hlt) Gr Dr _ wt srt hA (fun e => by rw [hsrc, hdst]; exact odd_hWc cc hlt) hAdm

end SymPlGH.Decision.Compile.Bal.OddPal
