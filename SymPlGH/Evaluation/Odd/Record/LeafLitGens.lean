module

public import SymPlGH.Evaluation.Odd.Record.LeafLitRows

/-!
# The generators of the odd palette as palette states (Section 44)

Section 44 (the generators are the identities and bends, the source, the conjugate field coupons at
the corresponding signed residues and all coordinate products on at most three legs on one shore; the table
is the adjoint of that effect, so a closed internal placement reads `f`, and a completed edge reads `H/√q`),
Lemma 15.6 (the cyclic palette: the coordinate products and their adjoints, the source
`U : V_(R,-1) → V_(L,1)`).

At a residue palette with a numbering `φ` of its colours by the literal colours of a cyclic datum `cc`, the generators
of the palette of the datum (`oddGens`) have palette states on the typed letters of their sorts (`OddGenState`):

* `zsorts_cup_letters`, …: the typed letters of the sorts of each generator;
* `oddGenState_cup`, `oddGenState_unit`, `oddGenState_prod`: the coordinate cups, the unit of `A_L` and the coordinate
  products on three legs of one shore, the copies of the palette;
* `oddGenState_edgeLR`, `oddGenState_edgeRL`, `oddGenState_edgeLRd`, `oddGenState_edgeRLd`: the edge on
  `V_{L,1} V_{R,1}` in both orders of the shores, and its conjugate on the dual charges: the source bent at its input,
  and its adjoint bent at its output, when the block of the palette reads the replicated edge of the datum;
* `oddGenState_of`: every generator has its palette state when the coupons have theirs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Branch
open scoped Kronecker

/-! ### The typed letters of the sorts of the generators -/

section Letters

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {N : ℕ} [NeZero N]
  {hL : R.leftOrder ∣ N} {hR : R.rightOrder ∣ N}

/-- The sort letter at a residue mod `N` is the charge current at that residue. -/
theorem oddSortLetter_mod (s : Bool) (u : ℕ) :
    oddSortLetter R N hL hR (s, ((u % N : ℕ) : ZMod N)) = (s, chargeCurrent R N hL hR s (u : ZMod N)) := by
  rw [ZMod.natCast_mod]
  rfl

/-- The sort letter at the negated residue mod `N` is the negated charge current. -/
theorem oddSortLetter_sub_mod (s : Bool) (u : ℕ) :
    oddSortLetter R N hL hR (s, (((N - u % N) % N : ℕ) : ZMod N)) =
      (s, -chargeCurrent R N hL hR s (u : ZMod N)) := by
  rw [cast_neg_mod, ← chargeCurrent_neg]
  rfl

/-- The left charge current at `1` has left component `1`. -/
theorem chargeCurrent_false_one : (chargeCurrent R N hL hR false 1).1 = 1 := by
  simp only [chargeCurrent, map_one]

/-- The right charge current at `1` has right component `1`. -/
theorem chargeCurrent_true_one : (chargeCurrent R N hL hR true 1).2 = 1 := by
  simp only [chargeCurrent, map_one]

/-- The left charge current at `0` is zero. -/
theorem chargeCurrent_false_zero : chargeCurrent R N hL hR false 0 = 0 := by
  simp only [chargeCurrent, map_zero]
  rfl

/-- The record letters of the sorts of a cup are the charge current at its grade and its negation. -/
theorem zsorts_cup_letters (s : Bool) (u : ℕ) :
    ((OGen.cup s u).zsorts N).map (oddSortLetter R N hL hR) =
      [(s, chargeCurrent R N hL hR s (u : ZMod N)), (s, -chargeCurrent R N hL hR s (u : ZMod N))] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil]
  rw [oddSortLetter_sub_mod, oddSortLetter_mod]

/-- The record letters of the sorts of the unit are the single left letter of charge zero. -/
theorem zsorts_unit_letters :
    (OGen.unit.zsorts N).map (oddSortLetter R N hL hR) = [(false, chargeCurrent R N hL hR false 0)] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, Nat.cast_zero]
  rfl

/-- The record letters of the sorts of a product are the negated charge currents of its two inputs followed by the
charge current of their sum. -/
theorem zsorts_prod_letters (s : Bool) (u u' : ℕ) :
    ((OGen.prod s u u').zsorts N).map (oddSortLetter R N hL hR) =
      [(s, -chargeCurrent R N hL hR s (u' : ZMod N)), (s, -chargeCurrent R N hL hR s (u : ZMod N)),
        (s, chargeCurrent R N hL hR s ((u + u' : ℕ) : ZMod N))] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil]
  rw [oddSortLetter_sub_mod, oddSortLetter_sub_mod, oddSortLetter_mod]

/-- The record letters of the sorts of the left-to-right edge are the left and right letters of charge one. -/
theorem zsorts_edgeLR_letters :
    (OGen.edgeLR.zsorts N).map (oddSortLetter R N hL hR) =
      [(false, chargeCurrent R N hL hR false 1), (true, chargeCurrent R N hL hR true 1)] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, oddSortLetter_mod, Nat.cast_one]

/-- The record letters of the sorts of the right-to-left edge are the right and left letters of charge one. -/
theorem zsorts_edgeRL_letters :
    (OGen.edgeRL.zsorts N).map (oddSortLetter R N hL hR) =
      [(true, chargeCurrent R N hL hR true 1), (false, chargeCurrent R N hL hR false 1)] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, oddSortLetter_mod, Nat.cast_one]

/-- The record letters of the sorts of the dual left-to-right edge are the right and left letters of charge minus one.
-/
theorem zsorts_edgeLRd_letters :
    (OGen.edgeLRd.zsorts N).map (oddSortLetter R N hL hR) =
      [(true, -chargeCurrent R N hL hR true 1), (false, -chargeCurrent R N hL hR false 1)] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, oddSortLetter_sub_mod, Nat.cast_one]

/-- The record letters of the sorts of the dual right-to-left edge are the left and right letters of charge minus one.
-/
theorem zsorts_edgeRLd_letters :
    (OGen.edgeRLd.zsorts N).map (oddSortLetter R N hL hR) =
      [(false, -chargeCurrent R N hL hR false 1), (true, -chargeCurrent R N hL hR true 1)] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil, oddSortLetter_sub_mod, Nat.cast_one]

end Letters

/-! ### The states of the generators -/

section Gens

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {cc : CycCode} [NeZero cc.2.2.1]
  {hL : R.leftOrder ∣ 2 ^ (cc.1 + 1)} {hR : R.rightOrder ∣ 2 ^ (cc.1 + 1)} (φ : litC cc ≃ Fin q)
  (T : ThetaData R emb)

include T in
/-- **The coordinate cup on `[V_{s,u}, V_{s,-u}]` is a palette state** with the replicated cup of the datum. -/
theorem oddGenState_cup (s : Bool) (u : ℕ) : OddGenState emb cc hL hR φ (OGen.cup s u) := by
  refine RowState.of_eq (zsorts_cup_letters s u).symm rfl ⟨cupStateMat (q := q), 1, one_ne_zero,
    isPaletteMap_cupStateMat T s _ rfl rfl, fun w => ?_⟩
  obtain ⟨a, b, ⟨⟩⟩ := w
  show (if a = b then (1 : ℂ) else 0) = 1 * ogState cc (repDeg cc) (OGen.cup s u) [φ.symm a, φ.symm b]
  rw [one_mul, ogState_cup]
  show _ = if φ.symm a = φ.symm b then 1 else 0
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right fun e => h (φ.symm.injective e)]

/-- **The unit of `A_L` is a palette state** with the replicated unit of the datum. -/
theorem oddGenState_unit : OddGenState emb cc hL hR φ OGen.unit := by
  refine RowState.of_eq zsorts_unit_letters.symm rfl ⟨unitStateMat' (q := q), 1, one_ne_zero,
    isPaletteMap_unitStateMat' false _ rfl (by rw [chargeCurrent_false_zero]; exact currentNeutral_zero false),
    fun w => ?_⟩
  obtain ⟨a, ⟨⟩⟩ := w
  show (1 : ℂ) = 1 * ogState cc (repDeg cc) OGen.unit [φ.symm a]
  rw [one_mul, ogState_unit]
  rfl

include T in
/-- **The coordinate product on three legs of one shore is a palette state** with the replicated product of the datum:
the copy on the three letters, whose currents sum to zero. -/
theorem oddGenState_prod (s : Bool) (u u' : ℕ) : OddGenState emb cc hL hR φ (OGen.prod s u u') := by
  refine RowState.of_eq (zsorts_prod_letters s u u').symm rfl ⟨copyStateMat _, 1, one_ne_zero,
    isPaletteMap_copyStateMat T s _ (by simp) ?_, fun w => ?_⟩
  · show -chargeCurrent R (2 ^ (cc.1 + 1)) hL hR s (u' : ZMod (2 ^ (cc.1 + 1))) +
        (-chargeCurrent R (2 ^ (cc.1 + 1)) hL hR s (u : ZMod (2 ^ (cc.1 + 1))) +
          (chargeCurrent R (2 ^ (cc.1 + 1)) hL hR s ((u + u' : ℕ) : ZMod (2 ^ (cc.1 + 1))) + 0)) = 0
    rw [Nat.cast_add, chargeCurrent_add]
    abel
  · obtain ⟨a, b, c, ⟨⟩⟩ := w
    rw [copyStateMat_apply, one_mul]
    show _ = ogState cc (repDeg cc) (OGen.prod s u u') [φ.symm a, φ.symm b, φ.symm c]
    rw [ogState_prod]
    show (∑ y : Fin q, if ∀ x ∈ [a, b, c], x = y then (1 : ℂ) else 0) =
      if φ.symm b = φ.symm c ∧ φ.symm a = φ.symm c then 1 else 0
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    by_cases h : b = c ∧ a = c
    · rw [ite_eq_left ⟨congrArg φ.symm h.1, congrArg φ.symm h.2⟩,
        Finset.sum_eq_single c (fun y _ hy => ite_eq_right fun h' => hy h'.2.2.symm) (by simp),
        ite_eq_left ⟨h.2, h.1, rfl⟩]
    · rw [ite_eq_right fun h' => h ⟨φ.symm.injective h'.1, φ.symm.injective h'.2⟩]
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h' => h ⟨h'.2.1.trans h'.2.2.symm, h'.1.trans h'.2.2.symm⟩

variable (hblock : ∀ a b, emb (P.block (φ a) (φ b)) = repEdge cc (repDeg cc) a b)

include T hblock in
/-- **The edge on `V_{L,1} V_{R,1}` is a palette state**: the source bent at its input, when the block of the palette
reads the replicated edge and the generator reads it (Section 44: a completed edge reads `H/√q`). -/
theorem oddGenState_edgeLR (hv : ∀ a b, ogState cc (repDeg cc) OGen.edgeLR [a, b] = repEdge cc (repDeg cc) a b) :
    OddGenState emb cc hL hR φ OGen.edgeLR := by
  refine RowState.of_eq zsorts_edgeLR_letters.symm rfl ⟨edgeStateLR (emb := emb) 1, 1, one_ne_zero,
    isPaletteMap_edgeStateLR T rfl rfl chargeCurrent_false_one chargeCurrent_true_one one_ne_zero, fun w => ?_⟩
  obtain ⟨a, b, ⟨⟩⟩ := w
  show 1 * emb (P.block a b) = 1 * ogState cc (repDeg cc) OGen.edgeLR [φ.symm a, φ.symm b]
  rw [hv, ← hblock, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include T hblock in
/-- **The edge on `V_{R,1} V_{L,1}` is a palette state**: the source bent at its input, the right letter first. -/
theorem oddGenState_edgeRL (hv : ∀ a b, ogState cc (repDeg cc) OGen.edgeRL [a, b] = repEdge cc (repDeg cc) b a) :
    OddGenState emb cc hL hR φ OGen.edgeRL := by
  refine RowState.of_eq zsorts_edgeRL_letters.symm rfl ⟨edgeStateRL (emb := emb) 1, 1, one_ne_zero,
    isPaletteMap_edgeStateRL T rfl rfl chargeCurrent_false_one chargeCurrent_true_one one_ne_zero, fun w => ?_⟩
  obtain ⟨b, a, ⟨⟩⟩ := w
  show 1 * emb (P.block a b) = 1 * ogState cc (repDeg cc) OGen.edgeRL [φ.symm b, φ.symm a]
  rw [hv, ← hblock, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include T hblock in
/-- **The conjugate edge on `V_{R,-1} V_{L,-1}` is a palette state**: the adjoint of the source bent at its output. -/
theorem oddGenState_edgeLRd (hv : ∀ a b, ogState cc (repDeg cc) OGen.edgeLRd [b, a] =
    star (repEdge cc (repDeg cc) a b)) : OddGenState emb cc hL hR φ OGen.edgeLRd := by
  refine RowState.of_eq zsorts_edgeLRd_letters.symm rfl ⟨edgeStateLRd (emb := emb) 1, 1, one_ne_zero,
    isPaletteMap_edgeStateLRd T rfl rfl chargeCurrent_false_one
      (by rw [Prod.snd_neg, chargeCurrent_true_one]) one_ne_zero, fun w => ?_⟩
  obtain ⟨b, a, ⟨⟩⟩ := w
  show 1 * star (emb (P.block a b)) = 1 * ogState cc (repDeg cc) OGen.edgeLRd [φ.symm b, φ.symm a]
  rw [hv, ← hblock, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include T hblock in
/-- **The conjugate edge on `V_{L,-1} V_{R,-1}` is a palette state**: the adjoint of the source bent at its output,
the left letter first. -/
theorem oddGenState_edgeRLd (hv : ∀ a b, ogState cc (repDeg cc) OGen.edgeRLd [a, b] =
    star (repEdge cc (repDeg cc) a b)) : OddGenState emb cc hL hR φ OGen.edgeRLd := by
  refine RowState.of_eq zsorts_edgeRLd_letters.symm rfl ⟨edgeStateRLd (emb := emb) 1, 1, one_ne_zero,
    isPaletteMap_edgeStateRLd T rfl rfl chargeCurrent_false_one
      (by rw [Prod.snd_neg, chargeCurrent_true_one]) one_ne_zero, fun w => ?_⟩
  obtain ⟨a, b, ⟨⟩⟩ := w
  show 1 * star (emb (P.block a b)) = 1 * ogState cc (repDeg cc) OGen.edgeRLd [φ.symm a, φ.symm b]
  rw [hv, ← hblock, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include T hblock in
/-- **Every generator of the palette has its palette state** when the coupons have theirs, the block reads the
replicated edge, and the edge generators read the edge and its conjugate (Section 44). -/
theorem oddGenState_of
    (hLR : ∀ a b, ogState cc (repDeg cc) OGen.edgeLR [a, b] = repEdge cc (repDeg cc) a b)
    (hRL : ∀ a b, ogState cc (repDeg cc) OGen.edgeRL [a, b] = repEdge cc (repDeg cc) b a)
    (hLRd : ∀ a b, ogState cc (repDeg cc) OGen.edgeLRd [b, a] = star (repEdge cc (repDeg cc) a b))
    (hRLd : ∀ a b, ogState cc (repDeg cc) OGen.edgeRLd [a, b] = star (repEdge cc (repDeg cc) a b))
    (hcoupon : ∀ s u f, OGen.coupon s u f ∈ oddGens cc → OddGenState emb cc hL hR φ (OGen.coupon s u f)) :
    ∀ g ∈ oddGens cc, OddGenState emb cc hL hR φ g
  | .cup s u, _ => oddGenState_cup φ T s u
  | .unit, _ => oddGenState_unit φ
  | .prod s u u', _ => oddGenState_prod φ T s u u'
  | .coupon s u f, hg => hcoupon s u f hg
  | .edgeLR, _ => oddGenState_edgeLR φ T hblock hLR
  | .edgeRL, _ => oddGenState_edgeRL φ T hblock hRL
  | .edgeLRd, _ => oddGenState_edgeLRd φ T hblock hLRd
  | .edgeRLd, _ => oddGenState_edgeRLd φ T hblock hRLd

end Gens

end SymPlGH.Evaluation.Odd.Record
