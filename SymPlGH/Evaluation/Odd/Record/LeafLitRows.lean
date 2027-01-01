module

public import SymPlGH.Evaluation.Odd.Typed.OddLeafStates
public import SymPlGH.Decision.Compile.Bal.OddCol.LeafLitFlat

/-!
# The leaf rows of the odd column form as palette states (Section 44)

Theorem 43.4 (the primitive states are the empty state and `σ_p = (1 ⊗ ι_Y p ι_X^*) cup :
1 → ω(X)^∨ ω(Y)` for each primitive `p : X → Y`, the identities on the individual letters being among the
primitives), Section 44 (the encodings `ι_{L,u} e_x = e_x^{⊗k}`, `ι_{R,u} e_y = (U e_y)^{⊗k}` into the
carrier `V`, which are cyclic isometries by the charge rule).

At a residue palette with a numbering `φ` of its colours by the literal colours of a cyclic datum `cc`, and a map `U`
of `V_{R,-1}` into `V` reading the right-shore unitary of the datum (`U (φ y) (φ z) = rightU cc y z`):

* `sum_lstWord_lsum`: a sum over the coordinates of a typed list word is the sum over the colour lists of its length;
* `encProd_eq_sortIotaFn`, `oddRowsR_eq_sortRows`: the typed encodings read the literal encodings of the sorts;
* `sortK_charge`: **the charge rule** `k ≡ u` on the left shore, `-k ≡ u` on the right shore, for the powers `sortK`;
* `encRowFn`, `adjRowFn`: the literal functions of the encoded state of a generator and of its bent adjoint;
* `RowState`: a palette state on a typed list word whose entries are a nonzero multiple of a literal function at the
  numbered colours; `OddGenState`: the palette state of a generator, a nonzero multiple of its replicated primitive
  state;
* `encodedRowState`, `adjointRowState`, `identityRowState`, `empty_row_state`: the encoded palette state `ι_Y p`, its
  mirror (the bent encoded adjoint), the encoded identity of a sort bent by the nested cup, and the empty state;
* `exists_leafRowState`: **every leaf row is a palette state** on the typed word of its carrier word, a nonzero
  multiple of its literal function, when every generator has its state.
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

/-! ### The charge rule of the powers of the sorts -/

/-- **The charge rule** (Section 44): the power `k` of a sort `(s, u)` satisfies `k ≡ u` on the left shore and `-k ≡ u`
on the right shore. -/
theorem sortK_charge (cc : CycCode) (x : OddSort (2 ^ (cc.1 + 1))) :
    (if x.1 then -((sortK cc x : ℕ) : ZMod (2 ^ (cc.1 + 1))) else ((sortK cc x : ℕ) : ZMod (2 ^ (cc.1 + 1)))) =
      x.2 := by
  obtain ⟨s, u⟩ := x
  have hh : 0 < 2 ^ (cc.1 + 1) := pow_pos two_pos _
  have hu : u.val < 2 ^ (cc.1 + 1) := ZMod.val_lt u
  have hcast : ((u.val : ℕ) : ZMod (2 ^ (cc.1 + 1))) = u := ZMod.natCast_zmod_val u
  cases s
  · show ((sortKi (2 ^ (cc.1 + 1)) (0 + u.val) : ℕ) : ZMod (2 ^ (cc.1 + 1))) = u
    rw [Nat.zero_add]
    unfold sortKi
    rw [ite_eq_left hu]
    by_cases h0 : u.val = 0
    · rw [ite_eq_left h0, ZMod.natCast_self]
      exact ((ZMod.val_eq_zero u).mp h0).symm
    · rw [ite_eq_right h0, hcast]
  · show -((sortKi (2 ^ (cc.1 + 1)) (2 ^ (cc.1 + 1) + u.val) : ℕ) : ZMod (2 ^ (cc.1 + 1))) = u
    unfold sortKi
    rw [ite_eq_right (by omega)]
    by_cases h0 : u.val = 0
    · rw [ite_eq_left (by omega), ZMod.natCast_self, neg_zero]
      exact ((ZMod.val_eq_zero u).mp h0).symm
    · rw [ite_eq_right (by omega), show 2 * 2 ^ (cc.1 + 1) - (2 ^ (cc.1 + 1) + u.val) = 2 ^ (cc.1 + 1) - u.val by
        omega, Nat.cast_sub hu.le, ZMod.natCast_self, zero_sub, neg_neg, hcast]

/-! ### Sums over the coordinates of typed list words -/

section Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  (cc : CycCode) [NeZero cc.2.2.1] (φ : litC cc ≃ Fin q)

/-- **A sum over the coordinates of a typed list word is the sum over the colour lists of its length**, read through
the numbering of the colours. -/
theorem sum_lstWord_lsum : ∀ (l : List (Letter R)) (G : List (litC cc) → ℂ),
    ∑ z : Index (fun _ : Letter R => q) (lstWord l), G ((lstColours l z).map φ.symm) =
      lsum (C := litC cc) l.length G
  | [], G => by
    change ∑ z : Unit, G ((lstColours ([] : List (Letter R)) z).map φ.symm) = lsum (C := litC cc) 0 G
    rw [Fintype.sum_unique, lsum_zero]
    rfl
  | a :: l, G => by
    rw [sum_lstWord_cons a l, List.length_cons, lsum_succ, ← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_lstWord_lsum l fun t => G (c :: t)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [lstColours_cons, List.map_cons, Equiv.symm_apply_apply]

/-! ### The typed encodings read the literal encodings -/

variable (U : Matrix (Fin q) (Fin q) ℂ) (hUφ : ∀ y z, U (φ y) (φ z) = rightU cc y z)
include hUφ

/-- The entry of the encoded row is the entry of the right-shore unitary on the right shore and of the identity on the
left shore, read through the colour equivalence. -/
theorem encEntry_eq (s : Bool) (c y : Fin q) :
    (if s then U c y else if c = y then (1 : ℂ) else 0) =
      (if s then rightU cc else fun y z => if y = z then 1 else 0) (φ.symm c) (φ.symm y) := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : c = y
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun e => h (φ.symm.injective e)]
  · simp only [↓reduceIte]
    rw [← hUφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The typed encoding of a sort reads its literal encoding** at the numbered colours. -/
theorem encProd_eq_sortIotaFn (x : OddSort (2 ^ (cc.1 + 1))) (cs : List (Fin q)) (y : Fin q) :
    (cs.map fun c => if x.1 then U c y else if c = y then (1 : ℂ) else 0).prod =
      sortIotaFn cc x (cs.map φ.symm) [φ.symm y] := by
  rw [sortIotaFn, List.map_map, List.headD_cons]
  congr 1
  exact List.map_congr_left fun c _ => encEntry_eq cc φ U hUφ x.1 c y

/-- **The typed tensor encoding of a list of sorts reads its literal encoding** `sortRows`. -/
theorem oddRowsR_eq_sortRows : ∀ (zs : List (OddSort (2 ^ (cc.1 + 1)))) (z w : List (Fin q)),
    w.length = zs.length →
      oddRowsR U (sortK cc) zs z w = sortRows cc zs (z.map φ.symm) (w.map φ.symm)
  | [], z, w, hw => by
    rw [List.eq_nil_of_length_eq_zero hw]
    show (if z = [] then (1 : ℂ) else 0) = if z.map φ.symm = [] then 1 else 0
    by_cases h : z = []
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; rfl)]
    · rw [ite_eq_right h, ite_eq_right fun e => h (List.map_eq_nil_iff.mp e)]
  | _ :: _, _, [], hw => absurd hw (by simp)
  | x :: zs, z, c :: w, hw => by
    show ((z.take (sortK cc x)).map fun y => if x.1 then U y c else if y = c then 1 else 0).prod *
        oddRowsR U (sortK cc) zs (z.drop (sortK cc x)) w =
      sortIotaFn cc x ((z.map φ.symm).take (sortK cc x)) [φ.symm c] *
        sortRows cc zs ((z.map φ.symm).drop (sortK cc x)) (w.map φ.symm)
    rw [encProd_eq_sortIotaFn cc φ U hUφ, oddRowsR_eq_sortRows zs (z.drop (sortK cc x)) w (by simpa using hw),
      List.map_take, List.map_drop]

end Generic

/-! ### The literal functions of the encoded leaf rows -/

section Literal

variable (cc : CycCode) [NeZero cc.2.2.1]

/-- The literal function of the encoded state of a generator (Theorem 43.4, `ι_Y p`): its replicated
primitive state after
the tensor encoding of its sorts. -/
def encRowFn (g : OGen) (z : List (litC cc)) : ℂ :=
  lsum (C := litC cc) g.len fun y => sortRows cc (g.zsorts (2 ^ (cc.1 + 1))) z y * ogState cc (repDeg cc) g y

/-- The literal function of the bent encoded adjoint of a generator. -/
def adjRowFn (g : OGen) (z : List (litC cc)) : ℂ :=
  lsum (C := litC cc) g.len fun y =>
    star (ogState cc (repDeg cc) g y) * star (sortRows cc (g.zsorts (2 ^ (cc.1 + 1))) z.reverse y)

/-- The bent encoded adjoint is the conjugate of the encoded state at the reversed colours. -/
theorem adjRowFn_eq (g : OGen) (z : List (litC cc)) : adjRowFn cc g z = star (encRowFn cc g z.reverse) := by
  simp only [adjRowFn, encRowFn, lsum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- The leaf row of a generator is its encoded row. -/
theorem leafRowFn_inl (k : Fin (oddGens cc).length) :
    leafRowFn cc (some (.inl k)) = encRowFn cc (oddGens cc)[k] := rfl

/-- The leaf row of the adjoint of a generator is its adjoint row. -/
theorem leafRowFn_inr_inl (k : Fin (oddGens cc).length) :
    leafRowFn cc (some (.inr (.inl k))) = adjRowFn cc (oddGens cc)[k] := rfl

end Literal

/-! ### Palette states of literal functions -/

section States

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (emb : P.field.K →+* ℂ) {cc : CycCode}
  (φ : litC cc ≃ Fin q)

/-- **A palette state of a literal function** on a typed list word: a palette state whose entries are a nonzero
multiple of the function at the colours numbered by `φ`. -/
def RowState (L : List (Letter R)) (F : List (litC cc) → ℂ) : Prop :=
  ∃ (M : Matrix (Index (fun _ : Letter R => q) (lstWord L)) Unit ℂ) (κ : ℂ), κ ≠ 0 ∧
    IsPaletteMap emb (X := .empty) (Y := lstWord L) M ∧ ∀ w, M w () = κ * F ((lstColours L w).map φ.symm)

variable {emb φ}

/-- A palette state of a function on the word of a list is one of an equal function on the word of an equal list. -/
theorem RowState.of_eq {L₀ L₁ : List (Letter R)} (h : L₀ = L₁) {F₀ F₁ : List (litC cc) → ℂ} (hF : F₀ = F₁)
    (H : RowState emb φ L₀ F₀) : RowState emb φ L₁ F₁ := by
  subst h hF
  exact H

end States

/-! ### The states of the generators and the leaf rows -/

section Rows

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (emb : P.field.K →+* ℂ)
  (cc : CycCode) [NeZero cc.2.2.1]
  (hL : R.leftOrder ∣ 2 ^ (cc.1 + 1)) (hR : R.rightOrder ∣ 2 ^ (cc.1 + 1)) (φ : litC cc ≃ Fin q)

/-- **A palette state of a generator** on the typed letters of its sorts: a nonzero multiple of its replicated
primitive state read through the numbering of the colours. -/
def OddGenState (g : OGen) : Prop :=
  RowState emb φ ((g.zsorts (2 ^ (cc.1 + 1))).map (oddSortLetter R (2 ^ (cc.1 + 1)) hL hR))
    (ogState cc (repDeg cc) g)

variable {emb cc hL hR}

/-- The letters of the carrier words of the leaf rows: `V` for the letter `W`, its dual for `Wᵛ`. -/
def oddRecLetter (b : Bool) : Letter R :=
  if b then lstDual (oddV R (2 ^ (cc.1 + 1)) hL hR) else oddV R (2 ^ (cc.1 + 1)) hL hR

/-- Flat-mapping a list by repetitions of a fixed `b` repeats `b` as often as the sum of the multiplicities. -/
theorem flatMap_replicate_const {α β : Type} (k : α → ℕ) (b : β) :
    ∀ zs : List α, zs.flatMap (fun x => List.replicate (k x) b) = List.replicate (zs.map k).sum b
  | [] => rfl
  | x :: zs => by
    rw [List.flatMap_cons, flatMap_replicate_const k b zs, List.map_cons, List.sum_cons, List.replicate_add]

/-- The carrier of a list of odd sorts is the letter `V` repeated as often as the sorts require. -/
theorem oddCarrier_eq (zs : List (OddSort (2 ^ (cc.1 + 1)))) :
    oddSortsCarrier (R := R) (hL := hL) (hR := hR) (sortK cc) zs =
      List.replicate (sortsK cc zs) (oddV R (2 ^ (cc.1 + 1)) hL hR) :=
  flatMap_replicate_const (sortK cc) _ zs

/-- The reversed dual of a repetition of a letter is the repetition of its dual. -/
theorem lstDualRev_replicate (k : ℕ) (a : Letter R) :
    lstDualRev (List.replicate k a) = List.replicate k (lstDual a) := by
  rw [lstDualRev, List.map_replicate, List.reverse_replicate]

/-- The empty leaf has no letters. -/
theorem leafLetters_none : (leafWordD cc none).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) = [] := rfl

/-- The letters of the leaf of a generator are the carrier of its sorts. -/
theorem leafLetters_inl (k : Fin (oddGens cc).length) :
    (leafWordD cc (some (.inl k))).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) =
      oddSortsCarrier (R := R) (hL := hL) (hR := hR) (sortK cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) := by
  show (List.replicate (nK cc (palWord cc k)) false).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) = _
  rw [List.map_replicate, oddCarrier_eq, nK_palWord_sortsK]
  rfl

/-- The letters of the leaf of the adjoint of a generator are the reversed dual of the carrier of its sorts. -/
theorem leafLetters_inr_inl (k : Fin (oddGens cc).length) :
    (leafWordD cc (some (.inr (.inl k)))).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) =
      lstDualRev (oddSortsCarrier (R := R) (hL := hL) (hR := hR) (sortK cc)
        ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))) := by
  show (List.replicate (nK cc (palWord cc k)) true).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) = _
  rw [List.map_replicate, oddCarrier_eq, lstDualRev_replicate, nK_palWord_sortsK]
  rfl

/-- The letters of the leaf of a sort are the reversed dual of its carrier followed by its carrier. -/
theorem leafLetters_inr_inr (x : OddSort (2 ^ (cc.1 + 1))) :
    (leafWordD cc (some (.inr (.inr x)))).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) =
      lstDualRev (List.replicate (sortK cc x) (oddV R (2 ^ (cc.1 + 1)) hL hR)) ++
        List.replicate (sortK cc x) (oddV R (2 ^ (cc.1 + 1)) hL hR) := by
  show (List.replicate (sortK cc x) true ++ List.replicate (sortK cc x) false).map
    (oddRecLetter (cc := cc) (hL := hL) (hR := hR)) = _
  rw [List.map_append, List.map_replicate, List.map_replicate, lstDualRev_replicate]
  rfl

/-- **The empty state is a palette state** with the literal function of the empty leaf row. -/
theorem empty_row_state : RowState emb φ ([] : List (Letter R)) (leafRowFn cc none) := by
  refine ⟨_, 1, one_ne_zero, isPaletteMap_one (emb := emb) (.empty : Word (Letter R)), fun w => ?_⟩
  obtain ⟨⟩ := w
  refine (Matrix.one_apply_eq ()).trans ?_
  show (1 : ℂ) = 1 * (if ([] : List (litC cc)) = [] then 1 else 0)
  rw [ite_eq_left rfl, one_mul]

variable (T : ThetaData R emb) (U : Matrix (Fin q) (Fin q) ℂ)
  (hU : IsPaletteMap emb (X := .letter (oddRm R (2 ^ (cc.1 + 1)) hL hR))
    (Y := .letter (oddV R (2 ^ (cc.1 + 1)) hL hR)) U)
  (hUφ : ∀ y z, U (φ y) (φ z) = rightU cc y z)

include T hU hUφ in
/-- **The encoded palette state of a generator is a palette state** (Theorem 43.4, `ι_Y p`): the tensor encoding of its
sorts after the state of the generator. -/
theorem encodedRowState (g : OGen) (hg : OddGenState emb cc hL hR φ g) :
    RowState emb φ (oddSortsCarrier (R := R) (hL := hL) (hR := hR) (sortK cc) (g.zsorts (2 ^ (cc.1 + 1))))
      (encRowFn cc g) := by
  obtain ⟨S, κ, hκ, hS, hSv⟩ := hg
  refine ⟨oddWordEnc U (sortK cc) (g.zsorts (2 ^ (cc.1 + 1))) * S, κ, hκ,
    hS.comp (isPaletteMap_oddWordEnc T hU (sortK cc) (sortK_charge cc) _), fun z => ?_⟩
  rw [Matrix.mul_apply]
  have e : ∀ w : Index (fun _ : Letter R => q)
      (lstWord ((g.zsorts (2 ^ (cc.1 + 1))).map (oddSortLetter R (2 ^ (cc.1 + 1)) hL hR))),
      oddWordEnc U (sortK cc) (g.zsorts (2 ^ (cc.1 + 1))) z w * S w () =
        κ * (sortRows cc (g.zsorts (2 ^ (cc.1 + 1))) ((lstColours _ z).map φ.symm)
          ((lstColours _ w).map φ.symm) * ogState cc (repDeg cc) g ((lstColours _ w).map φ.symm)) := by
    intro w
    rw [oddWordEnc_apply, hSv, oddRowsR_eq_sortRows cc φ U hUφ _ _ _ (by rw [length_lstColours, List.length_map])]
    ring
  rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.mul_sum,
    sum_lstWord_lsum cc φ _ (fun t => sortRows cc (g.zsorts (2 ^ (cc.1 + 1)))
      ((lstColours _ z).map φ.symm) t * ogState cc (repDeg cc) g t)]
  rw [List.length_map, OGen.length_zsorts]
  rfl

include T hU hUφ in
/-- **The bent encoded adjoint of a generator is a palette state** (Theorem 43.4; an adjoint
that can be a primitive is included): the mirror of the encoded palette state. -/
theorem adjointRowState (g : OGen) (hg : OddGenState emb cc hL hR φ g) :
    RowState emb φ (lstDualRev (oddSortsCarrier (R := R) (hL := hL) (hR := hR) (sortK cc)
      (g.zsorts (2 ^ (cc.1 + 1))))) (adjRowFn cc g) := by
  obtain ⟨M₀, κ, hκ, hM₀, hv⟩ := encodedRowState φ T U hU hUφ g hg
  refine ⟨lstMirror _ M₀, star κ, star_ne_zero.mpr hκ, isPaletteMap_lstMirror T hM₀, fun w => ?_⟩
  refine (lstMirror_apply _ M₀ (fun c => κ * encRowFn cc g (c.map φ.symm)) hv w).trans ?_
  show star (κ * encRowFn cc g ((lstColours _ w).reverse.map φ.symm)) = _
  rw [star_mul', adjRowFn_eq, List.map_reverse]

include T hU hUφ in
/-- **The bent encoded identity of a sort is a palette state** (Theorem 43.4, the identities of the
letters): the encoding
followed by its adjoint, bent by the nested cup of the carrier word. -/
theorem identityRowState (x : OddSort (2 ^ (cc.1 + 1))) :
    RowState emb φ (lstDualRev (List.replicate (sortK cc x) (oddV R (2 ^ (cc.1 + 1)) hL hR)) ++
      List.replicate (sortK cc x) (oddV R (2 ^ (cc.1 + 1)) hL hR)) (leafRowFn cc (some (.inr (.inr x)))) := by
  set Lk := List.replicate (sortK cc x) (oddV R (2 ^ (cc.1 + 1)) hL hR) with hLk
  set E := oddSortEnc U x.1 (sortK cc x) with hE
  have hEp : IsPaletteMap emb (X := .letter (oddSortLetter R (2 ^ (cc.1 + 1)) hL hR x)) (Y := lstWord Lk) E :=
    isPaletteMap_oddSortEnc T hU x (sortK cc x) (sortK_charge cc x)
  have hEE : IsPaletteMap emb (X := lstWord Lk) (Y := lstWord Lk) (E * Eᴴ) := hEp.adjoint.comp hEp
  refine ⟨ofEquiv (lstAppend (lstDualRev Lk) Lk).symm *
      (((1 : Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev Lk)))
        (Index (fun _ : Letter R => q) (lstWord (lstDualRev Lk))) ℂ) ⊗ₖ (E * Eᴴ)) * lstNestCup Lk), 1, one_ne_zero,
    (((isPaletteMap_lstNestCup T Lk).comp ((isPaletteMap_one (emb := emb) (lstWord (lstDualRev Lk))).tensor hEE)).comp
      (isPaletteMap_lstAppend_symm (lstDualRev Lk) Lk)), fun z => ?_⟩
  rw [one_mul]
  set z₁ := (lstAppend (lstDualRev Lk) Lk z).1 with hz₁
  set z₂ := (lstAppend (lstDualRev Lk) Lk z).2 with hz₂
  have hlen₁ : (lstColours _ z₁).length = sortK cc x := by
    rw [length_lstColours, length_lstDualRev, hLk, List.length_replicate]
  -- the entry of the composite
  have h1 : (ofEquiv (lstAppend (lstDualRev Lk) Lk).symm *
      (((1 : Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev Lk)))
        (Index (fun _ : Letter R => q) (lstWord (lstDualRev Lk))) ℂ) ⊗ₖ (E * Eᴴ)) * lstNestCup Lk)) z () =
      ∑ w₂ : Index (fun _ : Letter R => q) (lstWord Lk),
        (if (lstColours _ z₁).reverse = lstColours Lk w₂ then (1 : ℂ) else 0) * (E * Eᴴ) z₂ w₂ := by
    refine (congrFun (congrFun (ofEquiv_mul _ _) z) ()).trans ?_
    show (((1 : Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev Lk)))
        (Index (fun _ : Letter R => q) (lstWord (lstDualRev Lk))) ℂ) ⊗ₖ (E * Eᴴ)) * lstNestCup Lk) (z₁, z₂) () = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z₁ (fun w₁ _ hw₁ => Finset.sum_eq_zero
      fun w₂ _ => by rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw₁), zero_mul, zero_mul])
      (by simp)]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_comm]
    congr 1
    show (if lstColours (lstDualRev Lk) z₁ = (lstColours Lk w₂).reverse then (1 : ℂ) else 0) = _
    by_cases h : lstColours (lstDualRev Lk) z₁ = (lstColours Lk w₂).reverse
    · rw [ite_eq_left h, ite_eq_left (by rw [h, List.reverse_reverse])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [← h', List.reverse_reverse])]
  have hEv : ∀ (w : Index (fun _ : Letter R => q) (lstWord Lk)) (y : Fin q),
      E w y = (((lstColours Lk w).map fun c => if x.1 then U c y else if c = y then (1 : ℂ) else 0).prod) :=
    fun w y => oddSortEnc_apply U x.1 (sortK cc x) w y
  have h2 : ∀ w₂ : Index (fun _ : Letter R => q) (lstWord Lk), (E * Eᴴ) z₂ w₂ =
      (fun cs : List (Fin q) => ∑ y : Fin q,
        ((lstColours Lk z₂).map fun c => if x.1 then U c y else if c = y then (1 : ℂ) else 0).prod *
          star ((cs.map fun c => if x.1 then U c y else if c = y then (1 : ℂ) else 0).prod)) (lstColours Lk w₂) := by
    intro w₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hEv]
  have hsum := sum_lstColours_indicator Lk ((lstColours _ z₁).reverse)
    (by rw [List.length_reverse, hlen₁, hLk, List.length_replicate]) (fun cs : List (Fin q) => ∑ y : Fin q,
        ((lstColours Lk z₂).map fun c => if x.1 then U c y else if c = y then (1 : ℂ) else 0).prod *
          star ((cs.map fun c => if x.1 then U c y else if c = y then (1 : ℂ) else 0).prod))
  refine h1.trans ((Finset.sum_congr rfl fun w₂ _ => congrArg _ (h2 w₂)).trans (hsum.trans ?_))
  have hcols : (lstColours _ z).map φ.symm =
      (lstColours _ z₁).map φ.symm ++ (lstColours Lk z₂).map φ.symm := by
    rw [lstColours_append, List.map_append]
  have htake : ((lstColours _ z).map φ.symm).take (sortK cc x) = (lstColours _ z₁).map φ.symm := by
    rw [hcols, List.take_left' (by rw [List.length_map, hlen₁])]
  have hdrop : ((lstColours _ z).map φ.symm).drop (sortK cc x) = (lstColours Lk z₂).map φ.symm := by
    rw [hcols, List.drop_left' (by rw [List.length_map, hlen₁])]
  show ∑ y : Fin q, _ = lsum (C := litC cc) 1 fun y =>
    sortIotaFn cc x (((lstColours _ z).map φ.symm).drop (sortK cc x)) y *
      star (sortIotaFn cc x (((lstColours _ z).map φ.symm).take (sortK cc x)).reverse y)
  rw [htake, hdrop, lsum_succ, ← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lsum_zero, encProd_eq_sortIotaFn cc φ U hUφ, encProd_eq_sortIotaFn cc φ U hUφ, Equiv.symm_apply_apply,
    List.map_reverse]

include T hU hUφ in
/-- **Every leaf row is a palette state** on the typed word of its carrier word (`W ↦ V`, `Wᵛ ↦ Vᵛ`), a nonzero
multiple of its literal function, when every generator of the palette has its palette state. -/
theorem exists_leafRowState (hgen : ∀ g ∈ oddGens cc, OddGenState emb cc hL hR φ g) :
    ∀ ρ : Option (OddLeafRow cc),
      RowState emb φ ((leafWordD cc ρ).map (oddRecLetter (cc := cc) (hL := hL) (hR := hR))) (leafRowFn cc ρ)
  | none => RowState.of_eq leafLetters_none.symm rfl (empty_row_state φ)
  | some (.inl k) => RowState.of_eq (leafLetters_inl k).symm (leafRowFn_inl cc k).symm
      (encodedRowState φ T U hU hUφ (oddGens cc)[k] (hgen _ (List.getElem_mem _)))
  | some (.inr (.inl k)) => RowState.of_eq (leafLetters_inr_inl k).symm (leafRowFn_inr_inl cc k).symm
      (adjointRowState φ T U hU hUφ (oddGens cc)[k] (hgen _ (List.getElem_mem _)))
  | some (.inr (.inr x)) => RowState.of_eq (leafLetters_inr_inr x).symm rfl (identityRowState φ T U hU hUφ x)

end Rows

end SymPlGH.Evaluation.Odd.Record
