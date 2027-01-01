module

public import SymPlGH.Evaluation.Odd.Typed.ListWordCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# The encodings of the sorts and the states of the cyclic palette on typed words Section 44 and Lemma 15.6

Section 44,
Lemma 15.6 (the cyclic palette: the coordinate products, the source `U: V_(R,-1) → V_(L,1)`).

At a residue palette with a modulus `N` of the charges, a sort `(s, u)` is the typed letter of the shore `s` at the
current of `u` (`oddSortLetter`), `V = V_{L,1}` the carrier (`oddV`) and `V_{R,-1}` the input of the source (`oddRm`):

* `oddSortEnc`, `isPaletteMap_oddSortEnc`, `oddSortEnc_apply`: **the encodings of the sorts are palette maps**, the
  copies on the left shore and the copies followed by `U^{⊗k}` on the right shore, the charge rule giving the currents;
* `oddWordEnc`, `isPaletteMap_oddWordEnc`, `oddWordEnc_apply`: the tensor encoding `ι_X` of a list of sorts, into the
  concatenation of the carrier lists (`oddSortsCarrier`), with its entries on consecutive blocks (`oddRowsR`);
* `cupStateMat`, `unitStateMat'`, `copyStateMat`, `edgeStateLR`, `edgeStateRL`, `edgeStateLRd`, `edgeStateRLd`: the
  states of the palette on two or three letters, the coordinate cup, the unit, the copy on three legs and the source
  bent at either leg, with or without the adjoint, as palette maps.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}

/-! ### Products of indicators -/

/-- A product of indicator values `[c = y]` over a list is the indicator that every entry equals
    `y`. -/
theorem prod_map_ite_eq {α : Type} [DecidableEq α] (y : α) (l : List α) [Decidable (∀ c ∈ l, c = y)] :
    (l.map fun c => if c = y then (1 : ℂ) else 0).prod = if ∀ c ∈ l, c = y then 1 else 0 := by
  by_cases h : ∀ c ∈ l, c = y
  · rw [ite_eq_left h]
    refine List.prod_eq_one fun t ht => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    rw [ite_eq_left (h c hc)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨c, hc, hcy⟩ := h
    exact List.prod_eq_zero (List.mem_map.mpr ⟨c, hc, ite_eq_right hcy⟩)

/-- A copy matrix after a map of one letter, closed by the cup: the entries of the map. -/
theorem kron_one_mul_cupMat (A : Matrix (Fin q) (Fin q) ℂ) (y x : Fin q) :
    ((A ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      (Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ)) (y, x) () =
      A y x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single x]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Ne.symm hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : x = b
    · subst hb
      simp [Matrix.kroneckerMap_apply, ha]
    · simp [Matrix.kroneckerMap_apply, hb]
  · simp

/-- A map of one letter beside the identity, closed by the cup: the transposed entries of the map. -/
theorem one_kron_mul_cupMat (A : Matrix (Fin q) (Fin q) ℂ) (x y : Fin q) :
    (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A) *
      (Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ)) (x, y) () =
      A y x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single x]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Ne.symm hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm ha]
  · simp

/-! ### The letters and the encodings of the sorts -/

section Encodings

variable (R) (N : ℕ) [NeZero N] (hL : R.leftOrder ∣ N) (hR : R.rightOrder ∣ N)

/-- **The typed letter of a sort** `(s, u)`: the shore `s` at the current of the charge `u`. -/
def oddSortLetter (x : Bool × ZMod N) : Letter R := (x.1, chargeCurrent R N hL hR x.1 x.2)

/-- The carrier letter `V = V_{L,1}`. -/
abbrev oddV : Letter R := oddSortLetter R N hL hR (false, 1)

/-- The right letter `V_{R,-1}`, the input of the source. -/
abbrev oddRm : Letter R := oddSortLetter R N hL hR (true, -1)

variable {R N hL hR}

/-- The charge current at a natural number `k` is `k` times the charge current at one. -/
theorem chargeCurrent_natCast (s : Bool) (k : ℕ) :
    chargeCurrent R N hL hR s (k : ZMod N) = k • chargeCurrent R N hL hR s 1 := by
  cases s <;> simp only [chargeCurrent, map_natCast, map_one, Prod.smul_mk, nsmul_eq_mul, mul_one, smul_zero]

/-- **The encoding of a sort into `V^k`** (Section 44): the copy `e_x ↦ e_x^{⊗k}` on the left shore,
the copy followed by
`U^{⊗k}`, `e_y ↦ (U e_y)^{⊗k}`, on the right shore. -/
def oddSortEnc (U : Matrix (Fin q) (Fin q) ℂ) (s : Bool) (k : ℕ) :
    Matrix (Index (fun _ : Letter R => q) (lstWord (List.replicate k (oddV R N hL hR)))) (Fin q) ℂ :=
  if s then lstPow (oddRm R N hL hR) (oddV R N hL hR) U k * lstCopy (List.replicate k (oddRm R N hL hR))
  else lstCopy (List.replicate k (oddV R N hL hR))

/-- The entries of the encoding of a sort: the product along the colours of the carrier word. -/
theorem oddSortEnc_apply (U : Matrix (Fin q) (Fin q) ℂ) (s : Bool) (k : ℕ)
    (z : Index (fun _ : Letter R => q) (lstWord (List.replicate k (oddV R N hL hR)))) (y : Fin q) :
    oddSortEnc U s k z y =
      ((lstColours _ z).map fun c => if s then U c y else if c = y then 1 else 0).prod := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (lstCopy_apply _ z y).trans (prod_map_ite_eq y _).symm
  · exact lstPow_mul_lstCopy _ _ U k z y

/-- **The encodings of the sorts are palette maps** under the charge rule: `k ≡ u` on the left shore, `-k ≡ u` on the
right shore, `U` a palette map from `V_{R,-1}` to `V`. -/
theorem isPaletteMap_oddSortEnc (T : ThetaData R emb) {U : Matrix (Fin q) (Fin q) ℂ}
    (hU : IsPaletteMap emb (X := .letter (oddRm R N hL hR)) (Y := .letter (oddV R N hL hR)) U)
    (x : Bool × ZMod N) (k : ℕ) (hk : (if x.1 then -(k : ZMod N) else (k : ZMod N)) = x.2) :
    IsPaletteMap emb (X := .letter (oddSortLetter R N hL hR x)) (Y := lstWord (List.replicate k (oddV R N hL hR)))
      (oddSortEnc U x.1 k) := by
  obtain ⟨s, u⟩ := x
  cases s
  · have hk' : (k : ZMod N) = u := hk
    have hc : chargeCurrent R N hL hR false u = ((List.replicate k (oddV R N hL hR)).map Prod.snd).sum := by
      rw [List.map_replicate, List.sum_replicate, ← hk', chargeCurrent_natCast]
      rfl
    exact isPaletteMap_lstCopy T false _ _ (fun b hb => (List.eq_of_mem_replicate hb).symm ▸ rfl) hc
  · have hk' : -(k : ZMod N) = u := hk
    have hc : chargeCurrent R N hL hR true u = ((List.replicate k (oddRm R N hL hR)).map Prod.snd).sum := by
      rw [List.map_replicate, List.sum_replicate, ← hk', chargeCurrent_neg, chargeCurrent_natCast,
        ← smul_neg, ← chargeCurrent_neg]
      rfl
    exact (isPaletteMap_lstCopy T true _ _ (fun b hb => (List.eq_of_mem_replicate hb).symm ▸ rfl) hc).comp
      (isPaletteMap_lstPow hU k)

/-- **The carrier list of a list of sorts**: `V^{k(x)}` for each sort, concatenated. -/
def oddSortsCarrier (kf : Bool × ZMod N → ℕ) (zs : List (Bool × ZMod N)) : List (Letter R) :=
  zs.flatMap fun x => List.replicate (kf x) (oddV R N hL hR)

/-- **The tensor encoding of a list of sorts** (Theorem 43.4, `ι_X`): the encodings of the sorts on
consecutive blocks of
the carrier list. -/
def oddWordEnc (U : Matrix (Fin q) (Fin q) ℂ) (kf : Bool × ZMod N → ℕ) : (zs : List (Bool × ZMod N)) →
    Matrix (Index (fun _ : Letter R => q) (lstWord (oddSortsCarrier (hL := hL) (hR := hR) kf zs)))
      (Index (fun _ : Letter R => q) (lstWord (zs.map (oddSortLetter R N hL hR)))) ℂ
  | [] => (1 : Matrix Unit Unit ℂ)
  | x :: zs => ofEquiv (lstAppend (List.replicate (kf x) (oddV R N hL hR))
      (oddSortsCarrier (hL := hL) (hR := hR) kf zs)).symm * (oddSortEnc U x.1 (kf x) ⊗ₖ oddWordEnc U kf zs)

/-- The tensor encoding of a list of sorts is a palette map under the charge rule. -/
theorem isPaletteMap_oddWordEnc (T : ThetaData R emb) {U : Matrix (Fin q) (Fin q) ℂ}
    (hU : IsPaletteMap emb (X := .letter (oddRm R N hL hR)) (Y := .letter (oddV R N hL hR)) U)
    (kf : Bool × ZMod N → ℕ) (hkf : ∀ x : Bool × ZMod N, (if x.1 then -(kf x : ZMod N) else (kf x : ZMod N)) = x.2) :
    ∀ zs : List (Bool × ZMod N), IsPaletteMap emb (X := lstWord (zs.map (oddSortLetter R N hL hR)))
      (Y := lstWord (oddSortsCarrier (hL := hL) (hR := hR) kf zs)) (oddWordEnc U kf zs)
  | [] => isPaletteMap_one (emb := emb) (.empty : Word (Letter R))
  | x :: zs => ((isPaletteMap_oddSortEnc T hU x (kf x) (hkf x)).tensor
      (isPaletteMap_oddWordEnc T hU kf hkf zs)).comp
      (isPaletteMap_lstAppend_symm (List.replicate (kf x) (oddV R N hL hR))
        (oddSortsCarrier (hL := hL) (hR := hR) kf zs))

/-- The entries of the tensor encoding of a list of sorts, on consecutive blocks of the colours of the carrier. -/
def oddRowsR (U : Matrix (Fin q) (Fin q) ℂ) (kf : Bool × ZMod N → ℕ) :
    List (Bool × ZMod N) → List (Fin q) → List (Fin q) → ℂ
  | [], z, w => if z = w then 1 else 0
  | _ :: _, _, [] => 0
  | x :: zs, z, c :: w =>
      ((z.take (kf x)).map fun y => if x.1 then U y c else if y = c then 1 else 0).prod *
        oddRowsR U kf zs (z.drop (kf x)) w

/-- Entries of the encoding of the odd sorts on a typed word. -/
theorem oddWordEnc_apply (U : Matrix (Fin q) (Fin q) ℂ) (kf : Bool × ZMod N → ℕ) :
    ∀ (zs : List (Bool × ZMod N))
      (z : Index (fun _ : Letter R => q) (lstWord (oddSortsCarrier (hL := hL) (hR := hR) kf zs)))
      (w : Index (fun _ : Letter R => q) (lstWord (zs.map (oddSortLetter R N hL hR)))),
      oddWordEnc U kf zs z w = oddRowsR U kf zs (lstColours _ z) (lstColours _ w)
  | [], z, w => by
    show (1 : Matrix Unit Unit ℂ) z w = if ([] : List (Fin q)) = [] then 1 else 0
    rw [ite_eq_left rfl]
    exact Matrix.one_apply_eq ()
  | x :: zs, z, (c, w) => by
    have hz := lstColours_append (List.replicate (kf x) (oddV R N hL hR))
      (oddSortsCarrier (hL := hL) (hR := hR) kf zs) z
    have hlen : (lstColours _ (lstAppend (List.replicate (kf x) (oddV R N hL hR))
        (oddSortsCarrier (hL := hL) (hR := hR) kf zs) z).1).length = kf x := by
      rw [length_lstColours, List.length_replicate]
    have e1 : oddWordEnc U kf (x :: zs) z (c, w) =
        oddSortEnc U x.1 (kf x) (lstAppend (List.replicate (kf x) (oddV R N hL hR))
          (oddSortsCarrier (hL := hL) (hR := hR) kf zs) z).1 c *
        oddWordEnc U kf zs (lstAppend (List.replicate (kf x) (oddV R N hL hR))
          (oddSortsCarrier (hL := hL) (hR := hR) kf zs) z).2 w :=
      (congrFun (congrFun (ofEquiv_mul (lstAppend (List.replicate (kf x) (oddV R N hL hR))
        (oddSortsCarrier (hL := hL) (hR := hR) kf zs)).symm (oddSortEnc U x.1 (kf x) ⊗ₖ oddWordEnc U kf zs)) z)
          (c, w)).trans rfl
    rw [e1, oddSortEnc_apply, oddWordEnc_apply U kf zs]
    show _ = oddRowsR U kf (x :: zs) (lstColours (List.replicate (kf x) (oddV R N hL hR) ++
      oddSortsCarrier (hL := hL) (hR := hR) kf zs) z) (c :: lstColours _ w)
    rw [hz]
    simp only [oddRowsR, List.take_left' hlen, List.drop_left' hlen]

/-! ### States on two and three letters -/

/-- The coordinate cup on two letters: `[y₁ = y₂]`. -/
def cupStateMat : Matrix (Fin q × (Fin q × Unit)) Unit ℂ := Matrix.of fun w _ => if w.1 = w.2.1 then 1 else 0

/-- **The coordinate cup is a palette state** on two letters of one shore with opposite currents. -/
theorem isPaletteMap_cupStateMat (T : ThetaData R emb) {a b : Letter R} (s : Bool) (c : R.PortCurrent)
    (ha : a = (s, c)) (hb : b = (s, -c)) :
    IsPaletteMap emb (X := .empty) (Y := lstWord [a, b]) (cupStateMat (q := q)) := by
  subst ha hb
  exact (isPaletteMap_cup T s c).close_pair_out

/-- The unit on one letter: all ones. -/
def unitStateMat' : Matrix (Fin q × Unit) Unit ℂ := Matrix.of fun _ _ => 1

/-- **The unit is a palette state** on a letter of current zero on its shore. -/
theorem isPaletteMap_unitStateMat' {a : Letter R} (s : Bool) (c : R.PortCurrent) (ha : a = (s, c))
    (hc : R.CurrentNeutral s c) :
    IsPaletteMap emb (X := .empty) (Y := lstWord [a]) (unitStateMat' (q := q)) := by
  subst ha
  exact (isPaletteMap_unit s hc).closeOut

/-- The copy state on a list of letters: one exactly when all the colours agree. -/
def copyStateMat (l : List (Letter R)) : Matrix (Index (fun _ : Letter R => q) (lstWord l)) Unit ℂ :=
  lstCopy l * (Matrix.of fun _ _ => 1 : Matrix (Fin q) Unit ℂ)

/-- The COPY state on a list word counts the constant colourings. -/
theorem copyStateMat_apply (l : List (Letter R)) (z : Index (fun _ : Letter R => q) (lstWord l)) :
    copyStateMat l z () = ∑ y : Fin q, if ∀ c ∈ lstColours l z, c = y then (1 : ℂ) else 0 := by
  simp only [copyStateMat, Matrix.mul_apply, lstCopy_apply, Matrix.of_apply, mul_one]

/-- **The copy state is a palette state** on letters of one shore whose currents sum to zero. -/
theorem isPaletteMap_copyStateMat (T : ThetaData R emb) (s : Bool) (l : List (Letter R)) (hl : ∀ b ∈ l, b.1 = s)
    (hsum : (l.map Prod.snd).sum = 0) :
    IsPaletteMap emb (X := .empty) (Y := lstWord l) (copyStateMat l) :=
  (isPaletteMap_unit (emb := emb) s (currentNeutral_zero s)).comp (isPaletteMap_lstCopy T s l 0 hl hsum.symm)

/-- The source bent at its input: the state `B(y, x)` on the left letter `y` and the right letter `x`. -/
def edgeStateLR (c : ℂ) : Matrix (Fin q × (Fin q × Unit)) Unit ℂ :=
  Matrix.of fun w _ => c * emb (P.block w.1 w.2.1)

/-- The source bent at its input, the right letter first: `B(y, x)` on `x` then `y`. -/
def edgeStateRL (c : ℂ) : Matrix (Fin q × (Fin q × Unit)) Unit ℂ :=
  Matrix.of fun w _ => c * emb (P.block w.2.1 w.1)

/-- The adjoint of the source bent at its output: `conj B(y, x)` on the right letter `x` then the left letter `y`. -/
def edgeStateLRd (c : ℂ) : Matrix (Fin q × (Fin q × Unit)) Unit ℂ :=
  Matrix.of fun w _ => c * star (emb (P.block w.2.1 w.1))

/-- The adjoint of the source bent at its output, the left letter first: `conj B(y, x)` on `y` then `x`. -/
def edgeStateRLd (c : ℂ) : Matrix (Fin q × (Fin q × Unit)) Unit ℂ :=
  Matrix.of fun w _ => c * star (emb (P.block w.1 w.2.1))

/-- **The source bent at its input is a palette state** on `V_{L,1} V_{R,1}`. -/
theorem isPaletteMap_edgeStateLR (T : ThetaData R emb) {a b : Letter R} {o w : R.PortCurrent}
    (ha : a = (false, o)) (hb : b = (true, w)) (ho : o.1 = 1) (hw : w.2 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .empty) (Y := lstWord [a, b]) (edgeStateLR (emb := emb) c) := by
  subst ha hb
  have hcup := isPaletteMap_cup (emb := emb) T true (-w)
  rw [neg_neg] at hcup
  have hS := (isPaletteMap_sourceTurn (emb := emb) (u := -w) (o := o) (by rw [Prod.snd_neg, hw]) ho).smul hc
  have H := (hcup.comp (hS.tensor (isPaletteMap_one (emb := emb) (.letter (true, w))))).close_pair_out
  refine IsPaletteMap.of_eq H ?_
  ext ⟨y, x, ⟨⟩⟩ ⟨⟩
  refine Eq.trans ?_ (kron_one_mul_cupMat (c • (Matrix.of fun y x => emb (P.block y x) :
    Matrix (Fin q) (Fin q) ℂ)) y x).symm
  simp [edgeStateLR, Matrix.smul_apply]

/-- **The source bent at its input, the right letter first, is a palette state** on `V_{R,1} V_{L,1}`. -/
theorem isPaletteMap_edgeStateRL (T : ThetaData R emb) {a b : Letter R} {o w : R.PortCurrent}
    (ha : a = (true, w)) (hb : b = (false, o)) (ho : o.1 = 1) (hw : w.2 = 1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .empty) (Y := lstWord [a, b]) (edgeStateRL (emb := emb) c) := by
  subst ha hb
  have hcup := isPaletteMap_cup (emb := emb) T true w
  have hS := (isPaletteMap_sourceTurn (emb := emb) (u := -w) (o := o) (by rw [Prod.snd_neg, hw]) ho).smul hc
  have H := (hcup.comp ((isPaletteMap_one (emb := emb) (.letter (true, w))).tensor hS)).close_pair_out
  refine IsPaletteMap.of_eq H ?_
  ext ⟨x, y, ⟨⟩⟩ ⟨⟩
  refine Eq.trans ?_ (one_kron_mul_cupMat (c • (Matrix.of fun y x => emb (P.block y x) :
    Matrix (Fin q) (Fin q) ℂ)) x y).symm
  simp [edgeStateRL, Matrix.smul_apply]

/-- **The adjoint of the source bent at its output is a palette state** on `V_{R,-1} V_{L,-1}`. -/
theorem isPaletteMap_edgeStateLRd (T : ThetaData R emb) {a b : Letter R} {o w : R.PortCurrent}
    (ha : a = (true, w)) (hb : b = (false, -o)) (ho : o.1 = 1) (hw : w.2 = -1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .empty) (Y := lstWord [a, b]) (edgeStateLRd (emb := emb) c) := by
  subst ha hb
  have hcup := isPaletteMap_cup (emb := emb) T false o
  have hS := (isPaletteMap_sourceTurn (emb := emb) (u := w) (o := o) hw ho).adjoint.smul hc
  have H := (hcup.comp (hS.tensor (isPaletteMap_one (emb := emb) (.letter (false, -o))))).close_pair_out
  refine IsPaletteMap.of_eq H ?_
  ext ⟨x, y, ⟨⟩⟩ ⟨⟩
  refine Eq.trans ?_ (kron_one_mul_cupMat (c • (Matrix.of fun y x => emb (P.block y x) :
    Matrix (Fin q) (Fin q) ℂ)ᴴ) x y).symm
  simp [edgeStateLRd, Matrix.smul_apply, Matrix.conjTranspose_apply]

/-- **The adjoint of the source bent at its output, the left letter first, is a palette state** on
`V_{L,-1} V_{R,-1}`. -/
theorem isPaletteMap_edgeStateRLd (T : ThetaData R emb) {a b : Letter R} {o w : R.PortCurrent}
    (ha : a = (false, -o)) (hb : b = (true, w)) (ho : o.1 = 1) (hw : w.2 = -1) {c : ℂ} (hc : c ≠ 0) :
    IsPaletteMap emb (X := .empty) (Y := lstWord [a, b]) (edgeStateRLd (emb := emb) c) := by
  subst ha hb
  have hcup := isPaletteMap_cup (emb := emb) T false (-o)
  rw [neg_neg] at hcup
  have hS := (isPaletteMap_sourceTurn (emb := emb) (u := w) (o := o) hw ho).adjoint.smul hc
  have H := (hcup.comp ((isPaletteMap_one (emb := emb) (.letter (false, -o))).tensor hS)).close_pair_out
  refine IsPaletteMap.of_eq H ?_
  ext ⟨y, x, ⟨⟩⟩ ⟨⟩
  refine Eq.trans ?_ (one_kron_mul_cupMat (c • (Matrix.of fun y x => emb (P.block y x) :
    Matrix (Fin q) (Fin q) ℂ)ᴴ) y x).symm
  simp [edgeStateRLd, Matrix.smul_apply, Matrix.conjTranspose_apply]

end Encodings

end SymPlGH.Evaluation.Odd.Typed
