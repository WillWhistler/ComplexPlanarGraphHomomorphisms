module

public import SymPlGH.Even.Direct.Route.RouteDatum

/-!
# The coupons of the route datum at every letter

Lemma 14.13 (the letter transports), Lemma 14.37 (the rail
passages and COPY of the rails), Lemma 14.34.

The families of coupons indexed by all letters are read at the canonical letters (`canonLetter`): the letter
transport `transIdx x M` is the key `trans` of the canonical letter and name, with the transported current
`routeTr x M`, the true transport of the canonical pair. Its datum words are those of `x` and `M`
(`transIdx_input`, `transIdx_output`). The rail passages from the left and COPY are read in the same way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

/-- **The transported current of the route** (for Lemma 14.13): the true transport of the canonical letter and name. -/
def routeTr (κ : RouteKeyData (K := L.K)) (x : Letter) (M : ℕ) : ℕ :=
  κ.tr (canonLetter κ.names x) (canonName κ.names M)

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The letter transport of the current `M` through the letter `x`: the key of the canonical pair. -/
def transIdx (x : Letter) (M : ℕ) : Fin C.coupons :=
  H.idx (CouponKey.trans (canonLetter κ.names x) (canonName κ.names M))
    (mem_keys_trans κ (canonName_mem C.names_pos x.1) (canonName_mem C.names_pos M))

/-- The inputs of a transport coupon are its letter and the current. -/
theorem transIdx_input (x : Letter) (M : ℕ) :
    (C.datum f conj).signature.input (C.tableCoupon f conj (H.transIdx x M)) = [C.lo x, C.lo (M, false)] := by
  refine (H.idx_input (f := f) (conj := conj) _ _).trans ?_
  have hM : C.lo (canonName κ.names M, false) = C.lo (M, false) := C.lo_canonLetter (M, false)
  simp [RouteKeyData.words, C.lo_canonLetter, hM]
  rfl

/-- The outputs of a transport coupon are the transported current and the letter. -/
theorem transIdx_output (x : Letter) (M : ℕ) :
    (C.datum f conj).signature.output (C.tableCoupon f conj (H.transIdx x M)) =
      [C.lo (routeTr κ x M, false), C.lo x] := by
  refine (H.idx_output (f := f) (conj := conj) _ _).trans ?_
  simp [RouteKeyData.words, C.lo_canonLetter, routeTr]
  rfl

/-- The table of a transport coupon is the transport entry of the canonical letters. -/
theorem transIdx_table (x : Letter) (M : ℕ) :
    C.couponTable (H.transIdx x M) = κ.transE (canonLetter κ.names x) (canonName κ.names M) :=
  H.idx_table _ _

/-- The letter of a name with a given datum letter. -/
def nameLetterOf (j : Fin (2 * κ.names.length)) : Letter := (κ.names[nameOf j], orientOf j)

omit [StarRing L.K] in
/-- The name letter of a datum letter has a listed name. -/
theorem nameLetterOf_mem (j : Fin (2 * κ.names.length)) : (nameLetterOf (κ := κ) j).1 ∈ κ.names :=
  List.getElem_mem _

omit [StarRing L.K] in
/-- The datum letter of the name letter is the letter. -/
theorem lo_nameLetterOf (nodup : κ.names.Nodup) (j : Fin (2 * κ.names.length)) :
    C.lo (nameLetterOf (κ := κ) j) = j := by
  have hi : C.nameIdx κ.names[nameOf j] = nameOf j := by
    have h : κ.names.idxOf κ.names[nameOf j] = (nameOf j).val :=
      List.Nodup.idxOf_getElem nodup _ _
    apply Fin.ext
    simp only [EvenDatumCore.nameIdx, h, (nameOf j).2, dite_true]
  simp only [EvenDatumCore.lo, nameLetterOf, hi, nameLetter_nameOf]

omit [StarRing L.K] in
/-- The name letter of a datum letter of a listed name is the letter. -/
theorem nameLetterOf_lo {a : Letter} (ha : a.1 ∈ κ.names) : nameLetterOf (κ := κ) (C.lo a) = a := by
  have h : κ.names.idxOf a.1 < κ.names.length := List.idxOf_lt_length_iff.mpr ha
  have hi : C.nameIdx a.1 = ⟨_, h⟩ := by simp [EvenDatumCore.nameIdx, h]
  simp only [nameLetterOf, EvenDatumCore.lo, nameOf_nameLetter, orientOf_nameLetter, hi]
  exact Prod.ext (List.getElem_idxOf h) rfl

/-- A datum letter is a rail letter: the letter of its name is a letter of a physical strand. -/
def IsRail (j : Fin (2 * κ.names.length)) : Prop := nameLetterOf (κ := κ) j ∈ κ.railLetters

/-- The unit state of COPY at a rail letter. -/
def oneIdx (j : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j) : Fin C.coupons :=
  H.idx (CouponKey.one (nameLetterOf (κ := κ) j)) (mem_keys_one κ hj)

/-- The duplication of COPY at two rail letters of one strand. -/
def dupIdx (j j' : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
    (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1) : Fin C.coupons :=
  H.idx (CouponKey.dup (nameLetterOf (κ := κ) j) (nameLetterOf (κ := κ) j')) (mem_keys_dup κ hj hj' hjj)

/-- A one coupon has no inputs. -/
theorem oneIdx_input (j : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j) :
    (C.datum f conj).signature.input (C.tableCoupon f conj (H.oneIdx j hj)) = [] := by
  refine (H.idx_input (f := f) (conj := conj) _ _).trans ?_
  rfl

/-- A one coupon outputs its rail letter. -/
theorem oneIdx_output (nodup : κ.names.Nodup) (j : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j) :
    (C.datum f conj).signature.output (C.tableCoupon f conj (H.oneIdx j hj)) = [j] := by
  refine (H.idx_output (f := f) (conj := conj) _ _).trans ?_
  simp [RouteKeyData.words, lo_nameLetterOf nodup]
  rfl

/-- The input of a duplication coupon is its rail letter `j`. -/
theorem dupIdx_input (nodup : κ.names.Nodup) (j j' : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j)
    (hj' : IsRail (κ := κ) j') (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1) :
    (C.datum f conj).signature.input (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = [j] := by
  refine (H.idx_input (f := f) (conj := conj) _ _).trans ?_
  simp [RouteKeyData.words, lo_nameLetterOf nodup]
  rfl

/-- The outputs of a duplication coupon are the rail letters `j` and `j'`. -/
theorem dupIdx_output (nodup : κ.names.Nodup) (j j' : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j)
    (hj' : IsRail (κ := κ) j') (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1) :
    (C.datum f conj).signature.output (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = [j, j'] := by
  refine (H.idx_output (f := f) (conj := conj) _ _).trans ?_
  simp [RouteKeyData.words, lo_nameLetterOf nodup]
  rfl

/-- The table of a one coupon is one. -/
theorem oneIdx_table (j : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j) (o i : List ℕ) :
    C.couponTable (H.oneIdx j hj) o i = 1 := by
  refine (congrFun (congrFun (H.idx_table _ _) o) i).trans ?_
  rfl

/-- The table of a duplication coupon is one exactly when the output is the input repeated twice. -/
theorem dupIdx_table (j j' : Fin (2 * κ.names.length)) (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
    (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1) (o i : List ℕ) :
    C.couponTable (H.dupIdx j j' hj hj' hjj) o i = if o = i ++ i then 1 else 0 := by
  refine (congrFun (congrFun (H.idx_table _ _) o) i).trans ?_
  rfl

end RouteCoupons

end SymPlGH.Record.Direct
