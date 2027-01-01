module

public import SymPlGH.Evaluation.Odd.Record.LiftedDiagram
public import SymPlGH.Evaluation.Odd.Record.TypedAlphabet
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Route.RouteDatum

/-!
# The type lift of the route

Section 14 (the occurrences of the route), Lemma 14.34 (the compiled
expression of a terminal state), read in the labelled frame of Section 14 (the rectangular completion
with a prescribed right end, the root at `1`), in global coordinates.

* `TypedCoupon`, `typedCouponWords`, `typedCouponTable`: the coupons of the typed datum, every untyped coupon at
  every right lift (its two words on the canonical letters of the names, typed from that right lift) and the identity
  between two typings of every orientation of every name (the retypings of the tensor rule at two lifts).
* `routeLifted`: the lifted letters of the route, the untyped datum letter `j` at the left lift `l` being the typed
  datum letter of its letter at `l`.
* `untypedLetter_lo_canon`, `routeLifted_word`, `routeLifted_wordPerm`: the letter of the datum letter of any letter
  is its canonical letter; on a word of the untyped datum, the typed word and the permutation of the lifted letters
  are the typed word and the walk of its canonical letters.
* `LiftedLetters.realisedAs_of_table`, `LiftedLetters.realisedAs_letter_of_word`, `LiftedLetters.liftedReader`,
  `LiftedLetters.realisedAs_ofHEq`: a datum matrix read from a table at typed words realises the untyped matrix read
  from the same table; the readers of the typed letters; transport along equalities of words.
* `routeLifted_retype`, `routeLifted_coupon`, `routeLifted_cup`, `routeLifted_cap`, `routeLifted_signature`: the
  retypings, the untyped coupons at every right lift and the genuine cups and caps are diagrams of the typed datum;
  `typedCoupons_lift`, `typedCoupons_retype`: the typed coupons provide the coupons these need.
* `realisedAs_routeLiftTerm`: every lifted term of an untyped expression of the route is a diagram of the typed datum.
* `routeLiftRecord`, `routeLiftRecord_sum`, `routeLiftRecord_compile`: the lifted record of a closed expression sums to
  its value at every right lift; at the compiled expression of a terminal state, to the value of the state times the
  product of the node scales.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R]

/-! ## The coupons of the typed datum -/

section Coupons

variable (R) (coupons : ℕ) (names : List ℕ)

/-- **The coupons of the typed datum** (Lemma 13.25): an untyped coupon `k` at a right lift `ρ`, and the identity
between the typings at `l` and `l'` of the orientation `o` of the name `names[i]`. -/
abbrev TypedCoupon := (Fin coupons × Equiv.Perm R) ⊕ (Fin names.length × Bool × Equiv.Perm R × Equiv.Perm R)

/-- The numbering of the coupons of the typed datum. -/
def typedCouponNumbering : Fin (Fintype.card (TypedCoupon R coupons names)) ≃ TypedCoupon R coupons names :=
  (Fintype.equivFin _).symm

variable {R coupons names}

/-- **The words of the coupons of the typed datum**: an untyped coupon at the right lift `ρ` between its two words on
the canonical letters of the names (the letters the untyped datum reads), typed from `ρ` (Lemma 13.25:
`b = σ_Y⁻¹ ρ`, `a = σ_V⁻¹ ρ`), a retyping between the two typed letters. -/
def typedCouponWords (s : Letter → Equiv.Perm R) (couponWords : Fin coupons → Word × Word) :
    TypedCoupon R coupons names → Word × Word
  | .inl (k, ρ) => (typedWord s ((couponWords k).1.map (canonLetter names))
        ((LiftedCodes.walk s ((couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
      typedWord s ((couponWords k).2.map (canonLetter names))
        ((LiftedCodes.walk s ((couponWords k).2.map (canonLetter names)))⁻¹ * ρ))
  | .inr (i, o, l, l') => ([typedLetter s (names[i], o) l], [typedLetter s (names[i], o) l'])

/-- **The entries of the coupons of the typed datum**: an untyped coupon has its entries at every right lift (the
typed and untyped letters have the same dimensions), a retyping is the identity. -/
def typedCouponTable {K' : Type} [Field K'] (couponTable : Fin coupons → List ℕ → List ℕ → K') :
    TypedCoupon R coupons names → List ℕ → List ℕ → K'
  | .inl (k, _) => couponTable k
  | .inr _ => fun o i => if o = i then 1 else 0

end Coupons

/-! ## The lifted letters of the route -/

section Lifted

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- The letter of a datum letter of the names: its name in its orientation. -/
def untypedLetter (j : Fin (2 * names.length)) : Letter := (names[nameOf j], orientOf j)

/-- The letter of the datum letter of a letter of the names is that letter. -/
theorem untypedLetter_lo (C₀ : EvenDatumCore K' e names dimOf) {x : Letter} (hx : x.1 ∈ names) :
    untypedLetter (C₀.lo x) = x := by
  have h : names.idxOf x.1 < names.length := List.idxOf_lt_length_iff.mpr hx
  have hi : C₀.nameIdx x.1 = ⟨_, h⟩ := by simp [EvenDatumCore.nameIdx, h]
  obtain ⟨n, o⟩ := x
  simp only [untypedLetter, EvenDatumCore.lo, nameOf_nameLetter, orientOf_nameLetter, hi]
  exact Prod.ext (List.getElem_idxOf h) rfl

/-- **The letter of the datum letter of any letter is its canonical letter**: a letter of a name is its own canonical
letter, and any other letter is read by the untyped datum as the letter of the first name in its orientation. -/
theorem untypedLetter_lo_canon (C₀ : EvenDatumCore K' e names dimOf) (x : Letter) :
    untypedLetter (C₀.lo x) = canonLetter names x := by
  rw [← C₀.lo_canonLetter x]
  exact untypedLetter_lo C₀ (canonName_mem C₀.names_pos x.1)

variable (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R)

/-- **The lifted letters of the route** (Section 14): the untyped datum letter `j` at the left lift
`l` is the typed datum letter of its letter at `l`; the letters act on the lifts by their permutations. -/
def routeLifted : LiftedLetters (C.datum f conj) (2 * names.length) (Equiv.Perm R) where
  σ j := s (untypedLetter j)
  dim j := dimOf names[nameOf j]
  lo l j := C.lo (typedLetter s (untypedLetter j) l)
  dim_lo l j := by
    rw [C.letterDim_lo (typedName_mem R (List.getElem_mem _) _)]
    simp [typedLetter, untypedLetter, typedDimOf]

/-- **On a word of the untyped datum the typed word of the lifted letters is the typed word of its canonical
letters.** -/
theorem routeLifted_word (C₀ : EvenDatumCore K' e names dimOf) :
    ∀ (w : Word) (l : Equiv.Perm R),
      (routeLifted C f conj s).word (w.map C₀.lo) l = (typedWord s (w.map (canonLetter names)) l).map C.lo
  | [], _ => rfl
  | x :: w, l => by
      have hx : untypedLetter (C₀.lo x) = canonLetter names x := untypedLetter_lo_canon C₀ x
      change C.lo (typedLetter s (untypedLetter (C₀.lo x)) l) ::
          (routeLifted C f conj s).word (w.map C₀.lo) (s (untypedLetter (C₀.lo x)) * l) =
        C.lo (typedLetter s (canonLetter names x) l) ::
          (typedWord s (w.map (canonLetter names)) (s (canonLetter names x) * l)).map C.lo
      rw [hx, routeLifted_word C₀ w]

/-- **On a word of the untyped datum the permutation of the lifted letters is the walk of its canonical letters.** -/
theorem routeLifted_wordPerm (C₀ : EvenDatumCore K' e names dimOf) :
    ∀ w : Word, wordPerm (routeLifted C f conj s).σ (w.map C₀.lo) = LiftedCodes.walk s (w.map (canonLetter names))
  | [] => rfl
  | x :: w => by
      have hx : untypedLetter (C₀.lo x) = canonLetter names x := untypedLetter_lo_canon C₀ x
      change wordPerm (routeLifted C f conj s).σ (w.map C₀.lo) * s (untypedLetter (C₀.lo x)) =
        LiftedCodes.walk s (w.map (canonLetter names)) * s (canonLetter names x)
      rw [hx, routeLifted_wordPerm C₀ w]

end Lifted

end SymPlGH.Record.Direct

/-! ## Realisations at the lifted identifications -/

namespace SymPlGH.Evaluation.Odd.Record.LiftedLetters

open SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The index list of a typed word is that of its untyped word.** -/
theorem idxList_wordEquiv : ∀ (w : List (Fin n)) (l : H) (x : WordIdx R.letterDim (T.word w l)),
    idxList T.dim w (T.wordEquiv w l x) = idxList R.letterDim (T.word w l) x
  | [], _, _ => rfl
  | a :: w, l, ⟨xa, x⟩ => by
      change (T.letterEquiv l a xa).val :: idxList T.dim w (T.wordEquiv w (T.σ a * l) x) =
        xa.val :: idxList R.letterDim (T.word w (T.σ a * l)) x
      rw [idxList_wordEquiv w (T.σ a * l) x]
      rfl

/-- **A datum matrix read from a table at the typed words of two untyped words is a realisation, at the lifted
identifications, of the untyped matrix read from the same table.** -/
theorem realisedAs_of_table {u v : List (Fin n)} {lu lv : H} {tu tv : List (Fin R.letters)}
    (hu : tu = T.word u lu) (hv : tv = T.word v lv) {M : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tu) L.K}
    (hM : R.RealisedAs (R.eWord tu) (R.eWord tv) M) (F : List ℕ → List ℕ → L.K)
    (hMF : ∀ o i, M o i = F (idxList R.letterDim tv o) (idxList R.letterDim tu i))
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K}
    (hNF : ∀ o i, N o i = F (idxList T.dim v o) (idxList T.dim u i)) :
    R.RealisedAs (T.eWord u lu) (T.eWord v lv) N := by
  subst hu hv
  refine (hM.reindex (T.wordEquiv v lv) (T.wordEquiv u lu)).congr ?_
  ext o i
  rw [Matrix.submatrix_apply, hMF, hNF, ← T.idxList_wordEquiv v lv, ← T.idxList_wordEquiv u lu,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **A realisation on the one-letter typed words is one on the typed letters.** -/
theorem realisedAs_letter_of_word {a : Fin n} {l l' : H} {M : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K}
    (h : R.RealisedAs (T.eWord [a] l) (T.eWord [a] l') (M.submatrix Prod.fst Prod.fst)) :
    R.RealisedAs (T.eLet l a) (T.eLet l' a) M := by
  have h1 := (h.wordIn (Struct.unitR (R := R) (.letter (some (T.lo l a)))).symm).wordOut
    (Struct.unitR (R := R) (.letter (some (T.lo l' a))))
  refine (h1.ident_via (Equiv.prodUnique (Fin (T.dim a)) Unit) (Equiv.prodUnique (Fin (T.dim a)) Unit)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)).congr ?_
  ext o i
  rfl

/-- **The reader of an untyped letter at a lift is a diagram of the datum.** -/
theorem realisedAs_liftedReader (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (l : H) (a : Fin n) (i : Fin (readers a)) :
    R.RealisedAs (T.eF [a] l) (T.eF [a] l) (T.liftedReader readers hreaders l a i) :=
  ((realisedAs_wordReader (R := R) (T.lo l a) (finCongr (hreaders l a).symm i)).reindex
    ((Equiv.refl R.Reg).prodCongr (T.wordEquiv [a] l)) ((Equiv.refl R.Reg).prodCongr (T.wordEquiv [a] l))).congr_eq
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)

/-- **Transport of a realisation along equalities of the untyped words**, the lifts read from a common right
lift. -/
theorem realisedAs_ofHEq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {ρ : H}
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K} {N' : Matrix (WordIdx T.dim v') (WordIdx T.dim u') L.K}
    (h : HEq N N') (hN' : R.RealisedAs (T.eWord u' (leftLift T.σ u' ρ)) (T.eWord v' (leftLift T.σ v' ρ)) N') :
    R.RealisedAs (T.eWord u (leftLift T.σ u ρ)) (T.eWord v (leftLift T.σ v ρ)) N := by
  subst hu hv
  cases h
  exact hN'

end SymPlGH.Evaluation.Odd.Record.LiftedLetters

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R]

section RouteRealisations

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm R)

/-- The dual datum letter has the dual letter. -/
theorem untypedLetter_dualAt (j : Fin (2 * names.length)) : untypedLetter (dualAt j) = dualLetter (untypedLetter j) := by
  simp [untypedLetter, dualAt, dualLetter]

/-- **The dual of a lifted letter is the lifted dual letter at the lift after it** (Section 14: the dual of
`(x, λ)` is `(x^∨, σ_x λ)`). -/
theorem routeLifted_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (l : Equiv.Perm R) (j : Fin (2 * names.length)) :
    (C.datum f conj).dual ((routeLifted C f conj s).lo l j) =
      (routeLifted C f conj s).lo ((routeLifted C f conj s).σ j * l) (dualAt j) := by
  change (C.datum f conj).dual (C.lo (typedLetter s (untypedLetter j) l)) =
    C.lo (typedLetter s (untypedLetter (dualAt j)) (s (untypedLetter j) * l))
  rw [← EvenDatumCore.lo_dual_datum, dualLetter_typedLetter s mate, untypedLetter_dualAt]

/-- **The retypings of the route are diagrams of the typed datum**: the identity between two typings of a letter,
when the typed datum has these identities among its coupons (Lemma 13.25, the tensor rule at two lifts). -/
theorem routeLifted_retype (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hret : ∀ (j : Fin (2 * names.length)) (l l' : Equiv.Perm R), ∃ c : Fin C.coupons,
      C.couponWords c = ([typedLetter s (untypedLetter j) l], [typedLetter s (untypedLetter j) l']) ∧
      C.couponTable c = fun o i => if o = i then 1 else 0)
    (a : Fin (2 * names.length)) (l l' : Equiv.Perm R) :
    (C.datum f conj).RealisedAs ((routeLifted C f conj s).eLet l a) ((routeLifted C f conj s).eLet l' a)
      (1 : Matrix (Fin ((routeLifted C f conj s).dim a)) (Fin ((routeLifted C f conj s).dim a)) L.K) := by
  obtain ⟨c, hcw, hct⟩ := hret a l l'
  refine LiftedLetters.realisedAs_letter_of_word _ ?_
  refine LiftedLetters.realisedAs_of_table (routeLifted C f conj s) (tu := (C.datum f conj).couponIn c)
    (tv := (C.datum f conj).couponOut c) ?_ ?_ (RecordDatum.realisedAs_coupon (R := C.datum f conj) c)
    (fun o i => if o = i then 1 else 0)
    ?_ ?_
  · rw [EvenDatumCore.datum_couponIn, hcw]
    rfl
  · rw [EvenDatumCore.datum_couponOut, hcw]
    rfl
  · intro o i
    rw [EvenDatumCore.coupon_entry C hf φ hφ c o i, hct]
    change φ (if idxList (C.datum f conj).letterDim ((C.datum f conj).couponOut c) o =
      idxList (C.datum f conj).letterDim ((C.datum f conj).couponIn c) i then 1 else 0) = _
    split_ifs <;> simp
  · intro o i
    obtain ⟨o, ⟨⟩⟩ := o
    obtain ⟨i, ⟨⟩⟩ := i
    simp [Matrix.one_apply, idxList, Fin.ext_iff]

/-- **The coupons of the untyped datum at every right lift are diagrams of the typed datum**, when the typed datum
has every untyped coupon at every right lift among its coupons, with the words on the canonical letters typed from
that right lift and the same entries: the untyped matrix read from the table of the coupon is realised at the lifted
identifications. -/
theorem routeLifted_coupon (C₀ : EvenDatumCore K' e names dimOf)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hlift : ∀ (k : Fin C₀.coupons) (ρ : Equiv.Perm R), ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable k)
    (k : Fin C₀.coupons) (ρ : Equiv.Perm R)
    {N : Matrix (WordIdx (routeLifted C f conj s).dim ((C₀.couponWords k).2.map C₀.lo))
      (WordIdx (routeLifted C f conj s).dim ((C₀.couponWords k).1.map C₀.lo)) L.K}
    (hN : ∀ o i, N o i = φ (C₀.couponTable k (idxList (routeLifted C f conj s).dim _ o)
      (idxList (routeLifted C f conj s).dim _ i))) :
    (C.datum f conj).RealisedAs
      ((routeLifted C f conj s).eWord ((C₀.couponWords k).1.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords k).1.map C₀.lo) ρ))
      ((routeLifted C f conj s).eWord ((C₀.couponWords k).2.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords k).2.map C₀.lo) ρ)) N := by
  obtain ⟨c, hcw, hct⟩ := hlift k ρ
  refine LiftedLetters.realisedAs_of_table (routeLifted C f conj s) (tu := (C.datum f conj).couponIn c)
    (tv := (C.datum f conj).couponOut c) ?_ ?_ (RecordDatum.realisedAs_coupon (R := C.datum f conj) c)
    (fun o i => φ (C₀.couponTable k o i)) ?_ hN
  · rw [EvenDatumCore.datum_couponIn, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
      routeLifted_word C f conj s C₀]
  · rw [EvenDatumCore.datum_couponOut, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
      routeLifted_word C f conj s C₀]
  · intro o i
    rw [EvenDatumCore.coupon_entry C hf φ hφ c o i, hct]
    rfl

/-- **The genuine cup of an untyped letter at every right lift is a diagram of the typed datum**: the genuine cup of
the typed letter at the lift of the cup (Lemma 15.16 and Section 14). -/
theorem routeLifted_cup (C₀ : EvenDatumCore K' e names dimOf) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm R) :
    (C.datum f conj).RealisedAs ((routeLifted C f conj s).eWord [] (leftLift (routeLifted C f conj s).σ [] ρ))
      ((routeLifted C f conj s).eWord [b, dualAt b] (leftLift (routeLifted C f conj s).σ [b, dualAt b] ρ))
      ((C₀.datum f conj).cup b) := by
  set l := leftLift (routeLifted C f conj s).σ [b, dualAt b] ρ
  refine LiftedLetters.realisedAs_of_table (routeLifted C f conj s) (tu := [])
    (tv := [(routeLifted C f conj s).lo l b, (C.datum f conj).dual ((routeLifted C f conj s).lo l b)]) rfl ?_
    (RecordDatum.realisedAs_cup (R := C.datum f conj) ((routeLifted C f conj s).lo l b))
    (fun o _ => match o with
      | [p, q] => if p = q then 1 else 0
      | _ => 0) ?_ ?_
  · rw [routeLifted_dual C s mate l b]
    rfl
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    rw [C.cupsGenuine hf]
    simp [idxList]
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    exact (C₀.cupsGenuine hf₀ b x y).trans (by simp [idxList])

/-- **The genuine cap of an untyped letter at every right lift is a diagram of the typed datum**
(Lemma 15.16 and Section
14). -/
theorem routeLifted_cap (C₀ : EvenDatumCore K' e names dimOf) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm R) :
    (C.datum f conj).RealisedAs
      ((routeLifted C f conj s).eWord [dualAt b, b] (leftLift (routeLifted C f conj s).σ [dualAt b, b] ρ))
      ((routeLifted C f conj s).eWord [] (leftLift (routeLifted C f conj s).σ [] ρ))
      ((C₀.datum f conj).cap b) := by
  set l := leftLift (routeLifted C f conj s).σ [dualAt b, b] ρ
  set B := (routeLifted C f conj s).lo ((routeLifted C f conj s).σ (dualAt b) * l) b
  have hσ : (routeLifted C f conj s).σ b * ((routeLifted C f conj s).σ (dualAt b) * l) = l := by
    change s (untypedLetter b) * (s (untypedLetter (dualAt b)) * l) = l
    rw [untypedLetter_dualAt]
    have hm := mate (untypedLetter b)
    simp only [dualLetter] at hm ⊢
    rw [hm, mul_inv_cancel_left]
  refine LiftedLetters.realisedAs_of_table (routeLifted C f conj s) (tu := [(C.datum f conj).dual B, B]) (tv := [])
    ?_ rfl (RecordDatum.realisedAs_cap (R := C.datum f conj) B)
    (fun _ i => match i with
      | [p, q] => if p = q then 1 else 0
      | _ => 0) ?_ ?_
  · rw [routeLifted_dual C s mate _ b, hσ]
    rfl
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    rw [C.capsGenuine hf]
    simp [idxList]
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    exact (C₀.capsGenuine hf₀ b x y).trans (by simp [idxList])

/-- **The untyped signature of the route**: the coupons, cups and caps of the untyped datum, on the datum letters of
the names. -/
def routeSignature (C₀ : EvenDatumCore K' e names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K) :
    CouponSignature (2 * names.length) :=
  (C₀.datum f conj).signature

/-- The matrices of the untyped signature of the route. -/
def routeMat (C₀ : EvenDatumCore K' e names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K) :
    ∀ k : Fin (routeSignature C₀ f conj).coupons,
      Matrix (WordIdx C₀.dim ((routeSignature C₀ f conj).output k))
        (WordIdx C₀.dim ((routeSignature C₀ f conj).input k)) L.K :=
  (C₀.datum f conj).signatureMat

/-- **Every coupon of the untyped signature of the route, at every right lift, is a diagram of the typed datum** (the
hypothesis `hmat` of `LiftedLetters.realisedAs_liftTerm`): the coupons of the untyped datum through the typed
coupons at that right lift, the genuine cups and caps through those of the typed letters. -/
theorem routeLifted_signature (C₀ : EvenDatumCore K' e names dimOf) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hlift : ∀ (k : Fin C₀.coupons) (ρ : Equiv.Perm R), ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable k)
    (ρ : Equiv.Perm R) (k : Fin (routeSignature C₀ f conj).coupons) :
    (C.datum f conj).RealisedAs
      ((routeLifted C f conj s).eWord ((routeSignature C₀ f conj).input k)
        (leftLift (routeLifted C f conj s).σ ((routeSignature C₀ f conj).input k) ρ))
      ((routeLifted C f conj s).eWord ((routeSignature C₀ f conj).output k)
        (leftLift (routeLifted C f conj s).σ ((routeSignature C₀ f conj).output k) ρ))
      (routeMat C₀ f conj k) := by
  by_cases h1 : k.val < C₀.coupons
  · have h1' : k.val < (C₀.datum f conj).coupons := h1
    refine LiftedLetters.realisedAs_ofHEq (routeLifted C f conj s)
      (u' := (C₀.couponWords ⟨k.val, h1⟩).1.map C₀.lo) (v' := (C₀.couponWords ⟨k.val, h1⟩).2.map C₀.lo)
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', dite_true]; rfl)
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', dite_true]; rfl)
      (RecordDatum.signatureMat_heq_coupon (C₀.datum f conj) k h1)
      (routeLifted_coupon C s C₀ hf φ hφ hlift ⟨k.val, h1⟩ ρ
        (fun o i => EvenDatumCore.coupon_entry C₀ hf₀ φ hφ ⟨k.val, h1⟩ o i))
  have h1' : ¬ k.val < (C₀.datum f conj).coupons := h1
  by_cases h2 : k.val < C₀.coupons + 2 * names.length
  · have h2' : k.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
    refine LiftedLetters.realisedAs_ofHEq (routeLifted C f conj s) (u' := [])
      (v' := [⟨k.val - C₀.coupons, by omega⟩, dualAt ⟨k.val - C₀.coupons, by omega⟩])
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_true, dite_false]; rfl)
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_true, dite_false]; rfl)
      (RecordDatum.signatureMat_heq_cup (C₀.datum f conj) k h1 h2)
      (routeLifted_cup C s C₀ mate hf₀ hf _ ρ)
  have h2' : ¬ k.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
  have hk : k.val < C₀.coupons + 2 * names.length + 2 * names.length := k.2
  refine LiftedLetters.realisedAs_ofHEq (routeLifted C f conj s)
    (u' := [dualAt ⟨k.val - C₀.coupons - 2 * names.length, by omega⟩,
      ⟨k.val - C₀.coupons - 2 * names.length, by omega⟩]) (v' := [])
    (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_false]; rfl)
    (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_false]; rfl)
    (RecordDatum.signatureMat_heq_cap (C₀.datum f conj) k h1 h2)
    (routeLifted_cap C s C₀ mate hf₀ hf _ ρ)

/-- **The typed coupons carry the untyped coupons at every right lift**: when every typed coupon is a coupon of the
typed datum with its words and entries, every untyped coupon at every right lift is one (the hypothesis `hlift`). -/
theorem typedCoupons_lift (C₀ : EvenDatumCore K' e names dimOf)
    (num : TypedCoupon R C₀.coupons names → Fin C.coupons)
    (hnum : ∀ c, C.couponWords (num c) = typedCouponWords s C₀.couponWords c ∧
      C.couponTable (num c) = typedCouponTable C₀.couponTable c)
    (k : Fin C₀.coupons) (ρ : Equiv.Perm R) : ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable k :=
  ⟨num (.inl (k, ρ)), hnum _⟩

/-- **The typed coupons carry the retypings**: when every typed coupon is a coupon of the typed datum with its words
and entries, the identity between any two typings of every letter is one (the hypothesis `hret`). -/
theorem typedCoupons_retype {coupons₀ : ℕ} (couponWords₀ : Fin coupons₀ → Word × Word)
    (couponTable₀ : Fin coupons₀ → List ℕ → List ℕ → K') (num : TypedCoupon R coupons₀ names → Fin C.coupons)
    (hnum : ∀ c, C.couponWords (num c) = typedCouponWords s couponWords₀ c ∧
      C.couponTable (num c) = typedCouponTable couponTable₀ c)
    (j : Fin (2 * names.length)) (l l' : Equiv.Perm R) : ∃ c : Fin C.coupons,
      C.couponWords c = ([typedLetter s (untypedLetter j) l], [typedLetter s (untypedLetter j) l']) ∧
      C.couponTable c = fun o i => if o = i then 1 else 0 :=
  ⟨num (.inr (nameOf j, orientOf j, l, l')), hnum _⟩

/-- **The lifted record of a closed expression of the route** (Lemma 15.18 and Section 14): the lifted term of the
untyped expression over the typed datum at the right lift `ρ`, read at the root `σ(h)` and the character `ζ_α`. -/
def routeLiftRecord (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf) {G : Type} [Fintype G]
    (Pi : Equiv.Perm R → G → Matrix ((C.datum f conj).Reg × (C.datum f conj).Reg)
      ((C.datum f conj).Reg × (C.datum f conj).Reg) L.K)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
    (ρ : Equiv.Perm R) (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers E) : L.K :=
  SymPlGH.Evaluation.Odd.Record.Expr.readRoot (C.datum f conj).comul (C.datum f conj).root (C.datum f conj).reading
    (SymPlGH.Evaluation.Odd.Record.Expr.liftTerm ((C.datum f conj).regAlgebra laws) (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMat C₀ f conj) Pi readers
      ((routeLifted C f conj s).liftedReader readers hreaders) ρ E ℓ)

/-- **The lifted record identity of the route** (Lemma 15.18 and Section 14): at every right lift, the lifted record
of a closed expression of the route sums to its value over the untyped datum, for resolutions summing to the identity
at every twist. -/
theorem routeLiftRecord_sum (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf) {G : Type}
    [Fintype G]
    (Pi : Equiv.Perm R → G → Matrix ((C.datum f conj).Reg × (C.datum f conj).Reg)
      ((C.datum f conj).Reg × (C.datum f conj).Reg) L.K)
    (complete : ∀ t, ∑ g, Pi t g = 1) (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
    (ρ : Equiv.Perm R) (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) [] []) :
    ∑ ℓ, routeLiftRecord C s laws C₀ Pi readers hreaders ρ E ℓ =
      SymPlGH.Evaluation.Odd.Record.Expr.value C₀.dim (routeMat C₀ f conj) E () () :=
  SymPlGH.Evaluation.Odd.Record.Expr.liftRecord_sum _ _ _ _ _ _ complete readers _
    (fun l a => (routeLifted C f conj s).liftedReader_sum laws readers hreaders l a) _ laws.special _ _
    laws.reading_root ρ E

end RouteRealisations

end SymPlGH.Record.Direct
