module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelReduced
public import SymPlGH.Even.Direct.Compile.CompileCupNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The caps around a cap layer as a composite of record terms

Lemma 15.23, Lemma 15.16 (the cups and caps of the letters are coupons of the datum and
pass the reference), Lemma 13.25.

The cup and the cap of every letter are coupons of the signature, natural by the naturality laws of the datum, so at
the label `1` their terms are their completions (`letter_cup_terms`, `exists_termX_ocap`). Hence the nested cup and the
nested cap of every word are composites of record terms (`termR_atUnit_cupWord`, `termR_atUnit_capWord`). The caps
around a cap layer (`capsAround`: the cap of `l^v l`, the identity of `u₀`, the adjoint of the cup of `r r^v`) are
the nested cap of `l` placed before `u₀` times the adjoint of the nested cup of `r` placed after `l^v l u₀`
(`capsAround_eq`), so they are a composite of record terms and adjoints (`termR_capsAround`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (datumCup datumCap datumCup_input datumCup_output datumCap_input datumCap_output
  naturalCoupon_datumCup naturalCoupon_datumCap)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The cups and caps of the letters are terms -/

/-- A coupon, recast along equalities of its words, whose value at the unit at the label `1` is a given map. -/
theorem exists_termX_of_heq (k : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (hu : R.signature.input k = u) (hv : R.signature.output k = v)
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (h : HEq (R.termX laws (Expr.coupon k) (1 : R.Perms)) Y) :
    ∃ (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e), R.termX laws e ℓ = Y := by
  subst hu hv
  exact ⟨Expr.coupon k, (1 : R.Perms), eq_of_heq h⟩

/-- Conjugation respects transport along equalities of words. -/
theorem heq_conjugate {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K}
    {M' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K} (h : HEq M M') :
    HEq (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M)
      (conjugate (wordPassage (R.refPassage laws) u') (wordPassage (R.refPassage laws) v') M') := by
  subst hu hv
  cases h
  rfl

/-- **The term of a natural coupon at the label `1` is its completion.** -/
theorem termX_coupon_one_of_natural (k : Fin R.signature.coupons) (hk : R.NaturalCoupon laws k) :
    R.termX laws (Expr.coupon k) (1 : R.Perms) =
      conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
        (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k) := by
  rw [termX_coupon, twistPart_of_twisted laws (R.twisted_one hk) 1]
  simp

/-- A cast along an equality of types is heterogeneously equal to the original. -/
alias heq_eq_mpr := SymPlGH.Evaluation.Odd.Record.heq_mpr

/-- The signature matrix of the cup coupon of `a` is the cup of `a`. -/
theorem heq_signatureMat_datumCup (a : Fin R.letters) : HEq (R.signatureMat (datumCup R a)) (R.cup a) := by
  have h1 : ¬(datumCup R a).val < R.coupons := by simp [datumCup]
  have h2 : (datumCup R a).val < R.coupons + R.letters := by simp [datumCup]
  have ha : (⟨(datumCup R a).val - R.coupons, by omega⟩ : Fin R.letters) = a := by ext; simp [datumCup]
  simp only [RecordDatum.signatureMat, h1, h2, ↓reduceDIte]
  refine (heq_eq_mpr _ _).trans ((heq_eq_mpr _ _).trans ?_)
  exact congr_arg_heq R.cup ha

/-- The signature matrix of the cap coupon of `a` is the cap of `a`. -/
theorem heq_signatureMat_datumCap (a : Fin R.letters) : HEq (R.signatureMat (datumCap R a)) (R.cap a) := by
  have h1 : ¬(datumCap R a).val < R.coupons := by simp [datumCap]; omega
  have h2 : ¬(datumCap R a).val < R.coupons + R.letters := by simp [datumCap]
  have hlt : (datumCap R a).val - R.coupons - R.letters < R.letters := by simp [datumCap]; omega
  have ha : (⟨(datumCap R a).val - R.coupons - R.letters, hlt⟩ : Fin R.letters) = a := by
    ext; simp [datumCap]; omega
  simp only [RecordDatum.signatureMat, h1, h2, ↓reduceDIte]
  refine (heq_eq_mpr _ _).trans ((heq_eq_mpr _ _).trans ?_)
  exact congr_arg_heq R.cap ha

/-- **The cup of every letter is, at the unit, a record term**: the cup coupon at the label `1`. -/
theorem letter_cup_terms : R.LetterCupTerms laws := fun a => by
  refine exists_termX_of_heq laws (datumCup R a) (datumCup_input R a) (datumCup_output R a) _ ?_
  rw [termX_coupon_one_of_natural laws _ (naturalCoupon_datumCup laws a), ocup, ocomplete,
    completion_eq_leftExtend, atUnit_leftExtend]
  exact heq_conjugate laws (datumCup_input R a) (datumCup_output R a) (heq_signatureMat_datumCup a)

/-- **The cap of every letter is, at the unit, a record term**: the cap coupon at the label `1`. -/
theorem exists_termX_ocap (a : Fin R.letters) :
    ∃ (e : Expr R.signature [R.dual a, a] []) (ℓ : Expr.Labels R.Perms R.readerCount e),
      R.termX laws e ℓ = atUnit (R.regAlgebra laws) (ocap laws a) := by
  refine exists_termX_of_heq laws (datumCap R a) (datumCap_input R a) (datumCap_output R a) _ ?_
  rw [termX_coupon_one_of_natural laws _ (naturalCoupon_datumCap laws a), ocap, ocomplete,
    completion_eq_leftExtend, atUnit_leftExtend]
  exact heq_conjugate laws (datumCap_input R a) (datumCap_output R a) (heq_signatureMat_datumCap a)

/-- **The nested cap of a word is, at the unit, a root-free composite of record terms.** -/
theorem termR_atUnit_capWord : ∀ w : List (Fin R.letters), TermR laws (atUnit (R.regAlgebra laws) (capWord laws w))
  | [] => by
    have h := termR_one laws ([] : List (Fin R.letters))
    rw [← atUnit_oid_one laws []] at h
    exact h
  | a :: w => by
    obtain ⟨e, ℓ, he⟩ := exists_termX_ocap laws a
    rw [capWord, ocomp, atUnit_compNode, atUnit_ocast, atUnit_otensor_oid_oid, ← he]
    refine TermR.mul (termR_atUnit_capWord w) ?_
    have hT : TermR laws (R.termX laws e ℓ : Matrix (R.Reg × WordIdx R.letterDim [])
        (R.Reg × WordIdx R.letterDim [R.dual a, a]) L.K) := TermR.term e ℓ
    exact TermR.cast (by simp [revDual_cons]) rfl (hT.sandwich laws (R.revDual w) w)

/-! ### Maps acting as the identity on the reference -/

variable (R) in
/-- **`1_R ⊗ M`**: a plain map acting as the identity on the reference. -/
def diagRef {V U : Type} (M : Matrix V U L.K) : Matrix (R.Reg × V) (R.Reg × U) L.K :=
  Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * M p.2 q.2

/-- The diagonal reference extension commutes with adjoints. -/
theorem adj_diagRef {V U : Type} (M : Matrix V U L.K) : R.adj (R.diagRef M) = R.diagRef (R.adj M) := by
  ext ⟨g, v⟩ ⟨g', w⟩
  simp only [diagRef, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_mul]
  by_cases h : g = g'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The kernel of `1_l ⊗ M ⊗ 1_r` in the coordinates of the words. -/
def sandKer (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    Matrix (WordIdx R.letterDim (l ++ (v ++ r))) (WordIdx R.letterDim (l ++ (u ++ r))) L.K :=
  fun z z' => (if (appendEquiv R.letterDim l (v ++ r) z).1 = (appendEquiv R.letterDim l (u ++ r) z').1
      then 1 else 0) *
    (M (appendEquiv R.letterDim v r (appendEquiv R.letterDim l (v ++ r) z).2).1
        (appendEquiv R.letterDim u r (appendEquiv R.letterDim l (u ++ r) z').2).1 *
      if (appendEquiv R.letterDim v r (appendEquiv R.letterDim l (v ++ r) z).2).2 =
        (appendEquiv R.letterDim u r (appendEquiv R.letterDim l (u ++ r) z').2).2 then 1 else 0)

/-- **`1_R ⊗ M` placed between identities** is `1_R ⊗ (1_l ⊗ M ⊗ 1_r)`: the passages of `l` cancel. -/
theorem sandwich_diagRef (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    R.sandwich laws l r (R.diagRef M) = R.diagRef (R.sandKer l r M) := by
  classical
  ext ⟨g, z⟩ ⟨g', z'⟩
  have hc := congrFun (congrFun (wordPassage (R.refPassage laws) l).cinv_c
    (g, (appendEquiv R.letterDim l (v ++ r) z).1)) (g', (appendEquiv R.letterDim l (u ++ r) z').1)
  simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hc
  simp only [sandwich, diagRef, sandKer, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, R.loopMap_apply, extendRight, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases h1 : (appendEquiv R.letterDim v r (appendEquiv R.letterDim l (v ++ r) z).2).2 =
      (appendEquiv R.letterDim u r (appendEquiv R.letterDim l (u ++ r) z').2).2
  · simp only [h1, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [mul_right_comm _ (M _ _) _, ← Finset.sum_mul]
    rw [hc]
    by_cases h2 : (appendEquiv R.letterDim l (v ++ r) z).1 = (appendEquiv R.letterDim l (u ++ r) z').1 <;>
      by_cases h3 : g = g' <;> simp [h2, h3]
  · simp [h1]

/-- The kernel of `M ⊗ 1_r`. -/
theorem sandKer_nil (r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) (z : WordIdx R.letterDim ([] ++ (v ++ r)))
    (z' : WordIdx R.letterDim ([] ++ (u ++ r))) :
    R.sandKer [] r M z z' = M (appendEquiv R.letterDim v r z).1 (appendEquiv R.letterDim u r z').1 *
      if (appendEquiv R.letterDim v r z).2 = (appendEquiv R.letterDim u r z').2 then 1 else 0 := by
  simp only [sandKer]
  rw [appendEquiv_nil_apply, appendEquiv_nil_apply]
  simp

/-- **The nested cap at the unit** is `1_R ⊗ cap_w`. -/
theorem atUnit_capWord (w : List (Fin R.letters)) :
    atUnit (R.regAlgebra laws) (capWord laws w) = R.diagRef (R.capFlat w) := by
  rw [capWord_eq laws]
  refine atUnit_ocomplete_of_natural laws (R.capFlat w) fun q p => ?_
  obtain ⟨⟨⟩, g⟩ := q
  obtain ⟨g', z⟩ := p
  have h := capFlat_wordC laws w g g' z
  rw [Fintype.sum_unique, wordPassage_c, wordPassage_c]
  change (wordC R.passage [] ((), g) (g', ())) * R.capFlat w () z =
    ∑ y, R.capFlat w () y * wordC R.passage (R.revDual w ++ w) (y, g) (g', z)
  rw [h]
  simp only [wordC, Matrix.of_apply]
  split_ifs <;> simp

/-- **The nested cup at the unit** is `1_R ⊗ cup_w`. -/
theorem atUnit_cupWord' (w : List (Fin R.letters)) :
    atUnit (R.regAlgebra laws) (cupWord laws w) = R.diagRef (R.cupFlat w) :=
  atUnit_cupWord laws w

/-! ### Recasts of maps along equalities of words -/

/-- A map recast along equalities of its words. -/
def castM {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K :=
  hu ▸ hv ▸ X

/-- Entries of a matrix cast along equalities of words. -/
theorem castM_apply {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (p : R.Reg × WordIdx R.letterDim v') (q : R.Reg × WordIdx R.letterDim u') :
    castM hu hv X p q = X (p.1, cast (congrArg (WordIdx R.letterDim) hv.symm) p.2)
      (q.1, cast (congrArg (WordIdx R.letterDim) hu.symm) q.2) := by
  subst hu hv
  rfl

/-- A record term cast along equalities of words is a record term. -/
theorem TermR.castM {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (h : TermR laws X) :
    TermR laws (castM hu hv X) :=
  TermR.cast hu hv h

/-! ### The caps around a cap layer -/

end RecordDatum

section Words

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The coordinates of `(p q) s` at `((a, b), c)`, read in `p (q s)`, are `(a, (b, c))`. -/
theorem capsIdx_assoc : ∀ (p q s : List (Fin n)) (a : WordIdx dim p) (b : WordIdx dim q) (c : WordIdx dim s),
    cast (congrArg (WordIdx dim) (List.append_assoc p q s))
        ((appendEquiv dim (p ++ q) s).symm ((appendEquiv dim p q).symm (a, b), c)) =
      (appendEquiv dim p (q ++ s)).symm (a, (appendEquiv dim q s).symm (b, c))
  | [], q, s, a, b, c => by
    simp only [cast_eq]
    rfl
  | x :: p, q, s, a, b, c => by
    obtain ⟨i, a⟩ := a
    have ih := capsIdx_assoc p q s a b c
    change cast (congrArg (WordIdx dim) (List.append_assoc (x :: p) q s))
      ((i, (appendEquiv dim (p ++ q) s).symm ((appendEquiv dim p q).symm (a, b), c)) :
        WordIdx dim (x :: ((p ++ q) ++ s))) = (i, (appendEquiv dim p (q ++ s)).symm (a, (appendEquiv dim q s).symm (b, c)))
    rw [wordIdx_cast_cons dim x (List.append_assoc (x :: p) q s) i, ih]

/-- The coordinates of `p (q s)` at `(a, (b, c))`, read in `(p q) s`, are `((a, b), c)`. -/
theorem capsIdx_assoc_symm (p q s : List (Fin n)) (a : WordIdx dim p) (b : WordIdx dim q) (c : WordIdx dim s) :
    cast (congrArg (WordIdx dim) (List.append_assoc p q s).symm)
        ((appendEquiv dim p (q ++ s)).symm (a, (appendEquiv dim q s).symm (b, c))) =
      (appendEquiv dim (p ++ q) s).symm ((appendEquiv dim p q).symm (a, b), c) := by
  rw [← capsIdx_assoc dim p q s a b c, cast_cast, cast_eq]

/-- The coordinates of `v` read in `v []`. -/
theorem capsIdx_nil : ∀ (v : List (Fin n)) (x : WordIdx dim v),
    cast (congrArg (WordIdx dim) (List.append_nil v).symm) x = (appendEquiv dim v []).symm (x, ())
  | [], x => by simp only [cast_eq]; rfl
  | a :: v, x => by
    obtain ⟨i, x⟩ := x
    have ih := capsIdx_nil v x
    change cast (congrArg (WordIdx dim) (List.append_nil (a :: v)).symm) ((i, x) : WordIdx dim (a :: v)) =
      (i, (appendEquiv dim v []).symm (x, ()))
    rw [wordIdx_cast_cons dim a (List.append_nil (a :: v)).symm i, ih]

/-- The index identification of the caps around the empty word sends `x` to `(x, ())`. -/
theorem capsIdx_nil_apply (v : List (Fin n)) (x : WordIdx dim v) :
    appendEquiv dim v (([] : List (Fin n)) ++ ([] : List (Fin n))) ((appendEquiv dim v []).symm (x, ())) = (x, ()) :=
  Equiv.apply_symm_apply _ _

/-- The index identification of the caps commutes with casting along an equality of the right
    words. -/
theorem capsIdx_right (p : List (Fin n)) {r r' : List (Fin n)} (h : r = r') (a : WordIdx dim p)
    (b : WordIdx dim r) :
    cast (congrArg (WordIdx dim) (congrArg (p ++ ·) h)) ((appendEquiv dim p r).symm (a, b)) =
      (appendEquiv dim p r').symm (a, cast (congrArg (WordIdx dim) h) b) := by
  subst h; rfl

/-- **The coordinates of the bent word of a cap layer, regrouped as `(l^v (l u₀)) ((r r^v) [])`.** -/
theorem capsIdx_bent (rl l u r rr : List (Fin n))
    (h : rl ++ (((l ++ u) ++ r) ++ rr) = (rl ++ (l ++ u)) ++ ((r ++ rr) ++ ([] : List (Fin n))))
    (xb : WordIdx dim rl) (a : WordIdx dim (l ++ u)) (z : WordIdx dim r) (zb : WordIdx dim rr) :
    cast (congrArg (WordIdx dim) h) ((appendEquiv dim rl (((l ++ u) ++ r) ++ rr)).symm
          (xb, (appendEquiv dim ((l ++ u) ++ r) rr).symm ((appendEquiv dim (l ++ u) r).symm (a, z), zb))) =
      (appendEquiv dim (rl ++ (l ++ u)) ((r ++ rr) ++ ([] : List (Fin n)))).symm
        ((appendEquiv dim rl (l ++ u)).symm (xb, a),
          (appendEquiv dim (r ++ rr) []).symm ((appendEquiv dim r rr).symm (z, zb), ())) := by
  have e1 : ((l ++ u) ++ r) ++ rr = (l ++ u) ++ (r ++ rr) := List.append_assoc _ _ _
  have e2 : (rl ++ (l ++ u)) ++ (r ++ rr) = rl ++ ((l ++ u) ++ (r ++ rr)) := List.append_assoc _ _ _
  have e3 : r ++ rr = (r ++ rr) ++ ([] : List (Fin n)) := (List.append_nil _).symm
  have hcast : cast (congrArg (WordIdx dim) h) = cast (congrArg (WordIdx dim) (congrArg ((rl ++ (l ++ u)) ++ ·) e3)) ∘
      cast (congrArg (WordIdx dim) e2.symm) ∘ cast (congrArg (WordIdx dim) (congrArg (rl ++ ·) e1)) := by
    funext x
    simp only [Function.comp_apply, cast_cast]
  rw [hcast, Function.comp_apply, Function.comp_apply, capsIdx_right dim rl e1, capsIdx_assoc dim (l ++ u) r rr a z zb,
    ← capsIdx_assoc dim rl (l ++ u) (r ++ rr) xb a ((appendEquiv dim r rr).symm (z, zb)), cast_cast, cast_cast,
    capsIdx_right dim (rl ++ (l ++ u)) e3, capsIdx_nil]

end Words

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The left factor of the caps around a cap layer: the nested cap of `l` before `u₀`. -/
def capsLeft (l u : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim (R.revDual l ++ (l ++ u))) L.K :=
  castM (List.append_assoc (R.revDual l) l u) rfl
    (R.sandwich laws [] u (atUnit (R.regAlgebra laws) (capWord laws l)))

/-- The right factor of the caps around a cap layer: the adjoint of the nested cup of `r` after `l^v l u₀`. -/
def capsRight (l u r : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim (R.revDual l ++ (l ++ u)))
      (R.Reg × WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r))) L.K :=
  castM (by simp) (List.append_nil _)
    (R.sandwich laws (R.revDual l ++ (l ++ u)) [] (R.adj (atUnit (R.regAlgebra laws) (cupWord laws r))))

/-- The left caps around a layer form a record term. -/
theorem termR_capsLeft (l u : List (Fin R.letters)) : TermR laws (capsLeft laws l u) :=
  TermR.castM laws _ _ ((termR_atUnit_capWord laws l).sandwich laws [] u)

/-- The right caps around a layer form a record term. -/
theorem termR_capsRight (l u r : List (Fin R.letters)) : TermR laws (capsRight laws l u r) :=
  TermR.castM laws _ _ ((termR_atUnit_cupWord laws (letter_cup_terms laws) r).adj.sandwich laws _ [])

/-- Entrywise formula for the left caps. -/
theorem capsLeft_apply (l u : List (Fin R.letters)) (g : R.Reg) (y : WordIdx R.letterDim u) (h : R.Reg)
    (xb : WordIdx R.letterDim (R.revDual l)) (x : WordIdx R.letterDim l) (y₀ : WordIdx R.letterDim u) :
    capsLeft laws l u (g, y) (h, (appendEquiv R.letterDim (R.revDual l) (l ++ u)).symm
        (xb, (appendEquiv R.letterDim l u).symm (x, y₀))) =
      (if g = h then 1 else 0) * (R.capMat l xb x * if y = y₀ then 1 else 0) := by
  rw [capsLeft, castM_apply, atUnit_capWord, sandwich_diagRef]
  simp only [diagRef, Matrix.of_apply, cast_eq, capsIdx_assoc_symm]
  rw [sandKer_nil]
  simp only [Equiv.apply_symm_apply, capFlat]
  rfl

/-- Entrywise formula for the right caps. -/
theorem capsRight_apply (l u r : List (Fin R.letters)) (h : R.Reg) (m : WordIdx R.letterDim (R.revDual l ++ (l ++ u)))
    (g' : R.Reg) (xb : WordIdx R.letterDim (R.revDual l)) (x : WordIdx R.letterDim l) (y₀ : WordIdx R.letterDim u)
    (z : WordIdx R.letterDim r) (zb : WordIdx R.letterDim (R.revDual r)) :
    capsRight laws l u r (h, m) (g', (R.bentEquiv l u r).symm (xb, (((x, y₀), z), zb))) =
      (if h = g' then 1 else 0) *
        ((if m = (appendEquiv R.letterDim (R.revDual l) (l ++ u)).symm (xb, (appendEquiv R.letterDim l u).symm (x, y₀))
          then 1 else 0) * R.conj (R.cupMat r z zb)) := by
  rw [capsRight, castM_apply, atUnit_cupWord', adj_diagRef, sandwich_diagRef]
  simp only [diagRef, Matrix.of_apply]
  congr 1
  have ht : (R.bentEquiv l u r).symm (xb, (((x, y₀), z), zb)) =
      (appendEquiv R.letterDim (R.revDual l) (((l ++ u) ++ r) ++ R.revDual r)).symm
        (xb, (appendEquiv R.letterDim ((l ++ u) ++ r) (R.revDual r)).symm
          ((appendEquiv R.letterDim (l ++ u) r).symm ((appendEquiv R.letterDim l u).symm (x, y₀), z), zb)) := by
    rfl
  rw [ht]
  simp only [sandKer]
  rw [capsIdx_bent R.letterDim (R.revDual l) l u r (R.revDual r) (by simp), capsIdx_nil, capsIdx_nil_apply]
  simp only [Equiv.apply_symm_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, cupFlat,
    ↓reduceIte, mul_one]

/-- **The caps around a cap layer are the nested cap of `l` before `u₀` times the adjoint of the nested cup of `r`
after `l^v l u₀`.** -/
theorem capsAround_eq (l u r : List (Fin R.letters)) :
    R.capsAround l u r = capsLeft laws l u * capsRight laws l u r := by
  classical
  ext ⟨g, y⟩ ⟨g', t⟩
  obtain ⟨⟨xb, ⟨⟨x, y₀⟩, z⟩, zb⟩, rfl⟩ : ∃ s, (R.bentEquiv l u r).symm s = t :=
    ⟨R.bentEquiv l u r t, Equiv.symm_apply_apply _ t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [capsRight_apply laws]
  rw [Finset.sum_eq_single g' (fun h _ hh => by simp [hh]) (by simp)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single ((appendEquiv R.letterDim (R.revDual l) (l ++ u)).symm
      (xb, (appendEquiv R.letterDim l u).symm (x, y₀))) (fun m _ hm => by simp [hm]) (by simp)]
  simp only [↓reduceIte, capsLeft_apply laws]
  simp only [capsAround, Matrix.of_apply, Equiv.apply_symm_apply]
  by_cases hy : y = y₀
  · subst hy
    simp only [↓reduceIte]
    ring
  · have hy' : ¬ y₀ = y := fun h => hy h.symm
    simp only [hy, hy', ↓reduceIte]
    ring

/-- **The caps around a cap layer are a composite of record terms and adjoints.** -/
theorem termR_capsAround (l u r : List (Fin R.letters)) : TermR laws (R.capsAround l u r) := by
  rw [capsAround_eq laws]
  exact TermR.mul (termR_capsLeft laws l u) (termR_capsRight laws l u r)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
