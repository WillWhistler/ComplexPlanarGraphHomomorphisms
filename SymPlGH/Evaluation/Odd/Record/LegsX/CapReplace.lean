module

public import SymPlGH.Evaluation.Odd.Record.LegsX.Record
public import SymPlGH.Evaluation.Odd.Record.CapsUseCompile
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.ExprMirror
public import SymPlGH.Evaluation.Odd.Record.WordSnake
public import SymPlGH.Evaluation.Odd.Record.Legs.PairsDual

/-!
# Replacing the expanded caps by the nested caps of the expanded words

Lemmas 15.17 and 15.18 (the outside arcs
capped by the genuine dualities), Lemma 15.18.

The nested caps of a word `w` of letters of a datum `E` between the words `l` and `r` (`RecordDatum.nestedCaps`) are
the caps of the letters of `w`, innermost first; they form a cap system of caps of letters
(`RecordDatum.capsWith_nestedCaps`), and their value is the nested cap matrix of `w` (`RecordDatum.value_nestedCaps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace LegsX

section Split

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The coordinates of `l ++ m ++ r` split into those of the three parts. -/
def split3 (l m r : List (Fin n)) : WordIdx dim (l ++ m ++ r) ≃ WordIdx dim l × WordIdx dim m × WordIdx dim r :=
  ((appendEquiv dim (l ++ m) r).trans (Equiv.prodCongr (appendEquiv dim l m) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)

theorem split3_symm_apply (l m r : List (Fin n)) (yl : WordIdx dim l) (ym : WordIdx dim m) (yr : WordIdx dim r) :
    (split3 dim l m r).symm (yl, ym, yr) =
      (appendEquiv dim (l ++ m) r).symm ((appendEquiv dim l m).symm (yl, ym), yr) :=
  rfl

/-- The coordinates of `l ++ [] ++ r` split into those of the two parts. -/
def splitNil (l r : List (Fin n)) : WordIdx dim (l ++ [] ++ r) ≃ WordIdx dim l × WordIdx dim r :=
  (split3 dim l [] r).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd _))

theorem splitNil_symm_apply (l r : List (Fin n)) (yl : WordIdx dim l) (yr : WordIdx dim r) :
    (splitNil dim l r).symm (yl, yr) = (split3 dim l [] r).symm (yl, (), yr) := rfl

theorem cast_cons_mk {x : Fin n} {L L' : List (Fin n)} (h : x :: L = x :: L') (i : Fin (dim x))
    (Z : WordIdx dim L) (Z' : WordIdx dim L') (hZ : cast (congrArg (WordIdx dim) (List.cons.inj h).2) Z = Z') :
    cast (congrArg (WordIdx dim) h) ((i, Z) : WordIdx dim (x :: L)) = ((i, Z') : WordIdx dim (x :: L')) := by
  rw [wordIdx_cast_cons dim x h i Z, hZ]

/-- **The empty middle**: the coordinates of `l ++ [] ++ r` read on `l ++ r`. -/
theorem cast_split3_nil : ∀ (l r : List (Fin n)) (h : l ++ [] ++ r = l ++ r) (yl : WordIdx dim l)
    (yr : WordIdx dim r),
    cast (congrArg (WordIdx dim) h) ((split3 dim l [] r).symm (yl, (), yr)) = (appendEquiv dim l r).symm (yl, yr)
  | [], _, _, _, _ => rfl
  | _ :: l, r, h, (i, yl), yr => cast_cons_mk dim h i _ _ (cast_split3_nil l r (List.cons.inj h).2 yl yr)

theorem cast_split3_assoc_nil : ∀ (A B r : List (Fin n)) (h : A ++ [] ++ (B ++ r) = (A ++ B) ++ r)
    (ya : WordIdx dim A) (yb : WordIdx dim B) (yr : WordIdx dim r),
    cast (congrArg (WordIdx dim) h) ((split3 dim A [] (B ++ r)).symm (ya, (), (appendEquiv dim B r).symm (yb, yr))) =
      (appendEquiv dim (A ++ B) r).symm ((appendEquiv dim A B).symm (ya, yb), yr)
  | [], _, _, _, _, _, _ => rfl
  | _ :: A, B, r, h, (i, ya), yb, yr =>
    cast_cons_mk dim h i _ _ (cast_split3_assoc_nil A B r (List.cons.inj h).2 ya yb yr)

/-- **The nested reassociation**: the coordinates of `(l ++ A) ++ [] ++ (B ++ r)` read on `l ++ (A ++ B) ++ r`. -/
theorem cast_split3_assoc : ∀ (l A B r : List (Fin n)) (h : (l ++ A) ++ [] ++ (B ++ r) = l ++ (A ++ B) ++ r)
    (yl : WordIdx dim l) (ya : WordIdx dim A) (yb : WordIdx dim B) (yr : WordIdx dim r),
    cast (congrArg (WordIdx dim) h) ((split3 dim (l ++ A) [] (B ++ r)).symm
        ((appendEquiv dim l A).symm (yl, ya), (), (appendEquiv dim B r).symm (yb, yr))) =
      (split3 dim l (A ++ B) r).symm (yl, (appendEquiv dim A B).symm (ya, yb), yr)
  | [], A, B, r, h, (), ya, yb, yr => cast_split3_assoc_nil dim A B r h ya yb yr
  | _ :: l, A, B, r, h, (i, yl), ya, yb, yr =>
    cast_cons_mk dim h i _ _ (cast_split3_assoc l A B r (List.cons.inj h).2 yl ya yb yr)

theorem cast_split3_pair_nil : ∀ (A B r : List (Fin n)) (x y : Fin n)
    (h : ((A ++ [x]) ++ y :: B) ++ r = A ++ [x, y] ++ (B ++ r))
    (ya : WordIdx dim A) (yx : Fin (dim x)) (yy : Fin (dim y)) (yb : WordIdx dim B) (yr : WordIdx dim r),
    cast (congrArg (WordIdx dim) h) ((appendEquiv dim ((A ++ [x]) ++ y :: B) r).symm
        ((appendEquiv dim (A ++ [x]) (y :: B)).symm ((appendEquiv dim A [x]).symm (ya, (yx, ())), (yy, yb)), yr)) =
      (split3 dim A [x, y] (B ++ r)).symm (ya, (yx, (yy, ())), (appendEquiv dim B r).symm (yb, yr))
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: A, B, r, x, y, h, (i, ya), yx, yy, yb, yr =>
    cast_cons_mk dim h i _ _ (cast_split3_pair_nil A B r x y (List.cons.inj h).2 ya yx yy yb yr)

/-- **The cap reassociation**: the coordinates of `l ++ ((A ++ [x]) ++ y :: B) ++ r` read on
`(l ++ A) ++ [x, y] ++ (B ++ r)`. -/
theorem cast_split3_pair : ∀ (l A B r : List (Fin n)) (x y : Fin n)
    (h : l ++ ((A ++ [x]) ++ y :: B) ++ r = (l ++ A) ++ [x, y] ++ (B ++ r))
    (yl : WordIdx dim l) (ya : WordIdx dim A) (yx : Fin (dim x)) (yy : Fin (dim y)) (yb : WordIdx dim B)
    (yr : WordIdx dim r),
    cast (congrArg (WordIdx dim) h) ((split3 dim l ((A ++ [x]) ++ y :: B) r).symm
        (yl, (appendEquiv dim (A ++ [x]) (y :: B)).symm ((appendEquiv dim A [x]).symm (ya, (yx, ())), (yy, yb)),
          yr)) =
      (split3 dim (l ++ A) [x, y] (B ++ r)).symm
        ((appendEquiv dim l A).symm (yl, ya), (yx, (yy, ())), (appendEquiv dim B r).symm (yb, yr))
  | [], A, B, r, x, y, h, (), ya, yx, yy, yb, yr => cast_split3_pair_nil dim A B r x y h ya yx yy yb yr
  | _ :: l, A, B, r, x, y, h, (i, yl), ya, yx, yy, yb, yr =>
    cast_cons_mk dim h i _ _ (cast_split3_pair l A B r x y (List.cons.inj h).2 yl ya yx yy yb yr)

/-- The cap reassociation, with the first part read through an equality `A ++ [x] = A'`. -/
theorem cast_split3_pair' (l A A' B r : List (Fin n)) (x y : Fin n) (hA : A ++ [x] = A')
    (h : l ++ (A' ++ y :: B) ++ r = (l ++ A) ++ [x, y] ++ (B ++ r))
    (yl : WordIdx dim l) (ya : WordIdx dim A) (yx : Fin (dim x)) (yy : Fin (dim y)) (yb : WordIdx dim B)
    (yr : WordIdx dim r) :
    cast (congrArg (WordIdx dim) h) ((split3 dim l (A' ++ y :: B) r).symm
        (yl, (appendEquiv dim A' (y :: B)).symm
          (cast (congrArg (WordIdx dim) hA) ((appendEquiv dim A [x]).symm (ya, (yx, ()))), (yy, yb)), yr)) =
      (split3 dim (l ++ A) [x, y] (B ++ r)).symm
        ((appendEquiv dim l A).symm (yl, ya), (yx, (yy, ())), (appendEquiv dim B r).symm (yb, yr)) := by
  subst hA
  exact cast_split3_pair dim l A B r x y h yl ya yx yy yb yr

end Split

section Layer

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {𝕜 : Type} [CommRing 𝕜]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **A map between `l` and `r`**, on split coordinates. -/
theorem value_layer (l u v r : List (Fin n)) (X : Expr S u v) (zl : WordIdx dim l) (zv : WordIdx dim v)
    (zr : WordIdx dim r) (yl : WordIdx dim l) (yu : WordIdx dim u) (yr : WordIdx dim r) :
    Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))
        ((split3 dim l v r).symm (zl, zv, zr)) ((split3 dim l u r).symm (yl, yu, yr)) =
      (if zl = yl then 1 else 0) * Expr.value dim mat X zv yu * (if zr = yr then 1 else 0) := by
  simp only [split3_symm_apply, Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.apply_symm_apply, Matrix.one_apply]

/-- **A cap between `l` and `r` followed by `rest`**, on split coordinates. -/
theorem value_capLayer (l u r : List (Fin n)) (X : Expr S u []) (rest : Expr S (l ++ [] ++ r) [])
    (yl : WordIdx dim l) (yu : WordIdx dim u) (yr : WordIdx dim r) :
    Expr.value dim mat (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest) ()
        ((split3 dim l u r).symm (yl, yu, yr)) =
      Expr.value dim mat rest () ((splitNil dim l r).symm (yl, yr)) * Expr.value dim mat X () yu := by
  show (Expr.value dim mat rest * Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))) () _ = _
  rw [Matrix.mul_apply, ← (splitNil dim l r).symm.sum_comp, Fintype.sum_prod_type]
  have e : ∀ (zl : WordIdx dim l) (zr : WordIdx dim r),
      Expr.value dim mat rest () ((splitNil dim l r).symm (zl, zr)) *
          Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ((splitNil dim l r).symm (zl, zr))
            ((split3 dim l u r).symm (yl, yu, yr)) =
        if zr = yr then (if zl = yl then Expr.value dim mat rest () ((splitNil dim l r).symm (zl, zr)) *
          Expr.value dim mat X () yu else 0) else 0 := by
    intro zl zr
    rw [splitNil_symm_apply, value_layer]
    split_ifs <;> ring
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Layer

end LegsX

namespace RecordDatum

variable {L : ExactFieldPresentation} (E : RecordDatum L)

/-- The cap coupon of the letter `b` on the word `[b^v, b]`. -/
def capX (b : Fin E.letters) : Expr E.signature [E.dual b, b] [] :=
  castExpr (E.capSig_input b) (E.capSig_output b) (Expr.coupon (E.capSig b))

theorem signatureMat_cast_heq (k : Fin E.signature.coupons) {u v : List (Fin E.letters)}
    (hu : E.signature.input k = u) (hv : E.signature.output k = v)
    (M : Matrix (WordIdx E.letterDim v) (WordIdx E.letterDim u) L.K) (hM : HEq (E.signatureMat k) M)
    (y : WordIdx E.letterDim v) (x : WordIdx E.letterDim u) :
    E.signatureMat k (cast (congrArg (WordIdx E.letterDim) hv.symm) y)
      (cast (congrArg (WordIdx E.letterDim) hu.symm) x) = M y x := by
  subst hu hv
  obtain rfl := eq_of_heq hM
  rfl

theorem value_capX (b : Fin E.letters) (y : Fin (E.letterDim (E.dual b))) (x : Fin (E.letterDim b)) :
    Expr.value E.letterDim E.signatureMat (E.capX b) () (y, (x, ())) = E.cap b () (y, (x, ())) := by
  unfold capX
  rw [value_castExpr]
  exact E.signatureMat_cast_heq (E.capSig b) (E.capSig_input b) (E.capSig_output b) (E.cap b)
    (E.signatureMat_capSig b) () (y, (x, ()))

/-- The value of a cap coupon of the signature whose matrix is the cap of the letter `a`. -/
theorem value_capCoupon (k : Fin E.signature.coupons) (hk : E.signature.output k = []) (a : Fin E.letters)
    (ha : E.signature.input k = [E.dual a, a]) (hmat : HEq (E.signatureMat k) (E.cap a))
    (y : Fin (E.letterDim (E.dual a))) (x : Fin (E.letterDim a)) :
    Expr.value E.letterDim E.signatureMat (hk ▸ Expr.coupon k : Expr E.signature (E.signature.input k) []) ()
        (cast (congrArg (WordIdx E.letterDim) ha.symm) (y, (x, ()))) = E.cap a () (y, (x, ())) := by
  rw [Legs.eqRec_cod_eq_castExpr, value_castExpr, cast_eq]
  exact E.signatureMat_cast_heq k ha hk (E.cap a) hmat () (y, (x, ()))

/-- The cap of the letter `b` between `l` and `r`, followed by `rest`. -/
def capStepAt (l r : List (Fin E.letters)) (b : Fin E.letters) (rest : Expr E.signature (l ++ [] ++ r) []) :
    Expr E.signature (l ++ [E.dual b, b] ++ r) [] :=
  Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) (E.capX b)) (Expr.id r)) rest

theorem nestedCaps_nil_eq (l r : List (Fin E.letters)) : l ++ r = l ++ (E.revDual [] ++ []) ++ r := by
  simp [revDual]

theorem nestedCaps_cons_eq (l r w : List (Fin E.letters)) (b : Fin E.letters) :
    (l ++ E.revDual w) ++ [E.dual b, b] ++ (w ++ r) = l ++ (E.revDual (b :: w) ++ b :: w) ++ r := by
  rw [revDual_cons]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem nestedCaps_rest_eq (l r w : List (Fin E.letters)) :
    l ++ (E.revDual w ++ w) ++ r = (l ++ E.revDual w) ++ [] ++ (w ++ r) := by
  simp only [List.append_assoc, List.nil_append]

/-- **The nested caps of a word `w` between `l` and `r`**, innermost first, followed by `rest`. -/
def nestedCaps (l r : List (Fin E.letters)) :
    ∀ w : List (Fin E.letters), Expr E.signature (l ++ r) [] → Expr E.signature (l ++ (E.revDual w ++ w) ++ r) []
  | [], rest => castExpr (E.nestedCaps_nil_eq l r) rfl rest
  | b :: w, rest => castExpr (E.nestedCaps_cons_eq l r w b) rfl
      (E.capStepAt (l ++ E.revDual w) (w ++ r) b (castExpr (E.nestedCaps_rest_eq l r w) rfl (nestedCaps l r w rest)))

/-- **The nested caps use the caps of the letters.** -/
theorem capsWith_nestedCaps {P : Fin E.signature.coupons → Prop} (hP : ∀ b, P (E.capSig b))
    (l r : List (Fin E.letters)) : ∀ (w : List (Fin E.letters)) (rest : Expr E.signature (l ++ r) []),
      CapsWith E.signature P rest → CapsWith E.signature P (E.nestedCaps l r w rest)
  | [], _, h => h.castDom _
  | b :: w, rest, h => (CapsWith.castCap (E.capSig b) (E.capSig_input b) (E.capSig_output b) (hP b)
      ((capsWith_nestedCaps hP l r w rest h).castDom _)).castDom _

/-- **The value of the nested caps of a word** is the nested cap matrix of the word, after `rest`. -/
theorem value_nestedCaps (l r : List (Fin E.letters)) : ∀ (w : List (Fin E.letters))
    (rest : Expr E.signature (l ++ r) []) (yl : WordIdx E.letterDim l) (yd : WordIdx E.letterDim (E.revDual w))
    (yw : WordIdx E.letterDim w) (yr : WordIdx E.letterDim r),
    Expr.value E.letterDim E.signatureMat (E.nestedCaps l r w rest) ()
        ((LegsX.split3 E.letterDim l (E.revDual w ++ w) r).symm
          (yl, (appendEquiv E.letterDim (E.revDual w) w).symm (yd, yw), yr)) =
      Expr.value E.letterDim E.signatureMat rest () ((appendEquiv E.letterDim l r).symm (yl, yr)) *
        E.capMat w yd yw
  | [], rest, yl, (), (), yr => by
    show Expr.value E.letterDim E.signatureMat (castExpr (E.nestedCaps_nil_eq l r) rfl rest) () _ =
      _ * (1 : Matrix Unit Unit L.K) () ()
    rw [value_castExpr, cast_eq, Matrix.one_apply_eq, mul_one]
    congr 1
    exact LegsX.cast_split3_nil E.letterDim l r (E.nestedCaps_nil_eq l r).symm yl yr
  | b :: w, rest, yl, yd, (yb, yw), yr => by
    obtain ⟨⟨yd', ydb⟩, rfl⟩ := (E.revSplit b w).symm.surjective yd
    have hcap : E.capMat (b :: w) ((E.revSplit b w).symm (yd', ydb)) (yb, yw) =
        E.capMat w yd' yw * E.cap b () (ydb, (yb, ())) := by
      show E.capMat w ((E.revSplit b w) ((E.revSplit b w).symm (yd', ydb))).1 yw *
          E.cap b () (((E.revSplit b w) ((E.revSplit b w).symm (yd', ydb))).2, (yb, ())) = _
      rw [Equiv.apply_symm_apply]
    rw [hcap]
    show Expr.value E.letterDim E.signatureMat (castExpr (E.nestedCaps_cons_eq l r w b) rfl
      (E.capStepAt (l ++ E.revDual w) (w ++ r) b
        (castExpr (E.nestedCaps_rest_eq l r w) rfl (E.nestedCaps l r w rest)))) () _ = _
    rw [value_castExpr, cast_eq, revSplit_symm_apply,
      LegsX.cast_split3_pair' E.letterDim l (E.revDual w) (E.revDual (b :: w)) w r (E.dual b) b
        (revDual_cons b w).symm (E.nestedCaps_cons_eq l r w b).symm,
      capStepAt, LegsX.value_capLayer, value_capX, value_castExpr, cast_eq, LegsX.splitNil_symm_apply,
      LegsX.cast_split3_assoc E.letterDim l (E.revDual w) w r (E.nestedCaps_rest_eq l r w).symm,
      value_nestedCaps l r w rest yl yd' yw yr, mul_assoc]

end RecordDatum

namespace LegsX

section WordIsoSplit

variable {n m : ℕ} {dt : Fin m → ℕ} {dim : Fin n → ℕ} {𝕜 : Type} [CommRing 𝕜] (word : Fin n → List (Fin m))
  (iso : ∀ a, Matrix (WordIdx dt (word a)) (Fin (dim a)) 𝕜)

/-- **The expansion map of `l ++ u ++ r`** on split coordinates. -/
theorem wordIso_split3 (l u r : List (Fin n)) (U : List (Fin m)) (hU : U = flatWord word u)
    (h : flatWord word l ++ U ++ flatWord word r = flatWord word (l ++ u ++ r))
    (yl : WordIdx dt (flatWord word l)) (yu : WordIdx dt U) (yr : WordIdx dt (flatWord word r))
    (xl : WordIdx dim l) (xu : WordIdx dim u) (xr : WordIdx dim r) :
    wordIso dt dim word iso (l ++ u ++ r)
        (cast (congrArg (WordIdx dt) h) ((split3 dt (flatWord word l) U (flatWord word r)).symm (yl, yu, yr)))
        ((split3 dim l u r).symm (xl, xu, xr)) =
      wordIso dt dim word iso l yl xl * wordIso dt dim word iso u (cast (congrArg (WordIdx dt) hU) yu) xu *
        wordIso dt dim word iso r yr xr := by
  subst hU
  rw [cast_eq, wordIso_append, split3_symm_apply dim, Equiv.apply_symm_apply, ← appendEquiv_cast_flat, cast_cast,
    split3_symm_apply dt,
    appendEquiv_symm_cast_left dt (flatWord word r) (flatWord_append word l u).symm, Equiv.apply_symm_apply,
    wordIso_append, Equiv.apply_symm_apply, ← appendEquiv_cast_flat, cast_cast, cast_eq, Equiv.apply_symm_apply]

end WordIsoSplit

section Replace

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} (M : R.LegMapTo R')

theorem capReplace_restEq (l r : List (Fin R.letters)) :
    flatWord M.word (l ++ [] ++ r) = flatWord M.word l ++ flatWord M.word r := by
  rw [List.append_nil, flatWord_append]

theorem capReplace_stepEq (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (l r : List (Fin R.letters))
    (k : Fin R.signature.coupons) (a : Fin R.letters) (ha : R.signature.input k = [R.dual a, a]) :
    flatWord M.word l ++ (R'.revDual (M.word a) ++ M.word a) ++ flatWord M.word r =
      flatWord M.word (l ++ R.signature.input k ++ r) := by
  rw [ha, flatWord_append, flatWord_append, flatWord_cons, flatWord_singleton, hword]

/-- **The cap replacement** (Lemmas 15.17 and 15.18): `c'` is the cap system `c` over `R` with every cap of a letter
`a` replaced by the nested caps over `R'` of the word of `a`. -/
inductive CapReplace (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) :
    ∀ {u : List (Fin R.letters)}, Expr R.signature u [] → Expr R'.signature (flatWord M.word u) [] → Prop
  | done : CapReplace hword (Expr.id []) (Expr.id [])
  | step {l r : List (Fin R.letters)} (k : Fin R.signature.coupons) (hk : R.signature.output k = [])
      (a : Fin R.letters) (ha : R.signature.input k = [R.dual a, a]) (hmat : HEq (R.signatureMat k) (R.cap a))
      {rest : Expr R.signature (l ++ [] ++ r) []}
      {rest' : Expr R'.signature (flatWord M.word (l ++ [] ++ r)) []} :
      CapReplace hword rest rest' →
      CapReplace hword
        (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest)
        (castExpr (capReplace_stepEq M hword l r k a ha) rfl
          (R'.nestedCaps (flatWord M.word l) (flatWord M.word r) (M.word a)
            (castExpr (capReplace_restEq M l r) rfl rest')))

/-- **The genuine dual of a leg map**: the nested cap of the word of a letter, read on the maps of the dual letter and
of the letter, is the cap of the letter. -/
def GenuineDual (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) : Prop :=
  ∀ a (x' : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
    ∑ u, ∑ v, R'.capMat (M.word a) u v *
        M.iso (R.dual a) (cast (congrArg (WordIdx R'.letterDim) (hword a).symm) u) x' * M.iso a v x =
      R.cap a () (x', (x, ()))

theorem appendEquiv_cast_pair {n : ℕ} {d : Fin n → ℕ} {A B A' B' : List (Fin n)} (hA : A = A') (hB : B = B')
    (h : A ++ B = A' ++ B') (z : WordIdx d (A ++ B)) :
    appendEquiv d A' B' (cast (congrArg (WordIdx d) h) z) =
      (cast (congrArg (WordIdx d) hA) (appendEquiv d A B z).1,
        cast (congrArg (WordIdx d) hB) (appendEquiv d A B z).2) := by
  subst hA hB
  rfl

/-- The expansion map of the word `[a^v, a]` on the nested coordinates of the word of `a`. -/
theorem appendEquiv_flatSingleton (a : Fin R.letters) (y : WordIdx R'.letterDim (M.word a)) :
    (appendEquiv R'.letterDim (M.word a) (flatWord M.word [])
      (cast (congrArg (WordIdx R'.letterDim) (flatWord_singleton M.word a).symm) y)).1 = y := by
  show (appendEquiv R'.letterDim (M.word a) [] (cast (congrArg (WordIdx R'.letterDim)
    (flatWord_singleton M.word a).symm) y)).1 = y
  rw [appendEquiv_nil_right, ← cast_nil_eq R'.letterDim (M.word a) (List.append_nil _)]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- The expansion map of the word `[a^v, a]` on the nested coordinates of the word of `a`. -/
theorem wordIso_capPair (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (a : Fin R.letters)
    (U : List (Fin R.letters)) (hU : U = [R.dual a, a]) (hm : R'.revDual (M.word a) ++ M.word a = flatWord M.word U)
    (yd : WordIdx R'.letterDim (R'.revDual (M.word a))) (yw : WordIdx R'.letterDim (M.word a))
    (xd : Fin (R.letterDim (R.dual a))) (xa : Fin (R.letterDim a)) :
    wordIso R'.letterDim R.letterDim M.word M.iso U
        (cast (congrArg (WordIdx R'.letterDim) hm)
          ((appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (yd, yw)))
        (cast (congrArg (WordIdx R.letterDim) hU.symm) (xd, (xa, ()))) =
      M.iso (R.dual a) (cast (congrArg (WordIdx R'.letterDim) (hword a).symm) yd) xd * M.iso a yw xa := by
  subst hU
  rw [cast_eq]
  have hm' : R'.revDual (M.word a) ++ M.word a = M.word (R.dual a) ++ flatWord M.word [a] := hm
  have e1 : appendEquiv R'.letterDim (M.word (R.dual a)) (flatWord M.word [a])
      (@cast (WordIdx R'.letterDim (R'.revDual (M.word a) ++ M.word a))
        (WordIdx R'.letterDim (M.word (R.dual a) ++ flatWord M.word [a])) (congrArg (WordIdx R'.letterDim) hm')
        ((appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (yd, yw))) =
      (cast (congrArg (WordIdx R'.letterDim) (hword a).symm) yd,
        cast (congrArg (WordIdx R'.letterDim) (flatWord_singleton M.word a).symm) yw) := by
    rw [appendEquiv_cast_pair (hword a).symm (flatWord_singleton M.word a).symm hm', Equiv.apply_symm_apply]
  show M.iso (R.dual a) (appendEquiv R'.letterDim (M.word (R.dual a)) (flatWord M.word [a])
      (@cast (WordIdx R'.letterDim (R'.revDual (M.word a) ++ M.word a))
        (WordIdx R'.letterDim (M.word (R.dual a) ++ flatWord M.word [a])) (congrArg (WordIdx R'.letterDim) hm')
        ((appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (yd, yw)))).1 xd *
    (M.iso a (appendEquiv R'.letterDim (M.word a) (flatWord M.word [])
      (appendEquiv R'.letterDim (M.word (R.dual a)) (flatWord M.word [a])
        (@cast (WordIdx R'.letterDim (R'.revDual (M.word a) ++ M.word a))
          (WordIdx R'.letterDim (M.word (R.dual a) ++ flatWord M.word [a])) (congrArg (WordIdx R'.letterDim) hm')
          ((appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (yd, yw)))).2).1 xa *
      (1 : Matrix Unit Unit L.K) () ()) = _
  rw [e1]
  show M.iso (R.dual a) (cast (congrArg (WordIdx R'.letterDim) (hword a).symm) yd) xd *
      (M.iso a (appendEquiv R'.letterDim (M.word a) (flatWord M.word [])
        (cast (congrArg (WordIdx R'.letterDim) (flatWord_singleton M.word a).symm) yw)).1 xa * 1) = _
  rw [mul_one, appendEquiv_flatSingleton]

/-- The expansion map of `l ++ [] ++ r` on the coordinates of the two expanded parts. -/
theorem wordIso_splitNil (l r : List (Fin R.letters)) (yl : WordIdx R'.letterDim (flatWord M.word l))
    (yr : WordIdx R'.letterDim (flatWord M.word r)) (xl : WordIdx R.letterDim l) (xr : WordIdx R.letterDim r) :
    wordIso R'.letterDim R.letterDim M.word M.iso (l ++ [] ++ r)
        (cast (congrArg (WordIdx R'.letterDim) (capReplace_restEq M l r).symm)
          ((appendEquiv R'.letterDim (flatWord M.word l) (flatWord M.word r)).symm (yl, yr)))
        ((splitNil R.letterDim l r).symm (xl, xr)) =
      wordIso R'.letterDim R.letterDim M.word M.iso l yl xl *
        wordIso R'.letterDim R.letterDim M.word M.iso r yr xr := by
  have h0 : flatWord M.word l ++ [] ++ flatWord M.word r = flatWord M.word l ++ flatWord M.word r := by
    rw [List.append_nil]
  have h1 : flatWord M.word l ++ [] ++ flatWord M.word r = flatWord M.word (l ++ [] ++ r) := by
    rw [capReplace_restEq, List.append_nil]
  rw [← cast_split3_nil R'.letterDim (flatWord M.word l) (flatWord M.word r) h0 yl yr, cast_cast,
    splitNil_symm_apply, wordIso_split3 M.word M.iso l [] r [] rfl h1 yl () yr xl () xr]
  show _ * (1 : Matrix Unit Unit L.K) () () * _ = _
  rw [Matrix.one_apply_eq, mul_one]

/-- **The cap replacement keeps the value on the expanded vectors** (Lemma 15.17): the replaced cap system after the
expansion maps is the cap system. -/
theorem value_capReplace (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (hgen : GenuineDual M hword) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []} {c' : Expr R'.signature (flatWord M.word u) []},
      CapReplace M hword c c' →
      Expr.value R'.letterDim R'.signatureMat c' * wordIso R'.letterDim R.letterDim M.word M.iso u =
        Expr.value R.letterDim R.signatureMat c := by
  intro u c c' h
  induction h with
  | done => exact Matrix.one_mul _
  | @step l r k hk a ha hmat rest rest' _ ih =>
    ext ⟨⟩ x
    obtain ⟨⟨xl, xk, xr⟩, rfl⟩ := (split3 R.letterDim l (R.signature.input k) r).symm.surjective x
    obtain ⟨p, rfl⟩ : ∃ p : WordIdx R.letterDim [R.dual a, a],
        xk = cast (congrArg (WordIdx R.letterDim) ha.symm) p :=
      ⟨cast (congrArg (WordIdx R.letterDim) ha) xk, by rw [cast_cast, cast_eq]⟩
    obtain ⟨xd, xa, ⟨⟩⟩ := p
    rw [value_capLayer, R.value_capCoupon k hk a ha hmat xd xa, Matrix.mul_apply]
    have hm : R'.revDual (M.word a) ++ M.word a = flatWord M.word (R.signature.input k) := by
      rw [ha, flatWord_cons, flatWord_singleton, hword]
    let φ : WordIdx R'.letterDim (flatWord M.word l) × (WordIdx R'.letterDim (R'.revDual (M.word a)) ×
        WordIdx R'.letterDim (M.word a)) × WordIdx R'.letterDim (flatWord M.word r) ≃
        WordIdx R'.letterDim (flatWord M.word (l ++ R.signature.input k ++ r)) :=
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (Equiv.refl _))).trans
          (split3 R'.letterDim (flatWord M.word l) (R'.revDual (M.word a) ++ M.word a) (flatWord M.word r)).symm).trans
        (Equiv.cast (congrArg (WordIdx R'.letterDim) (capReplace_stepEq M hword l r k a ha)))
    have key : ∀ yl yd yw yr,
        Expr.value R'.letterDim R'.signatureMat (castExpr (capReplace_stepEq M hword l r k a ha) rfl
            (R'.nestedCaps (flatWord M.word l) (flatWord M.word r) (M.word a)
              (castExpr (capReplace_restEq M l r) rfl rest'))) () (φ (yl, (yd, yw), yr)) *
          wordIso R'.letterDim R.letterDim M.word M.iso (l ++ R.signature.input k ++ r) (φ (yl, (yd, yw), yr))
            ((split3 R.letterDim l (R.signature.input k) r).symm
              (xl, cast (congrArg (WordIdx R.letterDim) ha.symm) (xd, (xa, ())), xr)) =
        (R'.capMat (M.word a) yd yw * M.iso (R.dual a) (cast (congrArg (WordIdx R'.letterDim) (hword a).symm) yd) xd *
            M.iso a yw xa) *
          (Expr.value R'.letterDim R'.signatureMat rest' ()
              (cast (congrArg (WordIdx R'.letterDim) (capReplace_restEq M l r).symm)
                ((appendEquiv R'.letterDim (flatWord M.word l) (flatWord M.word r)).symm (yl, yr))) *
            (wordIso R'.letterDim R.letterDim M.word M.iso l yl xl *
              wordIso R'.letterDim R.letterDim M.word M.iso r yr xr)) := by
      intro yl yd yw yr
      show Expr.value R'.letterDim R'.signatureMat (castExpr (capReplace_stepEq M hword l r k a ha) rfl
            (R'.nestedCaps (flatWord M.word l) (flatWord M.word r) (M.word a)
              (castExpr (capReplace_restEq M l r) rfl rest'))) ()
            (cast (congrArg (WordIdx R'.letterDim) (capReplace_stepEq M hword l r k a ha))
              ((split3 R'.letterDim (flatWord M.word l) (R'.revDual (M.word a) ++ M.word a) (flatWord M.word r)).symm
                (yl, (appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (yd, yw), yr))) *
          wordIso R'.letterDim R.letterDim M.word M.iso (l ++ R.signature.input k ++ r)
            (cast (congrArg (WordIdx R'.letterDim) (capReplace_stepEq M hword l r k a ha))
              ((split3 R'.letterDim (flatWord M.word l) (R'.revDual (M.word a) ++ M.word a) (flatWord M.word r)).symm
                (yl, (appendEquiv R'.letterDim (R'.revDual (M.word a)) (M.word a)).symm (yd, yw), yr)))
            ((split3 R.letterDim l (R.signature.input k) r).symm
              (xl, cast (congrArg (WordIdx R.letterDim) ha.symm) (xd, (xa, ())), xr)) = _
      rw [value_castExpr, cast_eq, cast_cast, cast_eq, R'.value_nestedCaps, value_castExpr, cast_eq,
        wordIso_split3 M.word M.iso l (R.signature.input k) r (R'.revDual (M.word a) ++ M.word a) hm
          (capReplace_stepEq M hword l r k a ha),
        wordIso_capPair M hword a (R.signature.input k) ha hm]
      ring
    have hF : ∑ yl, ∑ yr, Expr.value R'.letterDim R'.signatureMat rest' ()
          (cast (congrArg (WordIdx R'.letterDim) (capReplace_restEq M l r).symm)
            ((appendEquiv R'.letterDim (flatWord M.word l) (flatWord M.word r)).symm (yl, yr))) *
          (wordIso R'.letterDim R.letterDim M.word M.iso l yl xl *
            wordIso R'.letterDim R.letterDim M.word M.iso r yr xr) =
        Expr.value R.letterDim R.signatureMat rest () ((splitNil R.letterDim l r).symm (xl, xr)) := by
      rw [← ih, Matrix.mul_apply, ← ((appendEquiv R'.letterDim (flatWord M.word l) (flatWord M.word r)).symm.trans
        (Equiv.cast (congrArg (WordIdx R'.letterDim) (capReplace_restEq M l r).symm))).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun yl _ => Finset.sum_congr rfl fun yr _ => ?_
      rw [← wordIso_splitNil M l r yl yr xl xr]
      rfl
    rw [← φ.sum_comp]
    simp only [Fintype.sum_prod_type, key, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hgen a xd xa, hF, mul_comm]

/-- **A cap system of caps of letters has a cap replacement.** -/
theorem exists_capReplace (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a))
    {P : Fin R.signature.coupons → Prop}
    (hP : ∀ k, P k → ∃ a, ∃ _ : R.signature.input k = [R.dual a, a], HEq (R.signatureMat k) (R.cap a)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse P c →
      ∃ c' : Expr R'.signature (flatWord M.word u) [], CapReplace M hword c c' := by
  intro u c h
  induction h with
  | done => exact ⟨_, CapReplace.done⟩
  | cap k hk rest hk' _ ih =>
    obtain ⟨a, ha, hmat⟩ := hP k hk'
    obtain ⟨rest', h'⟩ := ih
    exact ⟨_, CapReplace.step k hk a ha hmat h'⟩

/-- **The replaced cap system uses the caps of the letters** of `R'`. -/
theorem capsWith_capReplace (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []} {c' : Expr R'.signature (flatWord M.word u) []},
      CapReplace M hword c c' → CapsWith R'.signature R'.IsLetterCap c' := by
  intro u c c' h
  induction h with
  | done => exact CapsWith.done
  | step k hk a ha hmat _ ih =>
    exact (R'.capsWith_nestedCaps (fun b => by
      show R'.coupons + R'.letters ≤ R'.coupons + R'.letters + b.val
      omega) _ _ _ _ (ih.castDom _)).castDom _

end Replace

end LegsX

namespace RecordDatum

variable {L : ExactFieldPresentation} (E : RecordDatum L)

/-- The templates of the nested caps of a word, as codes: for every cap, innermost first, the codes added to the left
word, the code of the cap and the codes added to the right word. -/
def nestedTemplates : List (Fin E.letters) → List (List ℕ × ℕ × List ℕ)
  | [] => []
  | b :: w => ((E.revDual w).map Fin.val, (E.capSig b).val, w.map Fin.val) :: nestedTemplates w

theorem length_nestedTemplates : ∀ w : List (Fin E.letters), (E.nestedTemplates w).length = w.length
  | [] => rfl
  | _ :: w => congrArg (· + 1) (length_nestedTemplates w)

end RecordDatum

namespace LegsX

/-- The token word of a cap step between the words `l` and `r`: the left word, the cap `k`, the right word. -/
def capHeader (l : List ℕ) (k : ℕ) (r : List ℕ) : List ExprToken := [(1, l), (0, [k]), (4, []), (1, r), (4, [])]

/-- The token word of the cap steps of templates between the words `l` and `r`. -/
def nestedHeaders (T : List (List ℕ × ℕ × List ℕ)) (l r : List ℕ) : List ExprToken :=
  T.flatMap fun t => capHeader (l ++ t.1) t.2.1 (t.2.2 ++ r)

end LegsX

namespace RecordDatum

variable {L : ExactFieldPresentation} (E : RecordDatum L)

theorem tokens_capStepAt (l r : List (Fin E.letters)) (b : Fin E.letters) (rest : Expr E.signature (l ++ [] ++ r) []) :
    (E.capStepAt l r b rest).tokens =
      LegsX.capHeader (l.map Fin.val) (E.capSig b).val (r.map Fin.val) ++ rest.tokens ++ [(3, [])] := by
  simp [capStepAt, capX, Expr.tokens, Bend.tokens_castExpr, LegsX.capHeader]

/-- **The token word of the nested caps**: their cap steps, the rest, and a composition for every cap. -/
theorem tokens_nestedCaps (l r : List (Fin E.letters)) : ∀ (w : List (Fin E.letters))
    (rest : Expr E.signature (l ++ r) []),
    (E.nestedCaps l r w rest).tokens =
      LegsX.nestedHeaders (E.nestedTemplates w) (l.map Fin.val) (r.map Fin.val) ++ rest.tokens ++
        List.replicate w.length (3, [])
  | [], rest => by simp [nestedCaps, Bend.tokens_castExpr, LegsX.nestedHeaders, nestedTemplates]
  | b :: w, rest => by
    rw [nestedCaps, Bend.tokens_castExpr, tokens_capStepAt, Bend.tokens_castExpr, tokens_nestedCaps l r w rest]
    simp [LegsX.nestedHeaders, nestedTemplates, List.replicate_succ']

end RecordDatum

namespace LegsX

section ReplaceTokens

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} (M : R.LegMapTo R') (wordT : List (List ℕ))
  (templT : List (List (List ℕ × ℕ × List ℕ)))

/-- **The token words of a cap system and of its cap replacement**, from the codes of its cap steps. -/
theorem tokens_capReplace (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a))
    (htab : WordTable (word := M.word) wordT)
    (htempl : ∀ (k : Fin R.signature.coupons) (a : Fin R.letters), R.signature.input k = [R.dual a, a] →
      templT.getD k.val [] = R'.nestedTemplates (M.word a)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []} {c' : Expr R'.signature (flatWord M.word u) []},
      CapReplace M hword c c' → ∃ hs : List (List ℕ × ℕ × List ℕ),
        c.tokens = hs.flatMap (fun h => capHeader h.1 h.2.1 h.2.2) ++ [(1, [])] ++ List.replicate hs.length (3, []) ∧
        c'.tokens = hs.flatMap (fun h => nestedHeaders (templT.getD h.2.1 []) (Legs.flatN wordT h.1)
            (Legs.flatN wordT h.2.2)) ++ [(1, [])] ++
          List.replicate (hs.map fun h => (templT.getD h.2.1 []).length).sum (3, []) := by
  intro u c c' h
  induction h with
  | done => exact ⟨[], rfl, rfl⟩
  | @step l r k hk a ha hmat rest rest' _ ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    refine ⟨(l.map Fin.val, k.val, r.map Fin.val) :: hs, ?_, ?_⟩
    · show (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)).tokens ++ rest.tokens ++
          [(3, [])] = _
      rw [h1, Legs.eqRec_cod_eq_castExpr]
      simp [Expr.tokens, Bend.tokens_castExpr, capHeader, List.replicate_succ']
    · rw [Bend.tokens_castExpr, R'.tokens_nestedCaps, Bend.tokens_castExpr, h2]
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [htempl k a ha, R'.length_nestedTemplates, flatN_map wordT htab, flatN_map wordT htab]
      simp only [List.append_assoc]
      rw [Nat.add_comm, List.replicate_add]

/-- The number of coupon tokens of a token word. -/
def couponTokenCount (toks : List ExprToken) : ℕ := (toks.filter fun t => decide (t.1 = 0)).length

/-- The nested cap steps of a cap step `[(1, l), (0, [k]), (4, []), (1, r), (4, [])]`, by the templates of `k`. -/
def expandChunk (ch : List ExprToken) : List ExprToken :=
  nestedHeaders (templT.getD ((ch.getD 1 Legs.dTok).2.getD 0 0) []) (ch.getD 0 Legs.dTok).2 (ch.getD 3 Legs.dTok).2

/-- **The token word of the replaced cap system**, from the token word of a cap system followed by a composition:
every cap step replaced by its nested cap steps, and a composition for every cap. -/
def capTokensN (toks : List ExprToken) : List ExprToken :=
  let heads := ((List.replicate (couponTokenCount toks) 5).splitLengths
    (toks.take (5 * couponTokenCount toks))).flatMap (expandChunk templT)
  heads ++ [(1, [])] ++ List.replicate (couponTokenCount heads + 1) (3, [])

theorem couponTokenCount_append (A B : List ExprToken) :
    couponTokenCount (A ++ B) = couponTokenCount A + couponTokenCount B := by
  simp [couponTokenCount, List.filter_append]

theorem couponTokenCount_capHeaders : ∀ hs : List (List ℕ × ℕ × List ℕ),
    couponTokenCount (hs.flatMap fun h => capHeader h.1 h.2.1 h.2.2) = hs.length
  | [] => rfl
  | h :: hs => by
    rw [List.flatMap_cons, couponTokenCount_append, couponTokenCount_capHeaders hs]
    simp [couponTokenCount, capHeader]
    omega

theorem couponTokenCount_nestedHeaders (T : List (List ℕ × ℕ × List ℕ)) (l r : List ℕ) :
    couponTokenCount (nestedHeaders T l r) = T.length := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [nestedHeaders, List.flatMap_cons, couponTokenCount_append, ← nestedHeaders, ih]
    simp [couponTokenCount, capHeader]
    omega

theorem splitLengths_capHeaders : ∀ (hs : List (List ℕ × ℕ × List ℕ)),
    (List.replicate hs.length 5).splitLengths (hs.flatMap fun h => capHeader h.1 h.2.1 h.2.2) =
      hs.map fun h => capHeader h.1 h.2.1 h.2.2
  | [] => rfl
  | h :: hs => by
    rw [List.length_cons, List.replicate_succ, List.flatMap_cons, List.splitLengths_cons, List.map_cons]
    have h5 : (capHeader h.1 h.2.1 h.2.2).length = 5 := rfl
    rw [List.take_left' h5, List.drop_left' h5, splitLengths_capHeaders hs]

theorem length_capHeaders (hs : List (List ℕ × ℕ × List ℕ)) :
    (hs.flatMap fun h => capHeader h.1 h.2.1 h.2.2).length = 5 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [capHeader]
    ring

/-- **The replaced token word of a cap system**, from the codes of its cap steps. -/
theorem capTokensN_capHeaders (hs : List (List ℕ × ℕ × List ℕ)) :
    capTokensN templT (hs.flatMap (fun h => capHeader h.1 h.2.1 h.2.2) ++ [(1, [])] ++
        List.replicate (hs.length + 1) (3, [])) =
      hs.flatMap (fun h => nestedHeaders (templT.getD h.2.1 []) h.1 h.2.2) ++ [(1, [])] ++
        List.replicate ((hs.map fun h => (templT.getD h.2.1 []).length).sum + 1) (3, []) := by
  have hc : couponTokenCount (hs.flatMap (fun h => capHeader h.1 h.2.1 h.2.2) ++ [(1, [])] ++
      List.replicate (hs.length + 1) (3, [])) = hs.length := by
    rw [couponTokenCount_append, couponTokenCount_append, couponTokenCount_capHeaders]
    simp [couponTokenCount]
  have hheads : ((List.replicate hs.length 5).splitLengths
      (hs.flatMap (fun h => capHeader h.1 h.2.1 h.2.2))).flatMap (expandChunk templT) =
        hs.flatMap (fun h => nestedHeaders (templT.getD h.2.1 []) h.1 h.2.2) := by
    rw [splitLengths_capHeaders, List.flatMap_map]
    rfl
  have hcount : ∀ hs' : List (List ℕ × ℕ × List ℕ),
      couponTokenCount (hs'.flatMap (fun h => nestedHeaders (templT.getD h.2.1 []) h.1 h.2.2)) =
        (hs'.map fun h => (templT.getD h.2.1 []).length).sum := by
    intro hs'
    induction hs' with
    | nil => rfl
    | cons h hs' ih => rw [List.flatMap_cons, couponTokenCount_append, couponTokenCount_nestedHeaders, ih]; rfl
  unfold capTokensN
  rw [hc, List.append_assoc, List.append_assoc, ← length_capHeaders, List.take_left, hheads, hcount]
  simp only [List.append_assoc]

end ReplaceTokens

end LegsX

end SymPlGH.Evaluation.Odd.Record
