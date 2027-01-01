module

public import SymPlGH.Even.Direct.Route.RouteLiftNatural
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints
public import SymPlGH.Evaluation.Odd.Record.RouteTypedCoupons
public import SymPlGH.Evaluation.Odd.Record.TwistedRecord

/-!
# The untwisted lifted terms of the route as terms of the typed datum

See Lemma 13.25 (the rectangular completion with a prescribed right end; the tensor rule in global
coordinates; the twist `t_f(ρ) = a⁻¹ b` of a node, trivial when `d_f = s(V) s(Y)⁻¹ = 1`; the
letters of the typed datum are the pairs `(x, λ)`), Lemma 14.34 (consistent labels), Lemma 14.24 (forced
expressions), Section 14 (genuine cups and caps) and Section 13.

An expression is untwisted when at every coupon the permutations of its two words agree (`Expr.Untwisted`); every
node of an untwisted expression has the trivial twist at every right lift (`nodeTwist_eq_one_of_untwisted`). Read at a
right lift, an untwisted expression is an expression of the typed datum between the typed words of its two words
(`LiftedLetters.typedImage`): a coupon is the coupon of the typed datum chosen at the right lift
(`LiftedLetters.CouponImage`), an identity and a reader are those of the typed word and letter, a composite keeps the
right lift, and in a tensor product the first arm is read at the right lift after the second, the typed word of a
concatenation being the two typed words side by side (`LiftedLetters.word_append`). The labels are carried
along (`LiftedLetters.typedLabels`, applied as `LiftedLetters.typedLabel`), a reader of an untyped letter at a lift
being a reader of its typed letter.

On untwisted expressions the lifted calculus is the calculus of the typed datum:
* `liftNatural_iff_naturalCoupon`: a coupon is natural at a lift iff its typed coupon is natural;
* `liftConsistentNode_iff_typed`: labels are consistent at the lifts iff the typed labels are consistent;
* `liftTerm_typedImage`, `liftTerm_twisted_typedImage`, `liftUnitOf_typedImage`: the lifted term and its value at the
  unit are those of the typed image, renumbered by the coordinates of the typed words;
* `forced_typedImage`, `forcedR_typedImage`: an expression forced at every lift has a forced typed image.

For the route (`routeCouponImage`) a coupon of the table is its typed coupon at the right lift and the genuine cup or
cap of an untyped letter is the genuine cup or cap of its typed letter; the lifted record of a closed untwisted
expression of the route is the record of its typed image over the typed datum (`routeLiftRecord_eq_recordOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (idxList)
open scoped Kronecker

/-! ## Untwisted expressions -/

section Untwisted

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H)

/-- **An untwisted expression** (Lemma 14.24, `d_f = s(V) s(Y)⁻¹ = 1`): at every coupon the permutations of its
two words agree. -/
def Expr.Untwisted : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => wordPerm σ (S.input k) = wordPerm σ (S.output k)
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => Expr.Untwisted f ∧ Expr.Untwisted g
  | _, _, .tensor f g => Expr.Untwisted f ∧ Expr.Untwisted g

variable {σ}

/-- **The two words of an untwisted expression have the same permutation.** -/
theorem wordPerm_eq_of_untwisted : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Untwisted σ e →
    wordPerm σ u = wordPerm σ v
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, h => (wordPerm_eq_of_untwisted f h.1).trans (wordPerm_eq_of_untwisted g h.2)
  | _, _, .tensor f g, h => by
      rw [wordPerm_append, wordPerm_append, wordPerm_eq_of_untwisted f h.1, wordPerm_eq_of_untwisted g h.2]

/-- The two words of an untwisted expression have the same left lift at every right lift. -/
theorem leftLift_eq_of_untwisted {u v : List (Fin n)} {e : Expr S u v} (h : Expr.Untwisted σ e) (ρ : H) :
    leftLift σ u ρ = leftLift σ v ρ := by
  unfold leftLift
  rw [wordPerm_eq_of_untwisted e h]

/-- **Every node of an untwisted expression has the trivial twist** at every right lift. -/
theorem nodeTwist_eq_one_of_untwisted {u v : List (Fin n)} {e : Expr S u v} (h : Expr.Untwisted σ e) (ρ : H) :
    nodeTwist σ u v ρ = 1 := by
  unfold nodeTwist
  rw [leftLift_eq_of_untwisted h ρ, inv_mul_cancel]

end Untwisted

/-! ## Expressions rewritten along equalities of their words -/

section Casts

variable {n : ℕ} {S : CouponSignature n} {G : Type}

/-- The labels of an expression rewritten along equalities of its words are its labels. -/
def castExprLabels (readers : Fin n → ℕ) {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : Expr S u v) : Expr.Labels G readers (Bend.castExpr hu hv e) ≃ Expr.Labels G readers e := by
  subst hu hv
  exact Equiv.refl _

/-- The label at the root of an expression rewritten along equalities of its words is its label at the root. -/
theorem top_castExpr {readers : Fin n → ℕ} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : Expr S u v) (ℓ : Expr.Labels G readers (Bend.castExpr hu hv e)) :
    Expr.top (Bend.castExpr hu hv e) ℓ = Expr.top e (castExprLabels (G := G) readers hu hv e ℓ) := by
  subst hu hv
  rfl

/-- A read layer rewritten along equalities of its words is a read layer. -/
theorem isReadLayer_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    Expr.IsReadLayer (Bend.castExpr hu hv e) ↔ Expr.IsReadLayer e := by
  subst hu hv
  rfl

/-- A matrix read from a table is, on equal words, the matrix of the same table. -/
theorem heq_of_table {K : Type} {d : Fin n → ℕ} {tu tv tu' tv' : List (Fin n)} (hu : tu = tu') (hv : tv = tv')
    (M : Matrix (WordIdx d tv) (WordIdx d tu) K) (F : List ℕ → List ℕ → K)
    (hM : ∀ o i, M o i = F (idxList d tv o) (idxList d tu i)) :
    HEq M (Matrix.of fun (o : WordIdx d tv') (i : WordIdx d tu') => F (idxList d tv' o) (idxList d tu' i)) := by
  subst hu hv
  exact heq_of_eq (Matrix.ext hM)
/-- The coordinates of a word cast along an equality of its tail are those of the tail, cast. -/
theorem cast_cons_pair {d : Fin n → ℕ} (b : Fin n) {X Y : List (Fin n)} (h : X = Y) (p : Fin (d b))
    (q : WordIdx d X) :
    Equiv.cast (congrArg (WordIdx d) (congrArg (List.cons b) h)) ((p, q) : WordIdx d (b :: X)) =
      ((p, Equiv.cast (congrArg (WordIdx d) h) q) : WordIdx d (b :: Y)) := by
  subst h
  rfl


variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The term of an expression rewritten along equalities of its words** is its term, renumbered along the
equalities. -/
theorem term_castExpr (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels G readers (Bend.castExpr hu hv e)) :
    Expr.term A dim P mat Pi readers Θ (Bend.castExpr hu hv e) ℓ =
      (Expr.term A dim P mat Pi readers Θ e (castExprLabels (G := G) readers hu hv e ℓ)).submatrix
        (renumRow (Equiv.cast (congrArg (WordIdx dim) hv.symm)))
        (renumCol (Equiv.cast (congrArg (WordIdx dim) hu.symm))) := by
  subst hu hv
  rfl

omit [DecidableEq Λ] in
/-- **The resolution of a renumbered map** is the renumbered resolution. -/
theorem resolve_reindex {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (Pi : Matrix (Λ × Λ) (Λ × Λ) 𝕜) (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    Expr.resolve Pi (M.submatrix (renumRow eV) (renumCol eY)) =
      (Expr.resolve Pi M).submatrix (renumRow eV) (renumCol eY) := by
  have hk : Pi ⊗ₖ (1 : Matrix Y' Y' 𝕜) = (Pi ⊗ₖ (1 : Matrix Y Y 𝕜)).submatrix (renumCol eY) (renumCol eY) := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, renumCol, Prod.map, id_eq,
      eY.injective.eq_iff]
  unfold Expr.resolve
  rw [hk, show (renumCol eY : (Λ × Λ) × Y' → (Λ × Λ) × Y) = Equiv.prodCongr (Equiv.refl (Λ × Λ)) eY from rfl,
    Matrix.submatrix_mul_equiv]

/-- **The tensor rule of renumbered maps** is the renumbered tensor rule. -/
theorem tensorNode_reindex (A : RegAlgebra Λ 𝕜) {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V]
    [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    {V₂ Y₂ V₂' Y₂' : Type} [Fintype V₂] [DecidableEq V₂] [Fintype Y₂] [DecidableEq Y₂] [Fintype V₂']
    [DecidableEq V₂'] [Fintype Y₂'] [DecidableEq Y₂'] (eV : V₂ ≃ V) (eY : Y₂ ≃ Y) (eV' : V₂' ≃ V')
    (eY' : Y₂' ≃ Y') :
    tensorNode A (PY.reindex eY) (Z.submatrix (renumRow eV) (renumCol eY))
        (X.submatrix (renumRow eV') (renumCol eY')) =
      (tensorNode A PY Z X).submatrix (renumRow (eV.prodCongr eV')) (renumCol (eY.prodCongr eY')) := by
  unfold tensorNode
  rw [tensorConj_reindex]
  exact leftExtend_reindex A _ (eV.prodCongr eV') (eY.prodCongr eY')

omit [DecidableEq Λ] in
/-- **A renumbered map commutes with left multiplication beside the identity iff the map does.** -/
theorem renum_comm_iff {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y']
    [DecidableEq Y'] [Fintype V'] [DecidableEq V'] {N : Matrix (Λ × V) (Λ × Y) 𝕜} (B : Matrix Λ Λ 𝕜)
    (eV : V' ≃ V) (eY : Y' ≃ Y) :
    N.submatrix (renumRow eV) (renumRow eY) * (B ⊗ₖ (1 : Matrix Y' Y' 𝕜)) =
        (B ⊗ₖ (1 : Matrix V' V' 𝕜)) * N.submatrix (renumRow eV) (renumRow eY) ↔
      N * (B ⊗ₖ (1 : Matrix Y Y 𝕜)) = (B ⊗ₖ (1 : Matrix V V 𝕜)) * N := by
  refine ⟨fun h => ?_, SymPlGH.Record.Direct.renum_comm B eV eY⟩
  have h2 := SymPlGH.Record.Direct.renum_comm B eV.symm eY.symm h
  have hN : (N.submatrix (renumRow eV) (renumRow eY)).submatrix (renumRow eV.symm) (renumRow eY.symm) = N := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp
  rwa [hN] at h2

end Casts

section DatumCasts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Naturality read on equal words**: a coupon is natural iff a matrix equal to it, on words equal to its words,
commutes with left multiplication between the passages of those words. -/
theorem naturalCoupon_iff_of_heq {c : Fin R.signature.coupons} {tu tv : List (Fin R.letters)}
    (hin : R.signature.input c = tu) (hout : R.signature.output c = tv)
    {Mc : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tu) L.K} (hMc : HEq (R.signatureMat c) Mc) :
    R.NaturalCoupon laws c ↔ ∀ x,
      conjugate (wordPassage (R.refPassage laws) tu) (wordPassage (R.refPassage laws) tv) Mc *
          (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim tu) (WordIdx R.letterDim tu) L.K)) =
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tv) L.K)) *
          conjugate (wordPassage (R.refPassage laws) tu) (wordPassage (R.refPassage laws) tv) Mc := by
  subst hin hout
  obtain rfl := eq_of_heq hMc
  rfl

/-- Consistency of an expression rewritten along equalities of its words is its consistency. -/
theorem consistentNode_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount (Bend.castExpr hu hv e)) :
    R.ConsistentNode laws (Bend.castExpr hu hv e) ℓ ↔
      R.ConsistentNode laws e (castExprLabels (G := R.Perms) R.readerCount hu hv e ℓ) := by
  subst hu hv
  rfl

/-- An expression rewritten along equalities of its words is forced iff it is forced. -/
theorem forced_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (e : Expr R.signature u v) :
    SymPlGH.Record.Direct.Forced R laws (Bend.castExpr hu hv e) ↔ SymPlGH.Record.Direct.Forced R laws e := by
  subst hu hv
  rfl

/-- An expression rewritten along equalities of its words is forced up to read layers iff it is. -/
theorem forcedR_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (e : Expr R.signature u v) :
    SymPlGH.Record.Direct.ForcedR R laws (Bend.castExpr hu hv e) ↔ SymPlGH.Record.Direct.ForcedR R laws e := by
  subst hu hv
  rfl

/-- **The term of a coupon rewritten to equal words** is the resolution of its completion between the passages of
those words. -/
theorem term_castCoupon {G : Type} (Pi : G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    {c : Fin R.signature.coupons} {tu tv : List (Fin R.letters)} (hin : R.signature.input c = tu)
    (hout : R.signature.output c = tv) {Mc : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tu) L.K}
    (hMc : HEq (R.signatureMat c) Mc) (g : G) :
    Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi R.readerCount R.wordReader
        (Bend.castExpr hin hout (.coupon c)) ((castExprLabels (G := G) R.readerCount hin hout (.coupon c)).symm g) =
      Expr.resolve (Pi g) (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) tu)
        (wordPassage (R.refPassage laws) tv) Mc) := by
  subst hin hout
  obtain rfl := eq_of_heq hMc
  rfl

end DatumCasts

/-! ## The typed image of an untwisted expression -/

/-- The index list of a coordinate of a word does not change along an equality of words. -/
theorem idxList_cast {m : ℕ} {dim : Fin m → ℕ} {W W' : List (Fin m)} (h : W = W') (x : WordIdx dim W) :
    SymPlGH.Record.Direct.idxList dim W' (Equiv.cast (congrArg (WordIdx dim) h) x) =
      SymPlGH.Record.Direct.idxList dim W x := by
  subst h
  rfl

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- The typed input word of a tensor product whose second arm is untwisted, the first arm read at the right lift after
the second. -/
theorem word_tensor_in (u u' v' : List (Fin n)) (hg : wordPerm T.σ u' = wordPerm T.σ v') (ρ : H) :
    T.word u (leftLift T.σ u (leftLift T.σ v' ρ)) ++ T.word u' (leftLift T.σ u' ρ) =
      T.word (u ++ u') (leftLift T.σ (u ++ u') ρ) := by
  have h1 : leftLift T.σ u' ρ = leftLift T.σ v' ρ := by
    unfold leftLift
    rw [hg]
  rw [T.word_append, wordPerm_mul_leftLift_append, leftLift_append, h1]

/-- The typed output word of a tensor product, the first arm read at the right lift after the second. -/
theorem word_tensor_out (v v' : List (Fin n)) (ρ : H) :
    T.word v (leftLift T.σ v (leftLift T.σ v' ρ)) ++ T.word v' (leftLift T.σ v' ρ) =
      T.word (v ++ v') (leftLift T.σ (v ++ v') ρ) := by
  rw [T.word_append, wordPerm_mul_leftLift_append, leftLift_append]

open SymPlGH.Record.Direct (idxList_append idxList_injective length_idxList) in
/-- **The coordinates of the typed word of a concatenation split as those of the untyped words**, for any typed
words with the same concatenation. -/
theorem wordEquiv_append (v v' : List (Fin n)) (l l₁ l' : H) (h : T.word (v ++ v') l = T.word v l₁ ++ T.word v' l')
    (x : WordIdx R.letterDim (T.word (v ++ v') l)) :
    appendEquiv T.dim v v' (T.wordEquiv (v ++ v') l x) =
      Prod.map (T.wordEquiv v l₁) (T.wordEquiv v' l')
        (appendEquiv R.letterDim (T.word v l₁) (T.word v' l') (Equiv.cast (congrArg (WordIdx R.letterDim) h) x)) := by
  have key := idxList_append T.dim v v' (T.wordEquiv (v ++ v') l x)
  rw [T.idxList_wordEquiv, ← idxList_cast h x, idxList_append R.letterDim (T.word v l₁) (T.word v' l'),
    ← T.idxList_wordEquiv v l₁, ← T.idxList_wordEquiv v' l'] at key
  obtain ⟨h1, h2⟩ := List.append_inj key (by rw [length_idxList, length_idxList])
  exact Prod.ext (idxList_injective T.dim v h1.symm) (idxList_injective T.dim v' h2.symm)

/-- **The coordinates of the typed word of a concatenation split as those of the two typed words**: the splitting of
the untyped concatenation, letter by letter. -/
theorem appendEquiv_wordEquiv_symm : ∀ (u u' : List (Fin n)) (l l' : H) (_ : l' = wordPerm T.σ u * l)
    (h : T.word (u ++ u') l = T.word u l ++ T.word u' l') (y : WordIdx T.dim (u ++ u')),
    appendEquiv R.letterDim (T.word u l) (T.word u' l')
        (Equiv.cast (congrArg (WordIdx R.letterDim) h) ((T.wordEquiv (u ++ u') l).symm y)) =
      ((T.wordEquiv u l).symm (appendEquiv T.dim u u' y).1, (T.wordEquiv u' l').symm (appendEquiv T.dim u u' y).2) := by
  intro u u' l l' _ h y
  have e := T.wordEquiv_append u u' l l l' h ((T.wordEquiv (u ++ u') l).symm y)
  rw [Equiv.apply_symm_apply] at e
  rw [e, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The splitting of the coordinates of the typed word of a concatenation, the word read at a lift equal to that of
its first part. -/
theorem appendEquiv_wordEquiv_symm_of_eq (u u' : List (Fin n)) {l₀ l l' : H} (hl0 : l₀ = l)
    (hl : l' = wordPerm T.σ u * l) (h : T.word (u ++ u') l₀ = T.word u l ++ T.word u' l')
    (y : WordIdx T.dim (u ++ u')) :
    appendEquiv R.letterDim (T.word u l) (T.word u' l')
        (Equiv.cast (congrArg (WordIdx R.letterDim) h) ((T.wordEquiv (u ++ u') l₀).symm y)) =
      ((T.wordEquiv u l).symm (appendEquiv T.dim u u' y).1, (T.wordEquiv u' l').symm (appendEquiv T.dim u u' y).2) := by
  subst hl0
  exact T.appendEquiv_wordEquiv_symm u u' l₀ l' hl h y

variable {S : CouponSignature n}

/-- **The coupons of an untyped signature read as coupons of the typed datum** (Lemma 14.24): at every
right lift every untyped coupon has a coupon of the typed datum between the typed words of its two words at their
left lifts, both matrices read from one table. -/
structure CouponImage (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) where
  /-- The typed coupon of an untyped coupon at a right lift. -/
  coupon : H → Fin S.coupons → Fin R.signature.coupons
  input : ∀ ρ k, R.signature.input (coupon ρ k) = T.word (S.input k) (leftLift T.σ (S.input k) ρ)
  output : ∀ ρ k, R.signature.output (coupon ρ k) = T.word (S.output k) (leftLift T.σ (S.output k) ρ)
  table : ∀ ρ k, ∃ F : List ℕ → List ℕ → L.K,
    (∀ o i, R.signatureMat (coupon ρ k) o i = F (idxList R.letterDim (R.signature.output (coupon ρ k)) o)
      (idxList R.letterDim (R.signature.input (coupon ρ k)) i)) ∧
    ∀ o i, mat k o i = F (idxList T.dim (S.output k) o) (idxList T.dim (S.input k) i)

variable {T} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

/-- **The typed image of an untwisted expression at a right lift** (Lemma 14.24): every coupon is its
typed coupon at the right lift, an identity and a reader are those of the typed word and letter, a composite keeps the
right lift, and in a tensor product the first arm is read at the right lift after the second arm. -/
def typedImage (I : CouponImage T mat) :
    (ρ : H) → {u v : List (Fin n)} → (e : Expr S u v) → Expr.Untwisted T.σ e →
      Expr R.signature (T.word u (leftLift T.σ u ρ)) (T.word v (leftLift T.σ v ρ))
  | ρ, _, _, .coupon k, _ => Bend.castExpr (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))
  | ρ, _, _, .id w, _ => .id (T.word w (leftLift T.σ w ρ))
  | ρ, _, _, .read a, _ => .read (T.lo (leftLift T.σ [a] ρ) a)
  | ρ, _, _, .comp f g, h => .comp (typedImage I ρ f h.1) (typedImage I ρ g h.2)
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h =>
      Bend.castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
        (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))

/-- **The labels of the typed image** (Lemma 13.27): the same slot permutation on every reference edge, the slot of a
reader of an untyped letter read as the slot of a reader of its typed letter. -/
def typedLabels (I : CouponImage T mat) {G : Type} (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    (ρ : H) → {u v : List (Fin n)} → (e : Expr S u v) → (h : Expr.Untwisted T.σ e) →
      Expr.Labels G readers e ≃ Expr.Labels G R.readerCount (typedImage I ρ e h)
  | ρ, _, _, .coupon k, _ =>
      (castExprLabels R.readerCount (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))).symm
  | _, _, _, .id _, _ => Equiv.refl G
  | ρ, _, _, .read a, _ => (Equiv.refl G).prodCongr (finCongr (hreaders (leftLift T.σ [a] ρ) a).symm)
  | ρ, _, _, .comp f g, h =>
      (Equiv.refl G).prodCongr ((typedLabels I readers hreaders ρ f h.1).prodCongr
        (typedLabels I readers hreaders ρ g h.2))
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h =>
      ((Equiv.refl G).prodCongr ((typedLabels I readers hreaders (leftLift T.σ v' ρ) f h.1).prodCongr
        (typedLabels I readers hreaders ρ g h.2))).trans
        (castExprLabels R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
          (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))).symm

/-- The typed labels of labels of an untwisted expression (`typedLabels` applied). -/
def typedLabel (I : CouponImage T mat) {G : Type} (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels G readers e) : Expr.Labels G R.readerCount (typedImage I ρ e h) :=
  typedLabels (G := G) I readers hreaders ρ e h ℓ

variable (I : CouponImage T mat) (laws : R.Laws)

/-- **The matrix of an untyped coupon is the matrix of its typed coupon**, on the typed words, renumbered. -/
theorem CouponImage.mat_eq (ρ : H) (k : Fin S.coupons) :
    ∃ Mc : Matrix (WordIdx R.letterDim (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
        (WordIdx R.letterDim (T.word (S.input k) (leftLift T.σ (S.input k) ρ))) L.K,
      HEq (R.signatureMat (I.coupon ρ k)) Mc ∧
        mat k = Mc.submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ)).symm
          (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)).symm := by
  obtain ⟨F, hc, hk⟩ := I.table ρ k
  refine ⟨Matrix.of fun o i => F (idxList R.letterDim _ o) (idxList R.letterDim _ i),
    heq_of_table (I.input ρ k) (I.output ρ k) _ F hc, ?_⟩
  ext o i
  rw [Matrix.submatrix_apply, Matrix.of_apply, hk,
    ← T.idxList_wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ)
      ((T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ)).symm o),
    ← T.idxList_wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)
      ((T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)).symm i),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **An untwisted coupon is natural at a lift iff its typed coupon is natural** (Lemma 14.24): its node has
the trivial twist, and the passages through its words at their lifts are those of the typed datum through the typed
words, renumbered. -/
theorem liftNatural_iff_naturalCoupon (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1) (ρ : H) (k : Fin S.coupons)
    (hk : wordPerm T.σ (S.input k) = wordPerm T.σ (S.output k)) :
    R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k ↔ R.NaturalCoupon laws (I.coupon ρ k) := by
  obtain ⟨Mc, hMc, hmat⟩ := I.mat_eq ρ k
  rw [naturalCoupon_iff_of_heq laws (I.input ρ k) (I.output ρ k) hMc]
  have ht : nodeTwist T.σ (S.input k) (S.output k) ρ = 1 :=
    nodeTwist_eq_one_of_untwisted (e := Expr.coupon (S := S) k) hk ρ
  unfold RecordDatum.LiftNatural RecordDatum.TwistedBy
  rw [ht, hB1]
  refine forall_congr' fun x => ?_
  rw [Matrix.one_mulVec, T.wordPassageAt_eq_reindex laws (S.input k), T.wordPassageAt_eq_reindex laws (S.output k),
    hmat, conjugate_reindex]
  exact renum_comm_iff _ _ _

section Labels

variable {G : Type} (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The label at the root of the typed image is the label at the root. -/
theorem top_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e)
    (ℓ : Expr.Labels G readers e),
    Expr.top (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ) = Expr.top e ℓ
  | ρ, _, _, .coupon k, _, ℓ => by
      show Expr.top (Bend.castExpr (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k)))
          ((castExprLabels (G := G) R.readerCount (I.input ρ k) (I.output ρ k)
            (.coupon (I.coupon ρ k))).symm ℓ) = ℓ
      rw [top_castExpr, Equiv.apply_symm_apply]
      rfl
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | _, _, _, .comp _ _, _, _ => rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
      show Expr.top (Bend.castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
          (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2)))
          ((castExprLabels (G := G) R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
            (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1)
              (typedImage I ρ g h.2))).symm
            (ℓ.1, typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
              typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = ℓ.1
      rw [top_castExpr, Equiv.apply_symm_apply]
      rfl

/-- **Consistency at the lifts is consistency of the typed labels** on untwisted expressions (Lemma 13.27,
Lemma 14.24): with `B 1 = 1` and the trivial twist acting trivially on the slot permutations. -/
theorem liftConsistentNode_iff_typed (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1)
    (act : H → R.Perms → R.Perms) (hact : ∀ g, act 1 g = g) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e)
      (ℓ : Expr.Labels R.Perms readers e),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers ρ e ℓ ↔
        R.ConsistentNode laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ)
  | ρ, _, _, .coupon k, h, g => by
      have hc := consistentNode_castExpr laws (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))
        ((castExprLabels (G := R.Perms) R.readerCount (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))).symm g)
      rw [Equiv.apply_symm_apply] at hc
      refine Iff.trans ?_ hc.symm
      change (R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k → g = 1) ↔
        (R.NaturalCoupon laws (I.coupon ρ k) → g = 1)
      rw [liftNatural_iff_naturalCoupon I laws B hB1 ρ k h]
  | _, _, _, .id _, _, _ => Iff.rfl
  | _, _, _, .read _, _, _ => Iff.rfl
  | ρ, _, _, .comp (v := v) (w := w) f g, h, ℓ => by
      have ht : nodeTwist T.σ v w ρ = 1 := nodeTwist_eq_one_of_untwisted h.2 ρ
      change (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers ρ f ℓ.2.1 ∧
          R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers ρ g ℓ.2.2 ∧
          ℓ.1 = Expr.top g ℓ.2.2 * act (nodeTwist T.σ v w ρ) (Expr.top f ℓ.2.1)) ↔
        (R.ConsistentNode laws (typedImage I ρ f h.1) (typedLabel I readers hreaders ρ f h.1 ℓ.2.1) ∧
          R.ConsistentNode laws (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2) ∧
          ℓ.1 = R.topLabel (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2) *
            R.topLabel (typedImage I ρ f h.1) (typedLabel I readers hreaders ρ f h.1 ℓ.2.1))
      rw [ht, hact, liftConsistentNode_iff_typed B hB1 act hact ρ f h.1 ℓ.2.1,
        liftConsistentNode_iff_typed B hB1 act hact ρ g h.2 ℓ.2.2, R.topLabel_eq_top, R.topLabel_eq_top,
        top_typedImage, top_typedImage]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
      have ht : nodeTwist T.σ u v (leftLift T.σ v' ρ) = 1 := nodeTwist_eq_one_of_untwisted h.1 _
      have hc := consistentNode_castExpr laws (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
        (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))
        ((castExprLabels (G := R.Perms) R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
          (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1)
            (typedImage I ρ g h.2))).symm
          (ℓ.1, typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
            typedLabel I readers hreaders ρ g h.2 ℓ.2.2))
      rw [Equiv.apply_symm_apply] at hc
      refine Iff.trans ?_ hc.symm
      change (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers (leftLift T.σ v' ρ) f ℓ.2.1 ∧
          R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers ρ g ℓ.2.2 ∧
          ℓ.1 = Expr.top f ℓ.2.1 * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓ.2.2)) ↔
        (R.ConsistentNode laws (typedImage I (leftLift T.σ v' ρ) f h.1)
            (typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1) ∧
          R.ConsistentNode laws (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2) ∧
          ℓ.1 = R.topLabel (typedImage I (leftLift T.σ v' ρ) f h.1)
              (typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1) *
            R.topLabel (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2))
      rw [ht, hact, liftConsistentNode_iff_typed B hB1 act hact (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
        liftConsistentNode_iff_typed B hB1 act hact ρ g h.2 ℓ.2.2, R.topLabel_eq_top, R.topLabel_eq_top,
        top_typedImage, top_typedImage]

end Labels

section Terms

variable {G : Type} (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The term of the typed image of a coupon. -/
theorem term_typedImage_coupon (Pi' : G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) (ρ : H) (k : Fin S.coupons)
    (h : Expr.Untwisted T.σ (Expr.coupon (S := S) k)) (g : G)
    {Mc : Matrix (WordIdx R.letterDim (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
      (WordIdx R.letterDim (T.word (S.input k) (leftLift T.σ (S.input k) ρ))) L.K}
    (hMc : HEq (R.signatureMat (I.coupon ρ k)) Mc) :
    Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
        (typedImage I ρ (.coupon k) h) (typedLabel I readers hreaders ρ (.coupon k) h g) =
      Expr.resolve (Pi' g) (completion (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
        (wordPassage (R.refPassage laws) (T.word (S.output k) (leftLift T.σ (S.output k) ρ))) Mc) :=
  term_castCoupon laws Pi' (I.input ρ k) (I.output ρ k) hMc g

/-- The term of the typed image of an identity. -/
theorem term_typedImage_id (Pi' : G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) (ρ : H) (w : List (Fin n))
    (h : Expr.Untwisted T.σ (Expr.id (S := S) w)) (g : G) :
    Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
        (typedImage I ρ (.id w) h) (typedLabel I readers hreaders ρ (.id w) h g) =
      Expr.resolve (Pi' g) (completion (R.regAlgebra laws)
        (wordPassage (R.refPassage laws) (T.word w (leftLift T.σ w ρ)))
        (wordPassage (R.refPassage laws) (T.word w (leftLift T.σ w ρ))) 1) :=
  rfl

/-- The term of the typed image of a composite. -/
theorem term_typedImage_comp (Pi' : G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) (ρ : H)
    {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (h : Expr.Untwisted T.σ (Expr.comp f g))
    (ℓ : Expr.Labels G readers (Expr.comp f g)) :
    Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
        (typedImage I ρ (.comp f g) h) (typedLabel I readers hreaders ρ (.comp f g) h ℓ) =
      Expr.resolve (Pi' ℓ.1) (compNode (R.regAlgebra laws)
        (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
          (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2))
        (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
          (typedImage I ρ f h.1) (typedLabel I readers hreaders ρ f h.1 ℓ.2.1))) :=
  rfl

/-- The term of the typed image of a tensor product: the tensor rule of the terms of the two arms, renumbered along
the typed words of the concatenations. -/
theorem term_typedImage_tensor (Pi' : G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (h : Expr.Untwisted T.σ (Expr.tensor f g))
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) :
    Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
        (typedImage I ρ (.tensor f g) h) (typedLabel I readers hreaders ρ (.tensor f g) h ℓ) =
      (Expr.resolve (Pi' ℓ.1)
        ((tensorNode (R.regAlgebra laws)
            (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))))
            (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount
              R.wordReader (typedImage I (leftLift T.σ v' ρ) f h.1)
              (typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1))
            (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount
              R.wordReader (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2))).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim _ _))
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim _ _)))).submatrix
        (renumRow (Equiv.cast (congrArg (WordIdx R.letterDim) (T.word_tensor_out v v' ρ).symm)))
        (renumCol (Equiv.cast (congrArg (WordIdx R.letterDim)
          (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ).symm))) := by
  show Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi' R.readerCount R.wordReader
      (Bend.castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
        (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2)))
      ((castExprLabels (G := G) R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
        (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))).symm
        (ℓ.1, typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
          typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
  rw [term_castExpr, Equiv.apply_symm_apply]
  rfl

/-- **The lifted term of an untwisted expression is the term of its typed image** (Lemma 13.25, with the trivial
twists): at every right lift, the resolutions at the trivial twist on every node and the readers of the
typed letters, renumbered by the coordinates of the typed words. -/
theorem liftTerm_typedImage (Pi : H → G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (Pi₁ : G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) (hPi : Pi 1 = Pi₁) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels G readers e),
      Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers (T.liftedReader readers hreaders)
          ρ e ℓ =
        (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat Pi₁ R.readerCount R.wordReader
          (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ)).submatrix
          (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm) (renumCol (T.wordEquiv u (leftLift T.σ u ρ)).symm)
  | ρ, _, _, .coupon k, h, g => by
      obtain ⟨Mc, hMc, hmat⟩ := I.mat_eq ρ k
      rw [term_typedImage_coupon I laws readers hreaders Pi₁ ρ k h g hMc]
      change Expr.resolve (Pi (nodeTwist T.σ (S.input k) (S.output k) ρ) g)
        (completion (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ))
          (wordPassageAt T.σ (T.passage laws) (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k)) = _
      rw [nodeTwist_eq_one_of_untwisted (e := Expr.coupon (S := S) k) h ρ, hPi,
        T.wordPassageAt_eq_reindex laws (S.input k), T.wordPassageAt_eq_reindex laws (S.output k), hmat,
        completion_reindex, resolve_reindex]
  | ρ, _, _, .id w, h, g => by
      rw [term_typedImage_id I laws readers hreaders Pi₁ ρ w h g]
      change Expr.resolve (Pi (nodeTwist T.σ w w ρ) g)
        (completion (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) w (leftLift T.σ w ρ))
          (wordPassageAt T.σ (T.passage laws) w (leftLift T.σ w ρ)) 1) = _
      rw [nodeTwist_self, hPi, T.wordPassageAt_eq_reindex laws w,
        ← Matrix.submatrix_one_equiv (T.wordEquiv w (leftLift T.σ w ρ)).symm, completion_reindex, resolve_reindex]
  | ρ, _, _, .read a, _, ℓ => by
      change Expr.resolve (Pi (nodeTwist T.σ [a] [a] ρ) ℓ.1) (leftExtend (R.regAlgebra laws)
          (T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a ℓ.2)) = _
      rw [nodeTwist_self, hPi]
      exact (congrArg (Expr.resolve (Pi₁ ℓ.1)) (leftExtend_reindex (R.regAlgebra laws)
        (R.wordReader (T.lo (leftLift T.σ [a] ρ) a) (finCongr (hreaders (leftLift T.σ [a] ρ) a).symm ℓ.2))
        (T.wordEquiv [a] (leftLift T.σ [a] ρ)).symm (T.wordEquiv [a] (leftLift T.σ [a] ρ)).symm)).trans
        (resolve_reindex (Pi₁ ℓ.1) _ _ _)
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, h, ℓ => by
      rw [term_typedImage_comp I laws readers hreaders Pi₁ ρ f g h ℓ]
      change Expr.resolve (Pi (nodeTwist T.σ u w ρ) ℓ.1) (compNode (R.regAlgebra laws)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers (T.liftedReader readers hreaders)
          ρ g ℓ.2.2)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers (T.liftedReader readers hreaders)
          ρ f ℓ.2.1)) = _
      rw [nodeTwist_eq_one_of_untwisted (e := Expr.comp f g) h ρ, hPi, liftTerm_typedImage Pi Pi₁ hPi ρ g h.2 ℓ.2.2,
        liftTerm_typedImage Pi Pi₁ hPi ρ f h.1 ℓ.2.1, compNode_reindex, resolve_reindex]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
      have h1 : leftLift T.σ u' ρ = leftLift T.σ v' ρ := leftLift_eq_of_untwisted h.2 ρ
      have hl : leftLift T.σ (u ++ u') ρ = leftLift T.σ u (leftLift T.σ v' ρ) := by
        rw [leftLift_append, h1]
      have hPF : wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ) =
          wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)) := by
        rw [hl]
      rw [term_typedImage_tensor I laws readers hreaders Pi₁ ρ f g h ℓ, ← resolve_reindex, ← resolve_reindex]
      change Expr.resolve (Pi (nodeTwist T.σ (u ++ u') (v ++ v') ρ) ℓ.1)
          ((tensorNodeAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
              (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
              (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers
                (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓ.2.1)
              (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers
                (T.liftedReader readers hreaders) ρ g ℓ.2.2)).submatrix
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim v v'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u'))) = _
      rw [nodeTwist_eq_one_of_untwisted (e := Expr.tensor f g) h ρ, hPi, hPF, tensorNodeAt_self,
        liftTerm_typedImage Pi Pi₁ hPi (leftLift T.σ v' ρ) f h.1 ℓ.2.1, liftTerm_typedImage Pi Pi₁ hPi ρ g h.2 ℓ.2.2,
        T.wordPassageAt_eq_reindex laws u, tensorNode_reindex]
      simp only [Matrix.submatrix_submatrix]
      congr 2
      · funext ⟨a, y⟩
        exact congrArg (Prod.mk a) (T.appendEquiv_wordEquiv_symm_of_eq v v' (leftLift_append T.σ v v' ρ)
          (wordPerm_mul_leftLift T.σ v (leftLift T.σ v' ρ)).symm (T.word_tensor_out v v' ρ).symm y).symm
      · funext ⟨a, y⟩
        exact congrArg (Prod.mk a) (T.appendEquiv_wordEquiv_symm_of_eq u u' hl
          (by rw [wordPerm_mul_leftLift, h1]) (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ).symm
          y).symm

/-- **The value at the unit of an untwisted lifted term is that of its typed image**, the resolutions read through
`B` with `B 1 = 1`. -/
theorem liftUnitOf_typedImage (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e) :
    R.liftUnitOf laws T.dim T.σ (T.passage laws) mat B readers (T.liftedReader readers hreaders) ρ e ℓ =
      (R.unitOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ)).submatrix
        (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) := by
  have hPi : (fun t g => R.conjResolution (B t) g) 1 = R.resolution := by
    funext g
    show R.conjResolution (B 1) g = R.resolution g
    rw [hB1, R.conjResolution_one]
  change atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (B t) g) readers (T.liftedReader readers hreaders) ρ e ℓ) =
    (atUnit (R.regAlgebra laws) (R.termOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ))).submatrix
      _ _
  rw [liftTerm_typedImage I laws readers hreaders _ _ hPi ρ e h ℓ, atUnit_reindex]

end Terms

/-- The typed image of an untwisted expression is a read layer iff the expression is. -/
theorem isReadLayer_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e),
    Expr.IsReadLayer (typedImage I ρ e h) ↔ Expr.IsReadLayer e
  | ρ, _, _, .coupon k, _ => isReadLayer_castExpr (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))
  | _, _, _, .id _, _ => Iff.rfl
  | _, _, _, .read _, _ => Iff.rfl
  | _, _, _, .comp _ _, _ => Iff.rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h =>
      (isReadLayer_castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
        (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))).trans
        (and_congr (isReadLayer_typedImage (leftLift T.σ v' ρ) f h.1) (isReadLayer_typedImage ρ g h.2))

/-- **An untwisted expression forced at every lift has a forced typed image** (Lemmas 13.27 and 14.24): every coupon
natural at every lift has a natural typed coupon, and there is no reader. -/
theorem forced_typedImage (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e),
      SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) e →
        SymPlGH.Record.Direct.Forced R laws (typedImage I ρ e h)
  | ρ, _, _, .coupon k, h, hF =>
      (forced_castExpr laws (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))).mpr
        ((liftNatural_iff_naturalCoupon I laws B hB1 ρ k h).mp (hF ρ))
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, hF => hF.elim
  | ρ, _, _, .comp f g, h, hF => ⟨forced_typedImage B hB1 ρ f h.1 hF.1, forced_typedImage B hB1 ρ g h.2 hF.2⟩
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, hF =>
      (forced_castExpr laws (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
        (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))).mpr
        ⟨forced_typedImage B hB1 (leftLift T.σ v' ρ) f h.1 hF.1, forced_typedImage B hB1 ρ g h.2 hF.2⟩

/-- **An untwisted expression forced at every lift up to read layers has a typed image forced up to read layers**
(Lemmas 14.24 and 14.34). -/
theorem forcedR_typedImage (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e),
      SymPlGH.Record.Direct.ForcedRBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) e →
        SymPlGH.Record.Direct.ForcedR R laws (typedImage I ρ e h)
  | ρ, _, _, .coupon k, h, hF =>
      (forcedR_castExpr laws (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k))).mpr
        ((liftNatural_iff_naturalCoupon I laws B hB1 ρ k h).mp (hF ρ))
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, hF => hF.elim
  | ρ, _, _, .comp f g, h, hF => by
      rcases hF with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact Or.inl ⟨forcedR_typedImage B hB1 ρ f h.1 hf, forcedR_typedImage B hB1 ρ g h.2 hg⟩
      · exact Or.inr (Or.inl ⟨forced_typedImage I laws B hB1 ρ f h.1 hf, (isReadLayer_typedImage I ρ g h.2).mpr hg⟩)
      · exact Or.inr (Or.inr ⟨(isReadLayer_typedImage I ρ f h.1).mpr hf, forced_typedImage I laws B hB1 ρ g h.2 hg⟩)
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, hF =>
      (forcedR_castExpr laws (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
        (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2))).mpr
        ⟨forcedR_typedImage B hB1 (leftLift T.σ v' ρ) f h.1 hF.1, forcedR_typedImage B hB1 ρ g h.2 hF.2⟩

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed coupons of the route -/

section RouteImage

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation}

/-- The genuine cup of the typed letter of an untyped letter, at the left lift of its cup at a right lift. -/
def routeCupAt (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) (f : ℂ → L.K)
    (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (ρ : Equiv.Perm V) (b : Fin (2 * names.length)) :
    Fin (TD.datum f conj).signature.coupons :=
  datumCup (TD.datum f conj) ((routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [b, dualAt b] ρ) b)

/-- The genuine cap of the typed letter of an untyped letter, at the left lift of its cap at a right lift. -/
def routeCapAt (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) (f : ℂ → L.K)
    (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (ρ : Equiv.Perm V) (b : Fin (2 * names.length)) :
    Fin (TD.datum f conj).signature.coupons :=
  datumCap (TD.datum f conj) ((routeLifted TD f conj s).lo
    ((routeLifted TD f conj s).σ (dualAt b) * leftLift (routeLifted TD f conj s).σ [dualAt b, b] ρ) b)

variable {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {s : Letter → Equiv.Perm V}
  {C₀ : EvenDatumCore K' e names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The typed coupon of a coupon of the route at a right lift** (Section 14 and Lemma 14.24): a coupon of the table
is its typed coupon at the right lift, the genuine cup or cap of an untyped letter is the genuine cup or cap of its
typed letter at its left lift. -/
def routeTypedCoupon (hTC : TypedCouponsOf TD s C₀) (ρ : Equiv.Perm V) (k : Fin (routeSignature C₀ f conj).coupons) :
    Fin (TD.datum f conj).signature.coupons :=
  if h1 : k.val < C₀.coupons then TD.tableCoupon f conj (hTC.num (.inl (⟨k.val, h1⟩, ρ)))
  else if h2 : k.val < C₀.coupons + 2 * names.length then routeCupAt TD f conj s ρ ⟨k.val - C₀.coupons, by omega⟩
  else routeCapAt TD f conj s ρ ⟨k.val - C₀.coupons - 2 * names.length, by
    have hk : k.val < C₀.coupons + 2 * names.length + 2 * names.length := k.2
    omega⟩

/-- Every coupon of the route is a coupon of the table, a genuine cup or a genuine cap. -/
theorem routeCoupon_cases (k : Fin (routeSignature C₀ f conj).coupons) :
    (∃ k', k = C₀.tableCoupon f conj k') ∨ (∃ b : Fin (2 * names.length), k = datumCup (C₀.datum f conj) b) ∨
      ∃ b : Fin (2 * names.length), k = datumCap (C₀.datum f conj) b := by
  have hk : k.val < C₀.coupons + 2 * names.length + 2 * names.length := k.2
  by_cases h1 : k.val < C₀.coupons
  · exact Or.inl ⟨⟨k.val, h1⟩, Fin.ext rfl⟩
  by_cases h2 : k.val < C₀.coupons + 2 * names.length
  · refine Or.inr (Or.inl ⟨⟨k.val - C₀.coupons, by omega⟩, Fin.ext ?_⟩)
    change k.val = C₀.coupons + (k.val - C₀.coupons)
    omega
  · refine Or.inr (Or.inr ⟨⟨k.val - C₀.coupons - 2 * names.length, by omega⟩, Fin.ext ?_⟩)
    change k.val = C₀.coupons + 2 * names.length + (k.val - C₀.coupons - 2 * names.length)
    omega

/-- The typed coupon of a table coupon is the table coupon of the typed datum. -/
theorem routeTypedCoupon_table (hTC : TypedCouponsOf TD s C₀) (ρ : Equiv.Perm V) (k : Fin C₀.coupons) :
    routeTypedCoupon (f := f) (conj := conj) hTC ρ (C₀.tableCoupon f conj k) =
      TD.tableCoupon f conj (hTC.num (.inl (k, ρ))) := by
  have h1 : (C₀.tableCoupon f conj k).val < C₀.coupons := k.2
  unfold routeTypedCoupon
  exact dite_eq_left h1

/-- The typed coupon of a datum cup is the route cup. -/
theorem routeTypedCoupon_cup (hTC : TypedCouponsOf TD s C₀) (ρ : Equiv.Perm V) (b : Fin (2 * names.length)) :
    routeTypedCoupon (f := f) (conj := conj) hTC ρ (datumCup (C₀.datum f conj) b) = routeCupAt TD f conj s ρ b := by
  have hb := b.2
  have h1 : ¬ (datumCup (C₀.datum f conj) b).val < C₀.coupons := by
    change ¬ C₀.coupons + b.val < C₀.coupons
    omega
  have h2 : (datumCup (C₀.datum f conj) b).val < C₀.coupons + 2 * names.length := by
    change C₀.coupons + b.val < C₀.coupons + 2 * names.length
    omega
  unfold routeTypedCoupon
  rw [dite_eq_right h1, dite_eq_left h2]
  congr 1
  exact Fin.ext (by change C₀.coupons + b.val - C₀.coupons = b.val; omega)

/-- The typed coupon of a datum cap is the route cap. -/
theorem routeTypedCoupon_cap (hTC : TypedCouponsOf TD s C₀) (ρ : Equiv.Perm V) (b : Fin (2 * names.length)) :
    routeTypedCoupon (f := f) (conj := conj) hTC ρ (datumCap (C₀.datum f conj) b) = routeCapAt TD f conj s ρ b := by
  have hb := b.2
  have h1 : ¬ (datumCap (C₀.datum f conj) b).val < C₀.coupons := by
    change ¬ C₀.coupons + 2 * names.length + b.val < C₀.coupons
    omega
  have h2 : ¬ (datumCap (C₀.datum f conj) b).val < C₀.coupons + 2 * names.length := by
    change ¬ C₀.coupons + 2 * names.length + b.val < C₀.coupons + 2 * names.length
    omega
  unfold routeTypedCoupon
  rw [dite_eq_right h1, dite_eq_right h2]
  congr 1
  exact Fin.ext (by
    change C₀.coupons + 2 * names.length + b.val - C₀.coupons - 2 * names.length = b.val
    omega)

/-- The permutations of a letter and of its dual multiply to one, under the mate law. -/
theorem routeLifted_σ_mul_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * names.length)) :
    (routeLifted TD f conj s).σ b * (routeLifted TD f conj s).σ (dualAt b) = 1 := by
  change s (untypedLetter b) * s (untypedLetter (dualAt b)) = 1
  rw [untypedLetter_dualAt]
  have hm := mate (untypedLetter b)
  simp only [dualLetter] at hm ⊢
  rw [hm, mul_inv_cancel]

/-- **The typed coupons of the route** (Section 14 and Lemma 14.24): at every right lift a coupon of the table is its
typed coupon at that right lift and the genuine cup or cap of an untyped letter is the genuine cup or cap of its
typed letter, both read from one table. -/
def routeCouponImage (hTC : TypedCouponsOf TD s C₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) :
    (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj) where
  coupon := routeTypedCoupon hTC
  input ρ k := by
    rcases routeCoupon_cases k with ⟨k', rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [routeTypedCoupon_table, EvenDatumCore.tableCoupon_input, (hTC.num_spec _).1,
        show (routeSignature C₀ f conj).input (C₀.tableCoupon f conj k') = (C₀.couponWords k').1.map C₀.lo from
          C₀.tableCoupon_input k', leftLift, routeLifted_wordPerm TD f conj s C₀, routeLifted_word TD f conj s C₀]
      rfl
    · rw [routeTypedCoupon_cup, routeCupAt, datumCup_input,
        show (routeSignature C₀ f conj).input (datumCup (C₀.datum f conj) b) = [] from
          datumCup_input (C₀.datum f conj) b]
      rfl
    · rw [routeTypedCoupon_cap, routeCapAt, datumCap_input,
        show (routeSignature C₀ f conj).input (datumCap (C₀.datum f conj) b) = [dualAt b, b] from
          datumCap_input (C₀.datum f conj) b]
      change [(TD.datum f conj).dual ((routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (dualAt b) *
          leftLift (routeLifted TD f conj s).σ [dualAt b, b] ρ) b),
          (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (dualAt b) *
            leftLift (routeLifted TD f conj s).σ [dualAt b, b] ρ) b] =
        [(routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [dualAt b, b] ρ) (dualAt b),
          (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (dualAt b) *
            leftLift (routeLifted TD f conj s).σ [dualAt b, b] ρ) b]
      rw [routeLifted_dual TD s mate _ b, ← mul_assoc, routeLifted_σ_mul_dual mate b, one_mul]
  output ρ k := by
    rcases routeCoupon_cases k with ⟨k', rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [routeTypedCoupon_table, EvenDatumCore.tableCoupon_output, (hTC.num_spec _).1,
        show (routeSignature C₀ f conj).output (C₀.tableCoupon f conj k') = (C₀.couponWords k').2.map C₀.lo from
          C₀.tableCoupon_output k', leftLift, routeLifted_wordPerm TD f conj s C₀, routeLifted_word TD f conj s C₀]
      rfl
    · rw [routeTypedCoupon_cup, routeCupAt, datumCup_output,
        show (routeSignature C₀ f conj).output (datumCup (C₀.datum f conj) b) = [b, dualAt b] from
          datumCup_output (C₀.datum f conj) b]
      change [(routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [b, dualAt b] ρ) b,
          (TD.datum f conj).dual ((routeLifted TD f conj s).lo
            (leftLift (routeLifted TD f conj s).σ [b, dualAt b] ρ) b)] =
        [(routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [b, dualAt b] ρ) b,
          (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ b *
            leftLift (routeLifted TD f conj s).σ [b, dualAt b] ρ) (dualAt b)]
      rw [routeLifted_dual TD s mate _ b]
    · rw [routeTypedCoupon_cap, routeCapAt, datumCap_output,
        show (routeSignature C₀ f conj).output (datumCap (C₀.datum f conj) b) = [] from
          datumCap_output (C₀.datum f conj) b]
      rfl
  table ρ k := by
    rcases routeCoupon_cases k with ⟨k', rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [routeTypedCoupon_table]
      refine ⟨fun o i => φ (C₀.couponTable k' o i), fun o i => ?_, fun o i => ?_⟩
      · have hr := TD.mapRep_tableCoupon φ hφ hf (hTC.num (.inl (k', ρ))) o i
        rw [(hTC.num_spec _).2] at hr
        exact hr
      · exact C₀.mapRep_tableCoupon φ hφ hf₀ k' o i
    · rw [routeTypedCoupon_cup, routeCupAt]
      refine ⟨cupTable, ?_, ?_⟩
      · refine entries_eq_of_heq_idx (datumCup_input _ _) (datumCup_output _ _)
          (RecordDatum.heq_signatureMat_datumCup _) cupTable ?_
        rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
        rw [TD.cupsGenuine hf]
        simp [idxList, cupTable]
      · refine entries_eq_of_heq_idx (d := (routeLifted TD f conj s).dim) (datumCup_input (C₀.datum f conj) b)
          (datumCup_output (C₀.datum f conj) b) (RecordDatum.heq_signatureMat_datumCup (R := C₀.datum f conj) b)
          cupTable ?_
        rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
        exact (C₀.cupsGenuine hf₀ b x y).trans (by simp [idxList, cupTable])
    · rw [routeTypedCoupon_cap, routeCapAt]
      refine ⟨capTable, ?_, ?_⟩
      · refine entries_eq_of_heq_idx (datumCap_input _ _) (datumCap_output _ _)
          (RecordDatum.heq_signatureMat_datumCap _) capTable ?_
        rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
        rw [TD.capsGenuine hf]
        simp [idxList, capTable]
      · refine entries_eq_of_heq_idx (d := (routeLifted TD f conj s).dim) (datumCap_input (C₀.datum f conj) b)
          (datumCap_output (C₀.datum f conj) b) (RecordDatum.heq_signatureMat_datumCap (R := C₀.datum f conj) b)
          capTable ?_
        rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
        exact (C₀.capsGenuine hf₀ b x y).trans (by simp [idxList, capTable])

end RouteImage

/-! ## The untwisted occurrences of the route at the typed datum -/

section RouteStatements

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}

/-- **An untwisted coupon of the route is natural at the typed datum iff its typed coupons are
natural** (Lemma 14.24). -/
theorem routeLiftNatural_iff_naturalCoupon (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
    (hB1 : B 1 = 1) (k : Fin (C.datum f conj).signature.coupons)
    (hk : wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.input k) =
      wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.output k)) :
    RouteLiftNatural TD C f conj s laws B k ↔ ∀ ρ, (TD.datum f conj).NaturalCoupon laws (I.coupon ρ k) :=
  forall_congr' fun ρ => LiftedLetters.liftNatural_iff_naturalCoupon I laws B hB1 ρ k hk

/-- **An untwisted expression of the route forced at the typed datum has a forced typed image** at every right
lift. -/
theorem forced_typedImage_of_liftForced (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
    (hB1 : B 1 = 1) (ρ : Equiv.Perm V) {u v : List (Fin (C.datum f conj).letters)}
    (E : OExpr (C.datum f conj).signature u v) (h : Expr.Untwisted (routeLifted TD f conj s).σ E)
    (hE : LiftForced TD C f conj s laws B E) :
    Forced (TD.datum f conj) laws (LiftedLetters.typedImage I ρ E h) :=
  LiftedLetters.forced_typedImage I laws B hB1 ρ E h hE

/-- **An untwisted expression of the route forced at the typed datum up to read layers has a typed image forced up to
read layers** at every right lift. -/
theorem forcedR_typedImage_of_liftForcedR (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
    (hB1 : B 1 = 1) (ρ : Equiv.Perm V) {u v : List (Fin (C.datum f conj).letters)}
    (E : OExpr (C.datum f conj).signature u v) (h : Expr.Untwisted (routeLifted TD f conj s).σ E)
    (hE : LiftForcedR TD C f conj s laws B E) :
    ForcedR (TD.datum f conj) laws (LiftedLetters.typedImage I ρ E h) :=
  LiftedLetters.forcedR_typedImage I laws B hB1 ρ E h hE

end RouteStatements

end SymPlGH.Record.Direct
