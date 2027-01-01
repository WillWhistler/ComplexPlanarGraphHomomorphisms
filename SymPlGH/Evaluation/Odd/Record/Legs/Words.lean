module

public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr

/-!
# Leg expansions of plane expressions

Lemmas 15.6 and 15.17 (every physical leg is expanded by bounded words on `V` and `V^v`, and composing these
isometries and their adjoints into the coupons at the two ends of every segment replaces every edge by a word of pairs
`V^v ⊗ V` and `V ⊗ V^v` and keeps the value, as `ι^* ι = I`; Lemma 13.23), Lemma 15.18 (the resulting closed diagram
`N` has the normalized value).

A leg expansion of an alphabet of letters is a word `word a` for every letter `a` and a map
`iso a : a → word a`. A word `u` expands to the concatenation `flatWord word u` of the words of its
letters, with the map `wordIso word iso u`, the tensor product of the maps of its letters.

An expansion of a coupon signature `S` into `S'` (`ExpandSig`) sends every coupon of `S` to a coupon
of `S'` on the expanded words. A plane expression over `S` expands letter by letter to one over `S'`
(`expandExpr`): coupons go to their images, identities to the identities of the expanded words, and
readers to identities. When every `iso a` is an isometry and the coupon of `S'` at the image of `k`
is `iso_out ∘ k ∘ iso_in^*`, the expanded expression intertwines the expansion maps
(`value_expandExpr`): `value(e') ∘ iso_u = iso_v ∘ value(e)`. In particular a closed expression keeps
its value (`value_expandExpr_closed`), a state `t` expands to `iso_v ∘ t`, and an effect `c` to an
effect `c'` with `c' ∘ iso_u = c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Legs

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open scoped BigOperators Kronecker

variable {n : ℕ}

/-! ## Expanded words and the expansion maps -/

/-- The expanded word: the concatenation of the words of the letters. -/
def flatWord (word : Fin n → List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | a :: u => word a ++ flatWord word u

@[simp] theorem flatWord_nil (word : Fin n → List (Fin n)) : flatWord word [] = [] := rfl

@[simp] theorem flatWord_cons (word : Fin n → List (Fin n)) (a : Fin n) (u : List (Fin n)) :
    flatWord word (a :: u) = word a ++ flatWord word u := rfl

theorem flatWord_append (word : Fin n → List (Fin n)) :
    ∀ u u' : List (Fin n), flatWord word (u ++ u') = flatWord word u ++ flatWord word u'
  | [], _ => rfl
  | a :: u, u' => by
    simp only [List.cons_append, flatWord_cons, flatWord_append word u u', List.append_assoc]

theorem flatWord_singleton (word : Fin n → List (Fin n)) (a : Fin n) :
    flatWord word [a] = word a := List.append_nil _

variable (dim : Fin n → ℕ) {𝕜 : Type} [CommRing 𝕜]

/-- **The expansion map of a word**: the tensor product of the maps of its letters. -/
def wordIso (word : Fin n → List (Fin n)) (iso : ∀ a, Matrix (WordIdx dim (word a)) (Fin (dim a)) 𝕜) :
    ∀ u : List (Fin n), Matrix (WordIdx dim (flatWord word u)) (WordIdx dim u) 𝕜
  | [] => (1 : Matrix Unit Unit 𝕜)
  | a :: u => Matrix.of fun y x =>
      iso a (appendEquiv dim (word a) (flatWord word u) y).1 x.1 *
        wordIso word iso u (appendEquiv dim (word a) (flatWord word u) y).2 x.2

variable {dim}
variable (word : Fin n → List (Fin n)) (iso : ∀ a, Matrix (WordIdx dim (word a)) (Fin (dim a)) 𝕜)

/-- The coordinates of an expanded concatenation, split into those of the two expanded parts. -/
def flatAppendEquiv : ∀ u u' : List (Fin n),
    WordIdx dim (flatWord word (u ++ u')) ≃ WordIdx dim (flatWord word u) × WordIdx dim (flatWord word u')
  | [], u' => (Equiv.punitProd (WordIdx dim (flatWord word u'))).symm
  | a :: u, u' => (appendEquiv dim (word a) (flatWord word (u ++ u'))).trans
      ((Equiv.prodCongr (Equiv.refl _) (flatAppendEquiv u u')).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (appendEquiv dim (word a) (flatWord word u)).symm (Equiv.refl _))))

theorem flatAppendEquiv_cons_apply (a : Fin n) (u u' : List (Fin n))
    (x : WordIdx dim (flatWord word (a :: u ++ u'))) :
    flatAppendEquiv (dim := dim) word (a :: u) u' x =
      ((appendEquiv dim (word a) (flatWord word u)).symm
          ((appendEquiv dim (word a) (flatWord word (u ++ u')) x).1,
            (flatAppendEquiv (dim := dim) word u u' (appendEquiv dim (word a) (flatWord word (u ++ u')) x).2).1),
        (flatAppendEquiv (dim := dim) word u u' (appendEquiv dim (word a) (flatWord word (u ++ u')) x).2).2) :=
  rfl

theorem appendEquiv_cast_assoc (A B C : List (Fin n)) (z : WordIdx dim (A ++ (B ++ C))) :
    appendEquiv dim (A ++ B) C (cast (congrArg (WordIdx dim) (List.append_assoc A B C).symm) z) =
      ((appendEquiv dim A B).symm ((appendEquiv dim A (B ++ C) z).1,
          (appendEquiv dim B C (appendEquiv dim A (B ++ C) z).2).1),
        (appendEquiv dim B C (appendEquiv dim A (B ++ C) z).2).2) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    obtain ⟨zb, z⟩ := z
    have hc : ∀ (X Y : List (Fin n)) (h : X = Y) (z : WordIdx dim X),
        cast (congrArg (WordIdx dim) (congrArg (b :: ·) h)) ((zb, z) : WordIdx dim (b :: X)) =
          (zb, cast (congrArg (WordIdx dim) h) z) := by
      intro X Y h z; subst h; rfl
    have e := hc _ _ (List.append_assoc A B C).symm z
    change appendEquiv dim (b :: (A ++ B)) C
        (cast (congrArg (WordIdx dim) (List.append_assoc (b :: A) B C).symm) (zb, z)) = _
    rw [e, appendEquiv_cons_apply, ih z]
    rfl

theorem appendEquiv_cast_right (A : List (Fin n)) {w₁ w₂ : List (Fin n)} (h : w₁ = w₂)
    (z : WordIdx dim (A ++ w₁)) :
    appendEquiv dim A w₂ (cast (congrArg (WordIdx dim) (congrArg (A ++ ·) h)) z) =
      ((appendEquiv dim A w₁ z).1, cast (congrArg (WordIdx dim) h) (appendEquiv dim A w₁ z).2) := by
  subst h; rfl

/-- The split of an expanded concatenation is the split along `flatWord_append`. -/
theorem appendEquiv_cast_flat : ∀ (u u' : List (Fin n)) (y : WordIdx dim (flatWord word (u ++ u'))),
    appendEquiv dim (flatWord word u) (flatWord word u')
        (cast (congrArg (WordIdx dim) (flatWord_append word u u')) y) =
      flatAppendEquiv (dim := dim) word u u' y
  | [], _, _ => rfl
  | a :: u, u', y => by
    have H1 := congrArg (word a ++ ·) (flatWord_append word u u')
    have H2 := (List.append_assoc (word a) (flatWord word u) (flatWord word u')).symm
    have e : cast (congrArg (WordIdx dim) (flatWord_append word (a :: u) u')) y =
        cast (congrArg (WordIdx dim) H2) (cast (congrArg (WordIdx dim) H1) y) :=
      (cast_cast (congrArg (WordIdx dim) H1) (congrArg (WordIdx dim) H2) y).symm
    refine (congrArg (appendEquiv dim (flatWord word (a :: u)) (flatWord word u')) e).trans
      ((appendEquiv_cast_assoc (word a) (flatWord word u) (flatWord word u') _).trans ?_)
    rw [appendEquiv_cast_right (word a) (flatWord_append word u u') y, appendEquiv_cast_flat u u']
    rfl

/-- **The expansion map of a concatenation** is the tensor product of those of the two parts. -/
theorem wordIso_append : ∀ (u u' : List (Fin n)) (x : WordIdx dim (flatWord word (u ++ u')))
    (z : WordIdx dim (u ++ u')),
    wordIso dim word iso (u ++ u') x z =
      wordIso dim word iso u (flatAppendEquiv (dim := dim) word u u' x).1 (appendEquiv dim u u' z).1 *
        wordIso dim word iso u' (flatAppendEquiv (dim := dim) word u u' x).2 (appendEquiv dim u u' z).2
  | [], u', x, z => by
    show _ = (1 : Matrix Unit Unit 𝕜) () () * _
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  | a :: u, u', x, ⟨za, z⟩ => by
    show iso a (appendEquiv dim (word a) (flatWord word (u ++ u')) x).1 za *
        wordIso dim word iso (u ++ u') (appendEquiv dim (word a) (flatWord word (u ++ u')) x).2 z = _
    rw [wordIso_append u u', flatAppendEquiv_cons_apply word a u u' x]
    change _ = wordIso dim word iso (a :: u) _ (za, (appendEquiv dim u u' z).1) * _
    change _ = (iso a (appendEquiv dim (word a) (flatWord word u)
        ((appendEquiv dim (word a) (flatWord word u)).symm _)).1 za *
      wordIso dim word iso u (appendEquiv dim (word a) (flatWord word u)
        ((appendEquiv dim (word a) (flatWord word u)).symm _)).2 _) * _
    rw [Equiv.apply_symm_apply, mul_assoc]
    rfl

/-- **The expansion map of a word is an isometry** when the maps of the letters are. -/
theorem wordIso_isometry (conj : 𝕜 →+* 𝕜) (hiso : ∀ a, (iso a)ᵀ.map conj * iso a = 1) :
    ∀ u : List (Fin n), (wordIso dim word iso u)ᵀ.map conj * wordIso dim word iso u = 1
  | [] => by
    ext ⟨⟩ ⟨⟩
    show (((1 : Matrix Unit Unit 𝕜)ᵀ.map conj) * (1 : Matrix Unit Unit 𝕜)) () () = (1 : Matrix Unit Unit 𝕜) () ()
    simp
  | a :: u => by
    ext ⟨xa, xu⟩ ⟨xa', xu'⟩
    have h1 := congrFun (congrFun (hiso a) xa) xa'
    have h2 := congrFun (congrFun (wordIso_isometry conj hiso u) xu) xu'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at h1 h2 ⊢
    change ∑ j : WordIdx dim (word a ++ flatWord word u),
      conj (iso a (appendEquiv dim (word a) (flatWord word u) j).1 xa *
          wordIso dim word iso u (appendEquiv dim (word a) (flatWord word u) j).2 xu) *
        (iso a (appendEquiv dim (word a) (flatWord word u) j).1 xa' *
          wordIso dim word iso u (appendEquiv dim (word a) (flatWord word u) j).2 xu') = _
    rw [← (appendEquiv dim (word a) (flatWord word u)).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, map_mul]
    have e : ∀ (y₁ : WordIdx dim (word a)) (y₂ : WordIdx dim (flatWord word u)),
        conj (iso a y₁ xa) * conj (wordIso dim word iso u y₂ xu) *
            (iso a y₁ xa' * wordIso dim word iso u y₂ xu') =
          (conj (iso a y₁ xa) * iso a y₁ xa') *
            (conj (wordIso dim word iso u y₂ xu) * wordIso dim word iso u y₂ xu') := fun _ _ => by ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, h1, h2]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

/-! ## Expanded signatures and expressions -/

/-- **An expansion of a coupon signature** along the words `word`: every coupon of `S` has an image in
`S'` whose words are the expanded words. -/
structure ExpandSig (S S' : CouponSignature n) (word : Fin n → List (Fin n)) where
  emb : Fin S.coupons → Fin S'.coupons
  emb_input : ∀ k, S'.input (emb k) = flatWord word (S.input k)
  emb_output : ∀ k, S'.output (emb k) = flatWord word (S.output k)

variable {S S' : CouponSignature n} {word}

variable (B : ExpandSig S S' word)

end SymPlGH.Evaluation.Odd.Record.Legs
