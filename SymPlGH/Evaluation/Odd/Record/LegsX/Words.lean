module

public import SymPlGH.Evaluation.Odd.Record.Legs.Words

/-!
# Leg expansions into another alphabet

See Section 15.

As `Legs.wordIso` and `Legs.ExpandSig`, with the expanded words in a second alphabet: every letter `a` of an
alphabet `Fin n` (dimensions `dim`) goes to a word `word a` of an alphabet `Fin m` (dimensions `dt`), by a map
`iso a`. This is the form of the leg expansion followed by the fusion of the pairs: the letters `l(s, u)` of the
charged datum go to words of fused pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.LegsX

open Matrix SymPlGH.Evaluation.Odd.Record.Bend SymPlGH.Evaluation.Odd.Record.Legs
open scoped BigOperators Kronecker

variable {n m : ℕ}

/-- The expanded word: the concatenation of the words of the letters. -/
def flatWord (word : Fin n → List (Fin m)) : List (Fin n) → List (Fin m)
  | [] => []
  | a :: u => word a ++ flatWord word u

@[simp] theorem flatWord_nil (word : Fin n → List (Fin m)) : flatWord word [] = [] := rfl

@[simp] theorem flatWord_cons (word : Fin n → List (Fin m)) (a : Fin n) (u : List (Fin n)) :
    flatWord word (a :: u) = word a ++ flatWord word u := rfl

theorem flatWord_append (word : Fin n → List (Fin m)) :
    ∀ u u' : List (Fin n), flatWord word (u ++ u') = flatWord word u ++ flatWord word u'
  | [], _ => rfl
  | a :: u, u' => by
    simp only [List.cons_append, flatWord_cons, flatWord_append word u u', List.append_assoc]

theorem flatWord_singleton (word : Fin n → List (Fin m)) (a : Fin n) :
    flatWord word [a] = word a := List.append_nil _

variable (dt : Fin m → ℕ) (dim : Fin n → ℕ) {𝕜 : Type} [CommRing 𝕜]

/-- **The expansion map of a word**: the tensor product of the maps of its letters. -/
def wordIso (word : Fin n → List (Fin m)) (iso : ∀ a, Matrix (WordIdx dt (word a)) (Fin (dim a)) 𝕜) :
    ∀ u : List (Fin n), Matrix (WordIdx dt (flatWord word u)) (WordIdx dim u) 𝕜
  | [] => (1 : Matrix Unit Unit 𝕜)
  | a :: u => Matrix.of fun y x =>
      iso a (appendEquiv dt (word a) (flatWord word u) y).1 x.1 *
        wordIso word iso u (appendEquiv dt (word a) (flatWord word u) y).2 x.2

variable {dt dim}
variable (word : Fin n → List (Fin m)) (iso : ∀ a, Matrix (WordIdx dt (word a)) (Fin (dim a)) 𝕜)

/-- The coordinates of an expanded concatenation, split into those of the two expanded parts. -/
def flatAppendEquiv : ∀ u u' : List (Fin n),
    WordIdx dt (flatWord word (u ++ u')) ≃ WordIdx dt (flatWord word u) × WordIdx dt (flatWord word u')
  | [], u' => (Equiv.punitProd (WordIdx dt (flatWord word u'))).symm
  | a :: u, u' => (appendEquiv dt (word a) (flatWord word (u ++ u'))).trans
      ((Equiv.prodCongr (Equiv.refl _) (flatAppendEquiv u u')).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (appendEquiv dt (word a) (flatWord word u)).symm (Equiv.refl _))))

theorem flatAppendEquiv_cons_apply (a : Fin n) (u u' : List (Fin n))
    (x : WordIdx dt (flatWord word (a :: u ++ u'))) :
    flatAppendEquiv (dt := dt) word (a :: u) u' x =
      ((appendEquiv dt (word a) (flatWord word u)).symm
          ((appendEquiv dt (word a) (flatWord word (u ++ u')) x).1,
            (flatAppendEquiv (dt := dt) word u u' (appendEquiv dt (word a) (flatWord word (u ++ u')) x).2).1),
        (flatAppendEquiv (dt := dt) word u u' (appendEquiv dt (word a) (flatWord word (u ++ u')) x).2).2) :=
  rfl

/-- The split of an expanded concatenation is the split along `flatWord_append`. -/
theorem appendEquiv_cast_flat : ∀ (u u' : List (Fin n)) (y : WordIdx dt (flatWord word (u ++ u'))),
    appendEquiv dt (flatWord word u) (flatWord word u')
        (cast (congrArg (WordIdx dt) (flatWord_append word u u')) y) =
      flatAppendEquiv (dt := dt) word u u' y
  | [], _, _ => rfl
  | a :: u, u', y => by
    have H1 := congrArg (word a ++ ·) (flatWord_append word u u')
    have H2 := (List.append_assoc (word a) (flatWord word u) (flatWord word u')).symm
    have e : cast (congrArg (WordIdx dt) (flatWord_append word (a :: u) u')) y =
        cast (congrArg (WordIdx dt) H2) (cast (congrArg (WordIdx dt) H1) y) :=
      (cast_cast (congrArg (WordIdx dt) H1) (congrArg (WordIdx dt) H2) y).symm
    refine (congrArg (appendEquiv dt (flatWord word (a :: u)) (flatWord word u')) e).trans
      ((Legs.appendEquiv_cast_assoc (word a) (flatWord word u) (flatWord word u') _).trans ?_)
    rw [Legs.appendEquiv_cast_right (word a) (flatWord_append word u u') y, appendEquiv_cast_flat u u']
    rfl

/-- **The expansion map of a concatenation** is the tensor product of those of the two parts. -/
theorem wordIso_append : ∀ (u u' : List (Fin n)) (x : WordIdx dt (flatWord word (u ++ u')))
    (z : WordIdx dim (u ++ u')),
    wordIso dt dim word iso (u ++ u') x z =
      wordIso dt dim word iso u (flatAppendEquiv (dt := dt) word u u' x).1 (appendEquiv dim u u' z).1 *
        wordIso dt dim word iso u' (flatAppendEquiv (dt := dt) word u u' x).2 (appendEquiv dim u u' z).2
  | [], u', x, z => by
    show _ = (1 : Matrix Unit Unit 𝕜) () () * _
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  | a :: u, u', x, ⟨za, z⟩ => by
    show iso a (appendEquiv dt (word a) (flatWord word (u ++ u')) x).1 za *
        wordIso dt dim word iso (u ++ u') (appendEquiv dt (word a) (flatWord word (u ++ u')) x).2 z = _
    rw [wordIso_append u u', flatAppendEquiv_cons_apply word a u u' x]
    change _ = wordIso dt dim word iso (a :: u) _ (za, (appendEquiv dim u u' z).1) * _
    change _ = (iso a (appendEquiv dt (word a) (flatWord word u)
        ((appendEquiv dt (word a) (flatWord word u)).symm _)).1 za *
      wordIso dt dim word iso u (appendEquiv dt (word a) (flatWord word u)
        ((appendEquiv dt (word a) (flatWord word u)).symm _)).2 _) * _
    rw [Equiv.apply_symm_apply, mul_assoc]
    rfl

/-- **The expansion map of a word is an isometry** when the maps of the letters are. -/
theorem wordIso_isometry (conj : 𝕜 →+* 𝕜) (hiso : ∀ a, (iso a)ᵀ.map conj * iso a = 1) :
    ∀ u : List (Fin n), (wordIso dt dim word iso u)ᵀ.map conj * wordIso dt dim word iso u = 1
  | [] => by
    ext ⟨⟩ ⟨⟩
    show (((1 : Matrix Unit Unit 𝕜)ᵀ.map conj) * (1 : Matrix Unit Unit 𝕜)) () () = (1 : Matrix Unit Unit 𝕜) () ()
    simp
  | a :: u => by
    ext ⟨xa, xu⟩ ⟨xa', xu'⟩
    have h1 := congrFun (congrFun (hiso a) xa) xa'
    have h2 := congrFun (congrFun (wordIso_isometry conj hiso u) xu) xu'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at h1 h2 ⊢
    change ∑ j : WordIdx dt (word a ++ flatWord word u),
      conj (iso a (appendEquiv dt (word a) (flatWord word u) j).1 xa *
          wordIso dt dim word iso u (appendEquiv dt (word a) (flatWord word u) j).2 xu) *
        (iso a (appendEquiv dt (word a) (flatWord word u) j).1 xa' *
          wordIso dt dim word iso u (appendEquiv dt (word a) (flatWord word u) j).2 xu') = _
    rw [← (appendEquiv dt (word a) (flatWord word u)).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, map_mul]
    have e : ∀ (y₁ : WordIdx dt (word a)) (y₂ : WordIdx dt (flatWord word u)),
        conj (iso a y₁ xa) * conj (wordIso dt dim word iso u y₂ xu) *
            (iso a y₁ xa' * wordIso dt dim word iso u y₂ xu') =
          (conj (iso a y₁ xa) * iso a y₁ xa') *
            (conj (wordIso dt dim word iso u y₂ xu) * wordIso dt dim word iso u y₂ xu') := fun _ _ => by ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, h1, h2]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

/-- **An expansion of a coupon signature into a signature of another alphabet** along the words `word`. -/
structure ExpandSig (S : CouponSignature n) (S' : CouponSignature m) (word : Fin n → List (Fin m)) where
  emb : Fin S.coupons → Fin S'.coupons
  emb_input : ∀ k, S'.input (emb k) = flatWord word (S.input k)
  emb_output : ∀ k, S'.output (emb k) = flatWord word (S.output k)

end SymPlGH.Evaluation.Odd.Record.LegsX
