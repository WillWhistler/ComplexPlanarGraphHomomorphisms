module

public import SymPlGH.Evaluation.Odd.Record.Legs.Pairs
public import SymPlGH.Evaluation.Odd.Record.WordSnake
public import SymPlGH.Evaluation.Odd.Record.DualRev

/-!
# The expansion of the dual letter is the genuine dual of the expansion

See Section 15.

At an expansion table whose leg letters have genuine caps (the cap of `l(s, d)` pairs equal colours, a law of the
table), the nested cap of the word of a letter, read on the expansion maps of the dual letter and of the letter, is
the cap of the letter (`ExpansionTable.genuineDual_pairsExpansion`).

The word of a letter is a word of `m` pairs `V^v V = l(s, e) l(s, −e)`, and so is the word of its dual letter, the
reversed dual word. The nested cap of a word of pairs meets the first pair of the word with the last pair of the
reversed dual word, one pair at a time (`capMat_pairsMap`): for maps into the pairs by factors `F` and `G` of one pair,
it is the `m`-th power of the caps of one pair on `G ⊗ F`. For factors read through the colours of the pair,
`f(x, p, r)` and `g(x', p, r)`, the caps of one pair give `∑_(p, r) g(x', p, r) f(x, r, p)` (`pairing_colourFactor`).
For the factors of a degree and of its negative, read in the orientation of the shore, this is `δ(x, x')`
(`pairColour_pairing`): the seed `σ ⊗ e_x` of a negative oriented degree against its genuine dual `e_x' ⊗ σ̄` gives
`∑_p σ̄(p) σ(p) δ(x, x')`, and the copies `e_x ⊗ e_x` of the degree `0` give `δ(x, x')`. Hence the nested cap is
`δ(x, x')^m = δ(x, x')`, the cap of the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Legs
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped BigOperators

namespace Legs

section Sums

/-- A double sum over `(ι × γ × δ) × (β₁ × β₂ × κ)` of a product of a function on `ι × κ` and one on
`γ × δ × β₁ × β₂` is the product of the sums. -/
theorem sum_split_factor {ι γ δ β₁ β₂ κ K : Type*} [Fintype ι] [Fintype γ] [Fintype δ] [Fintype β₁]
    [Fintype β₂] [Fintype κ] [CommRing K] (A : ι → κ → K) (B : γ → δ → β₁ → β₂ → K) :
    ∑ t : ι × γ × δ, ∑ v : β₁ × β₂ × κ, A t.1 v.2.2 * B t.2.1 t.2.2 v.1 v.2.1 =
      (∑ i, ∑ k, A i k) * ∑ c, ∑ d, ∑ b₁, ∑ b₂, B c d b₁ b₂ := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]

/-- A fourfold sum over `Fin aᵢ` of a function of the casts to `Fin b` is the fourfold sum over `Fin b`. -/
theorem sum_fin_cast₄ {M : Type*} [AddCommMonoid M] {a₁ a₂ a₃ a₄ b : ℕ} (h₁ : a₁ = b) (h₂ : a₂ = b)
    (h₃ : a₃ = b) (h₄ : a₄ = b) (φ : Fin b → Fin b → Fin b → Fin b → M) :
    ∑ i₁ : Fin a₁, ∑ i₂ : Fin a₂, ∑ i₃ : Fin a₃, ∑ i₄ : Fin a₄,
        φ (Fin.cast h₁ i₁) (Fin.cast h₂ i₂) (Fin.cast h₃ i₃) (Fin.cast h₄ i₄) =
      ∑ p, ∑ r, ∑ k, ∑ l, φ p r k l := by
  subst h₁ h₂ h₃ h₄
  rfl

end Sums

variable {n : ℕ} (dim : Fin n → ℕ)

theorem cast_cons_cons {b c : Fin n} {l l' : List (Fin n)} (h : l = l') (H : b :: c :: l = b :: c :: l')
    (y : Fin (dim b)) (z : Fin (dim c)) (r : WordIdx dim l) :
    cast (congrArg (WordIdx dim) H) ((y, z, r) : WordIdx dim (b :: c :: l)) =
      ((y, z, cast (congrArg (WordIdx dim) h) r) : WordIdx dim (b :: c :: l')) := by
  subst h
  rfl

/-- The coordinates of `(A b') c'` read on `B b c`, for `A = B`, `b' = b`, `c' = c`. -/
theorem cast_append_pair {A B : List (Fin n)} (hA : A = B) {b' c' b c : Fin n} (e₁ : b' = b) (e₂ : c' = c)
    (H : (A ++ [b']) ++ [c'] = B ++ [b, c]) (r : WordIdx dim A) (y : Fin (dim b')) (z : Fin (dim c')) :
    cast (congrArg (WordIdx dim) H)
        ((appendEquiv dim (A ++ [b']) [c']).symm ((appendEquiv dim A [b']).symm (r, (y, ())), (z, ()))) =
      (appendEquiv dim B [b, c]).symm (cast (congrArg (WordIdx dim) hA) r,
        (Fin.cast (congrArg dim e₁) y, (Fin.cast (congrArg dim e₂) z, ()))) := by
  subst B b c
  refine (cast_assoc_eq dim A [b'] [c'] H _).trans ?_
  apply (appendEquiv dim A [b', c']).injective
  refine (appendEquiv_assocIdx dim A [b'] [c'] _).trans ?_
  simp only [Equiv.apply_symm_apply]
  rfl

variable {𝕜 : Type} [CommRing 𝕜] {q : ℕ}

theorem pairsMap_succ (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (m : ℕ)
    (y : WordIdx dim (pairs b c (m + 1))) (x : Fin q) :
    pairsMap b c f (m + 1) y x = f x y.1 y.2.1 * pairsMap b c f m y.2.2 x := rfl

/-- **The map into `m + 1` pairs, split at its last pair.** -/
theorem pairsMap_snoc (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (m : ℕ) :
    ∀ (w : WordIdx dim (pairs b c m)) (y : Fin (dim b)) (z : Fin (dim c)) (x : Fin q),
      pairsMap b c f (m + 1) (cast (congrArg (WordIdx dim) (ExpansionTable.pairs_append b c m))
        ((appendEquiv dim (pairs b c m) [b, c]).symm (w, (y, (z, ()))))) x = pairsMap b c f m w x * f x y z := by
  induction m with
  | zero =>
    intro w y z x
    show f x y z * 1 = 1 * f x y z
    ring
  | succ m ih =>
    intro w y z x
    obtain ⟨w₀, w₁, w⟩ := w
    rw [show cast (congrArg (WordIdx dim) (ExpansionTable.pairs_append b c (m + 1)))
        ((appendEquiv dim (pairs b c (m + 1)) [b, c]).symm ((w₀, w₁, w), (y, (z, ())))) =
        ((w₀, w₁, cast (congrArg (WordIdx dim) (ExpansionTable.pairs_append b c m))
          ((appendEquiv dim (pairs b c m) [b, c]).symm (w, (y, (z, ()))))) :
            WordIdx dim (pairs b c (m + 1 + 1))) from
      cast_cons_cons dim (ExpansionTable.pairs_append b c m) (ExpansionTable.pairs_append b c (m + 1)) w₀ w₁ _]
    show f x w₀ w₁ * pairsMap b c f (m + 1) _ x = f x w₀ w₁ * pairsMap b c f m w x * f x y z
    rw [ih w y z x]
    ring

end Legs

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

theorem revSplit_symm_apply (a : Fin R.letters) (w : List (Fin R.letters))
    (r : WordIdx R.letterDim (R.revDual w)) (y : Fin (R.letterDim (R.dual a))) :
    (R.revSplit a w).symm (r, y) =
      cast (congrArg (WordIdx R.letterDim) (revDual_cons a w).symm)
        ((appendEquiv R.letterDim (R.revDual w) [R.dual a]).symm (r, (y, ()))) := rfl

/-- The nested cap of a word with two first letters `a b`, at the coordinates of its reversed dual word split into
those of the rest, of `b^v` and of `a^v`. -/
theorem capMat_cons_cons (a b : Fin R.letters) (w : List (Fin R.letters))
    (uin : WordIdx R.letterDim (R.revDual w)) (ub : Fin (R.letterDim (R.dual b)))
    (ua : Fin (R.letterDim (R.dual a))) (v : WordIdx R.letterDim (a :: b :: w)) :
    R.capMat (a :: b :: w) ((R.revSplit a (b :: w)).symm ((R.revSplit b w).symm (uin, ub), ua)) v =
      R.capMat w uin v.2.2 * R.cap b () (ub, (v.2.1, ())) * R.cap a () (ua, (v.1, ())) := by
  simp only [RecordDatum.capMat, Equiv.apply_symm_apply]

end RecordDatum

namespace ExpansionTable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q}
  {Res : ResiduePalette Pr} {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

theorem dual_pairDeg (s : Bool) : R.dual (T.legLetter s (pairDeg N s)) = T.legLetter s (pairDegV N s) := by
  rw [T.dualCharge, neg_pairDeg]

theorem dual_pairDegV (s : Bool) : R.dual (T.legLetter s (pairDegV N s)) = T.legLetter s (pairDeg N s) := by
  rw [T.dualCharge, neg_pairDegV]

/-- The coordinates of the reversed dual word of `m + 1` pairs from those of `m` pairs and of the last pair. -/
def pairSplit (s : Bool) (m : ℕ) :
    WordIdx R.letterDim (R.revDual (T.pairWord s m)) × (Fin (R.letterDim (R.dual (T.legLetter s (pairDegV N s)))) ×
        Fin (R.letterDim (R.dual (T.legLetter s (pairDeg N s))))) ≃
      WordIdx R.letterDim (R.revDual (T.pairWord s (m + 1))) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (R.revSplit (T.legLetter s (pairDegV N s)) (T.pairWord s m)).symm (Equiv.refl _)).trans
      (R.revSplit (T.legLetter s (pairDeg N s)) (T.legLetter s (pairDegV N s) :: T.pairWord s m)).symm)

theorem pairSplit_apply (s : Bool) (m : ℕ) (uin : WordIdx R.letterDim (R.revDual (T.pairWord s m)))
    (uc : Fin (R.letterDim (R.dual (T.legLetter s (pairDegV N s)))))
    (ub : Fin (R.letterDim (R.dual (T.legLetter s (pairDeg N s))))) :
    T.pairSplit s m (uin, uc, ub) =
      (R.revSplit (T.legLetter s (pairDeg N s)) (T.legLetter s (pairDegV N s) :: T.pairWord s m)).symm
        ((R.revSplit (T.legLetter s (pairDegV N s)) (T.pairWord s m)).symm (uin, uc), ub) := rfl

/-- The coordinates of the reversed dual word of `m + 1` pairs read on the word of pairs: those of the reversed dual
word of `m` pairs, then the last pair. -/
theorem cast_revDual_pairWord_succ (s : Bool) (m : ℕ) (uin : WordIdx R.letterDim (R.revDual (T.pairWord s m)))
    (uc : Fin (R.letterDim (R.dual (T.legLetter s (pairDegV N s)))))
    (ub : Fin (R.letterDim (R.dual (T.legLetter s (pairDeg N s))))) :
    cast (congrArg (WordIdx R.letterDim) (T.revDual_pairWord s (m + 1))) (T.pairSplit s m (uin, uc, ub)) =
      cast (congrArg (WordIdx R.letterDim) (pairs_append _ _ m))
        ((appendEquiv R.letterDim (T.pairWord s m) [T.legLetter s (pairDeg N s), T.legLetter s (pairDegV N s)]).symm
          (cast (congrArg (WordIdx R.letterDim) (T.revDual_pairWord s m)) uin,
            (Fin.cast (congrArg R.letterDim (T.dual_pairDegV s)) uc,
              (Fin.cast (congrArg R.letterDim (T.dual_pairDeg s)) ub, ())))) := by
  have H : (R.revDual (T.pairWord s m) ++ [R.dual (T.legLetter s (pairDegV N s))]) ++
      [R.dual (T.legLetter s (pairDeg N s))] =
        T.pairWord s m ++ [T.legLetter s (pairDeg N s), T.legLetter s (pairDegV N s)] := by
    rw [T.revDual_pairWord, T.dual_pairDegV, T.dual_pairDeg]
    exact List.append_assoc _ _ _
  apply eq_of_heq
  refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
  rw [← Legs.cast_append_pair R.letterDim (T.revDual_pairWord s m) (T.dual_pairDegV s) (T.dual_pairDeg s) H]
  refine HEq.trans ?_ (cast_heq _ _).symm
  rw [pairSplit_apply, RecordDatum.revSplit_symm_apply, RecordDatum.revSplit_symm_apply,
    ← appendEquiv_symm_cast_left R.letterDim [R.dual (T.legLetter s (pairDeg N s))]
      (RecordDatum.revDual_cons (T.legLetter s (pairDegV N s)) (T.pairWord s m)).symm]
  exact (cast_heq _ _).trans (cast_heq _ _)

theorem capMat_pairsMap_step (s : Bool)
    (F G : Fin q → Fin (R.letterDim (T.legLetter s (pairDeg N s))) →
      Fin (R.letterDim (T.legLetter s (pairDegV N s))) → L.K)
    (x x' : Fin q) (m : ℕ) (uin : WordIdx R.letterDim (R.revDual (T.pairWord s m)))
    (uc : Fin (R.letterDim (R.dual (T.legLetter s (pairDegV N s)))))
    (ub : Fin (R.letterDim (R.dual (T.legLetter s (pairDeg N s)))))
    (v : WordIdx R.letterDim (T.pairWord s (m + 1))) :
    R.capMat (T.pairWord s (m + 1)) (T.pairSplit s m (uin, uc, ub)) v *
        pairsMap _ _ G (m + 1)
          (cast (congrArg (WordIdx R.letterDim) (T.revDual_pairWord s (m + 1))) (T.pairSplit s m (uin, uc, ub))) x' *
        pairsMap _ _ F (m + 1) v x =
      (R.capMat (T.pairWord s m) uin v.2.2 *
          pairsMap _ _ G m (cast (congrArg (WordIdx R.letterDim) (T.revDual_pairWord s m)) uin) x' *
          pairsMap _ _ F m v.2.2 x) *
        (R.cap (T.legLetter s (pairDegV N s)) () (uc, (v.2.1, ())) *
          R.cap (T.legLetter s (pairDeg N s)) () (ub, (v.1, ())) *
          G x' (Fin.cast (congrArg R.letterDim (T.dual_pairDegV s)) uc)
            (Fin.cast (congrArg R.letterDim (T.dual_pairDeg s)) ub) * F x v.1 v.2.1) := by
  rw [show R.capMat (T.pairWord s (m + 1)) (T.pairSplit s m (uin, uc, ub)) v =
      R.capMat (T.pairWord s m) uin v.2.2 * R.cap (T.legLetter s (pairDegV N s)) () (uc, (v.2.1, ())) *
        R.cap (T.legLetter s (pairDeg N s)) () (ub, (v.1, ())) from
      RecordDatum.capMat_cons_cons (T.legLetter s (pairDeg N s)) (T.legLetter s (pairDegV N s)) (T.pairWord s m) uin
        uc ub v,
    T.cast_revDual_pairWord_succ, Legs.pairsMap_snoc, Legs.pairsMap_succ]
  ring

/-- **The nested cap of a word of pairs on two maps into the pairs** by factors `F` and `G` of one pair: the `m`-th
power of the caps of one pair on `G ⊗ F`. -/
theorem capMat_pairsMap (s : Bool)
    (F G : Fin q → Fin (R.letterDim (T.legLetter s (pairDeg N s))) →
      Fin (R.letterDim (T.legLetter s (pairDegV N s))) → L.K)
    (x x' : Fin q) (m : ℕ) :
    ∑ u, ∑ v, R.capMat (T.pairWord s m) u v *
        pairsMap _ _ G m (cast (congrArg (WordIdx R.letterDim) (T.revDual_pairWord s m)) u) x' *
        pairsMap _ _ F m v x =
      (∑ uc, ∑ ub, ∑ v₁, ∑ v₂, R.cap (T.legLetter s (pairDegV N s)) () (uc, (v₂, ())) *
        R.cap (T.legLetter s (pairDeg N s)) () (ub, (v₁, ())) *
        G x' (Fin.cast (congrArg R.letterDim (T.dual_pairDegV s)) uc)
          (Fin.cast (congrArg R.letterDim (T.dual_pairDeg s)) ub) * F x v₁ v₂) ^ m := by
  induction m with
  | zero =>
    show ∑ _u : Unit, ∑ _v : Unit, (1 : Matrix Unit Unit L.K) _u _v * 1 * 1 = _
    simp
  | succ m ih =>
    refine ((T.pairSplit s m).sum_comp _).symm.trans ?_
    refine (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ =>
      T.capMat_pairsMap_step s F G x x' m t.1 t.2.1 t.2.2 v).trans ?_
    refine (Legs.sum_split_factor
      (fun (uin : WordIdx R.letterDim (R.revDual (T.pairWord s m))) (vP : WordIdx R.letterDim (T.pairWord s m)) =>
        R.capMat (T.pairWord s m) uin vP *
          pairsMap _ _ G m (cast (congrArg (WordIdx R.letterDim) (T.revDual_pairWord s m)) uin) x' *
          pairsMap _ _ F m vP x)
      (fun (uc : Fin (R.letterDim (R.dual (T.legLetter s (pairDegV N s)))))
          (ub : Fin (R.letterDim (R.dual (T.legLetter s (pairDeg N s)))))
          (v₁ : Fin (R.letterDim (T.legLetter s (pairDeg N s))))
          (v₂ : Fin (R.letterDim (T.legLetter s (pairDegV N s)))) =>
        R.cap (T.legLetter s (pairDegV N s)) () (uc, (v₂, ())) * R.cap (T.legLetter s (pairDeg N s)) () (ub, (v₁, ())) *
          G x' (Fin.cast (congrArg R.letterDim (T.dual_pairDegV s)) uc)
            (Fin.cast (congrArg R.letterDim (T.dual_pairDeg s)) ub) * F x v₁ v₂)).trans ?_
    rw [ih, pow_succ]

/-- A map of the colour into one pair read through the colours of the pair. -/
def colourFactor (s : Bool) (f : Fin q → Fin q → Fin q → L.K) (x : Fin q)
    (y : Fin (R.letterDim (T.legLetter s (pairDeg N s)))) (z : Fin (R.letterDim (T.legLetter s (pairDegV N s)))) :
    L.K :=
  f x (T.colour s (pairDeg N s) y) (T.colour s (pairDegV N s) z)

/-- **The caps of one pair on two maps read through the colours**: `∑_(p, r) g(x', p, r) f(x, r, p)`, the genuine caps
pairing the colour `p` of the first letter of the dual pair with the second letter of the pair, and `r` with the
first. -/
theorem pairing_colourFactor {root : L.K} (TL : T.Laws root) (s : Bool) (f g : Fin q → Fin q → Fin q → L.K)
    (x x' : Fin q) :
    ∑ uc, ∑ ub, ∑ v₁, ∑ v₂, R.cap (T.legLetter s (pairDegV N s)) () (uc, (v₂, ())) *
        R.cap (T.legLetter s (pairDeg N s)) () (ub, (v₁, ())) *
        T.colourFactor s g x' (Fin.cast (congrArg R.letterDim (T.dual_pairDegV s)) uc)
          (Fin.cast (congrArg R.letterDim (T.dual_pairDeg s)) ub) * T.colourFactor s f x v₁ v₂ =
      ∑ p, ∑ r, g x' p r * f x r p := by
  calc _ = ∑ p, ∑ r, ∑ k, ∑ l, (if p = l then (1 : L.K) else 0) * (if r = k then 1 else 0) * g x' p r * f x k l := by
        rw [← Legs.sum_fin_cast₄ (T.dualDim s (pairDegV N s)) (T.dualDim s (pairDeg N s)) (T.legDim s (pairDeg N s))
          (T.legDim s (pairDegV N s))]
        refine Finset.sum_congr rfl fun uc _ => Finset.sum_congr rfl fun ub _ => Finset.sum_congr rfl fun v₁ _ =>
          Finset.sum_congr rfl fun v₂ _ => ?_
        rw [TL.cap, TL.cap]
        rfl
    _ = ∑ p, ∑ r, g x' p r * f x r p := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The map of a letter of degree `d` into one pair is read through the colours of the pair. -/
theorem pairFactorAt_eq (d : Degree N) (σ : Fin q → L.K) (s : Bool) :
    T.pairFactorAt d σ s = T.colourFactor s (shoreOrder s (pairColour R d σ)) := rfl

/-- The pairing of two maps of colours is the pairing of the same maps read in the order of a shore. -/
theorem shoreOrder_pairing (s : Bool) (f g : Fin q → Fin q → Fin q → L.K) (x x' : Fin q) :
    ∑ p, ∑ r, shoreOrder s g x' p r * shoreOrder s f x r p = ∑ p, ∑ r, g x' p r * f x r p := by
  cases s
  · exact Finset.sum_comm
  · rfl

omit [NeZero N] in
/-- **The maps of a degree and of its negative into one pair pair to the colour pairing** for a normalised seed:
`∑_(p, r) g_(−d)(x', p, r) g_d(x, r, p) = δ(x, x')`. -/
theorem pairColour_pairing (σ : Fin q → L.K) (hσ : ∑ w, R.conj (σ w) * σ w = 1) (d : Degree N) (x x' : Fin q) :
    ∑ p, ∑ r, pairColour R (-d) σ x' p r * pairColour R d σ x r p = if x = x' then 1 else 0 := by
  have hneg := Degree.toInt_neg d
  rcases lt_trichotomy d.toInt 0 with h | h | h
  · have h₁ : ¬ (-d).toInt < 0 := by omega
    have h₂ : ¬ (-d).toInt = 0 := by omega
    have e : ∀ p r, pairColour R (-d) σ x' p r * pairColour R d σ x r p =
        (if p = x then (if p = x' then (1 : L.K) else 0) else 0) * (R.conj (σ r) * σ r) := fun p r => by
      simp only [pairColour, h, h₁, h₂, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [e, ← Finset.sum_mul_sum]
    simp only [hσ, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have h₀ : ¬ d.toInt < 0 := by omega
    have h₁ : ¬ (-d).toInt < 0 := by omega
    have h₂ : (-d).toInt = 0 := by omega
    have e : ∀ p r, pairColour R (-d) σ x' p r * pairColour R d σ x r p =
        (if p = x then (if p = x' then (1 : L.K) else 0) else 0) *
          (if r = x then (if r = x' then (1 : L.K) else 0) else 0) := fun p r => by
      simp only [pairColour, h₀, h₁, eq_true h, eq_true h₂, ↓reduceIte, ite_and]
      split_ifs <;> ring
    simp_rw [e, ← Finset.sum_mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hx : x = x' <;> simp [hx]
  · have h₀ : ¬ d.toInt < 0 := by omega
    have h₀' : ¬ d.toInt = 0 := by omega
    have h₁ : (-d).toInt < 0 := by omega
    have e : ∀ p r, pairColour R (-d) σ x' p r * pairColour R d σ x r p =
        (R.conj (σ p) * σ p) * (if r = x then (if r = x' then (1 : L.K) else 0) else 0) := fun p r => by
      simp only [pairColour, h₀, h₀', h₁, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [e, ← Finset.sum_mul_sum]
    simp only [hσ, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The genuine cap of a leg letter pairs equal coordinates. -/
theorem cap_legLetter {root : L.K} (TL : T.Laws root) (b : Fin R.letters) (s : Bool) (d : Degree N)
    (hb : T.legLetter s d = b) (x' : Fin (R.letterDim (R.dual b))) (x : Fin (R.letterDim b)) :
    R.cap b () (x', (x, ())) = if (x' : ℕ) = x then 1 else 0 := by
  subst hb
  rw [TL.cap]
  simp only [Fin.ext_iff, Fin.val_cast, colour]

/-- The nested cap of a word of `legCount d` pairs on the expansion maps of the degrees `−d` and `d` is the colour
pairing, for a normalised seed. -/
theorem capMat_pairsMap_dual {root : L.K} (TL : T.Laws root) (σ : Fin q → L.K)
    (hσ : ∑ w, R.conj (σ w) * σ w = 1) (s : Bool) (d : Degree N) (s' : Bool) (d' : Degree N) (σ' : Fin q → L.K)
    (m' : ℕ) (hs : s' = s) (hd : d' = -d) (hσ' : σ' = σ) (hm : m' = legCount d)
    (h : WordIdx R.letterDim (R.revDual (T.pairWord s (legCount d))) = WordIdx R.letterDim (T.pairWord s' m'))
    (X X' : Fin q) :
    ∑ u, ∑ v, R.capMat (T.pairWord s (legCount d)) u v *
        pairsMap _ _ (T.pairFactorAt d' σ' s') m' (cast h u) X' *
        pairsMap _ _ (T.pairFactorAt d σ s) (legCount d) v X = if X = X' then 1 else 0 := by
  subst s' d' σ' m'
  rw [T.pairFactorAt_eq, T.pairFactorAt_eq, T.capMat_pairsMap, T.pairing_colourFactor TL, shoreOrder_pairing,
    pairColour_pairing σ hσ]
  obtain ⟨k, hk⟩ : ∃ k, legCount d = k + 1 := ⟨legCount d - 1, by have := legCount_pos d; omega⟩
  rw [hk]
  by_cases hx : X = X' <;> simp [hx]

end ExpansionTable

namespace ExpansionTable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q}
  {Res : ResiduePalette Pr} {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
  (T : ExpansionTable R Pr Res N embed) (pick : Fin R.letters → Bool × Degree N)
  (hpick : ∀ a, T.legLetter (pick a).1 (pick a).2 = a) (σ : Bool → Fin q → L.K)

/-- **The expansion of the dual letter is the genuine dual of the expansion** (Lemma 15.17):
when `pick` carries the duality of the letters to the negation of the degrees and the seeds are normalised, the nested
cap of the word of a letter, read on the expansion maps of the dual letter and of the letter, is the cap of the
letter. -/
theorem genuineDual_pairsExpansion {root : L.K} (TL : T.Laws root)
    (hdual : ∀ a, pick (R.dual a) = ((pick a).1, -(pick a).2)) (hσ : ∀ s, ∑ w, R.conj (σ s w) * σ s w = 1)
    (a : Fin R.letters) (x' : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)) :
    ∑ u, ∑ v, R.capMat ((pairsExpansion T pick hpick σ).word a) u v *
        (pairsExpansion T pick hpick σ).iso (R.dual a)
          (cast (congrArg (WordIdx R.letterDim) (pairsExpansion_word_dual T pick hpick σ hdual a).symm) u) x' *
        (pairsExpansion T pick hpick σ).iso a v x =
      R.cap a () (x', (x, ())) := by
  have hs : (pick (R.dual a)).1 = (pick a).1 := by rw [hdual a]
  have hd : (pick (R.dual a)).2 = -(pick a).2 := by rw [hdual a]
  have hm : legCount (pick (R.dual a)).2 = legCount (pick a).2 := by rw [hd, legCount_neg]
  refine (T.capMat_pairsMap_dual TL (σ (pick a).1) (hσ _) (pick a).1 (pick a).2 (pick (R.dual a)).1
    (pick (R.dual a)).2 (σ (pick (R.dual a)).1) (legCount (pick (R.dual a)).2) hs hd (by rw [hs]) hm _ _ _).trans ?_
  rw [T.cap_legLetter TL a _ _ (hpick a)]
  have hiff : ∀ (h₁ : R.letterDim a = q) (h₂ : R.letterDim (R.dual a) = q),
      (Fin.cast h₁ x = Fin.cast h₂ x') ↔ ((x' : ℕ) = x) := fun h₁ h₂ => by
    rw [Fin.ext_iff, Fin.val_cast, Fin.val_cast, eq_comm]
  simp only [hiff]

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
