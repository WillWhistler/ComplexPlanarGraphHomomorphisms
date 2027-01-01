module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# The snake identities of the nested cups and caps of a word

Lemma 13.25 (the duality of a letter and its dual), Lemma 15.24 (the
nested cap of `T^v T` and the nested cup of `T T^v`).

The nested cap `capWord w : w^v w → []` and the nested cup `cupWord w : [] → w w^v` are completions of
plain maps (`capWord_eq`, `cupWord_eq`). Read as matrices `capMat w : w^v × w` and `cupMat w : w × w^v`
they are mutually inverse (`capMat_mul_cupMat`, `cupMat_mul_capMat`): the letter by letter snake
identities of `RecordDatum.Snake`, the coordinates of `w^v = (a w')^v` being split into those of `w'^v`
and of `a^v` (`revSplit`). Hence the two snake identities of the words:

* `snakeWord_right`: `(capWord w ⊗ 1_{w^v}) ∘ (1_{w^v} ⊗ cupWord w) = 1_{w^v}`;
* `snakeWord_left`: `(1_w ⊗ capWord w) ∘ (cupWord w ⊗ 1_w) = 1_w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Splitting the coordinates of a reversed word -/

section Words

variable {n : ℕ} (dim : Fin n → ℕ)

/-- Splitting an index of `[a] ++ l` gives the head and the tail. -/
theorem appendEquiv_single (a : Fin n) (l : List (Fin n)) (j : WordIdx dim ([a] ++ l)) :
    appendEquiv dim [a] l j = ((j.1, ()), (j.2 : WordIdx dim l)) := rfl

/-- The coordinates in the cap step of the nested cap: `r = r₁ b` against `a w`. -/
theorem split_cap_step {r r₁ : List (Fin n)} (b a : Fin n) (w : List (Fin n)) (h : r = r₁ ++ [b])
    (h₂ : r₁ ++ ([b, a] ++ w) = r ++ (a :: w)) (y : WordIdx dim r) (i : Fin (dim a)) (x : WordIdx dim w) :
    appendEquiv dim r₁ ([b, a] ++ w)
        (cast (congrArg (WordIdx dim) h₂.symm) ((appendEquiv dim r (a :: w)).symm (y, (i, x)))) =
      ((appendEquiv dim r₁ [b] (cast (congrArg (WordIdx dim) h) y)).1,
        (appendEquiv dim [b, a] w).symm
          (((appendEquiv dim r₁ [b] (cast (congrArg (WordIdx dim) h) y)).2.1, (i, ())), x)) := by
  subst h
  have e : cast (congrArg (WordIdx dim) h₂.symm) ((appendEquiv dim (r₁ ++ [b]) (a :: w)).symm (y, (i, x))) =
      assocIdx dim r₁ [b] (a :: w) ((appendEquiv dim (r₁ ++ [b]) (a :: w)).symm (y, (i, x))) :=
    cast_assoc_eq dim r₁ [b] (a :: w) h₂.symm _
  rw [e]
  refine (appendEquiv_assocIdx dim r₁ [b] (a :: w) _).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- The coordinates in the cup step of the nested cup: `a w` against `r = r₁ b`. -/
theorem split_cup_step {r r₁ : List (Fin n)} (b a : Fin n) (w : List (Fin n)) (h : r = r₁ ++ [b])
    (h₂ : [a] ++ ((w ++ r₁) ++ [b]) = (a :: w) ++ r) (i : Fin (dim a)) (x : WordIdx dim w)
    (y : WordIdx dim r) :
    cast (congrArg (WordIdx dim) h₂.symm) ((appendEquiv dim (a :: w) r).symm ((i, x), y)) =
      ((i, (appendEquiv dim (w ++ r₁) [b]).symm
        ((appendEquiv dim w r₁).symm (x, (appendEquiv dim r₁ [b] (cast (congrArg (WordIdx dim) h) y)).1),
          (appendEquiv dim r₁ [b] (cast (congrArg (WordIdx dim) h) y)).2)) :
        WordIdx dim ([a] ++ ((w ++ r₁) ++ [b]))) := by
  subst h
  set Q := (appendEquiv dim (w ++ r₁) [b]).symm
    ((appendEquiv dim w r₁).symm (x, (appendEquiv dim r₁ [b] y).1), (appendEquiv dim r₁ [b] y).2) with hQ
  have key : (appendEquiv dim w (r₁ ++ [b])).symm (x, y) =
      cast (congrArg (WordIdx dim) (List.append_assoc w r₁ [b])) Q := by
    rw [cast_assoc_eq dim w r₁ [b] (List.append_assoc w r₁ [b]) Q]
    apply (appendEquiv dim w (r₁ ++ [b])).injective
    rw [Equiv.apply_symm_apply, appendEquiv_assocIdx, hQ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  have e1 : ((appendEquiv dim (a :: w) (r₁ ++ [b])).symm ((i, x), y) : WordIdx dim (a :: (w ++ (r₁ ++ [b])))) =
      (i, (appendEquiv dim w (r₁ ++ [b])).symm (x, y)) := rfl
  rw [e1, wordIdx_cast_cons dim a h₂.symm, key, cast_cast, cast_eq]
  rfl

end Words

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- The coordinates of `(a w)^v = w^v a^v` split into those of `w^v` and of `a^v`. -/
def revSplit (a : Fin R.letters) (w : List (Fin R.letters)) :
    WordIdx R.letterDim (R.revDual (a :: w)) ≃ WordIdx R.letterDim (R.revDual w) × Fin (R.letterDim (R.dual a)) :=
  (Equiv.cast (congrArg (WordIdx R.letterDim) (revDual_cons a w))).trans
    ((appendEquiv R.letterDim (R.revDual w) [R.dual a]).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _)))

variable (R) in
/-- **The nested cap of a word as a matrix** `w^v × w`. -/
def capMat : ∀ w : List (Fin R.letters), Matrix (WordIdx R.letterDim (R.revDual w)) (WordIdx R.letterDim w) L.K
  | [] => (1 : Matrix Unit Unit L.K)
  | a :: w => fun y x => capMat w (R.revSplit a w y).1 x.2 * R.cap a () ((R.revSplit a w y).2, (x.1, ()))

variable (R) in
/-- **The nested cup of a word as a matrix** `w × w^v`. -/
def cupMat : ∀ w : List (Fin R.letters), Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim (R.revDual w)) L.K
  | [] => (1 : Matrix Unit Unit L.K)
  | a :: w => fun x y => R.cup a (x.1, ((R.revSplit a w y).2, ())) () * cupMat w x.2 (R.revSplit a w y).1

/-- Two indices are equal exactly when both parts of their reversed splits are equal. -/
theorem revSplit_eq_iff (a : Fin R.letters) (w : List (Fin R.letters)) (y y' : WordIdx R.letterDim (R.revDual (a :: w))) :
    y = y' ↔ (R.revSplit a w y).1 = (R.revSplit a w y').1 ∧ (R.revSplit a w y).2 = (R.revSplit a w y').2 := by
  rw [← Prod.ext_iff, (R.revSplit a w).injective.eq_iff]

/-- **The nested cap and the nested cup are inverse matrices** (`w^v` side). -/
theorem capMat_mul_cupMat (snake : R.Snake) :
    ∀ w : List (Fin R.letters), R.capMat w * R.cupMat w = 1
  | [] => Matrix.mul_one (1 : Matrix Unit Unit L.K)
  | a :: w => by
    ext y y'
    have ih := congrFun (congrFun (capMat_mul_cupMat snake w) (R.revSplit a w y).1) (R.revSplit a w y').1
    have hs := snake.snake_right a (R.revSplit a w y).2 (R.revSplit a w y').2
    rw [Matrix.mul_apply] at ih
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc ∑ i, ∑ x, R.capMat (a :: w) y (i, x) * R.cupMat (a :: w) (i, x) y'
        = (∑ i, R.cap a () ((R.revSplit a w y).2, (i, ())) * R.cup a (i, ((R.revSplit a w y').2, ())) ()) *
            ∑ x, R.capMat w (R.revSplit a w y).1 x * R.cupMat w x (R.revSplit a w y').1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [capMat, cupMat]
          ring
      _ = _ := by
          rw [hs, ih, Matrix.one_apply, Matrix.one_apply]
          by_cases h : y = y'
          · subst h; simp
          · have hn := mt (revSplit_eq_iff a w y y').2 h
            by_cases h1 : (R.revSplit a w y).1 = (R.revSplit a w y').1
            · have h2 : ¬ (R.revSplit a w y).2 = (R.revSplit a w y').2 := fun h2 => hn ⟨h1, h2⟩
              simp [h, h1, h2]
            · simp [h, h1]

/-- **The nested cup and the nested cap are inverse matrices** (`w` side). -/
theorem cupMat_mul_capMat (snake : R.Snake) :
    ∀ w : List (Fin R.letters), R.cupMat w * R.capMat w = 1
  | [] => Matrix.mul_one (1 : Matrix Unit Unit L.K)
  | a :: w => by
    ext ⟨i, x⟩ ⟨i', x'⟩
    have ih := congrFun (congrFun (cupMat_mul_capMat snake w) x) x'
    rw [Matrix.mul_apply] at ih
    rw [Matrix.mul_apply, ← (R.revSplit a w).symm.sum_comp, Fintype.sum_prod_type]
    calc ∑ y, ∑ b, R.cupMat (a :: w) (i, x) ((R.revSplit a w).symm (y, b)) *
          R.capMat (a :: w) ((R.revSplit a w).symm (y, b)) (i', x')
        = (∑ b, R.cup a (i, (b, ())) () * R.cap a () (b, (i', ()))) *
            ∑ y, R.cupMat w x y * R.capMat w y x' := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [capMat, cupMat, Equiv.apply_symm_apply]
          ring
      _ = _ := by
          rw [snake.snake_left a i i', ih, Matrix.one_apply, Matrix.one_apply]
          by_cases h1 : i = i' <;> by_cases h2 : x = x' <;> simp [h1, h2]

/-! ## The nested cup and cap as completions -/

variable (R) in
/-- The nested cap of a word as a plain map `w^v w → []`. -/
def capFlat (w : List (Fin R.letters)) :
    Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim (R.revDual w ++ w)) L.K :=
  fun _ z => R.capMat w (appendEquiv R.letterDim (R.revDual w) w z).1 (appendEquiv R.letterDim (R.revDual w) w z).2

variable (R) in
/-- The nested cup of a word as a plain map `[] → w w^v`. -/
def cupFlat (w : List (Fin R.letters)) :
    Matrix (WordIdx R.letterDim (w ++ R.revDual w)) (WordIdx R.letterDim []) L.K :=
  fun z _ => R.cupMat w (appendEquiv R.letterDim w (R.revDual w) z).1 (appendEquiv R.letterDim w (R.revDual w) z).2

variable (laws : R.Laws)

/-- Transport of a completion along equalities of words reindexes the plain map. -/
theorem ocast_ocomplete {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    ocast R hu hv (ocomplete laws M) =
      ocomplete laws (M.submatrix (cast (congrArg (WordIdx R.letterDim) hv.symm))
        (cast (congrArg (WordIdx R.letterDim) hu.symm))) := by
  subst hu hv
  rfl

/-- **The nested cap is a completion.** -/
theorem capWord_eq : ∀ w : List (Fin R.letters), capWord laws w = ocomplete laws (R.capFlat w)
  | [] => by
    rw [capWord, oid_eq_ocomplete]
    congr 1
  | a :: w => by
    rw [capWord, capWord_eq w, oid_eq_ocomplete, oid_eq_ocomplete, ocap, otensor_ocomplete,
      otensor_ocomplete, ocast_ocomplete, ocomp_ocomplete]
    congr 1
    ext u z
    obtain ⟨⟨y, ⟨i, x⟩⟩, rfl⟩ : ∃ q, (appendEquiv R.letterDim (R.revDual (a :: w)) (a :: w)).symm q = z :=
      ⟨_, Equiv.symm_apply_apply _ z⟩
    rw [Matrix.mul_apply, ← (appendEquiv R.letterDim (R.revDual w) w).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply]
    rw [split_cap_step R.letterDim (R.dual a) a w (revDual_cons a w) (by simp [revDual_cons])]
    simp only [cast_eq, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simp only [capFlat, capMat, Equiv.apply_symm_apply]
    set y₁ := ((appendEquiv R.letterDim (R.revDual w) [R.dual a]) (cast (congrArg (WordIdx R.letterDim)
      (revDual_cons a w)) y)).1 with hy₁
    rw [Finset.sum_eq_single y₁ (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single x (fun c _ hc => by
      have hc' : ¬ ((appendEquiv R.letterDim [] w) c).2 = x := hc
      simp [hc']) (by simp)]
    split_ifs with hc
    · rfl
    · exact absurd rfl hc

/-- **The nested cup is a completion.** -/
theorem cupWord_eq : ∀ w : List (Fin R.letters), cupWord laws w = ocomplete laws (R.cupFlat w)
  | [] => by
    rw [cupWord, oid_eq_ocomplete]
    congr 1
  | a :: w => by
    rw [cupWord, cupWord_eq w, oid_eq_ocomplete, oid_eq_ocomplete, ocup, otensor_ocomplete,
      otensor_ocomplete, ocomp_ocomplete, ocast_ocomplete]
    congr 1
    ext z u
    obtain ⟨⟨⟨i, x⟩, y⟩, rfl⟩ : ∃ q, (appendEquiv R.letterDim (a :: w) (R.revDual (a :: w))).symm q = z :=
      ⟨_, Equiv.symm_apply_apply _ z⟩
    rw [Matrix.submatrix_apply, split_cup_step R.letterDim (R.dual a) a w (revDual_cons a w)
      (by simp [revDual_cons]), Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [appendEquiv_single R.letterDim a _ (i, _)]
    dsimp only
    rw [Equiv.apply_symm_apply]
    set q := (appendEquiv R.letterDim (R.revDual w) [R.dual a])
      (cast (congrArg (WordIdx R.letterDim) (revDual_cons a w)) y) with hq
    refine (Finset.sum_eq_single ((i, q.2) : WordIdx R.letterDim ([a] ++ ([] ++ [R.dual a]))) ?_ ?_).trans ?_
    · intro j _ hj
      obtain ⟨j₁, j₂⟩ := j
      rw [appendEquiv_single R.letterDim a _ (j₁, j₂), appendEquiv_nil_apply]
      dsimp only
      by_cases h1 : i = j₁
      · subst h1
        have h2 : ¬ q.2 = j₂ := fun h2 => hj (by rw [h2])
        simp [h2]
      · simp [h1]
    · simp
    · show (if ((i, ()) : Fin (R.letterDim a) × Unit) = (i, ()) then (1 : L.K) else 0) *
          (R.cupFlat w ((appendEquiv R.letterDim w (R.revDual w)).symm (x, q.1)) () *
            (if q.2 = q.2 then (1 : L.K) else 0)) * R.cup a (i, q.2) () = _
      simp only [ite_true, one_mul, mul_one]
      unfold cupFlat
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact mul_comm _ _

/-- **The snake identity of a word on the dual side**:
`(capWord w ⊗ 1_{w^v}) ∘ (1_{w^v} ⊗ cupWord w) = 1_{w^v}`. -/
theorem snakeWord_right (snake : R.Snake) (w : List (Fin R.letters)) :
    ocomp laws (otensor laws (capWord laws w) (oid laws (R.revDual w)))
        (ocast R rfl (List.append_assoc (R.revDual w) w (R.revDual w)).symm
          (otensor laws (oid laws (R.revDual w)) (cupWord laws w))) =
      ocast R (List.append_nil (R.revDual w)).symm rfl (oid laws (R.revDual w)) := by
  rw [capWord_eq, cupWord_eq, oid_eq_ocomplete, otensor_ocomplete, otensor_ocomplete, ocast_ocomplete,
    ocomp_ocomplete, ocast_ocomplete]
  congr 1
  ext p q
  rw [Matrix.mul_apply, ← ((appendEquiv R.letterDim (R.revDual w ++ w) (R.revDual w)).trans
    (Equiv.prodCongr (appendEquiv R.letterDim (R.revDual w) w) (Equiv.refl _))).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map, id,
    Equiv.apply_symm_apply]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl
    fun x₂ _ => (?_ : _ = R.capMat w x x₁ *
      (1 : Matrix (WordIdx R.letterDim (R.revDual w)) (WordIdx R.letterDim (R.revDual w)) L.K) p x₂ *
      ((1 : Matrix (WordIdx R.letterDim (R.revDual w)) (WordIdx R.letterDim (R.revDual w)) L.K) x
        (nilIdx R.letterDim _ q) * R.cupMat w x₁ x₂))).trans ?_
  · rw [cast_assoc_eq R.letterDim (R.revDual w) w (R.revDual w) (List.append_assoc _ _ _),
      appendEquiv_assocIdx, Equiv.apply_symm_apply, Equiv.apply_symm_apply, appendEquiv_nil_right]
    unfold capFlat cupFlat
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · rw [cast_eq, cast_nil_eq R.letterDim _ (List.append_nil _) q]
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    have h := congrFun (congrFun (capMat_mul_cupMat snake w) (nilIdx R.letterDim (R.revDual w) q)) p
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hp : p = nilIdx R.letterDim (R.revDual w) q
    · rw [hp]
    · simp [hp, Ne.symm hp]

/-- **The snake identity of a word**: `(1_w ⊗ capWord w) ∘ (cupWord w ⊗ 1_w) = 1_w`. -/
theorem snakeWord_left (snake : R.Snake) (w : List (Fin R.letters)) :
    ocomp laws (otensor laws (oid laws w) (capWord laws w))
        (ocast R rfl (List.append_assoc w (R.revDual w) w)
          (otensor laws (cupWord laws w) (oid laws w))) =
      ocast R rfl (List.append_nil w).symm (oid laws w) := by
  rw [capWord_eq, cupWord_eq, oid_eq_ocomplete, otensor_ocomplete, otensor_ocomplete, ocast_ocomplete,
    ocomp_ocomplete, ocast_ocomplete]
  congr 1
  ext p q
  rw [Matrix.mul_apply, ← ((Equiv.prodCongr (appendEquiv R.letterDim w (R.revDual w)).symm (Equiv.refl _)).trans
    ((appendEquiv R.letterDim (w ++ R.revDual w) w).symm.trans
      (Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_assoc w (R.revDual w) w))))).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Equiv.cast_apply]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl
    fun x₂ _ => (?_ : _ = (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)
      (nilIdx R.letterDim _ p) x * R.capMat w y x₂ *
      (R.cupMat w x y * (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) x₂ q))).trans ?_
  · rw [cast_cast, cast_eq, cast_assoc_eq R.letterDim w (R.revDual w) w (List.append_assoc _ _ _),
      appendEquiv_assocIdx, Equiv.apply_symm_apply, Equiv.apply_symm_apply, appendEquiv_nil_right]
    unfold capFlat cupFlat
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · rw [cast_eq, cast_nil_eq R.letterDim _ (List.append_nil _) p]
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    have h := congrFun (congrFun (cupMat_mul_capMat snake w) (nilIdx R.letterDim w p)) q
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
