module

public import SymPlGH.Tensor.Symmetry.SitePairFamily
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# The coend of two readings in coordinates, and a natural tensor transformation

Theorem 13.32 (a tensor isomorphism between two fibres of the same source, from the character of
the opened coefficient algebra of Section 13), Lemma 13.33 (the characters of the opened algebra).

For a pair family `F` (`SitePair.PairFamily`), a tensor transformation from the first reading to the second is a family
of matrices `g_a` of the letters, read on a word as their tensor product (`SitePair.word`), with
`word g U' * x₁ = x₂ * word g U` for every pair `x` of the family. In coordinates, the opened coefficient algebra of the
two readings is the polynomial ring in the entries of the letter matrices (`SitePair.Var`) modulo the naturality
equations (`SitePair.PairFamily.natIdeal`), the entries of `X_{U'} x₁ - x₂ X_U` for the word matrices `X_U` of the
variables (`SitePair.wordX`). A point of its zero locus is a natural tensor transformation.

The quotient is nonzero: the unit-sector projection `t` of `SitePair.PairFamily.unitSector`, natural and the identity
on the empty word, gives a linear functional `Λ` on the polynomials (`SitePair.coendFun`), the entry `t_U(y, x)` on the
monomial of the entries of `X_U` at `(y, x)`. It is well defined because `t` is natural for the exchanges of
neighbouring sites (`SitePair.val_perm`), it vanishes on the naturality ideal (`SitePair.PairFamily.coendFun_natIdeal`:
on a monomial `X_W(R, C)` times an equation it is an entry of `t_{W U'} (1 ⊗ x₁) - (1 ⊗ x₂) t_{W U}`), and `Λ 1 = 1`.
So the ideal is proper, a maximal ideal over it is the ideal of a complex point (the weak Nullstellensatz,
`MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`), and that point is a natural tensor transformation
(`SitePair.PairFamily.exists_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Tensor.Symmetry.SitePair

open SymPlGH.Evaluation.Odd.Overlap
open Matrix MvPolynomial
open scoped BigOperators

variable {S : SiteAlphabet}

/-- **The coordinate ring**: the polynomials in the entries of the letter matrices. -/
abbrev Coord (S : SiteAlphabet) := MvPolynomial (Var S) ℂ

/-- **The word matrix of the variables**: `X_U(y, x) = ∏_r X(U_r, y_r, x_r)`. -/
def wordX : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) (Coord S)
  | [] => 1
  | a :: U => Matrix.of fun y x => X ⟨a, (y.1, x.1)⟩ * wordX U y.2 x.2

/-- The empty word monomial is one. -/
theorem wordX_nil_apply (y x : WordSiteIdx S []) : wordX (S := S) [] y x = 1 := rfl

/-- A word monomial is the first variable times the monomial of the rest. -/
theorem wordX_cons_apply (a : Fin S.types) (U : List (Fin S.types)) (y x : WordSiteIdx S (a :: U)) :
    wordX (a :: U) y x = X ⟨a, (y.1, x.1)⟩ * wordX U y.2 x.2 := rfl

/-- The entry of a tensor product with a letter matrix on the left. -/
theorem kron_single_apply {a : Fin S.types} {U U' : List (Fin S.types)} (A : SiteMatrix ℂ S [a] [a])
    (B : SiteMatrix ℂ S U U') (y : WordSiteIdx S (a :: U')) (x : WordSiteIdx S (a :: U)) :
    siteKron A B y x = A (y.1, ()) (x.1, ()) * B y.2 x.2 :=
  kron_cat_apply A B (y.1, ()) y.2 (x.1, ()) x.2

/-- The variables of an entry of a word matrix. -/
def trip : ∀ U : List (Fin S.types), WordSiteIdx S U → WordSiteIdx S U → List (Var S)
  | [], _, _ => []
  | a :: U, y, x => ⟨a, (y.1, x.1)⟩ :: trip U y.2 x.2

/-- The exponent of the monomial of a list of variables. -/
def mono (L : List (Var S)) : Var S →₀ ℕ := (L.map fun v => Finsupp.single v 1).sum

/-- The exponent of a list with a head adds one at the head. -/
theorem mono_cons (v : Var S) (L : List (Var S)) : mono (v :: L) = Finsupp.single v 1 + mono L := by
  simp only [mono, List.map_cons, List.sum_cons]

/-- The product of variables is the monomial of their exponent. -/
theorem prod_map_X (L : List (Var S)) : (L.map (X : Var S → Coord S)).prod = monomial (mono L) 1 := by
  induction L with
  | nil => simp [mono]
  | cons v L ih =>
    rw [List.map_cons, List.prod_cons, ih, mono_cons, X, monomial_mul_monomial, one_mul]

/-- The exponent multiset of a list is its multiset. -/
theorem toMultiset_mono (L : List (Var S)) : Finsupp.toMultiset (mono L) = (L : Multiset (Var S)) := by
  induction L with
  | nil => simp [mono]
  | cons v L ih =>
    rw [mono_cons, map_add, ih, Finsupp.toMultiset_single, one_smul, Multiset.singleton_add, Multiset.cons_coe]

/-- A word monomial is the product of its triple variables. -/
theorem wordX_apply : ∀ (U : List (Fin S.types)) (y x : WordSiteIdx S U),
    wordX U y x = ((trip U y x).map (X : Var S → Coord S)).prod
  | [], _, _ => by simp [wordX, trip]
  | a :: U, y, x => by
    show X ⟨a, (y.1, x.1)⟩ * wordX U y.2 x.2 = _
    rw [wordX_apply U y.2 x.2]
    rfl

/-- The word monomial of a variable list is the product of its variables. -/
theorem wordX_wd : ∀ L : List (Var S), wordX (wd L) (rowI L) (colI L) = (L.map (X : Var S → Coord S)).prod
  | [] => by
    show (1 : Matrix Unit Unit (Coord S)) () () = ([].map (X : Var S → Coord S)).prod
    simp
  | v :: L => by
    show X ⟨v.1, (v.2.1, v.2.2)⟩ * wordX (wd L) (rowI L) (colI L) = _
    rw [wordX_wd L]
    rfl

/-- **A word matrix of a concatenation is the product of the word matrices.** -/
theorem wordX_append : ∀ (W U : List (Fin S.types)) (R C : WordSiteIdx S W) (I J : WordSiteIdx S U),
    wordX (W ++ U) (cat R I) (cat C J) = wordX W R C * wordX U I J
  | [], U, _, _, I, J => by
    show wordX U I J = 1 * wordX U I J
    rw [one_mul]
  | a :: W, U, R, C, I, J => by
    show X ⟨a, (R.1, C.1)⟩ * wordX (W ++ U) (cat R.2 I) (cat C.2 J) = (X ⟨a, (R.1, C.1)⟩ * wordX W R.2 C.2) * _
    rw [wordX_append W U R.2 C.2 I J, mul_assoc]

/-! ### The value of a family of matrices on a list of variables -/

/-- **The value on a list of variables**: the entry of the matrix of its word at its row and column coordinates. -/
def val (t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ) (L : List (Var S)) : ℂ :=
  t (wd L) (rowI L) (colI L)

/-- The value on the variables of an entry is the entry. -/
theorem apply_trip (f : ∀ U : List (Fin S.types), WordSiteIdx S U → WordSiteIdx S U → ℂ) :
    ∀ (U : List (Fin S.types)) (y x : WordSiteIdx S U), f (wd (trip U y x)) (rowI (trip U y x)) (colI (trip U y x)) =
      f U y x
  | [], _, _ => rfl
  | a :: U, y, x => apply_trip (fun U' y' x' => f (a :: U') (y.1, y') (x.1, x')) U y.2 x.2

/-- The value of a triple list is the family value. -/
theorem val_trip (t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ)
    (U : List (Fin S.types)) (y x : WordSiteIdx S U) : val t (trip U y x) = t U y x :=
  apply_trip (fun U y x => t U y x) U y x

variable (F : PairFamily S)

/-- **The value of a natural family is invariant under an exchange of neighbouring variables.** -/
theorem PairFamily.val_swap {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) (P : List (Var S)) (x y : Var S)
    (R : List (Var S)) : val t (P ++ y :: x :: R) = val t (P ++ x :: y :: R) := by
  have h := apply_perm_of_natural (t (wd (P ++ x :: y :: R))) (t (wd (P ++ y :: x :: R))) (flipAt P x y R)
    (swapIdx P x y R) (swapIdx_injective P x y R) (flipAt_apply P x y R) (ht _ _ _ (F.flipAt_mem P x y R))
    (rowI (P ++ x :: y :: R)) (colI (P ++ x :: y :: R))
  rw [← rowI_swap, ← colI_swap] at h
  exact h

/-- Family values are invariant under permuting a middle segment. -/
theorem PairFamily.val_perm_aux {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) {L L' : List (Var S)}
    (h : L.Perm L') : ∀ P Q : List (Var S), val t (P ++ L ++ Q) = val t (P ++ L' ++ Q) := by
  induction h with
  | nil => intro P Q; rfl
  | cons v _ ih =>
    intro P Q
    have e : ∀ l : List (Var S), P ++ v :: l ++ Q = (P ++ [v]) ++ l ++ Q := fun l => by simp
    rw [e, e, ih]
  | swap v w l =>
    intro P Q
    have e : ∀ a b : Var S, P ++ a :: b :: l ++ Q = P ++ a :: b :: (l ++ Q) := fun a b => by simp
    rw [e, e]
    exact F.val_swap ht P v w (l ++ Q)
  | trans _ _ ih₁ ih₂ => intro P Q; exact (ih₁ P Q).trans (ih₂ P Q)

/-- **The value of a natural family does not depend on the order of the variables.** -/
theorem PairFamily.val_perm {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) {L L' : List (Var S)}
    (h : L.Perm L') : val t L = val t L' := by
  simpa using F.val_perm_aux ht h [] []

/-! ### The functional on the coordinate ring -/

/-- **The functional of a family of matrices on the coordinate ring**: the value on the variables of each monomial,
listed in some order. -/
def coendFun (t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ) : Coord S →ₗ[ℂ] ℂ :=
  (basisMonomials (Var S) ℂ).constr ℂ fun m => val t (Finsupp.toMultiset m).toList

/-- The coend function of a monomial is the value of its variables. -/
theorem coendFun_monomial (t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ)
    (m : Var S →₀ ℕ) : coendFun t (monomial m 1) = val t (Finsupp.toMultiset m).toList := by
  have h := (basisMonomials (Var S) ℂ).constr_basis ℂ (fun m => val t (Finsupp.toMultiset m).toList) m
  rw [coe_basisMonomials] at h
  exact h

/-- On the product of the variables of a list, the functional of a natural family is the value on the list. -/
theorem PairFamily.coendFun_prod {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) (L : List (Var S)) :
    coendFun t (L.map (X : Var S → Coord S)).prod = val t L := by
  rw [prod_map_X, coendFun_monomial, toMultiset_mono]
  apply F.val_perm ht
  exact Multiset.coe_eq_coe.mp (Multiset.coe_toList _)

/-- **On an entry of a word matrix the functional of a natural family is the entry.** -/
theorem PairFamily.coendFun_wordX {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) (U : List (Fin S.types))
    (y x : WordSiteIdx S U) : coendFun t (wordX U y x) = t U y x := by
  rw [wordX_apply, F.coendFun_prod ht, val_trip]

/-! ### The naturality ideal -/

/-- **The naturality equations of a pair**: `X_{U'} x₁ - x₂ X_U` over the coordinate ring. -/
def natEq {U U' : List (Fin S.types)} (x : MatPair S U U') : Matrix (WordSiteIdx S U') (WordSiteIdx S U) (Coord S) :=
  wordX U' * x.1.map (C : ℂ →+* Coord S) - x.2.map (C : ℂ →+* Coord S) * wordX U

/-- The naturality equation at `(i, j)` is `∑ K, C (x.1 K j) * wordX U' i K - ∑ K, C (x.2 i K) *
    wordX U K j`. -/
theorem natEq_apply {U U' : List (Fin S.types)} (x : MatPair S U U') (i : WordSiteIdx S U') (j : WordSiteIdx S U) :
    natEq x i j = ∑ K, C (x.1 K j) * wordX U' i K - ∑ K, C (x.2 i K) * wordX U K j := by
  simp only [natEq, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun K _ => mul_comm _ _

/-- **The naturality ideal**: the entries of `X_{U'} x₁ - x₂ X_U` for the pairs `x` of the family. -/
def PairFamily.natIdeal : Ideal (Coord S) :=
  Ideal.span {p | ∃ (U U' : List (Fin S.types)) (x : MatPair S U U') (_ : x ∈ F.V U U') (i : WordSiteIdx S U')
    (j : WordSiteIdx S U), p = natEq x i j}

/-- Every monomial is an entry of a word matrix. -/
theorem exists_wordX_eq_monomial (m : Var S →₀ ℕ) :
    ∃ (W : List (Fin S.types)) (R C : WordSiteIdx S W), wordX W R C = monomial m 1 := by
  classical
  let L := (Finsupp.toMultiset m).toList
  have hm : mono L = m := by
    apply Multiset.toFinsupp.symm.injective
    rw [Multiset.toFinsupp_symm_apply, Multiset.toFinsupp_symm_apply, toMultiset_mono, Multiset.coe_toList]
  exact ⟨wd L, rowI L, colI L, by rw [wordX_wd, prod_map_X, hm]⟩

/-- The entry of `t_{W U'} (1 ⊗ A)` at concatenated coordinates. -/
theorem mul_kron_one_cat {W U U' : List (Fin S.types)} (T : Matrix (WordSiteIdx S (W ++ U')) (WordSiteIdx S (W ++ U'))
    ℂ) (A : SiteMatrix ℂ S U U') (R : WordSiteIdx S W) (i : WordSiteIdx S U') (C : WordSiteIdx S W)
    (j : WordSiteIdx S U) :
    (T * siteKron (1 : SiteMatrix ℂ S W W) A) (cat R i) (cat C j) = ∑ K, T (cat R i) (cat C K) * A K j := by
  rw [Matrix.mul_apply, ← (siteAppendEquiv S W U').symm.sum_comp, Fintype.sum_prod_type]
  simp only [kron_cat_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single C]
  · simp
  · intro C' _ hC'
    simp [hC']
  · simp

/-- The entry of `(1 ⊗ B) t_{W U}` at concatenated coordinates. -/
theorem kron_one_mul_cat {W U U' : List (Fin S.types)} (T : Matrix (WordSiteIdx S (W ++ U)) (WordSiteIdx S (W ++ U)) ℂ)
    (B : SiteMatrix ℂ S U U') (R : WordSiteIdx S W) (i : WordSiteIdx S U') (C : WordSiteIdx S W)
    (j : WordSiteIdx S U) :
    (siteKron (1 : SiteMatrix ℂ S W W) B * T) (cat R i) (cat C j) = ∑ K, B i K * T (cat R K) (cat C j) := by
  rw [Matrix.mul_apply, ← (siteAppendEquiv S W U).symm.sum_comp, Fintype.sum_prod_type]
  simp only [kron_cat_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single R]
  · simp
  · intro R' _ hR'
    simp [Ne.symm hR']
  · simp

/-- **The functional of a natural family vanishes on the multiples of a naturality equation.** -/
theorem PairFamily.coendFun_mul_gen {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) {U U' : List (Fin S.types)}
    {x : MatPair S U U'} (hx : x ∈ F.V U U') (i : WordSiteIdx S U') (j : WordSiteIdx S U) (q : Coord S) :
    coendFun t (q * natEq x i j) = 0 := by
  -- on a monomial
  have hmono : ∀ m : Var S →₀ ℕ, coendFun t (monomial m 1 * natEq x i j) = 0 := by
    intro m
    obtain ⟨W, R, C', hW⟩ := exists_wordX_eq_monomial m
    rw [← hW, natEq_apply, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∀ K, wordX W R C' * (C (x.1 K j) * wordX U' i K) =
        x.1 K j • wordX (W ++ U') (cat R i) (cat C' K) := by
      intro K
      rw [wordX_append, smul_eq_C_mul, mul_left_comm]
    have e2 : ∀ K, wordX W R C' * (C (x.2 i K) * wordX U K j) =
        x.2 i K • wordX (W ++ U) (cat R K) (cat C' j) := by
      intro K
      rw [wordX_append, smul_eq_C_mul, mul_left_comm]
    simp only [e1, e2, map_sub, map_sum, map_smul, F.coendFun_wordX ht, smul_eq_mul]
    have hnat := ht _ _ _ (F.kron_one_mem W hx)
    have e := congrFun (congrFun hnat (cat R i)) (cat C' j)
    rw [mul_kron_one_cat, kron_one_mul_cat] at e
    rw [sub_eq_zero]
    calc ∑ K, x.1 K j * t (W ++ U') (cat R i) (cat C' K) = ∑ K, t (W ++ U') (cat R i) (cat C' K) * x.1 K j :=
          Finset.sum_congr rfl fun K _ => mul_comm _ _
      _ = ∑ K, x.2 i K * t (W ++ U) (cat R K) (cat C' j) := e
  rw [as_sum q, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [show monomial m (q.coeff m) = q.coeff m • monomial m 1 by rw [smul_monomial, smul_eq_mul, mul_one],
    smul_mul_assoc, map_smul, hmono, smul_zero]

/-- **The functional of a natural family vanishes on the naturality ideal.** -/
theorem PairFamily.coendFun_natIdeal {t : ∀ U : List (Fin S.types), Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ}
    (ht : ∀ U U' (x : MatPair S U U'), x ∈ F.V U U' → t U' * x.1 = x.2 * t U) {p : Coord S}
    (hp : p ∈ F.natIdeal) : coendFun t p = 0 := by
  suffices h : ∀ q : Coord S, coendFun t (q * p) = 0 by simpa using h 1
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨U, U', x, hx, i, j, rfl⟩ := hp
    exact fun q => F.coendFun_mul_gen ht hx i j q
  | zero => intro q; rw [mul_zero, map_zero]
  | add p p' _ _ h h' => intro q; rw [mul_add, map_add, h, h', add_zero]
  | smul r p _ h => intro q; rw [smul_eq_mul, ← mul_assoc]; exact h (q * r)

/-- **The naturality ideal is proper**: the functional of the unit-sector projection is `1` on `1`. -/
theorem PairFamily.natIdeal_ne_top : F.natIdeal ≠ ⊤ := by
  intro h
  have h1 : (1 : Coord S) ∈ F.natIdeal := h ▸ Submodule.mem_top
  have h0 := F.coendFun_natIdeal (fun U U' x hx => F.unitSector_natural hx) h1
  have hone : coendFun F.unitSector (1 : Coord S) = 1 := by
    rw [← C_1, C_apply, coendFun_monomial, Finsupp.toMultiset_zero, Multiset.toList_zero]
    show F.unitSector [] () () = 1
    rw [F.unitSector_nil, Matrix.one_apply_eq]
  rw [hone] at h0
  exact one_ne_zero h0

/-! ### The natural tensor transformation -/

/-- The letter matrices of a point of the variables. -/
def pointLetters (z : Var S → ℂ) (a : Fin S.types) : SiteMatrix ℂ S [a] [a] :=
  Matrix.of fun y x => z ⟨a, (y.1, x.1)⟩

/-- **The word matrix at a point is the tensor product of the letter matrices.** -/
theorem aeval_wordX (z : Var S → ℂ) : ∀ (U : List (Fin S.types)) (y x : WordSiteIdx S U),
    aeval z (wordX U y x) = word (pointLetters z) U y x
  | [], _, _ => by
    rw [wordX_nil_apply, map_one, word_nil]
    rfl
  | a :: U, y, x => by
    rw [wordX_cons_apply, word_cons, kron_single_apply, map_mul, aeval_X, aeval_wordX z U y.2 x.2]
    rfl

/-- **Two readings in a pair family have a natural tensor transformation** (Theorem 13.32, the character of
Lemma 13.33): a family of letter matrices whose tensor products intertwine the two components of every pair. -/
theorem PairFamily.exists_natural : ∃ g : ∀ a : Fin S.types, SiteMatrix ℂ S [a] [a],
    ∀ (U U' : List (Fin S.types)) (x : MatPair S U U'), x ∈ F.V U U' → word g U' * x.1 = x.2 * word g U := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ F.natIdeal_ne_top
  obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hzero : ∀ p ∈ F.natIdeal, aeval z p = 0 := by
    intro p hp
    have hp' : p ∈ MvPolynomial.vanishingIdeal ℂ ({z} : Set (Var S → ℂ)) := hz ▸ hle hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z p).mp hp'
  refine ⟨pointLetters z, fun U U' x hx => ?_⟩
  ext i j
  have hgen := hzero _ (Ideal.subset_span ⟨U, U', x, hx, i, j, rfl⟩)
  rw [natEq_apply, map_sub, map_sum, map_sum] at hgen
  simp only [map_mul, aeval_C, aeval_wordX] at hgen
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero]
  rw [← hgen]
  congr 1
  · exact Finset.sum_congr rfl fun K _ => mul_comm _ _

end SymPlGH.Tensor.Symmetry.SitePair
