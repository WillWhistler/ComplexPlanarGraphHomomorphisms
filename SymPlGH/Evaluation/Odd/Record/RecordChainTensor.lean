module

public import SymPlGH.Evaluation.Odd.Record.RecordChainRealize
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.TermRules

/-!
# The realization along a column chain and the tensor products with identities (Lemmas 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17 (the opening of a carrier, its passage the cable of the letters, the right action of the
opening through the passage).

Maps of the openings of carriers over the reference of a slot resolution are realized along a column chain into a
Frobenius reference (`RefChain.realizeMat`); the realization commutes with the tensor products with identities.

* On the right: a map `f` tensored on the right with the identity of a carrier `T` (`openWhiskerRight`) is realized
  as the realization of `f` tensored with the identity (`RefChain.realizeMat_whiskerRight`).
* On the left: a map `g` tensored on the left with the identity of `T` through the passage `c` of the reference
  through `T`, `(c ⊗ 1)^* (1 ⊗ g) (c ⊗ 1)` (`openWhiskerLeft`), is realized as the realization of `g` tensored on
  the left through the passage `c'` of the target reference, when `c' (K ⊗ 1) = (1 ⊗ K) c`
  (`RefChain.realizeMat_whiskerLeft`): both are left linear and agree on the range of `K ⊗ 1`
  (`openWhiskerLeft_wire`). Through a unitary passage natural for the product the tensored map is left linear
  (`leftLin_openWhiskerLeft`): its blocks are the opened right actions of the blocks of `g`.
* On the opened words of a record, in the coordinates of the juxtaposed words, the realizations of the tensored maps
  are the opened tensor products of the realizations with the identities of the words
  (`otensor_oid_recordWordRealizeAtL`, `oid_otensor_recordWordRealizeAtL`), the passage of the word being that of the
  target reference through the carrier (`WordPassAt`); at the unit, the identity of a word tensored on the left with
  a map is the loop of the map through the passage of the word (`atUnit_oid_otensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Induce

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The entries of the induced map. -/
theorem indMat_apply (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ)
    (f : Matrix (X × Z) (X × Y) ℂ) (i : X') (z : Z) (j : X') (y : Y) :
    indMat m' η K f (i, z) (j, y) = frobRight m' (K * fcol η f z y) i j := by
  simp only [indMat, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single y (fun y' _ hy' => Finset.sum_eq_zero fun z' _ => by simp [hy']) (by simp),
    Finset.sum_eq_single z (fun z' _ hz' => by simp [hz']) (by simp)]
  simp

variable {T : Type} [Fintype T] [DecidableEq T]

/-- **A map of openings tensored on the right with the identity of a carrier.** -/
def openWhiskerRight (T : Type) [DecidableEq T] (f : Matrix (X × Z) (X × Y) ℂ) :
    Matrix (X × (Z × T)) (X × (Y × T)) ℂ :=
  Matrix.of fun p q => f (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- The column of the open right whiskering of `f` is the column of `f` times the Kronecker delta on
the new factor. -/
theorem fcol_openWhiskerRight (η : Matrix X Unit ℂ) (f : Matrix (X × Z) (X × Y) ℂ) (z : Z) (t : T) (y : Y)
    (t' : T) : fcol η (openWhiskerRight T f) (z, t) (y, t') = (if t = t' then (1 : ℂ) else 0) • fcol η f z y := by
  ext x u
  simp only [fcol, blockAt, openWhiskerRight, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- **The induced map of a map tensored with an identity is the induced map tensored with the identity.** -/
theorem indMat_openWhiskerRight (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ)
    (f : Matrix (X × Z) (X × Y) ℂ) :
    indMat m' η K (openWhiskerRight T f) = openWhiskerRight T (indMat m' η K f) := by
  ext ⟨i, z, t⟩ ⟨j, y, t'⟩
  rw [indMat_apply, fcol_openWhiskerRight, Matrix.mul_smul, frobRight_smul]
  simp only [openWhiskerRight, Matrix.of_apply, indMat_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Induce

/-! ### The tensor product on the left with the identity of a carrier -/

section Left

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {Y Z T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- The passage of the reference through the first carrier of a pair, `c ⊗ 1`. -/
def passFirstC (c : Matrix (T × X) (X × T) ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (T × (X × Y)) (X × (T × Y)) ℂ :=
  Matrix.of fun p q => c (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- A map of openings beside a carrier, `1 ⊗ g`. -/
def onSecondC (T : Type) [DecidableEq T] {P Q : Type} (g : Matrix P Q ℂ) : Matrix (T × P) (T × Q) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then g p.2 q.2 else 0

/-- **A map of openings tensored on the left with the identity of a carrier**, through the passage `c` of the
reference through the carrier: `(c ⊗ 1)ᴴ (1 ⊗ g) (c ⊗ 1)`. -/
def openWhiskerLeft (c : Matrix (T × X) (X × T) ℂ) (g : Matrix (X × Z) (X × Y) ℂ) :
    Matrix (X × (T × Z)) (X × (T × Y)) ℂ :=
  (passFirstC c Z)ᴴ * onSecondC T g * passFirstC c Y

/-- The entries of the open left whiskering are sums of products of the passage, its conjugate and
`g`. -/
theorem openWhiskerLeft_apply (c : Matrix (T × X) (X × T) ℂ) (g : Matrix (X × Z) (X × Y) ℂ) (r : X) (t' : T)
    (z : Z) (b : X) (t : T) (y : Y) :
    openWhiskerLeft c g (r, (t', z)) (b, (t, y)) =
      ∑ t₁, ∑ s, ∑ s', star (c (t₁, s) (r, t')) * g (s, z) (s', y) * c (t₁, s') (b, t) := by
  simp only [openWhiskerLeft, passFirstC, onSecondC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, apply_ite (star : ℂ → ℂ), star_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Acting on the second factor is multiplicative. -/
theorem onSecondC_mul {P Q W : Type} [Fintype Q] [DecidableEq Q] (g : Matrix P Q ℂ) (h : Matrix Q W ℂ) :
    onSecondC T g * onSecondC T h = onSecondC T (g * h) := by
  ext ⟨t', p⟩ ⟨t, q⟩
  simp only [onSecondC, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite,
    mul_zero]
  by_cases ht : t' = t
  · subst ht; simp
  · simp [ht]

/-- **The passage through the first carrier carries a column map**, from the tie of the passages. -/
theorem passFirstC_wire (K : Matrix X' X ℂ) {c : Matrix (T × X) (X × T) ℂ} {c' : Matrix (T × X') (X' × T) ℂ}
    (htie : c' * (K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ K) * c) :
    passFirstC c' Y * (K ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) =
      onSecondC T (K ⊗ₖ (1 : Matrix Y Y ℂ)) * passFirstC c Y := by
  ext ⟨t', r, y'⟩ ⟨a, t, y⟩
  have h := congrFun (congrFun htie (t', r)) (a, t)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at h
  simp only [passFirstC, onSecondC, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y' = y
  · subst hy
    simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm] using h
  · have h0 : ∀ (x : X') (x₁ : T) (x₂ : Y), (if x₁ = t ∧ x₂ = y then if y' = x₂ then c' (t', r) (x, x₁) * K x a
        else 0 else (0 : ℂ)) = 0 := fun x x₁ x₂ => by
      by_cases h1 : x₁ = t ∧ x₂ = y
      · simp [h1, hy]
      · simp [h1]
    simp [hy, h0]

/-- **The adjoint passage through the first carrier carries a column map.** -/
theorem passFirstC_adj_wire (K : Matrix X' X ℂ) {c : Matrix (T × X) (X × T) ℂ} {c' : Matrix (T × X') (X' × T) ℂ}
    (htie : c'ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix T T ℂ)) * cᴴ) :
    (passFirstC c' Z)ᴴ * onSecondC T (K ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (K ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) * (passFirstC c Z)ᴴ := by
  ext ⟨r, t', z'⟩ ⟨t, a, z⟩
  have h := congrFun (congrFun htie (r, t')) (t, a)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply] at h
  simp only [passFirstC, onSecondC, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, star_mul',
    apply_ite (star : ℂ → ℂ), star_one, star_zero]
  by_cases hz : z' = z
  · subst hz
    simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm] using h
  · simp [hz, Ne.symm hz]

/-- The adjoint tie of two unitary passages. -/
theorem adj_tie (K : Matrix X' X ℂ) {c : Matrix (T × X) (X × T) ℂ} {c' : Matrix (T × X') (X' × T) ℂ}
    (htie : c' * (K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ K) * c) (hc : c * cᴴ = 1)
    (hc' : c'ᴴ * c' = 1) : c'ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix T T ℂ)) * cᴴ :=
  calc c'ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ K) = c'ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ K) * c) * cᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hc, Matrix.mul_one]
    _ = (K ⊗ₖ (1 : Matrix T T ℂ)) * cᴴ := by rw [← htie, ← Matrix.mul_assoc c'ᴴ, hc', Matrix.one_mul]

/-- **The tensor product on the left with an identity carries a column map**, from the tie of the passages. -/
theorem openWhiskerLeft_wire (K : Matrix X' X ℂ) {c : Matrix (T × X) (X × T) ℂ}
    {c' : Matrix (T × X') (X' × T) ℂ} (htie : c' * (K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ K) * c)
    (hc : c * cᴴ = 1) (hc' : c'ᴴ * c' = 1) {g : Matrix (X × Z) (X × Y) ℂ} {g' : Matrix (X' × Z) (X' × Y) ℂ}
    (hg : g' * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = (K ⊗ₖ (1 : Matrix Z Z ℂ)) * g) :
    openWhiskerLeft c' g' * (K ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) =
      (K ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) * openWhiskerLeft c g := by
  unfold openWhiskerLeft
  calc (passFirstC c' Z)ᴴ * onSecondC T g' * passFirstC c' Y * (K ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ))
      = (passFirstC c' Z)ᴴ * (onSecondC T g' * onSecondC T (K ⊗ₖ (1 : Matrix Y Y ℂ))) * passFirstC c Y := by
        rw [Matrix.mul_assoc _ (passFirstC c' Y), passFirstC_wire K htie]
        simp only [Matrix.mul_assoc]
    _ = (passFirstC c' Z)ᴴ * onSecondC T (K ⊗ₖ (1 : Matrix Z Z ℂ)) * onSecondC T g * passFirstC c Y := by
        rw [onSecondC_mul, hg, ← onSecondC_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [passFirstC_adj_wire K (adj_tie K htie hc hc')]
        simp only [Matrix.mul_assoc]

/-- The entries of a map tensored on the left with an identity at two carrier labels: the passage conjugate of the
block. -/
theorem openWhiskerLeft_apply_block (c : Matrix (T × X) (X × T) ℂ) (g : Matrix (X × Z) (X × Y) ℂ) (r : X) (t' : T)
    (z : Z) (b : X) (t : T) (y : Y) :
    openWhiskerLeft c g (r, (t', z)) (b, (t, y)) =
      (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ blockAt g z y) * c) (r, t') (b, t) := by
  rw [openWhiskerLeft_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, blockAt,
    Matrix.of_apply, Matrix.conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- **A map of openings tensored on the left with an identity commutes with the left multiplications**, when the
passage is unitary and natural for the product. -/
theorem leftLin_openWhiskerLeft (laws : SpecialDaggerFrobeniusMatrix m η 1) {c : Matrix (T × X) (X × T) ℂ}
    (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {g : Matrix (X × Z) (X × Y) ℂ} (hg : LeftLin m g) : LeftLin m (openWhiskerLeft c g) := by
  intro a
  have hS : frobeniusLeftAction m a ∈ regularAlg m laws := frobeniusLeftAction_intertwines _ _ laws.assoc
  have hcomm : ∀ z y, (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ blockAt g z y) * c) *
      (frobeniusLeftAction m a ⊗ₖ (1 : Matrix T T ℂ)) =
      (frobeniusLeftAction m a ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ blockAt g z y) * c) := by
    intro z y
    have e : cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ blockAt g z y) * c = openedRight m η c (blockAt g z y) := by
      unfold openedRight
      rw [← eq_frobRight_of_comm laws (blockAt g z y) (blockAt_comm hg z y)]
    rw [e, openedRight_eq_rightActM cu cu' passMul]
    exact (kron_comm_rightActM laws hS _ _).symm
  ext ⟨r, t', z⟩ ⟨b, t, y⟩
  have h := congrFun (congrFun (hcomm z y) (r, t')) (b, t)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    openWhiskerLeft_apply_block, Prod.mk.injEq]
  simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and] using h

end Left

namespace RefChain

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (C : RefChain R m' η')
  {Y Z T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- **The realization of a map tensored with an identity is the realization tensored with the identity.** -/
theorem realizeMat_whiskerRight (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    C.realizeMat (openWhiskerRight T f) = openWhiskerRight T (C.realizeMat f) :=
  indMat_openWhiskerRight m' R.unitCol C.K f

/-- **The realization of a map tensored on the left with an identity** is the realization tensored on the left with
the identity, through the passage of the target reference tied to the old passage by the column map. -/
theorem realizeMat_whiskerLeft {c : Matrix (T × Fin k) (Fin k × T) ℂ} {c' : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (htie : c' * (C.K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ C.K) * c) (hc : c * cᴴ = 1)
    (hc' : c'ᴴ * c' = 1) {g : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hg : LeftLin (F.compMulOf sort R.ι) g)
    (hG : LeftLin (F.compMulOf sort R.ι) (openWhiskerLeft c g))
    (hN : LeftLin m' (openWhiskerLeft c' (C.realizeMat g))) :
    C.realizeMat (openWhiskerLeft c g) = openWhiskerLeft c' (C.realizeMat g) := by
  have h0 : (C.realizeMat (openWhiskerLeft c g) - openWhiskerLeft c' (C.realizeMat g)) *
      (C.K ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) = 0 := by
    rw [Matrix.sub_mul, C.realizeMat_wire hG, openWhiskerLeft_wire C.K htie hc hc' (C.realizeMat_wire hg), sub_self]
  exact sub_eq_zero.mp (eq_zero_of_leftLin_wire C.laws C.K C.unit (leftLin_sub (C.leftLin_realizeMat _) hN) h0)

end RefChain

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  {u v x : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
  (et : WordIdx Rr.letterDim x ≃ T)

/-- The coordinates of a juxtaposed word as the pairs of the coordinates of its two words. -/
abbrev appendIdx {Y T : Type} {u x : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y)
    (et : WordIdx Rr.letterDim x ≃ T) : WordIdx Rr.letterDim (u ++ x) ≃ Y × T :=
  (appendEquiv Rr.letterDim u x).trans (Equiv.prodCongr eu et)

/-- The entries of the realization on the opened words. -/
theorem recordWordRealizeMatAt_apply (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) (p : Rr.Reg × WordIdx Rr.letterDim v)
    (q : Rr.Reg × WordIdx Rr.letterDim u) :
    recordWordRealizeMatAt C eu ev f p q = C.realizeMat f (p.1, ev p.2) (q.1, eu q.2) := by
  simp only [recordWordRealizeMatAt, wordWire, Matrix.mul_apply, Matrix.submatrix_apply, conjTranspose_apply,
    Matrix.one_apply, id, apply_ite (Star.star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, wordOpenEquiv, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map]

/-- **The realization of a map tensored with an identity**, in the coordinates of the juxtaposed words: the
realization of the map tensored with the identity of the word. -/
theorem recordWordRealizeMatAt_whiskerRight (f : Matrix (Fin k × Z) (Fin k × Y) ℂ)
    (p : Rr.Reg × WordIdx Rr.letterDim (v ++ x)) (q : Rr.Reg × WordIdx Rr.letterDim (u ++ x)) :
    recordWordRealizeMatAt C (appendIdx eu et) (appendIdx ev et) (openWhiskerRight T f) p q =
      recordWordRealizeMatAt C eu ev f (p.1, (appendEquiv Rr.letterDim v x p.2).1)
          (q.1, (appendEquiv Rr.letterDim u x q.2).1) *
        if (appendEquiv Rr.letterDim v x p.2).2 = (appendEquiv Rr.letterDim u x q.2).2 then 1 else 0 := by
  rw [recordWordRealizeMatAt_apply, recordWordRealizeMatAt_apply, C.realizeMat_whiskerRight]
  simp only [openWhiskerRight, Matrix.of_apply, appendIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    et.injective.eq_iff]

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (hK : MatOverL L C.K) (hu : MatOverL L R.unitCol)

/-- A map over `L` tensored with an identity is over `L`. -/
theorem openWhiskerRight_overL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) :
    MatOverL L (openWhiskerRight T f) := by
  intro p q
  simp only [openWhiskerRight, Matrix.of_apply]
  split
  · rw [mul_one]; exact hf _ _
  · rw [mul_zero]; exact Subring.zero_mem _

/-- **The realization over `L` of a map tensored with an identity is the opened tensor product of the realization
with the identity of the word.** -/
theorem otensor_oid_recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) :
    otensor laws (recordWordRealizeAtL laws C hm eu ev hK hu hf) (oid laws x) =
      recordWordRealizeAtL laws C hm (appendIdx eu et) (appendIdx ev et) hK hu (openWhiskerRight_overL hf) := by
  rw [Rr.eq_leftExtend_atUnit laws (leftLinear_otensor laws _ _)]
  refine (recordWordRealizeAtL_eq laws C hm _ _ hK hu _ _ ?_).symm
  ext p q
  have e := congrFun (congrFun (atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf)
    (p.1, (appendEquiv Rr.letterDim v x p.2).1)) (q.1, (appendEquiv Rr.letterDim u x q.2).1)
  rw [Matrix.map_apply] at e
  rw [Matrix.map_apply, atUnit_otensor_oid, map_mul, e, recordWordRealizeMatAt_whiskerRight,
    apply_ite L.complexEmbedding, map_one, map_zero]

/-- **The identity of a word tensored on the left with an opened map**, at the unit: the loop of the map through the
passage of the word. -/
theorem atUnit_oid_otensor {u v : List (Fin Rr.letters)} (A : Rr.OMap u v) (x : List (Fin Rr.letters)) :
    atUnit (Rr.regAlgebra laws) (otensor laws (oid laws x) A) =
      (Rr.loopMap (wordPassage (Rr.refPassage laws) x) (atUnit (Rr.regAlgebra laws) A)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Rr.letterDim x v))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Rr.letterDim x u)) := by
  have h1 : Rr.extendRight (1 : Matrix (Rr.Reg × WordIdx Rr.letterDim x) (Rr.Reg × WordIdx Rr.letterDim x) L.K)
      (WordIdx Rr.letterDim v) = 1 := by
    ext ⟨r, y, w⟩ ⟨b, y', w'⟩
    simp only [extendRight, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : r = b <;> by_cases h2 : y = y' <;> by_cases h3 : w = w' <;> simp [h1, h2, h3]
  rw [atUnit_otensor, Rr.tensorConj_eq_loop laws, atUnit_oid_one, h1, Matrix.one_mul]

variable {cT : Matrix (T × Fin k) (Fin k × T) ℂ} {cT' : Matrix (T × Fin Rr.rdim) (Fin Rr.rdim × T) ℂ}

/-- **The realization over `L` of a map tensored on the left with an identity is the opened tensor product of the
identity of the word with the realization**, when the passage of the word is the passage of the target reference
through the carrier, tied to the old passage by the column map. -/
theorem oid_otensor_recordWordRealizeAtL (hx : WordPassAt laws cT' x et)
    (htie : cT' * (C.K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ C.K) * cT) (hc : cT * cTᴴ = 1)
    (hc' : cT'ᴴ * cT' = 1) {g : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hgl : LeftLin (F.compMulOf sort R.ι) g)
    (hG : LeftLin (F.compMulOf sort R.ι) (openWhiskerLeft cT g))
    (hN : LeftLin m' (openWhiskerLeft cT' (C.realizeMat g))) (hg : MatOverL L g)
    (hG' : MatOverL L (openWhiskerLeft cT g)) :
    otensor laws (oid laws x) (recordWordRealizeAtL laws C hm eu ev hK hu hg) =
      recordWordRealizeAtL laws C hm (appendIdx et eu) (appendIdx et ev) hK hu hG' := by
  rw [Rr.eq_leftExtend_atUnit laws (leftLinear_otensor laws _ _)]
  refine (recordWordRealizeAtL_eq laws C hm _ _ hK hu hG' _ ?_).symm
  have hcx : ∀ a b, L.complexEmbedding ((wordPassage (Rr.refPassage laws) x).c a b) =
      cT' (et a.1, a.2) (b.1, et b.2) := fun a b => congrFun (congrFun hx a) b
  have hcinv : ∀ a b, L.complexEmbedding ((wordPassage (Rr.refPassage laws) x).cinv a b) =
      Star.star (cT' (et b.1, b.2) (a.1, et a.2)) := by
    intro a b
    have h := congrFun (congrFun (show (wordPassage (Rr.refPassage laws) x).cinv.map L.complexEmbedding =
      ((wordPassage (Rr.refPassage laws) x).c.map L.complexEmbedding)ᴴ by
        rw [Rr.unitary_word laws x, laws.map_adj]) a) b
    rw [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.map_apply, hcx] at h
    exact h
  have hZ : ∀ a b,
      L.complexEmbedding (atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eu ev hK hu hg) a b) =
        C.realizeMat g (a.1, ev a.2) (b.1, eu b.2) := by
    intro a b
    have h := congrFun (congrFun (atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hg) a) b
    rw [Matrix.map_apply] at h
    rw [h, recordWordRealizeMatAt_apply]
  ext ⟨r, p₂⟩ ⟨b, q₂⟩
  rw [Matrix.map_apply, atUnit_oid_otensor, Matrix.submatrix_apply, recordWordRealizeMatAt_apply,
    C.realizeMat_whiskerLeft htie hc hc' hgl hG hN]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, appendIdx, Equiv.trans_apply]
  rcases appendEquiv Rr.letterDim x v p₂ with ⟨y', w'⟩
  rcases appendEquiv Rr.letterDim x u q₂ with ⟨y, w⟩
  rw [Rr.loopMap_apply, openWhiskerLeft_apply]
  simp only [map_sum, map_mul, hcinv, hZ, hcx]
  exact Fintype.sum_equiv et _ _ fun _ => rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
