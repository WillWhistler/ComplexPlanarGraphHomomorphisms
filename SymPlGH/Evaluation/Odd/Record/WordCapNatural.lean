module

public import SymPlGH.Evaluation.Odd.Record.CupWordTerm

/-!
# The nested cap of a word passes the reference

Lemma 13.25 (completed maps of natural coupons are `1_R ⊗ M` at the unit), Lemma 15.23. The cap of a
letter is `1_R ⊗ cap` at the unit (`atUnit_ocap`, the naturality law of the caps). Maps
of the form `1_R ⊗ M` (`RefDiag`) are closed under products, recasts and placing between identities (the passages of
the outer word cancel, `refDiag_sandwich`), so the nested cap of a word is `1_R ⊗ M` at the unit, and comparing with its
completion on the unit gives `M = capFlat` (`atUnit_capWord`). Hence the nested cap passes the reference through the
word (`capFlat_wordC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cap of a letter at the unit is `1_R ⊗ cap`** (the naturality law of the caps). -/
theorem atUnit_ocap (a : Fin R.letters) :
    atUnit (R.regAlgebra laws) (ocap laws a) =
      Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * R.cap a p.2 q.2 :=
  atUnit_ocomplete_of_natural laws (R.cap a) fun q p => by
    rw [wordPassage_c, wordPassage_c]
    exact laws.cap_natural a p q

variable (R) in
/-- **Maps acting as the identity on the reference**: `1_R ⊗ M`. -/
def RefDiag {V U : Type} (X : Matrix (R.Reg × V) (R.Reg × U) L.K) : Prop :=
  ∃ M : Matrix V U L.K, X = Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * M p.2 q.2

/-- Reference-diagonal matrices are closed under products. -/
theorem refDiag_mul {V U W : Type} [Fintype U] {X : Matrix (R.Reg × V) (R.Reg × U) L.K}
    {Y : Matrix (R.Reg × U) (R.Reg × W) L.K} (hX : R.RefDiag X) (hY : R.RefDiag Y) : R.RefDiag (X * Y) := by
  classical
  obtain ⟨M, rfl⟩ := hX
  obtain ⟨N, rfl⟩ := hY
  refine ⟨M * N, ?_⟩
  ext ⟨g, v⟩ ⟨g', w⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  by_cases h : g = g' <;> simp [h]

/-- Reference-diagonal matrices are preserved by transport. -/
theorem refDiag_cast {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (hX : R.RefDiag X) :
    R.RefDiag (hu ▸ hv ▸ X : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K) := by
  subst hu hv
  exact hX

/-- **A map acting as the identity on the reference, placed between identities, still does** (the passages of the
outer word cancel). -/
theorem refDiag_sandwich (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (hX : R.RefDiag X) :
    R.RefDiag (R.sandwich laws l r X) := by
  classical
  obtain ⟨M, rfl⟩ := hX
  refine ⟨fun z z' => (if (appendEquiv R.letterDim l (v ++ r) z).1 = (appendEquiv R.letterDim l (u ++ r) z').1
      then 1 else 0) *
    (M (appendEquiv R.letterDim v r (appendEquiv R.letterDim l (v ++ r) z).2).1
        (appendEquiv R.letterDim u r (appendEquiv R.letterDim l (u ++ r) z').2).1 *
      if (appendEquiv R.letterDim v r (appendEquiv R.letterDim l (v ++ r) z).2).2 =
        (appendEquiv R.letterDim u r (appendEquiv R.letterDim l (u ++ r) z').2).2 then 1 else 0), ?_⟩
  ext ⟨g, z⟩ ⟨g', z'⟩
  have hc := congrFun (congrFun (wordPassage (R.refPassage laws) l).cinv_c
    (g, (appendEquiv R.letterDim l (v ++ r) z).1)) (g', (appendEquiv R.letterDim l (u ++ r) z').1)
  simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hc
  simp only [sandwich, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    R.loopMap_apply, extendRight, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases h1 : (appendEquiv R.letterDim v r (appendEquiv R.letterDim l (v ++ r) z).2).2 =
      (appendEquiv R.letterDim u r (appendEquiv R.letterDim l (u ++ r) z').2).2
  · simp only [h1, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [mul_right_comm _ (M _ _) _, ← Finset.sum_mul]
    rw [hc]
    by_cases h2 : (appendEquiv R.letterDim l (v ++ r) z).1 = (appendEquiv R.letterDim l (u ++ r) z').1 <;>
      by_cases h3 : g = g' <;> simp [h2, h3]
  · simp [h1]

/-- **The nested cap of a word acts as the identity on the reference.** -/
theorem refDiag_atUnit_capWord : ∀ w : List (Fin R.letters), R.RefDiag (atUnit (R.regAlgebra laws) (capWord laws w))
  | [] => by
    refine ⟨fun _ _ => 1, ?_⟩
    have h := atUnit_oid_one laws ([] : List (Fin R.letters))
    change atUnit (R.regAlgebra laws) (oid laws []) = _
    rw [h]
    ext ⟨g, ⟨⟩⟩ ⟨g', ⟨⟩⟩
    simp [Matrix.one_apply]
    rfl
  | a :: w => by
    rw [capWord, ocomp, atUnit_compNode, atUnit_ocast, atUnit_otensor_oid_oid]
    refine refDiag_mul (refDiag_atUnit_capWord w) ?_
    exact refDiag_cast (u := R.revDual w ++ ([R.dual a, a] ++ w)) (u' := R.revDual (a :: w) ++ (a :: w))
      (by simp [revDual_cons]) rfl (refDiag_sandwich laws _ _ ⟨R.cap a, atUnit_ocap laws a⟩)

/-- The completion of a plain map to the empty word, at the unit, read through the passage of its input word. -/
theorem atUnit_ocomplete_nil {u : List (Fin R.letters)} (M : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim u) L.K)
    (g g' : R.Reg) (z : WordIdx R.letterDim u) :
    atUnit (R.regAlgebra laws) (ocomplete laws M) (g, ()) (g', z) =
      ∑ z', M () z' * wordC R.passage u (z', g) (g', z) := by
  rw [ocomplete, completion_eq_leftExtend, atUnit_leftExtend, conjugate, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, wordPassage_c,
    wordPassage_cinv, wordCinv, Matrix.of_apply, Fintype.sum_unique, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

include laws in
/-- Some register entry of the unit is nonzero. -/
theorem exists_unit_ne_zero : ∃ g, R.unit g ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have := laws.reading_unit
  simp [h] at this

include laws in
/-- **The nested cap of a word passes the reference through the word.** -/
theorem capFlat_wordC (w : List (Fin R.letters)) (g g' : R.Reg) (z : WordIdx R.letterDim (R.revDual w ++ w)) :
    ∑ z', R.capFlat w () z' * wordC R.passage (R.revDual w ++ w) (z', g) (g', z) =
      if g = g' then R.capFlat w () z else 0 := by
  classical
  obtain ⟨M, hM⟩ := refDiag_atUnit_capWord laws w
  have e1 : ∀ g g' z, ∑ z', R.capFlat w () z' * wordC R.passage (R.revDual w ++ w) (z', g) (g', z) =
      (if g = g' then 1 else 0) * M () z := by
    intro g g' z
    rw [← atUnit_ocomplete_nil laws, ← capWord_eq laws w, hM]
    rfl
  have hMc : ∀ z, M () z = R.capFlat w () z := by
    obtain ⟨g₀, hg₀⟩ := exists_unit_ne_zero laws
    intro z
    have h1 : ∑ g', R.unit g' * ∑ z', R.capFlat w () z' * wordC R.passage (R.revDual w ++ w) (z', g₀) (g', z) =
        R.unit g₀ * R.capFlat w () z := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ z', ∑ g', R.unit g' * (R.capFlat w () z' * wordC R.passage (R.revDual w ++ w) (z', g₀) (g', z)) =
          R.capFlat w () z' * (if z' = z then R.unit g₀ else 0) := by
        intro z'
        rw [← wordC_unit laws (R.revDual w ++ w) z' z g₀, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have h2 : ∑ g', R.unit g' * ∑ z', R.capFlat w () z' * wordC R.passage (R.revDual w ++ w) (z', g₀) (g', z) =
        R.unit g₀ * M () z := by
      simp only [e1, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (mul_left_cancel₀ hg₀ (h2.symm.trans h1))
  rw [e1, hMc]
  split_ifs <;> simp

include laws in
/-- **The word cap naturality, split**: `Σ cap(z₁, z₂) c_{w^v}((z₁, t), (g', xb)) c_w((z₂, g), (t, x)) = [g = g'] cap(xb, x)`. -/
theorem capMat_wordC_split (w : List (Fin R.letters)) (g g' : R.Reg) (xb : WordIdx R.letterDim (R.revDual w))
    (x : WordIdx R.letterDim w) :
    ∑ z₁, ∑ z₂, ∑ t, R.capMat w z₁ z₂ * (wordPassage (R.refPassage laws) (R.revDual w)).c (z₁, t) (g', xb) *
        (wordPassage (R.refPassage laws) w).c (z₂, g) (t, x) =
      if g = g' then R.capMat w xb x else 0 := by
  have h := capFlat_wordC laws w g g' ((appendEquiv R.letterDim (R.revDual w) w).symm (xb, x))
  rw [← (appendEquiv R.letterDim (R.revDual w) w).symm.sum_comp, Fintype.sum_prod_type] at h
  simp only [capFlat, Equiv.apply_symm_apply, wordC_append] at h
  rw [← h]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [wordPassage_c, wordPassage_c, mul_assoc]
  rfl

include laws in
/-- **The inverse passage of the reversed dual word, bent by the cap, is the passage of the word.** -/
theorem capMat_cinv_bend (w : List (Fin R.letters)) (x : WordIdx R.letterDim w) (g : R.Reg)
    (yb : WordIdx R.letterDim (R.revDual w)) (h : R.Reg) :
    ∑ xb, R.capMat w xb x * (wordPassage (R.refPassage laws) (R.revDual w)).cinv (g, xb) (yb, h) =
      ∑ y, R.capMat w yb y * (wordPassage (R.refPassage laws) w).c (y, g) (h, x) := by
  classical
  set C := wordPassage (R.refPassage laws) (R.revDual w)
  set Φ : WordIdx R.letterDim (R.revDual w) × R.Reg → L.K :=
    fun q => ∑ z₂, R.capMat w q.1 z₂ * (wordPassage (R.refPassage laws) w).c (z₂, g) (q.2, x) with hΦ
  set ρ : R.Reg × WordIdx R.letterDim (R.revDual w) → L.K :=
    fun q => if g = q.1 then R.capMat w q.2 x else 0 with hρ
  have hN : Φ ᵥ* C.c = ρ := by
    funext ⟨k, xb'⟩
    show _ = (if g = k then R.capMat w xb' x else 0)
    rw [← capMat_wordC_split laws w g k xb' x]
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hΦ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hΦ' : Φ = ρ ᵥ* C.cinv := by
    rw [← hN, Matrix.vecMul_vecMul, C.c_cinv, Matrix.vecMul_one]
  have e := congrFun hΦ' (yb, h)
  simp only [hΦ, hρ, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
  exact e.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
