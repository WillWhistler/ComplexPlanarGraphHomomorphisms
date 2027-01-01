module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAlgTables
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio

/-!
# Lemma 17.29: one number field

Lemma 17.29 as printed (`one_number_field`). The coupon matrices and the tags of complex tables on a signature are the
finitely many arrays of coordinates of the tensors of the list and of the operators of the labels. Every array, every
value of a closed diagram at a face label and every entry of a table is a polynomial in the entries of the arrays and
their complex conjugates; the tables of the scheme are given as such polynomials (`poly`), with algebraic
coefficients. Among them are the records of closed expressions (`recordPoly`, `recordPoly_eval`) and the means over
the face labels of tables at single face labels (`meanPoly`, `meanPoly_eval`, `meanPoly_alg`): the table `F` and the
tables of the tests are taken as they are computed, as such means. Every table of the scheme (`Sch`) is zero or has,
at a pivot `r` of its support, algebraic quotients `T(s)/T(r)` (Lemmas 17.24 and 12.3(a): zero or roots of unity;
`schemeRatios_of_family`). There are algebraic arrays such that

* (a) the tags at each position still sum to the identity, and each tag that is equal to its conjugate transpose is
  still so;
* (b) every polynomial identity with algebraic coefficients in the entries of the arrays and their complex conjugates
  is kept: the form of every array on its slots (an entry that is zero or an algebraic number stays so, two entries
  that are equal or conjugate stay so), the array of an adjoint is the conjugate transpose, and the closure of a map
  of a wire by each of the two cups of the wire and its adjoint is still the trace over the coordinate spaces;
* (c) every table of the scheme computed with the new arrays is a multiple of the same table computed with the old
  ones, by a number that may be zero; for any given finitely many tables of the scheme that are not zero the choice
  is made so that their multiples are not zero (an inverse unknown `w` with `w · T(r) = 1` at a pivot of each);
* (d) every entry of a table that is an algebraic number is kept;
* (e) every relation `κ₁ · Z(𝒟) = κ₂` with algebraic `κ₁, κ₂` is kept, for the value of a closed expression and for
  the value at every face label of the outer face, a polynomial in the entries.

The core is `exists_algebraic_keep`, on any finite tuple of complex numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open MvPolynomial Matrix
open scoped BigOperators

/-! ## Polynomials in a tuple and its conjugate -/

section Poly

variable {σ : Type}

/-- The evaluation of a polynomial at a tuple and its complex conjugate. -/
def evc (u : σ → ℂ) (P : MvPolynomial (σ ⊕ σ) ℂ) : ℂ := eval (Sum.elim u fun s => starRingEnd ℂ (u s)) P

/-- A polynomial with algebraic coefficients. -/
def AlgPoly {τ : Type} (P : MvPolynomial τ ℂ) : Prop := ∀ m, IsAlgebraic ℚ (P.coeff m)

theorem algPoly_C {τ : Type} {c : ℂ} (hc : IsAlgebraic ℚ c) : AlgPoly (C c : MvPolynomial τ ℂ) := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact isAlgebraic_zero

theorem algPoly_X {τ : Type} (v : τ) : AlgPoly (X v : MvPolynomial τ ℂ) := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

theorem algPoly_add {τ : Type} {P Q : MvPolynomial τ ℂ} (hP : AlgPoly P) (hQ : AlgPoly Q) : AlgPoly (P + Q) :=
  fun m => by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact (hP m).add (hQ m)

theorem algPoly_sub {τ : Type} {P Q : MvPolynomial τ ℂ} (hP : AlgPoly P) (hQ : AlgPoly Q) : AlgPoly (P - Q) :=
  fun m => by
    rw [MvPolynomial.coeff_sub]
    exact (hP m).sub (hQ m)

theorem algPoly_C_mul {τ : Type} {c : ℂ} {P : MvPolynomial τ ℂ} (hc : IsAlgebraic ℚ c) (hP : AlgPoly P) :
    AlgPoly (C c * P) := fun m => by
  rw [coeff_C_mul]
  exact hc.mul (hP m)

theorem algPoly_mul_X {τ : Type} [DecidableEq τ] {P : MvPolynomial τ ℂ} (hP : AlgPoly P) (v : τ) :
    AlgPoly (P * X v) := fun m => by
  rw [coeff_mul_X']
  split_ifs
  · exact hP _
  · exact isAlgebraic_zero

theorem algPoly_sum {τ ι : Type} (s : Finset ι) {P : ι → MvPolynomial τ ℂ} (hP : ∀ i, AlgPoly (P i)) :
    AlgPoly (∑ i ∈ s, P i) := fun m => by
  classical
  rw [coeff_sum]
  induction s using Finset.induction_on with
  | empty => simpa using isAlgebraic_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hP a m).add ih

theorem algPoly_map_int {τ : Type} (Q : MvPolynomial τ ℤ) : AlgPoly (map (Int.castRingHom ℂ) Q) := fun m => by
  rw [coeff_map]
  exact isAlgebraic_intCast _

theorem algPoly_rename {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) {P : MvPolynomial τ ℂ}
    (hP : AlgPoly P) : AlgPoly (rename f P) := fun m => by
  classical
  by_cases hm : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := hm
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push Not at hm
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hne
      exact hm u (mem_support_iff.mpr hne) hu]
    exact isAlgebraic_zero

theorem evc_rename_inl {ι : Type} (u : σ ⊕ ι → ℂ) (P : MvPolynomial (σ ⊕ σ) ℂ) :
    evc u (rename (Sum.map Sum.inl Sum.inl) P) = evc (fun s => u (Sum.inl s)) P := by
  unfold evc
  rw [eval_rename]
  congr 2
  funext x
  rcases x with x | x <;> rfl

/-- **The mean over the face labels of tables at single face labels**, as a polynomial. -/
def meanPoly {Λ : Type} [Fintype Λ] (P : Λ → MvPolynomial (σ ⊕ σ) ℂ) : MvPolynomial (σ ⊕ σ) ℂ :=
  C (Fintype.card Λ : ℂ)⁻¹ * ∑ b, P b

theorem meanPoly_eval {Λ : Type} [Fintype Λ] (P : Λ → MvPolynomial (σ ⊕ σ) ℂ) (u : σ → ℂ) :
    evc u (meanPoly P) = (Fintype.card Λ : ℂ)⁻¹ * ∑ b, evc u (P b) := by
  simp [meanPoly, evc, map_sum]

theorem meanPoly_alg {Λ : Type} [Fintype Λ] {P : Λ → MvPolynomial (σ ⊕ σ) ℂ} (hP : ∀ b, AlgPoly (P b)) :
    AlgPoly (meanPoly P) :=
  algPoly_C_mul (isAlgebraic_natCast (R := ℚ) (Fintype.card Λ)).inv (algPoly_sum _ hP)

end Poly

/-! ## The core: a finite tuple -/

section Core

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **Algebraic tuples keep the identities, the multiples and the nonzero tables** (the proof of Lemma 17.29): for
a finite tuple `z` of complex numbers and tables given by polynomials with algebraic coefficients in it and its
conjugate, each table of `Sch` zero or with algebraic quotients at a pivot, there is an algebraic tuple keeping every
polynomial identity with algebraic coefficients, making every table of `Sch` a multiple of its old value, and the
tables of the finite list `keep`, not zero, nonzero multiples. -/
theorem exists_algebraic_keep (z : σ → ℂ) {Tab : Type} (ar dd : Tab → ℕ)
    (poly : ∀ τ, (Fin (ar τ) → Fin (dd τ)) → MvPolynomial (σ ⊕ σ) ℂ) (halg : ∀ τ t, AlgPoly (poly τ t))
    (Sch : Tab → Prop)
    (hSch : ∀ τ, Sch τ → (∀ t, evc z (poly τ t) = 0) ∨
      ∃ r, evc z (poly τ r) ≠ 0 ∧ ∀ s, IsAlgebraic ℚ (evc z (poly τ s) / evc z (poly τ r)))
    (keep : List Tab) (hkeep : ∀ τ ∈ keep, Sch τ ∧ ∃ t, evc z (poly τ t) ≠ 0) :
    ∃ w : σ → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      (∀ P : MvPolynomial (σ ⊕ σ) ℂ, AlgPoly P → evc z P = 0 → evc w P = 0) ∧
      (∀ τ, Sch τ → ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧ ∀ t, evc w (poly τ t) = μ * evc z (poly τ t)) := by
  classical
  have hpiv : ∀ i : Fin keep.length, ∃ t, evc z (poly (keep.get i) t) ≠ 0 :=
    fun i => (hkeep _ (List.get_mem _ _)).2
  let piv : ∀ i : Fin keep.length, Fin (ar (keep.get i)) → Fin (dd (keep.get i)) := fun i => (hpiv i).choose
  -- the unknowns: the tuple and one inverse for each table to keep
  let z' : σ ⊕ Fin keep.length → ℂ := Sum.elim z fun i => (evc z (poly (keep.get i) (piv i)))⁻¹
  obtain ⟨w', walg', -, wpres⟩ := SymPlGH.Decision.RealTest.exists_algebraic_complex_realization z' [] (by simp)
    (by simp)
  let f : σ ⊕ σ → (σ ⊕ Fin keep.length) ⊕ (σ ⊕ Fin keep.length) := Sum.map Sum.inl Sum.inl
  have hf : Function.Injective f := Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩
  have hz' : (fun s => z' (Sum.inl s)) = z := rfl
  have pres' : ∀ P : MvPolynomial ((σ ⊕ Fin keep.length) ⊕ (σ ⊕ Fin keep.length)) ℂ, AlgPoly P →
      evc z' P = 0 → evc w' P = 0 := fun P hP h => wpres P hP h
  -- an identity with algebraic coefficients persists
  have pres : ∀ P : MvPolynomial (σ ⊕ σ) ℂ, AlgPoly P → evc z P = 0 → evc (fun s => w' (Sum.inl s)) P = 0 := by
    intro P hP h
    have key := pres' (rename f P) (algPoly_rename hf hP) ((evc_rename_inl z' P).trans (hz' ▸ h))
    exact (evc_rename_inl w' P).symm.trans key
  refine ⟨fun s => w' (Sum.inl s), fun s => walg' _, pres, fun τ hτ => ?_⟩
  -- the tables to keep stay nonzero at their pivots
  have hK : ∀ i : Fin keep.length, evc (fun s => w' (Sum.inl s)) (poly (keep.get i) (piv i)) ≠ 0 := by
    intro i h0
    let Q := rename f (poly (keep.get i) (piv i)) * X (Sum.inl (Sum.inr i)) - C 1
    have hQ : ∀ u : σ ⊕ Fin keep.length → ℂ,
        evc u Q = evc (fun s => u (Sum.inl s)) (poly (keep.get i) (piv i)) * u (Sum.inr i) - 1 := fun u => by
      rw [← evc_rename_inl u]
      simp [Q, evc, f]
    have h1 := pres' Q (algPoly_sub (algPoly_mul_X (algPoly_rename hf (halg _ _)) _) (algPoly_C isAlgebraic_one))
      (by
        rw [hQ, hz']
        exact sub_eq_zero.mpr (mul_inv_cancel₀ (hpiv i).choose_spec))
    rw [hQ, h0, zero_mul, zero_sub] at h1
    exact neg_ne_zero.mpr one_ne_zero h1
  rcases hSch τ hτ with hzero | ⟨r, hr, hq⟩
  · refine ⟨0, fun hk => ?_, fun t => ?_⟩
    · obtain ⟨t, ht⟩ := (hkeep _ hk).2
      exact fun _ => ht (hzero t)
    · rw [zero_mul]
      exact pres _ (halg τ t) (hzero t)
  · have hmul : ∀ s, evc (fun s => w' (Sum.inl s)) (poly τ s) =
        evc (fun s => w' (Sum.inl s)) (poly τ r) / evc z (poly τ r) * evc z (poly τ s) := fun s => by
      have hev : ∀ u : σ → ℂ, evc u (poly τ s - C (evc z (poly τ s) / evc z (poly τ r)) * poly τ r) =
          evc u (poly τ s) - evc z (poly τ s) / evc z (poly τ r) * evc u (poly τ r) := fun u => by
        simp [evc]
      have h' := pres _ (algPoly_sub (halg τ s) (algPoly_C_mul (hq s) (halg τ r))) (by
        rw [hev, div_mul_cancel₀ _ hr, sub_self])
      rw [hev] at h'
      linear_combination h'
    refine ⟨_, fun hk hμ => ?_, hmul⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hk
    have hK' : ∃ t, evc (fun s => w' (Sum.inl s)) (poly (keep.get i) t) ≠ 0 := ⟨_, hK i⟩
    rw [hi] at hK'
    obtain ⟨t, ht⟩ := hK'
    exact ht (by rw [hmul t, hμ, zero_mul])

end Core

/-! ## The arrays -/

section Arrays

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) (D : ℕ)

/-- The generic arrays: the entries are the variables of the first copy. -/
def genVec : TableCoord S dim D → MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℤ := fun s => X (Sum.inl s)

/-- **The table of a closed expression** over arrays `mat`, `tag`, on tuples of tags of the alphabet `Fin d`. -/
def recordTable {K : Type} [CommRing K] (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
    (tag : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) K) (e : Expr S [] []) (d : ℕ) :
    (Fin (tagCount e) → Fin d) → K :=
  tupleTagged e (fun ℓ => taggedValue (fun _ => D) dim mat tag e ℓ () ())

/-- **The record of a closed expression as a polynomial in the entries.** -/
def recordPoly (e : Expr S [] []) (d : ℕ) (t : Fin (tagCount e) → Fin d) :
    MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℂ :=
  map (Int.castRingHom ℂ) (recordTable dim D (vecMat (genVec dim D)) (vecTag (genVec dim D)) e d t)

/-- **The value of a closed expression as a polynomial in the entries.** -/
def valuePoly (e : Expr S [] []) : MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℂ :=
  map (Int.castRingHom ℂ) (Expr.value dim (vecMat (genVec dim D)) e () ())

theorem evc_map_int (u : TableCoord S dim D → ℂ) (Q : MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℤ) :
    evc u (map (Int.castRingHom ℂ) Q) =
      eval₂Hom (Int.castRingHom ℂ) (Sum.elim u fun s => starRingEnd ℂ (u s)) Q := by
  unfold evc
  rw [eval_map]
  rfl

theorem vecMat_gen (u : TableCoord S dim D → ℂ) :
    (fun k => (vecMat (genVec dim D) k).map (eval₂Hom (Int.castRingHom ℂ) (Sum.elim u fun s => starRingEnd ℂ (u s))))
      = vecMat u := by
  funext k
  ext i j
  simp [vecMat, genVec]

theorem vecTag_gen (u : TableCoord S dim D → ℂ) :
    (fun a t => (vecTag (genVec dim D) a t).map
      (eval₂Hom (Int.castRingHom ℂ) (Sum.elim u fun s => starRingEnd ℂ (u s)))) = vecTag u := by
  funext a t
  ext i j
  simp [vecTag, genVec]

/-- The record polynomial evaluates to the record of the arrays. -/
theorem recordPoly_eval (u : TableCoord S dim D → ℂ) (e : Expr S [] []) (d : ℕ) (t : Fin (tagCount e) → Fin d) :
    evc u (recordPoly dim D e d t) = recordTable dim D (vecMat u) (vecTag u) e d t := by
  unfold recordPoly recordTable
  rw [evc_map_int, tupleTagged_map]
  congr 1
  funext ℓ
  rw [← vecMat_gen dim D u, ← vecTag_gen dim D u, taggedValue_map (fun _ => D) _ (vecMat (genVec dim D))
    (vecTag (genVec dim D)) e ℓ]
  rfl

theorem recordPoly_alg (e : Expr S [] []) (d : ℕ) (t : Fin (tagCount e) → Fin d) :
    AlgPoly (recordPoly dim D e d t) :=
  algPoly_map_int _

/-- The value polynomial evaluates to the value of the arrays. -/
theorem valuePoly_eval (u : TableCoord S dim D → ℂ) (e : Expr S [] []) :
    evc u (valuePoly dim D e) = Expr.value dim (vecMat u) e () () := by
  unfold valuePoly
  rw [evc_map_int]
  have h1 := congrFun (congrFun (exprValue_map (eval₂Hom (Int.castRingHom ℂ)
    (Sum.elim u fun s => starRingEnd ℂ (u s))) dim (vecMat (genVec dim D)) e) ()) ()
  rw [vecMat_gen dim D u] at h1
  exact h1.symm

/-- **Lemma 17.29 (one number field)**, as printed: algebraic arrays with (a)–(e), for the tables of the scheme
given as polynomials in the entries and their conjugates (`poly`), among them the records (`recordPoly`) and the
means over the face labels of tables at single face labels (`meanPoly`). -/
theorem one_number_field
    (matC : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    -- the tables of the scheme
    {Tab : Type} (ar dd : Tab → ℕ)
    (poly : ∀ τ, (Fin (ar τ) → Fin (dd τ)) → MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℂ)
    (halg : ∀ τ t, AlgPoly (poly τ t)) (Sch : Tab → Prop)
    (hSch : ∀ τ, Sch τ → (∀ t, evc (tableVec matC tagC) (poly τ t) = 0) ∨
      ∃ r, evc (tableVec matC tagC) (poly τ r) ≠ 0 ∧
        ∀ s, IsAlgebraic ℚ (evc (tableVec matC tagC) (poly τ s) / evc (tableVec matC tagC) (poly τ r)))
    -- finitely many tables of the scheme that are not zero
    (keep : List Tab) (hkeep : ∀ τ ∈ keep, Sch τ ∧ ∃ t, evc (tableVec matC tagC) (poly τ t) ≠ 0) :
    ∃ w : TableCoord S dim D → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag w a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag w a i)ᴴ = vecTag w a i) ∧
      -- (b)
      (∀ P : MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℂ, AlgPoly P →
        evc (tableVec matC tagC) P = 0 → evc w P = 0) ∧
      (∀ s s', tableVec matC tagC s' = starRingEnd ℂ (tableVec matC tagC s) → w s' = starRingEnd ℂ (w s)) ∧
      (∀ s c, IsAlgebraic ℚ c → tableVec matC tagC s = c → w s = c) ∧
      -- (c)
      (∀ τ, Sch τ → ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (poly τ t) = μ * evc (tableVec matC tagC) (poly τ t)) ∧
      -- (d)
      (∀ τ t c, IsAlgebraic ℚ c → evc (tableVec matC tagC) (poly τ t) = c → evc w (poly τ t) = c) ∧
      (∀ (e : Expr S [] []) (d : ℕ) (t : Fin (tagCount e) → Fin d) (c : ℂ), IsAlgebraic ℚ c →
        recordTable dim D matC tagC e d t = c → recordTable dim D (vecMat w) (vecTag w) e d t = c) ∧
      -- (e)
      (∀ (e : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value dim matC e () () = κ₂ → κ₁ * Expr.value dim (vecMat w) e () () = κ₂) ∧
      (∀ (Z : MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℂ) (κ₁ κ₂ : ℂ), AlgPoly Z →
        IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc (tableVec matC tagC) Z = κ₂ → κ₁ * evc w Z = κ₂) := by
  classical
  obtain ⟨w, walg, pres, hmul⟩ := exists_algebraic_keep (tableVec matC tagC) ar dd poly halg Sch hSch keep hkeep
  -- a relation `κ₁ Z = κ₂` with algebraic coefficients
  have rel : ∀ (Z : MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℂ) (κ₁ κ₂ : ℂ), AlgPoly Z →
      IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc (tableVec matC tagC) Z = κ₂ → κ₁ * evc w Z = κ₂ := by
    intro Z κ₁ κ₂ hZ h₁ h₂ h
    have hev : ∀ u : TableCoord S dim D → ℂ, evc u (C κ₁ * Z - C κ₂) = κ₁ * evc u Z - κ₂ := fun u => by
      simp [evc]
    have key := pres (C κ₁ * Z - C κ₂) (algPoly_sub (algPoly_C_mul h₁ hZ) (algPoly_C h₂)) (by rw [hev, h, sub_self])
    rw [hev] at key
    exact sub_eq_zero.mp key
  -- the entries
  have hX : ∀ (u : TableCoord S dim D → ℂ) (s : TableCoord S dim D), evc u (X (Sum.inl s)) = u s := fun u s => by
    simp [evc]
  have hXc : ∀ (u : TableCoord S dim D → ℂ) (s : TableCoord S dim D),
      evc u (X (Sum.inr s)) = starRingEnd ℂ (u s) := fun u s => by simp [evc]
  have conjE : ∀ s s', tableVec matC tagC s' = starRingEnd ℂ (tableVec matC tagC s) →
      w s' = starRingEnd ℂ (w s) := by
    intro s s' h
    have hev : ∀ u : TableCoord S dim D → ℂ, evc u (X (Sum.inl s') - X (Sum.inr s)) =
        u s' - starRingEnd ℂ (u s) := fun u => by simp [evc]
    have key := pres _ (algPoly_sub (algPoly_X _) (algPoly_X _)) (by rw [hev, h, sub_self])
    rw [hev] at key
    exact sub_eq_zero.mp key
  have entE : ∀ s c, IsAlgebraic ℚ c → tableVec matC tagC s = c → w s = c := by
    intro s c hc h
    have := rel (X (Sum.inl s)) 1 c (algPoly_X _) isAlgebraic_one hc (by rw [hX, h, one_mul])
    rwa [hX, one_mul] at this
  refine ⟨w, walg, fun a => ?_, fun a i h => ?_, pres, conjE, entE, hmul, fun τ t c hc h => ?_,
    fun e d t c hc h => ?_, fun e κ₁ κ₂ h₁ h₂ h => ?_, rel⟩
  · -- (a) the tags resolve the identity
    ext j k
    have hev : ∀ u : TableCoord S dim D → ℂ,
        evc u (∑ t : Fin D, X (Sum.inl (.inr ⟨a, t, j, k⟩))) = ∑ t : Fin D, u (.inr ⟨a, t, j, k⟩) := fun u => by
      simp [evc]
    have hCa := congrFun (congrFun (hC a) j) k
    rw [Matrix.sum_apply, Matrix.one_apply] at hCa
    have h := rel (∑ t : Fin D, X (Sum.inl (.inr ⟨a, t, j, k⟩))) 1 (if j = k then 1 else 0)
      (algPoly_sum _ fun _ => algPoly_X _) isAlgebraic_one
      (by split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]) (by
        rw [one_mul, hev]
        simpa [tableVec] using hCa)
    rw [one_mul, hev] at h
    rw [Matrix.sum_apply, Matrix.one_apply]
    simpa [vecTag] using h
  · -- (a) a tag equal to its conjugate transpose stays so
    ext j k
    have hjk := congrFun (congrFun h j) k
    rw [conjTranspose_apply] at hjk
    rw [conjTranspose_apply]
    have := conjE (.inr ⟨a, i, k, j⟩) (.inr ⟨a, i, j, k⟩) (by
      simp only [tableVec]
      exact hjk.symm)
    simp only [vecTag, Matrix.of_apply]
    rw [this]
    rfl
  · -- (d) for the tables of the scheme
    have := rel (poly τ t) 1 c (halg τ t) isAlgebraic_one hc (by rw [one_mul, h])
    rwa [one_mul] at this
  · -- (d) for the records
    have hr := rel (recordPoly dim D e d t) 1 c (recordPoly_alg dim D e d t) isAlgebraic_one hc (by
      rw [one_mul, recordPoly_eval, vecMat_tableVec, vecTag_tableVec]
      exact h)
    rwa [one_mul, recordPoly_eval] at hr
  · -- (e) for the values of closed expressions
    have hv := rel (valuePoly dim D e) κ₁ κ₂ (algPoly_map_int _) h₁ h₂ (by
      rw [valuePoly_eval, vecMat_tableVec]
      exact h)
    rwa [valuePoly_eval] at hv

/-- **The quotients of a table of a closed family of finite type** (Lemmas 17.24 and 12.3(a)): a table that is zero or
the complex image of a nonzero multiple of a member of a closed family with finitely many rays at the square arity is
zero or has, at a pivot of its support, quotients that are roots of unity, hence algebraic; this is the hypothesis of
`one_number_field` on the tables of the scheme. -/
theorem schemeRatios_of_family {dL : ℕ} {Pr : SymPlGH.Statement.Presentation dL} (κ : Pr.K →+* ℂ)
    (family : SymPlGH.Problem.CaiChen.ClosedRecordFamily Pr)
    (finite : (SymPlGH.projectiveRay Pr.K '' family.functions (dL * dL)).Finite) {m : ℕ} (T : (Fin m → Fin dL) → ℂ)
    (hT : (∀ t, T t = 0) ∨ ∃ f ∈ family.scaled.functions m, ∀ t, T t = κ (f t)) :
    (∀ t, T t = 0) ∨ ∃ r, T r ≠ 0 ∧ ∀ s, IsAlgebraic ℚ (T s / T r) := by
  rcases hT with h0 | ⟨f, hf, hT⟩
  · exact Or.inl h0
  · by_cases hall : ∀ t, T t = 0
    · exact Or.inl hall
    push Not at hall
    obtain ⟨r, hr⟩ := hall
    refine Or.inr ⟨r, hr, fun s => ?_⟩
    by_cases hs : T s = 0
    · rw [hs, zero_div]
      exact isAlgebraic_zero
    have hfr : f r ≠ 0 := fun h => hr (by rw [hT, h, map_zero])
    have hfs : f s ≠ 0 := fun h => hs (by rw [hT, h, map_zero])
    obtain ⟨k, hk, hpow⟩ := ratio_pow_eq_one_scaled family finite hf hfs hfr
    have hc : (T s / T r) ^ k = 1 := by
      rw [hT, hT, ← map_div₀, ← map_pow, hpow, map_one]
    refine ⟨Polynomial.X ^ k - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hk 1, ?_⟩
    simp [hc]

end Arrays

end SymPlGH.Paper.Section17
