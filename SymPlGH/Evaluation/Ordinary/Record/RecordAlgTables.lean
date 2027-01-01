module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgTables
public import SymPlGH.Decision.RealTest.FixedTablesComplex

/-!
# Algebraic tables with the identities of complex tables

Lemma 17.29 (fixed tables).

The coupon matrices and the tags of complex tables need not be algebraic. Their entries form one finite tuple of
complex numbers (`TableCoord`). The fixed-tables lemma (`exists_algebraic_complex_realization`) replaces it by an
algebraic tuple preserving every polynomial identity with algebraic coefficients in the entries and their conjugates,
so (`exists_algebraic_tables`):

* the tags still resolve the identity;
* every record of a closed expression at a tuple of tags with an algebraic value keeps that value;
* every relation `c₁ · value(e) = c₂` with algebraic `c₁`, `c₂` persists.

The record and the value of a closed expression are polynomials in the entries with integer coefficients: they are
the record and the value over the generic tables whose entries are the variables (`taggedValue_map`,
`exprValue_map`).

Algebraic tables are carried to a record field by a section of its complex embedding on their entries
(`fieldTables`): their record and value map to the record and value of the algebraic tables
(`tupleRecord_fieldTables`, `value_fieldTables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## The coordinates of complex tables -/

section Coordinates

variable {n : ℕ} (S : CouponSignature n) (dim : Fin n → ℕ) (D : ℕ)

/-- **The coordinates of tables**: the entries of the coupon matrices and of the tags. -/
abbrev TableCoord : Type :=
  (Σ k : Fin S.coupons, WordIdx dim (S.output k) × WordIdx dim (S.input k)) ⊕
    (Σ a : Fin n, Fin D × Fin (dim a) × Fin (dim a))

variable {S dim D} {K : Type}

/-- The entries of tables as one tuple. -/
def tableVec (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
    (tag : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) K) : TableCoord S dim D → K
  | .inl ⟨k, i, j⟩ => mat k i j
  | .inr ⟨a, t, i, j⟩ => tag a t i j

/-- The coupon matrices of a tuple of entries. -/
def vecMat (w : TableCoord S dim D → K) (k : Fin S.coupons) :
    Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K :=
  Matrix.of fun i j => w (.inl ⟨k, i, j⟩)

/-- The tags of a tuple of entries. -/
def vecTag (w : TableCoord S dim D → K) (a : Fin n) (t : Fin D) : Matrix (Fin (dim a)) (Fin (dim a)) K :=
  Matrix.of fun i j => w (.inr ⟨a, t, i, j⟩)

/-- The coupon matrices of the table vector are the given matrices. -/
theorem vecMat_tableVec (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
    (tag : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) K) : vecMat (tableVec mat tag) = mat := by
  funext k
  ext i j
  rfl

/-- The tags of the table vector are the given tags. -/
theorem vecTag_tableVec (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
    (tag : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) K) : vecTag (tableVec mat tag) = tag := by
  funext a t
  ext i j
  rfl

end Coordinates

/-! ## Algebraic tables -/

section Algebraic

open MvPolynomial

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) (D : ℕ)

/-- **Complex tables have algebraic tables with the same identities** (Lemma 17.29): the tags resolve the
identity, the records with algebraic values keep them, and the relations `c₁ · value(e) = c₂` with algebraic `c₁, c₂`
persist. -/
theorem exists_algebraic_tables
    (matC : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1) :
    ∃ w : TableCoord S dim D → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧ (∀ a, ∑ i, vecTag w a i = 1) ∧
      (∀ (e : Expr S [] []) {d : ℕ} (t : Fin (tagCount e) → Fin d) (c : ℂ), IsAlgebraic ℚ c →
        tupleTagged e (fun ℓ => taggedValue (fun _ => D) dim matC tagC e ℓ () ()) t = c →
        tupleTagged e (fun ℓ => taggedValue (fun _ => D) dim (vecMat w) (vecTag w) e ℓ () ()) t = c) ∧
      (∀ (e : Expr S [] []) (c₁ c₂ : ℂ), IsAlgebraic ℚ c₁ → IsAlgebraic ℚ c₂ →
        c₁ * Expr.value dim matC e () () = c₂ → c₁ * Expr.value dim (vecMat w) e () () = c₂) := by
  classical
  set z : TableCoord S dim D → ℂ := tableVec matC tagC with hz
  obtain ⟨w, walg, -, wpres⟩ := SymPlGH.Decision.RealTest.exists_algebraic_complex_realization z [] (by simp)
    (by simp)
  -- the evaluation of integer polynomials at a tuple and its conjugate
  let ev : (TableCoord S dim D → ℂ) → MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℤ →+* ℂ := fun u =>
    eval₂Hom (Int.castRingHom ℂ) (Sum.elim u fun s => starRingEnd ℂ (u s))
  -- the generic tables
  let gen : TableCoord S dim D → MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℤ := fun s => X (Sum.inl s)
  have hmat : ∀ u, (fun k => (vecMat gen k).map (ev u)) = vecMat u := fun u => by
    funext k
    ext i j
    simp [vecMat, ev, gen]
  have htag : ∀ u, (fun a t => (vecTag gen a t).map (ev u)) = vecTag u := fun u => by
    funext a t
    ext i j
    simp [vecTag, ev, gen]
  -- an identity with algebraic coefficients persists
  have transfer : ∀ (Q : MvPolynomial (TableCoord S dim D ⊕ TableCoord S dim D) ℤ) (c₁ c₂ : ℂ), IsAlgebraic ℚ c₁ →
      IsAlgebraic ℚ c₂ → c₁ * ev z Q = c₂ → c₁ * ev w Q = c₂ := by
    intro Q c₁ c₂ h₁ h₂ h
    have hev : ∀ u, eval (Sum.elim u fun s => starRingEnd ℂ (u s))
        (C c₁ * map (Int.castRingHom ℂ) Q - C c₂) = c₁ * ev u Q - c₂ := fun u => by
      rw [map_sub, map_mul, eval_C, eval_C, eval_map]
      rfl
    have key := wpres (C c₁ * map (Int.castRingHom ℂ) Q - C c₂) (fun m => ?_) (by rw [hev, h, sub_self])
    · rw [hev, sub_eq_zero] at key
      exact key
    · rw [MvPolynomial.coeff_sub, coeff_C_mul, coeff_map, coeff_C]
      refine (h₁.mul (isAlgebraic_intCast _)).sub ?_
      split_ifs
      · exact h₂
      · exact isAlgebraic_zero
  refine ⟨w, walg, fun a => ?_, fun e d t c hc h => ?_, fun e c₁ c₂ h₁ h₂ h => ?_⟩
  · -- the tags resolve the identity
    ext i j
    have h := transfer (∑ t : Fin D, gen (.inr ⟨a, t, i, j⟩)) 1 (if i = j then 1 else 0) isAlgebraic_one
      (by split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]) (by
        rw [one_mul, map_sum]
        have hCa := congrFun (congrFun (hC a) i) j
        rw [Matrix.sum_apply, Matrix.one_apply] at hCa
        simpa [ev, gen, hz, tableVec] using hCa)
    rw [one_mul, map_sum] at h
    rw [Matrix.sum_apply, Matrix.one_apply]
    simpa [ev, gen, vecTag] using h
  · -- the records
    have hrec : ∀ u,
        ev u (tupleTagged e (fun ℓ => taggedValue (fun _ => D) dim (vecMat gen) (vecTag gen) e ℓ () ()) t) =
        tupleTagged e (fun ℓ => taggedValue (fun _ => D) dim (vecMat u) (vecTag u) e ℓ () ()) t := fun u => by
      rw [tupleTagged_map]
      congr 1
      funext ℓ
      rw [← hmat u, ← htag u, taggedValue_map (fun _ => D) (ev u) (vecMat gen) (vecTag gen) e ℓ]
      rfl
    have h' := transfer _ 1 c isAlgebraic_one hc (by
      rw [one_mul, hrec z, hz, vecMat_tableVec, vecTag_tableVec]
      exact h)
    rw [one_mul, hrec w] at h'
    exact h'
  · -- the values
    have hval : ∀ u, ev u (Expr.value dim (vecMat gen) e () ()) = Expr.value dim (vecMat u) e () () := fun u => by
      have h1 := congrFun (congrFun (exprValue_map (ev u) dim (vecMat gen) e) ()) ()
      rw [hmat u] at h1
      exact h1.symm
    have h' := transfer _ c₁ c₂ h₁ h₂ (by rw [hval z, hz, vecMat_tableVec]; exact h)
    rw [hval w] at h'
    exact h'

end Algebraic

/-! ## Tables over a record field -/

section Field

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} (T : TypedRecordTables Lp)
  {L' : PlanarCounting.Statement.ExactFieldPresentation} (dim : Fin T.letters → ℕ) (D : ℕ)
  (w : TableCoord T.signature dim D → ℂ) (f : ℂ → L'.K) (hf : ∀ s, L'.complexEmbedding (f (w s)) = w s)
  (hw : ∀ a, ∑ i, vecTag w a i = 1)

include hf hw in
/-- The tags of each letter of the field tables sum to the identity. -/
theorem fieldTables_complete (a : Fin T.letters) : ∑ i, (vecTag w a i).map f = 1 := by
  ext x y
  apply L'.complexEmbedding.injective
  have h := congrFun (congrFun (hw a) x) y
  rw [Matrix.sum_apply, Matrix.one_apply] at h
  rw [Matrix.sum_apply, Matrix.one_apply, map_sum]
  simp only [Matrix.map_apply, vecTag, Matrix.of_apply, hf] at h ⊢
  rw [h]
  split_ifs <;> simp

/-- **Tables over the record field from a tuple of entries** covered by a section of the complex embedding. -/
def fieldTables : TypedRecordTables L' :=
  T.withData dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw)

include hf in
/-- The complex images of the coupon matrices of the field tables are the given matrices. -/
theorem map_vecMat_fieldTables (k : Fin T.signature.coupons) :
    ((vecMat w k).map f).map L'.complexEmbedding = vecMat w k := by
  ext i j
  simp only [Matrix.map_apply, vecMat, Matrix.of_apply, hf]

include hf in
/-- The complex images of the tags of the field tables are the given tags. -/
theorem map_vecTag_fieldTables (a : Fin T.letters) (i : Fin D) :
    ((vecTag w a i).map f).map L'.complexEmbedding = vecTag w a i := by
  ext x y
  simp only [Matrix.map_apply, vecTag, Matrix.of_apply, hf]

include hf in
/-- **The record of the tables over the record field maps to the record of the tuple of entries.** -/
theorem tupleRecord_fieldTables (e : Expr T.signature [] []) {d : ℕ} (t : Fin (tagCount e) → Fin d) :
    L'.complexEmbedding ((fieldTables T dim D w f hf hw).tupleRecord e t) =
      tupleTagged e (fun ℓ => taggedValue (fun _ => D) dim (vecMat w) (vecTag w) e ℓ () ()) t := by
  refine (tupleRecord_withData_map T dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw) e t).trans ?_
  simp only [map_vecMat_fieldTables T dim D w f hf, map_vecTag_fieldTables T dim D w f hf]

include hf in
/-- **The value of the tables over the record field maps to the value of the tuple of entries.** -/
theorem value_fieldTables (e : Expr T.signature [] []) :
    L'.complexEmbedding ((fieldTables T dim D w f hf hw).value e) = Expr.value dim (vecMat w) e () () := by
  have h1 := congrFun (congrFun (exprValue_map L'.complexEmbedding dim (fun k => (vecMat w k).map f) e) ()) ()
  simp only [map_vecMat_fieldTables T dim D w f hf] at h1
  exact h1.symm

end Field

end SymPlGH.Evaluation.Ordinary.TypedRecord
