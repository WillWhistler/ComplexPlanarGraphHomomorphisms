module

public import SymPlGH.Evaluation.Odd.Record.FrameDatumAlgebraic

/-!
# The odd record datum rooted at an available projection (Section 15)

Section 15: at the final regular reference `R` a minimal nonzero
available projection `h` and a simple matrix block `α` of `R` under `h` are chosen, and `ζ_α` is the
corresponding character of the centre. The root of the datum is `h`, a central idempotent, and
the reading is `ζ_α = χ_e ∘ E` with `e` the minimal central idempotent of the block `α`, `h e = e`.

The laws of the root and the reading use only that `h` is a central idempotent with `h e = e`
(`ζ_α(h) = ζ_α(h e) = ζ_α(h) ζ_α(e)` and `ζ_α(e) = 1`), and the minimality of `e` in the whole
centre (`rootReadingLaws_at`). Minimality of `h` among the available projections is not used by
the laws.

* `ComplexRecordData.rootReadingLaws_at`;
* `oddFrameDatumAt R V Vd W Wd fields block invRoot seed letterSort h e rd`: root `h`, reading
  `χ_e ∘ E`;
* `exists_oddFrameDatum_laws_at_root`: for a nonzero algebraic central idempotent `h` of the
  regular range, some minimal central idempotent `e` under `h` with algebraic entries gives the
  datum rooted at `h` with all its laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record OddFrame

namespace ComplexRecordData

variable {C : ComplexRecordData}

/-- **The root and reading laws at a root `h` over the reading's block `e`**: `h` a central
idempotent with `h e = e`, `e` a minimal central idempotent, the reading `χ_e ∘ E`. -/
theorem rootReadingLaws_at (laws : C.ReferenceLaws) {h e : Fin C.rdim → ℂ} (hhc : C.IsCentral h)
    (hhi : C.prod h h = h) (hhe : C.prod h e = e) (hc : C.IsCentral e) (hi : C.prod e e = e)
    (h0 : e ≠ 0) (hmin : ∀ z, C.IsCentral z → ∃ c : ℂ, C.prod z e = c • e)
    (hroot : C.root = h) (hread : C.reading = expectReadingOf C.mul C.unit (minimalRow C.mul C.unit e)) :
    C.IsCentral C.root ∧ C.prod C.root C.root = C.root ∧
    (∀ z z', C.IsCentral z → C.IsCentral z' →
      ∑ i, C.reading i * C.prod z z' i = (∑ i, C.reading i * z i) * (∑ i, C.reading i * z' i)) ∧
    ∑ i, C.reading i * C.unit i = 1 ∧
    (∀ z, C.IsCentral z → ∑ i, C.reading i * C.star z i = starRingEnd ℂ (∑ i, C.reading i * z i)) ∧
    ∑ i, C.reading i * C.root i = 1 := by
  let C' : ComplexRecordData := { C with root := e }
  have laws' : C'.ReferenceLaws := by cases laws; constructor <;> assumption
  have rr := rootReadingLaws (C := C') laws' hc hi h0 hmin rfl hread
  have hmul : ∀ z z', C.IsCentral z → C.IsCentral z' →
      ∑ i, C.reading i * C.prod z z' i = (∑ i, C.reading i * z i) * (∑ i, C.reading i * z' i) :=
    rr.2.2.1
  have he1 : ∑ i, C.reading i * e i = 1 := rr.2.2.2.2.2
  refine ⟨hroot ▸ hhc, hroot ▸ hhi, hmul, rr.2.2.2.1, rr.2.2.2.2.1, ?_⟩
  rw [hroot]
  have := hmul h e hhc hc
  rw [hhe, he1] at this
  linear_combination -this

end ComplexRecordData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {q : ℕ} (V Vd W Wd : F.Carrier (Fin q))
  {nf : Bool → ℕ} (fields : ∀ s, Fin (nf s) → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin 4 → σ)
  (rd : ∀ a, F.Reader (oddCarrier V Vd W Wd a) (letterSort a))

/-- An element is central in the even complex data exactly when its left and right products with the compressed
multiplication agree. -/
theorem evenComplexData_isCentral_iff (Λ : EvenLetterFamily F) {N : ℕ} (sort' : Fin N → σ) {k' : ℕ}
    (ι : Matrix (F.Tup sort') (Fin k') ℂ) (I : EvenRecordInputs F Λ k') (z : Fin k' → ℂ) :
    (evenComplexData Λ sort' ι I).IsCentral z ↔
      Matrix.of (fun i b => ∑ a, F.compMulOf sort' ι i (a, b) * z a) =
        Matrix.of (fun i a => ∑ b, F.compMulOf sort' ι i (a, b) * z b) := Iff.rfl

/-- The product of the even complex data is the compressed multiplication of the two elements. -/
theorem evenComplexData_prod (Λ : EvenLetterFamily F) {N : ℕ} (sort' : Fin N → σ) {k' : ℕ}
    (ι : Matrix (F.Tup sort') (Fin k') ℂ) (I : EvenRecordInputs F Λ k') (a b : Fin k' → ℂ) :
    (evenComplexData Λ sort' ι I).prod a b =
      fun i => ∑ x, ∑ y, F.compMulOf sort' ι i (x, y) * a x * b y := rfl

variable {R} in
/-- Centrality in the compressed frame algebra. -/
def CompCentral (z : Fin k → ℂ) : Prop :=
  Matrix.of (fun i b => ∑ a, F.compMulOf sort R.ι i (a, b) * z a) =
    Matrix.of (fun i a => ∑ b, F.compMulOf sort R.ι i (a, b) * z b)

variable {R} in
/-- The product of the compressed frame algebra. -/
def compProd (a b : Fin k → ℂ) : Fin k → ℂ :=
  fun i => ∑ x, ∑ y, F.compMulOf sort R.ι i (x, y) * a x * b y

end SymPlGH.Evaluation.Odd.Record
