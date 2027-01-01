module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMidAct
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist

/-!
# The value at the unit of a middle action on pinned factors (Lemma 15.17)

Section 15 (in `F_R` the operation sends the `c` copy of the input to the `c` summand of the output),
Lemmas 13.19 and 15.17.

When the actions of the middle action are pinned, `U(f ⊗ g) = Σ_t F_t ⊗ P_t` with orthogonal pins `F_t`, and the
reference factors of the state are pinned images `F_t' Y_z` moving through `d` by `F_t' Y_z ↦ Σ F_t'' Y_z' ⊗ Q`,
the pins of the actions meet those of the moved state only on the diagonal, so the value at the unit of the middle
action is `Σ_(t, z) F_t Y_z ⊗ M_(t z)` with slices `M_(t z) = P_t Σ_i X_i (t, z)`
(`RecordDatum.unitValC_omidAct_pins`, from the matrix identity `RecordDatum.pinned_mul_collapse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

/-- **Pinned products collapse on the diagonal of the pins**: for orthogonal `F_t`,
`(Σ_t F_t ⊗ P_t) Σ_i Σ_(t', z) (F_t' Y_z) ⊗ X_i (t', z) = Σ_(t, z) (F_t Y_z) ⊗ (P_t Σ_i X_i (t, z))`. -/
theorem pinned_mul_collapse {G A B C T Z I : Type} [Fintype G] [DecidableEq G] [Fintype B] [Fintype T]
    [DecidableEq T] [Fintype Z] [Fintype I] (F : T → Matrix G G ℂ)
    (horth : ∀ t t', F t * F t' = if t = t' then F t else 0) (Y : Z → Matrix G G ℂ) (P : T → Matrix A B ℂ)
    (X : I → T × Z → Matrix B C ℂ) :
    (∑ t, F t ⊗ₖ P t) * (∑ i, ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ X i q) =
      ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (P q.1 * ∑ i, X i q) := by
  rw [Finset.sum_comm (f := fun i q => (F q.1 * Y q.2) ⊗ₖ X i q), Matrix.sum_mul]
  simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, horth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single q.1 (fun t _ ht => by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right ht, Matrix.zero_mul, Matrix.zero_kronecker]) (fun h => absurd (Finset.mem_univ _) h),
    ite_eq_left rfl]
  exact (SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place _ _ _).symm

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The value at the unit of a middle action on pinned factors** (Lemma 15.17): for pinned actions
`U(f ⊗ g) = Σ_t F_t ⊗ P_t` with orthogonal pins, and a state `U(s) = Σ_i (F_t' Y_z) ⊗ E_i` (`i = ((t', z), k)`) whose
reference factors move through `d` as `F_t Y_z ↦ Σ_(t'', z') F_t'' Y_z' ⊗ BF_(t'' t) BY_(z' z)`, the middle action is
`Σ_(t, z) F_t Y_z ⊗ P_t Σ_i (BF_(t t'_i) BY_(z z_i) ⊗ (E_i ⊗ 1))`, reindexed. -/
theorem unitValC_omidAct_pins {d x y e : List (Fin R.letters)} {s : R.OMap [] (x ++ y)} (f : R.OMap (d ++ x) d)
    (g : R.OMap (y ++ e) e) (hs : R.OBimod laws s) {T Z K : Type} [Fintype T] [DecidableEq T] [Fintype Z]
    [Fintype K] (F : T → Matrix R.Reg R.Reg ℂ) (horth : ∀ t t', F t * F t' = if t = t' then F t else 0)
    (Y : Z → Matrix R.Reg R.Reg ℂ) (E : (T × Z) × K → Matrix (WordIdx R.letterDim (x ++ y)) (WordIdx R.letterDim []) ℂ)
    (hsS : R.unitValC laws s = ∑ i, (F i.1.1 * Y i.1.2) ⊗ₖ E i)
    (BF : T → T → Matrix (WordIdx R.letterDim d) (WordIdx R.letterDim d) ℂ)
    (BY : Z → Z → Matrix (WordIdx R.letterDim d) (WordIdx R.letterDim d) ℂ)
    (hB : ∀ t z, rightCutMat (R.wordPassC laws d) (F t * Y z) = ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (BF q.1 t * BY q.2 z))
    (P : T → Matrix (WordIdx R.letterDim (d ++ e)) (WordIdx R.letterDim ((d ++ x) ++ (y ++ e))) ℂ)
    (hfg : R.unitValC laws (otensor laws f g) = ∑ t, F t ⊗ₖ P t) :
    R.unitValC laws (omidAct laws s f g) = ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (P q.1 * ∑ i,
      ((BF q.1 i.1.1 * BY q.2 i.1.2) ⊗ₖ
        (E i ⊗ₖ (1 : Matrix (WordIdx R.letterDim e) (WordIdx R.letterDim e) ℂ)).submatrix
          (appendEquiv R.letterDim (x ++ y) e) (appendEquiv R.letterDim [] e)).submatrix
        ((Equiv.cast (congrArg (WordIdx R.letterDim) (midIns_word d x y e).symm)).trans
          (appendEquiv R.letterDim d ((x ++ y) ++ e)))
        (appendEquiv R.letterDim d ([] ++ e))) := by
  have h1 := unitValC_omidAct_kron laws f g hs (fun i : (T × Z) × K => F i.1.1 * Y i.1.2) E hsS
    (κ := fun _ => T × Z) (fun _ q => F q.1 * Y q.2) (fun i q => BF q.1 i.1.1 * BY q.2 i.1.2)
    (fun i => hB i.1.1 i.1.2)
  rw [h1, hfg]
  rw [← pinned_mul_collapse F horth Y P]
  congr 1
  ext ⟨r, w⟩ ⟨r', w'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Matrix.sum_apply, Fintype.sum_sigma, Matrix.kroneckerMap_apply]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
