module

public import SymPlGH.Evaluation.Odd.Fine.CodeCross
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.MixedProbeCablePoint
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# The code passages through a fine strand are natural for the COPY of the strand (Lemma 15.16)

Lemma 15.16 (the restrictions `γ_Y: K ⊗ Y → Y ⊗ K` of the code passages are unitary and
natural for the COPY of `Y`, since `R` is natural for the COPY of `D`; Lemma 13.9).

* `copyNatural_of_columnProduct`: a passage whose blocks multiply as a magic array along the
  columns (`P_(a x) P_(c x) = [a = c] P_(a x)`) is natural for the coordinate coproduct of the label
  it carries.
* `columnProduct_successiveCarrierPassage`: the column law passes to the passage of a label through
  two carriers in succession; `columnProduct_restrict`: and to its compression to a range commuting
  with the blocks.
* `FineCodeData.strandCopyNatural`: the passage `strandPass p c` of the strand `p` through the code
  of `c` (the adjoint of the code passage `pass c p`) is natural for the coordinate coproduct of the
  strand: the physical exchange of the strand through the strand `c` is a magic array (its COPY
  naturality, `checkerboardBlockProjections_of_copyNatural`), the cable through the pair of `c` keeps
  the column law, and so does the compression to the atoms of `c`, whose range the blocks preserve
  (`strand_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Kronecker

/-- The column law of the blocks of a passage. -/
def ColumnProduct {Y U : Type} [Fintype Y] [DecidableEq Y] [DecidableEq U]
    (P : Matrix (Y × U) (U × Y) ℂ) : Prop :=
  ∀ x a c, passageBlock P a x * passageBlock P c x = if a = c then passageBlock P a x else 0

/-- **A magic array carries the coordinate coproduct of its label.** -/
theorem copyNatural_of_columnProduct {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] (P : Matrix (Y × U) (U × Y) ℂ) (col : ColumnProduct P) :
    MatrixPassNatural P (successiveCablePassage P P) (coordinateCopy (C := U)) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨v₁, v₂⟩ u
  have lhs : (∑ w : U × U, coordinateCopy (C := U) w u •
      passageBlock (successiveCablePassage P P) (v₁, v₂) w) =
      passageBlock P v₁ u * passageBlock P v₂ u := by
    rw [Finset.sum_eq_single (u, u)]
    · simp [coordinateCopy, passageBlock_successiveCablePassage]
    · intro w _ hw
      have : coordinateCopy (C := U) w u = 0 := by
        simp only [coordinateCopy]
        rcases w with ⟨a, b⟩
        by_cases ha : a = u <;> by_cases hb : b = u <;> simp_all
      simp [this]
    · simp
  have rhs : (∑ w : U, coordinateCopy (C := U) (v₁, v₂) w • passageBlock P w u) =
      if v₁ = v₂ then passageBlock P v₁ u else 0 := by
    by_cases h : v₁ = v₂
    · subst h
      rw [Finset.sum_eq_single v₁]
      · simp [coordinateCopy]
      · intro w _ hw; simp [coordinateCopy, Ne.symm hw]
      · simp
    · simp only [coordinateCopy, h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases e : (v₁, v₂) = (x, x)
      · exact absurd ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm) h
      · simp [e]
  rw [lhs, rhs, col]

/-- **The column law passes to a passage through two carriers in succession.** -/
theorem columnProduct_successiveCarrierPassage {X Y D : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
    (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ) (colA : ColumnProduct A)
    (colB : ColumnProduct B) : ColumnProduct (successiveCarrierPassage A B) := by
  intro x a c
  simp only [passageBlock_successiveCarrierPassage]
  have inner (h : D) : ∑ h', (passageBlock A h x * passageBlock A h' x) ⊗ₖ
      (passageBlock B a h * passageBlock B c h') =
      passageBlock A h x ⊗ₖ (passageBlock B a h * passageBlock B c h) := by
    rw [Finset.sum_eq_single h]
    · rw [colA x h h, ite_eq_left rfl]
    · intro h' _ hh'
      rw [colA x h h', ite_eq_right (Ne.symm hh'), zero_kronecker]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  rw [Finset.sum_mul_sum]
  calc ∑ i, ∑ j, (passageBlock A i x ⊗ₖ passageBlock B a i) * (passageBlock A j x ⊗ₖ passageBlock B c j)
      = ∑ i, ∑ j, (passageBlock A i x * passageBlock A j x) ⊗ₖ
          (passageBlock B a i * passageBlock B c j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_kronecker_mul _ _ _ _).symm
    _ = ∑ i, passageBlock A i x ⊗ₖ (passageBlock B a i * passageBlock B c i) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = ∑ i, passageBlock A i x ⊗ₖ (if a = c then passageBlock B a i else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [colB i a c]
    _ = _ := by
        by_cases hac : a = c
        · simp [hac]
        · simp [hac]

set_option linter.unusedSimpArgs false in
/-- **The column law passes to a compression to a range preserved by the blocks.** -/
theorem columnProduct_restrict {G H U : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] [Fintype U] [DecidableEq U] (J : Matrix H G ℂ) (iso : Jᴴ * J = 1)
    (V : Matrix (H × U) (U × H) ℂ) (col : ColumnProduct V)
    (keep : ∀ a x, passageBlock V a x * (J * Jᴴ) = (J * Jᴴ) * passageBlock V a x) :
    ColumnProduct (restrictBetweenCurrentCharts J J V) := by
  have block (a x : U) : passageBlock (restrictBetweenCurrentCharts J J V) a x =
      Jᴴ * passageBlock V a x * J := by
    ext i j
    simp only [restrictBetweenCurrentCharts, passageBlock, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, conjTranspose_apply, Matrix.of_apply]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, apply_ite (starRingEnd ℂ), map_zero, Finset.sum_mul, Finset.mul_sum]
    have inner (h : H) : (∑ u, ∑ u', ∑ h', if u' = x then star (if u = a then J h i else 0) *
        (V (h, u) (u', h') * (1 * J h' j)) else 0) =
        ∑ h', star (J h i) * V (h, a) (x, h') * J h' j := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single x]
        · simp only [ite_true]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · intro u' _ hu'; simp [hu']
        · intro hh; exact absurd (Finset.mem_univ x) hh
      · intro u _ hu; simp [hu]
      · intro hh; exact absurd (Finset.mem_univ a) hh
    rw [Finset.sum_congr rfl fun h _ => inner h, Finset.sum_comm]
  intro x a c
  simp only [block]
  calc Jᴴ * passageBlock V a x * J * (Jᴴ * passageBlock V c x * J)
      = Jᴴ * (passageBlock V a x * (J * Jᴴ)) * passageBlock V c x * J := by
        simp only [Matrix.mul_assoc]
    _ = Jᴴ * (J * Jᴴ) * (passageBlock V a x * passageBlock V c x) * J := by
        rw [keep]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc Jᴴ J Jᴴ, iso, Matrix.one_mul, Matrix.mul_assoc Jᴴ (passageBlock V a x),
          col]
        by_cases hac : a = c <;> simp [hac, Matrix.mul_assoc]

/-- Blocks of a passage commute with a map that the passage carries on its carrier. -/
theorem block_comm_of_carried {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (P : Matrix (Y × U) (U × Y) ℂ) (M : Matrix Y Y ℂ)
    (h : P * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * P) (a x : U) :
    passageBlock P a x * M = M * passageBlock P a x := by
  ext y z
  have e := congrFun (congrFun h (y, a)) (x, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  simpa [passageBlock, Matrix.mul_apply] using e

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SymPlGH.TwoSorted.SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **Lemma 15.16 for the fine codes: the code passages are natural for the COPY of the strand.**
The passage `strandPass p c` of the strand `p` through the code of `c` (the adjoint of the code
passage `pass c p`) carries the coordinate coproduct of the strand. -/
theorem strandCopyNatural (p c : Bool) :
    MatrixPassNatural (d.strandPass p c) (successiveCablePassage (d.strandPass p c) (d.strandPass p c))
      (coordinateCopy (C := SymPlGH.TwoSorted.FineProbeLabel S T p)) := by
  refine copyNatural_of_columnProduct _ ?_
  set E := d.F.exchange p c
  have rowUnit : ∀ k, ∑ i, passageBlock E.exchange k i = 1 := by
    intro k
    ext y z
    have h := E.units.first y k z
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
    rw [h]
  have colX : ColumnProduct E.exchange :=
    (checkerboardBlockProjections_of_copyNatural E.exchange E.iso E.coiso E.copyLeft rowUnit).columnProduct
  have colS := columnProduct_successiveCarrierPassage E.exchange E.exchange colX colX
  have keep := block_comm_of_carried _ _ (d.strand_transport p c)
  have eq : d.strandPass p c = restrictBetweenCurrentCharts (d.B c) (d.B c)
      (successiveCarrierPassage (d.exch p c) (d.exch p c)) := by
    unfold strandPass
    rw [mixedProbePassage_eq_carrierPassage E]
  rw [eq]
  exact columnProduct_restrict (d.B c) (d.B_isometry c) _ colS keep

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
