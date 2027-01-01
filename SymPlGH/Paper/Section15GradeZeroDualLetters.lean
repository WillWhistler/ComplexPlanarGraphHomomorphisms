module

public import SymPlGH.Paper.Section15GradeZeroSwapProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): a dual letter is turned into a letter, keeping the grades

The dual of a fine class has the coordinates of the class, and the passage of the numbering wire through a dual letter
is that through the letter (`letterPn_dual`). On the component of the fine opening the numbered parts of a dual letter
are those of the letter at the negative number (`letterTheta_dual_cut`), and a dual letter counts with the negative of
its number; so the numbered parts of total grade `γ` of a string are those of the string with every letter made a letter
of its side, read through the identity of the coordinates. Compressed to the component, the part of grade zero of a
string is that of the string without duals:

  `P_{X'} = P_X`, read through the identity of the coordinates, `X'` the string `X` with every dual letter replaced by
  the letter of its side.

* `unflag`, `unflagEquiv`: the string without duals and the identity of the coordinates.
* `carryAcross_reindex`, `liftTail_reindex`: reading the tail through an identification passes carrying and lifting.
* `unflag_numPartsOn`: the numbered parts, on the component.
* `sideZeroProj_unflag`, `gradeZeroProj_unflag`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Reindex

variable {K Z T T' : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  [Fintype T'] [DecidableEq T']

/-- **Carrying across a letter passes an identification of the tail.** -/
theorem carryAcross_reindex (Pn : Matrix (Z × K) (K × Z) ℂ) (e : T' ≃ T) (A : Matrix (K × T) (K × T) ℂ) :
    (carryAcross Pn A).submatrix (Equiv.prodCongr (Equiv.refl K) (Equiv.prodCongr (Equiv.refl Z) e))
        (Equiv.prodCongr (Equiv.refl K) (Equiv.prodCongr (Equiv.refl Z) e)) =
      carryAcross Pn (A.submatrix (Equiv.prodCongr (Equiv.refl K) e) (Equiv.prodCongr (Equiv.refl K) e)) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    carryAcross_apply]

/-- **A map of the numbered letter beside the tail passes an identification of the tail.** -/
theorem liftTail_reindex (e : T' ≃ T) (M : Matrix (K × Z) (K × Z) ℂ) :
    (liftTail M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ).submatrix
        (Equiv.prodCongr (Equiv.refl K) (Equiv.prodCongr (Equiv.refl Z) e))
        (Equiv.prodCongr (Equiv.refl K) (Equiv.prodCongr (Equiv.refl Z) e)) =
      (liftTail M : Matrix (K × (Z × T')) (K × (Z × T')) ℂ) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, liftY,
    Matrix.of_apply, Matrix.one_apply, e.injective.eq_iff]

/-- **The projection of the numbering wire passes an identification of the tail.** -/
theorem kron_one_reindex (e : T' ≃ T) (W : Matrix K K ℂ) (M : Matrix T T ℂ) :
    (W ⊗ₖ M).submatrix (Equiv.prodCongr (Equiv.refl K) e) (Equiv.prodCongr (Equiv.refl K) e) =
      W ⊗ₖ M.submatrix e e := by
  ext ⟨k₁, u⟩ ⟨k₂, u'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    kroneckerMap_apply]

end Reindex

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

/-- **The string without duals**: every dual letter replaced by the letter of its side. -/
def unflag (L : List FineLetter) : List FineLetter := L.map fun l => (l.1, false)

variable (d) in
/-- The identity of the coordinates of a string and of the string without duals. -/
def unflagEquiv : (L : List FineLetter) → stringWire d (unflag L) ≃ stringWire d L
  | [] => Equiv.refl _
  | l :: L => Equiv.prodCongr (Equiv.refl (fineWire d l.1)) (unflagEquiv L)

section Numbered

variable (c : FineCut d) (b : Bool)

/-- A map of the numbered string read on the string without duals. -/
abbrev unflagMap (L : List FineLetter) (M : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) :
    Matrix (Fin c.k × stringWire d (unflag L)) (Fin c.k × stringWire d (unflag L)) ℂ :=
  M.submatrix (Equiv.prodCongr (Equiv.refl (Fin c.k)) (unflagEquiv d L))
    (Equiv.prodCongr (Equiv.refl (Fin c.k)) (unflagEquiv d L))

theorem unflagMap_mul (L : List FineLetter) (M N : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) :
    unflagMap c L (M * N) = unflagMap c L M * unflagMap c L N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem unflagMap_cutPk (L : List FineLetter) : unflagMap c L (cutPk c L) = cutPk c (unflag L) := by
  unfold unflagMap
  rw [cutPk, kron_one_reindex, Matrix.submatrix_one_equiv]

/-- A map of the numbered string `l L` read on `l` followed by the tail without duals. -/
abbrev unflagMapC (l : FineLetter) (L : List FineLetter)
    (M : Matrix (Fin c.k × (fineWire d l.1 × stringWire d L)) (Fin c.k × (fineWire d l.1 × stringWire d L)) ℂ) :
    Matrix (Fin c.k × (fineWire d l.1 × stringWire d (unflag L)))
      (Fin c.k × (fineWire d l.1 × stringWire d (unflag L))) ℂ :=
  M.submatrix (Equiv.prodCongr (Equiv.refl (Fin c.k)) (Equiv.prodCongr (Equiv.refl (fineWire d l.1)) (unflagEquiv d L)))
    (Equiv.prodCongr (Equiv.refl (Fin c.k)) (Equiv.prodCongr (Equiv.refl (fineWire d l.1)) (unflagEquiv d L)))

theorem unflagMapC_mul (l : FineLetter) (L : List FineLetter)
    (M N : Matrix (Fin c.k × (fineWire d l.1 × stringWire d L)) (Fin c.k × (fineWire d l.1 × stringWire d L)) ℂ) :
    unflagMapC c l L (M * N) = unflagMapC c l L M * unflagMapC c l L N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem unflagMapC_sum (l : FineLetter) (L : List FineLetter) {ι : Type} (s : Finset ι)
    (M : ι → Matrix (Fin c.k × (fineWire d l.1 × stringWire d L)) (Fin c.k × (fineWire d l.1 × stringWire d L)) ℂ) :
    unflagMapC c l L (∑ i ∈ s, M i) = ∑ i ∈ s, unflagMapC c l L (M i) := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

theorem unflagMapC_cut (l : FineLetter) (L : List FineLetter) :
    unflagMapC c l L ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ)) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d (unflag L))
        (fineWire d l.1 × stringWire d (unflag L)) ℂ) := by
  unfold unflagMapC
  rw [kron_one_reindex, Matrix.submatrix_one_equiv]

/-- The numbered parts of `l L`, in the coordinates of two factors. -/
abbrev numPartsAt (l : FineLetter) (L : List FineLetter) (γ : CutNum c b) :
    Matrix (Fin c.k × (fineWire d l.1 × stringWire d L)) (Fin c.k × (fineWire d l.1 × stringWire d L)) ℂ :=
  numPartsOn c b (l :: L) γ

/-- The term of a letter cut by the projection of the component, when the carried map commutes with it. -/
theorem cut_carry_term (l : FineLetter) (L : List FineLetter)
    (M : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) (hM : cutPk c L * M = M * cutPk c L)
    (Θ : Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ)) *
        (carryAcross (letterPnOn c l) M * liftTail Θ) =
      carryAcross (letterPnOn c l) (cutPk c L * M) * liftTail (cutP₁ c l.1 * Θ) := by
  have hu := letterPnOn_unitary c l
  have hC : carryAcross (letterPnOn c l) (cutPk c L) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ) :=
    carry_cutPkOn c l L
  have hE : (liftTail (cutP₁ c l.1) : Matrix (Fin c.k × (fineWire d l.1 × stringWire d L))
      (Fin c.k × (fineWire d l.1 × stringWire d L)) ℂ) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ) := by
    rw [cutP₁, liftTail_kron, Matrix.one_kronecker_one]
  have hEE : cutPk c L * M = cutPk c L * M * cutPk c L := by
    rw [Matrix.mul_assoc, ← hM, ← Matrix.mul_assoc, cutPk_idem]
  calc ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ)) *
        (carryAcross (letterPnOn c l) M * liftTail Θ)
      = carryAcross (letterPnOn c l) (cutPk c L * M) * liftTail Θ := by
        rw [← hC, ← Matrix.mul_assoc, ← carryAcross_mul hu.2]
    _ = carryAcross (letterPnOn c l) (cutPk c L * M * cutPk c L) * liftTail Θ := by rw [← hEE]
    _ = carryAcross (letterPnOn c l) (cutPk c L * M) * liftTail (cutP₁ c l.1 * Θ) := by
        rw [carryAcross_mul hu.2, hC, ← hE, Matrix.mul_assoc, liftTail_mul]

/-- **The numbered parts of the string without duals**, on the component: the numbered parts of total grade `γ` of a
string, read on the string without duals. -/
theorem unflag_numPartsOn : ∀ (L : List FineLetter) (γ : CutNum c b),
    cutPk c (unflag L) * numPartsOn c b (unflag L) γ = unflagMap c L (cutPk c L * numPartsOn c b L γ)
  | [], γ => by
    ext ⟨k₁, u⟩ ⟨k₂, u'⟩
    rfl
  | (b', du) :: L, γ => by
    have ih := unflag_numPartsOn L
    have hNE : ∀ (L' : List FineLetter) (g : CutNum c b), cutPk c L' * numPartsOn c b L' g =
        numPartsOn c b L' g * cutPk c L' := fun L' g => (numPartsOn_cutParts c b L').comm g
    have hPn : letterPnOn c (b', du) = letterPnOn c (b', false) := by
      cases du
      · rfl
      · exact letterPn_dual c b'
    have hmap : ∀ (M : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ),
        unflagMapC c (b', du) L (carryAcross (letterPnOn c (b', du)) M) =
          carryAcross (letterPnOn c (b', false)) (unflagMap c L M) := fun M => by
      rw [hPn]
      exact carryAcross_reindex _ (unflagEquiv d L) M
    have hlift : ∀ Θ : Matrix (Fin c.k × fineWire d b') (Fin c.k × fineWire d b') ℂ,
        unflagMapC c (b', du) L (liftTail Θ) = liftTail Θ := fun Θ => liftTail_reindex (unflagEquiv d L) Θ
    suffices key : ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b' × stringWire d (unflag L))
        (fineWire d b' × stringWire d (unflag L)) ℂ)) * numPartsAt c b (b', false) (unflag L) γ =
        unflagMapC c (b', du) L (((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b' × stringWire d L)
          (fineWire d b' × stringWire d L) ℂ)) * numPartsAt c b (b', du) L γ) from key
    by_cases hb : b' = b
    · subst hb
      have e1 : numPartsAt c b' (b', false) (unflag L) γ = ∑ h, carryAcross (letterPnOn c (b', false))
          (numPartsOn c b' (unflag L) (γ - h)) * liftTail (letterTheta c b' false h) :=
        numPartsOn_cons_side c b' false (unflag L) γ
      have e2 : numPartsAt c b' (b', du) L γ = ∑ h, carryAcross (letterPnOn c (b', du))
          (numPartsOn c b' L (if du then γ + h else γ - h)) * liftTail (letterTheta c b' du h) :=
        numPartsOn_cons_side c b' du L γ
      rw [e1, e2, Matrix.mul_sum, Matrix.mul_sum, unflagMapC_sum]
      have term : ∀ h, unflagMapC c (b', du) L (((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b' × stringWire d L)
          (fineWire d b' × stringWire d L) ℂ)) * (carryAcross (letterPnOn c (b', du))
          (numPartsOn c b' L (if du then γ + h else γ - h)) * liftTail (letterTheta c b' du h))) =
          carryAcross (letterPnOn c (b', false)) (cutPk c (unflag L) *
            numPartsOn c b' (unflag L) (if du then γ + h else γ - h)) *
            liftTail (cutP₁ c b' * letterTheta c b' false (if du then -h else h)) := fun h => by
        rw [cut_carry_term c (b', du) L _ (hNE L _), unflagMapC_mul, hmap, hlift, ← ih]
        cases du
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          rw [letterTheta_dual_cut c b' h]
      simp only [term]
      have term' : ∀ h, ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b' × stringWire d (unflag L))
          (fineWire d b' × stringWire d (unflag L)) ℂ)) * (carryAcross (letterPnOn c (b', false))
          (numPartsOn c b' (unflag L) (γ - h)) * liftTail (letterTheta c b' false h)) =
          carryAcross (letterPnOn c (b', false)) (cutPk c (unflag L) * numPartsOn c b' (unflag L) (γ - h)) *
            liftTail (cutP₁ c b' * letterTheta c b' false h) := fun h =>
        cut_carry_term c (b', false) (unflag L) _ (hNE (unflag L) _) _
      simp only [term']
      cases du
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · refine (Fintype.sum_equiv (Equiv.neg _) _ _ fun h => ?_).symm
        simp only [↓reduceIte, Equiv.neg_apply, neg_neg, sub_neg_eq_add]
    · have e1 : numPartsAt c b (b', false) (unflag L) γ =
          carryAcross (letterPnOn c (b', false)) (numPartsOn c b (unflag L) γ) :=
        numPartsOn_cons_other c b (b', false) hb (unflag L) γ
      have e2 : numPartsAt c b (b', du) L γ = carryAcross (letterPnOn c (b', du)) (numPartsOn c b L γ) :=
        numPartsOn_cons_other c b (b', du) hb L γ
      have hC : ∀ (l : FineLetter) (L' : List FineLetter), carryAcross (letterPnOn c l) (cutPk c L') =
          (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × stringWire d L') (fineWire d l.1 × stringWire d L') ℂ) :=
        fun l L' => carry_cutPkOn c l L'
      rw [e1, e2, ← hC (b', false) (unflag L), ← hC (b', du) L,
        ← carryAcross_mul (letterPnOn_unitary c (b', false)).2, ← carryAcross_mul (letterPnOn_unitary c (b', du)).2,
        hmap, ih γ]

end Numbered

/-- **A dual letter is turned into a letter, keeping the grades** (Lemma 15.44(iii)): the projection of each side of a
string is that of the string without duals, read through the identity of the coordinates. -/
theorem sideZeroProj_unflag (b : Bool) (L : List FineLetter) :
    sideZeroProj d b (unflag L) = (sideZeroProj d b L).submatrix (unflagEquiv d L) (unflagEquiv d L) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have h := unflag_numPartsOn c b L 0
  rw [pN, pN] at h
  refine kron_cancel c ?_
  rw [h]
  exact kron_one_reindex (unflagEquiv d L) _ _

/-- **The part of grade zero of the string without duals** is that of the string, read through the identity of the
coordinates. -/
theorem gradeZeroProj_unflag (L : List FineLetter) :
    gradeZeroProj d (unflag L) = (gradeZeroProj d L).submatrix (unflagEquiv d L) (unflagEquiv d L) := by
  unfold gradeZeroProj
  rw [sideZeroProj_unflag, sideZeroProj_unflag, Matrix.submatrix_mul_equiv]

end SymPlGH.Paper.Section15Steps
