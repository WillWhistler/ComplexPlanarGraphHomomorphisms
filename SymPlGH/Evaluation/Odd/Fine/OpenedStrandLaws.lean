module

public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Structure.OpenedFrobenius
public import SymPlGH.Evaluation.Frames.CompressedPassageProduct
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius

/-!
# The passage laws of the opened fine strand Lemma 15.17, Lemma 13.19

Lemma 15.17, Lemma 13.19 (the passage laws of the compressed passage).

* `coordinateCopy_specialDaggerFrobenius`: the coordinate product of a finite set with the vector of
  ones is a special dagger Frobenius algebra.
* `compPass_natK`, `compPass_unitK`: the compressed passage is natural for the coproduct and the
  unit of the reference, in the form of `opened_specialDaggerFrobenius`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Kronecker

section Coord

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The vector of ones. -/
def onesCol (Y : Type) : Matrix Y Unit ℂ := Matrix.of fun _ _ => 1

set_option linter.unusedSimpArgs false in
/-- **The coordinate product is special dagger Frobenius.** -/
theorem coordinateCopy_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix (coordinateCopy (C := Y))ᴴ (onesCol Y) 1 where
  leftUnit := by
    ext i j
    rw [coordinateCopy_adjoint_mul_apply]
    simp [insertLeftUnit, onesCol, kroneckerMap_apply, Matrix.one_apply]
  rightUnit := by
    ext i j
    rw [coordinateCopy_adjoint_mul_apply]
    simp [insertRightUnit, onesCol, kroneckerMap_apply, Matrix.one_apply]
  assoc := by
    ext i ⟨a, b, c⟩
    rw [coordinateCopy_adjoint_mul_apply, coordinateCopy_adjoint_mul_apply]
    simp only [multiplyFirstPair, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, id,
      Equiv.prodAssoc_symm_apply, conjTranspose_apply, coordinateCopy]
    simp only [Prod.mk.injEq]
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;> (try subst_vars) <;>
      simp_all [eq_comm]
  special := by
    rw [conjTranspose_conjTranspose]
    exact coordinateCopy_isometry
  frobenius := by
    rw [conjTranspose_conjTranspose, coordinateCopy_mul_adjoint]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [pairProjection, diagonal_apply, Matrix.mul_apply, multiplyFirstPair, submatrix_apply,
      kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply, conjTranspose_apply,
      coordinateCopy, Fintype.sum_prod_type, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h1 : a = b <;> by_cases h2 : c = d <;> by_cases h3 : a = c <;> by_cases h4 : b = c <;>
      (try subst_vars) <;> simp_all [eq_comm]

end Coord

section RowUnit

/-- The row sums of the blocks of a passage are the identity. -/
def RowUnit {Y U : Type} [DecidableEq Y] [Fintype U] (P : Matrix (Y × U) (U × Y) ℂ) : Prop :=
  ∀ a, ∑ x, passageBlock P a x = 1

/-- The Kronecker product distributes over finite sums in the first factor. -/
theorem sum_kron_left {ι a b c d : Type} [Fintype ι] (f : ι → Matrix a b ℂ) (B : Matrix c d ℂ) :
    (∑ i, f i) ⊗ₖ B = ∑ i, f i ⊗ₖ B := by
  ext ⟨x, y⟩ ⟨z, w⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The Kronecker product distributes over finite sums in the right factor. -/
theorem sum_kron_right {ι a b c d : Type} [Fintype ι] (A : Matrix a b ℂ) (f : ι → Matrix c d ℂ) :
    A ⊗ₖ (∑ i, f i) = ∑ i, A ⊗ₖ f i := by
  ext ⟨x, y⟩ ⟨z, w⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The successive carrier passage of two passages with unit rows has unit rows. -/
theorem rowUnit_successiveCarrierPassage {X Y D : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
    (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ) (hA : RowUnit A)
    (hB : RowUnit B) : RowUnit (successiveCarrierPassage A B) := by
  unfold RowUnit at *
  intro a
  simp only [passageBlock_successiveCarrierPassage]
  rw [Finset.sum_comm]
  simp only [← sum_kron_left, hA, ← sum_kron_right, hB, one_kronecker_one]

set_option linter.unusedSimpArgs false in
/-- The blocks of a passage restricted between charts are the compressed blocks. -/
theorem passageBlock_restrict {G H U : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] [Fintype U] [DecidableEq U] (J : Matrix H G ℂ) (V : Matrix (H × U) (U × H) ℂ)
    (a x : U) : passageBlock (restrictBetweenCurrentCharts J J V) a x = Jᴴ * passageBlock V a x * J := by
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

/-- Restricting a passage with unit rows along an isometry `J` gives a passage with unit rows. -/
theorem rowUnit_restrict {G H U : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] [Fintype U] [DecidableEq U] (J : Matrix H G ℂ) (iso : Jᴴ * J = 1)
    (V : Matrix (H × U) (U × H) ℂ) (hV : RowUnit V) :
    RowUnit (restrictBetweenCurrentCharts J J V) := by
  intro a
  simp only [passageBlock_restrict]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hV a, Matrix.mul_one, iso]

/-- The row sums of the blocks of the adjoint of a passage through a carrier, in entries. -/
def CarrierRowUnit {X C : Type} [Fintype X] [DecidableEq C] (P : Matrix (X × C) (C × X) ℂ) : Prop :=
  ∀ u w a, ∑ x, passageBlock P w u x a = if u = w then 1 else 0

/-- The adjoint of a passage has unit rows exactly when the passage has the carrier row-unit
    property. -/
theorem rowUnit_adjoint_iff {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    (P : Matrix (X × C) (C × X) ℂ) : RowUnit Pᴴ ↔ CarrierRowUnit P := by
  constructor
  · intro h u w a
    have e := congrFun (congrFun (h a) u) w
    simp only [Matrix.sum_apply, passageBlock, conjTranspose_apply, Matrix.one_apply] at e
    have e' := congrArg star e
    simp only [star_sum, star_star] at e'
    show ∑ x, P (x, w) (u, a) = _
    rw [e']
    split_ifs <;> simp
  · intro h a
    ext u w
    simp only [Matrix.sum_apply, passageBlock, conjTranspose_apply, Matrix.one_apply]
    rw [← star_sum]
    have := h u w a
    simp only [passageBlock] at this
    rw [this]
    split_ifs <;> simp

open SymPlGH.Evaluation.Odd.Opened in
/-- **The cable of passages with carrier row sums has them.** -/
theorem carrierRowUnit_cablePass {X : Type} [Fintype X] [DecidableEq X] :
    ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
      (P : ∀ i, Matrix (X × C i) (C i × X) ℂ), (∀ i, CarrierRowUnit (P i)) →
      CarrierRowUnit (cablePass P)
  | 0, C, _, _, P, _ => by
    intro u w a
    have one : ∀ a c : ∀ i : Fin 0, C i, cableBlocks P a c = 1 := fun _ _ => by simp [cableBlocks]
    have uw : u = w := funext fun i => Fin.elim0 i
    simp only [passageBlock_cablePass, one, Matrix.one_apply, uw, ite_true]
    simp
  | k + 1, C, _, _, P, hP => by
    intro u w a
    have ih := carrierRowUnit_cablePass (fun i => P i.succ) (fun i => hP i.succ)
    simp only [passageBlock_cablePass, cableBlocks_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have h0 : ∀ m, ∑ x, passageBlock (P 0) (w 0) (u 0) x m = if u 0 = w 0 then 1 else 0 :=
      fun m => hP 0 (u 0) (w 0) m
    simp only [h0]
    have ih' := ih (fun i => u i.succ) (fun i => w i.succ) a
    simp only [passageBlock_cablePass] at ih'
    have split : (u = w) ↔ (u 0 = w 0 ∧ (fun i : Fin k => u i.succ) = fun i : Fin k => w i.succ) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun h1 j
    by_cases e0 : u 0 = w 0
    · simp only [e0, ite_true, one_mul]
      rw [ih']
      by_cases e1 : (fun i : Fin k => u i.succ) = fun i : Fin k => w i.succ
      · rw [ite_eq_left e1, ite_eq_left (split.mpr ⟨e0, e1⟩)]
      · rw [ite_eq_right e1, ite_eq_right (fun h => e1 (split.mp h).2)]
    · simp only [e0, ite_false, zero_mul, Finset.sum_const_zero]
      rw [ite_eq_right (fun h => e0 (split.mp h).1)]

end RowUnit

section Laws

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- A triple finite sum may be reversed. -/
theorem sum_three_rev {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

set_option linter.unusedSimpArgs false in
/-- The product law of the compressed passage as a naturality square. -/
theorem compPass_productNatural :
    MatrixPassNatural (successiveCablePassage (F.compPass P sort R.ι) (F.compPass P sort R.ι))
      (F.compPass P sort R.ι) (F.compMulOf sort R.ι) := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨⟨x, z⟩, y⟩
  have h := F.compPass_mul P sort R.ι R.iso (R.comm P) R.mulIn y' v x y z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one,
    mul_zero]
  rw [h]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_eq_single y']
  · simp only [↓reduceIte]
    rw [sum_three_rev]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.symm hb
  · intro hh; exact absurd (Finset.mem_univ y') hh

/-- **The compressed passage is natural for the coproduct of the reference.** -/
theorem compPass_natK :
    MatrixPassNatural (F.compPass P sort R.ι)
      (successiveCablePassage (F.compPass P sort R.ι) (F.compPass P sort R.ι))
      (F.compMulOf sort R.ι)ᴴ := by
  have u := F.compPass_unitary P sort R.ι R.iso (R.comm P)
  have hc := successiveCablePassage_unitary _ _ u.1 u.2 u.1 u.2
  exact (compPass_productNatural R P).adjoint hc.2 u.1

set_option linter.unusedSimpArgs false in
/-- **The compressed passage passes the unit of the reference.** -/
theorem compPass_unitK : MatrixPassNatural unitCarrierPassage (F.compPass P sort R.ι) R.unitCol := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨u, y⟩
  have h := F.compPass_unit P sort R.ι R.iso (R.comm P) y' v y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage,
    submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique,
    CodeFamily.SlotResolution.unitCol, of_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The adjoint of the compressed passage has unit row sums** when every code passage through the
carrier has carrier row sums. -/
theorem compPass_rowUnit (hP : ∀ t, CarrierRowUnit (P.pass t)) :
    RowUnit (F.compPass P sort R.ι)ᴴ := by
  have cable : RowUnit (F.framePassage P sort)ᴴ :=
    (rowUnit_adjoint_iff _).mpr (carrierRowUnit_cablePass _ fun i => hP (sort i))
  have eq : (F.compPass P sort R.ι)ᴴ =
      restrictBetweenCurrentCharts R.ι R.ι (F.framePassage P sort)ᴴ := by
    unfold CodeFamily.compPass restrictBetweenCurrentCharts
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_conjTranspose]
  rw [eq]
  exact rowUnit_restrict R.ι R.iso _ cable

set_option linter.unusedSimpArgs false in
/-- **The compressed passage passes the unit of the carrier.** -/
theorem compPass_unitA (hP : ∀ t, CarrierRowUnit (P.pass t)) :
    MatrixPassNatural unitCarrierPassage (F.compPass P sort R.ι)ᴴ (onesCol Y) := by
  have h := compPass_rowUnit R P hP
  unfold MatrixPassNatural
  ext ⟨t, a⟩ ⟨u, t'⟩
  have e := congrFun (congrFun (h a) t) t'
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage,
    submatrix_apply, onesCol, of_apply, mul_one, one_mul, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique]
  rw [e]

end Laws

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The strand passages have unit rows. -/
theorem strandPass_rowUnit (p c : Bool) : RowUnit (d.strandPass p c) := by
  set E := d.F.exchange p c
  have rowX : RowUnit E.exchange := by
    intro k
    ext y z
    have h := E.units.first y k z
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
    rw [h]
  have eq : d.strandPass p c = restrictBetweenCurrentCharts (d.B c) (d.B c)
      (successiveCarrierPassage (d.exch p c) (d.exch p c)) := by
    unfold strandPass
    rw [mixedProbePassage_eq_carrierPassage E]
  rw [eq]
  exact rowUnit_restrict (d.B c) (d.B_isometry c) _ (rowUnit_successiveCarrierPassage _ _ rowX rowX)

/-- The carrier passages of the strands have unit rows. -/
theorem strandCarrier_rowUnit (p t : Bool) : CarrierRowUnit ((d.strandCarrier p).pass t) := by
  apply (rowUnit_adjoint_iff (d.pass t p)).mp
  show RowUnit (d.strandPass p t)ᴴᴴ
  rw [conjTranspose_conjTranspose]
  exact d.strandPass_rowUnit p t

/-- **Lemma 15.17 for an opened fine strand**: on a slot resolution of the fine code family, the
opening `K ⊗ D_p` of a fine strand, with the product `(m ⊗ μ)(I ⊗ cᴴ ⊗ I)` through the compressed
passage, is a special dagger Frobenius algebra. -/
theorem openedStrand_specialDaggerFrobenius {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
    (R : d.codeFamily.SlotResolution sort k) (p : Bool) :
    SpecialDaggerFrobeniusMatrix
      (Structure.openedMul (d.codeFamily.compMulOf sort R.ι)
        (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ
        (coordinateCopy (C := FineProbeLabel S T p))ᴴ)
      (columnTensor R.unitCol (onesCol (FineProbeLabel S T p))) 1 := by
  have u := d.codeFamily.compPass_unitary (d.strandCarrier p) sort R.ι R.iso (R.comm _)
  have natA := d.strandCarrier_copyNatural R p
  rw [← conjTranspose_conjTranspose (coordinateCopy (C := FineProbeLabel S T p))] at natA
  exact Structure.opened_specialDaggerFrobenius _ _ _ _ _ R.specialDaggerFrobenius
    coordinateCopy_specialDaggerFrobenius u.1 u.2 (compPass_natK R _) natA (compPass_unitK R _)
    (compPass_unitA R _ (d.strandCarrier_rowUnit p))

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
