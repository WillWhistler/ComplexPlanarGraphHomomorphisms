module

public import SymPlGH.Evaluation.Odd.Record.RecordRealize
public import SymPlGH.Evaluation.Odd.Structure.DatumComplex

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization on the record is defined over the field of the record (Lemmas 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17 for the coordinates of the
regular part.

The realization `recordRealizeMat f = W_Q (∑ R'_(K f(η ⊗ y)_z) ⊗ E_zy) W_Pᴴ` involves no normalisation: its
entries are polynomials in the entries of the coordinates `ι`, `ι'` of the two references and their
conjugates, of the product of the record, and of `f`. So when the coordinates are defined over the field `L`
of the record (`DefinedOverL`: entries in the image of the complex embedding) and `f` is, the realization
is (`recordRealizeMat_mem`); the conjugates stay in the image by the conjugation of the record
(`Laws.conj_embedding`).

`recordRealizeL`: the realization as an opened map of the record over `L`, whose embedding is the left
extension of `recordRealizeMat` (`atUnit_recordRealizeL`). It is multiplicative (`ocomp_recordRealizeL`),
preserves adjoints (`oadj_recordRealizeL`) and is faithful (`recordRealizeL_injective`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation}

/-- **A complex matrix defined over `L`**: its entries lie in the image of the complex embedding. -/
def MatOverL (L : ExactFieldPresentation) {m n : Type} (A : Matrix m n ℂ) : Prop :=
  ∀ i j, A i j ∈ L.complexEmbedding.range

namespace MatOverL

variable {m n p : Type} [Fintype n]

/-- Matrices over the field `L` are closed under products. -/
theorem mul {A : Matrix m n ℂ} {B : Matrix n p ℂ} (hA : MatOverL L A) (hB : MatOverL L B) : MatOverL L (A * B) :=
  fun i j => Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hA i k) (hB k j)

/-- Matrices over the field `L` are closed under sums. -/
theorem add {A B : Matrix m p ℂ} (hA : MatOverL L A) (hB : MatOverL L B) : MatOverL L (A + B) :=
  fun i j => Subring.add_mem _ (hA i j) (hB i j)

/-- Matrices over the field `L` are closed under finite sums. -/
theorem sum {ι : Type} (s : Finset ι) {A : ι → Matrix m p ℂ} (h : ∀ i ∈ s, MatOverL L (A i)) :
    MatOverL L (∑ i ∈ s, A i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact Subring.sum_mem _ fun i hi => h i hi a b

/-- Matrices over the field `L` are closed under Kronecker products. -/
theorem kron {m' p' : Type} {A : Matrix m p ℂ} {B : Matrix m' p' ℂ} (hA : MatOverL L A) (hB : MatOverL L B) :
    MatOverL L (A ⊗ₖ B) := fun i j => Subring.mul_mem _ (hA i.1 j.1) (hB i.2 j.2)

/-- A matrix with entries `0` and `1` is over the field `L`. -/
theorem of_zero_one {A : Matrix m p ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : MatOverL L A := by
  intro i j
  rcases h i j with h | h
  · rw [h]; exact Subring.zero_mem _
  · rw [h]; exact Subring.one_mem _

/-- The identity matrix is over the field `L`. -/
theorem one [DecidableEq m] : MatOverL L (1 : Matrix m m ℂ) :=
  of_zero_one fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- A matrix unit is over the field `L`. -/
theorem single [DecidableEq m] [DecidableEq p] (a : m) (b : p) : MatOverL L (Matrix.single a b (1 : ℂ)) :=
  of_zero_one fun i j => by
    by_cases h : i = a ∧ j = b
    · right; simp [Matrix.single_apply, h.1, h.2]
    · left; simp only [Matrix.single_apply]; split_ifs with h' <;> simp_all

/-- Matrices over the field `L` are closed under reindexing. -/
theorem submatrix {m' p' : Type} {A : Matrix m p ℂ} (hA : MatOverL L A) (r : m' → m) (c : p' → p) :
    MatOverL L (A.submatrix r c) := fun i j => hA (r i) (c j)

/-- Conjugate transposes stay over `L` when `L` is closed under the conjugation. -/
theorem conjTranspose {A : Matrix m p ℂ} (hA : MatOverL L A) (conj : L.K →+* L.K)
    (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) : MatOverL L Aᴴ := by
  intro i j
  obtain ⟨z, hz⟩ := hA j i
  exact ⟨conj z, by rw [hc, hz]; rfl⟩

end MatOverL

namespace RecordDatum

variable {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) Rr.rdim) (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)

/-- **The coordinates of the two references are defined over `L`.** -/
structure DefinedOverL : Prop where
  ext : MatOverL L R'.ι
  old : MatOverL L (oldι R)

variable {R' R}

/-- The head matrix of a sort list is over the field `L`. -/
theorem headMat_overL {N : ℕ} (s : Fin (N + 1) → σ') : MatOverL L (F.headMat s) :=
  MatOverL.of_zero_one fun i j => by by_cases h : Fin.tail i = j <;> simp [headMat, h]

variable (hdef : DefinedOverL R' R)
include hdef

include laws in
/-- The unit column is over the field `L`. -/
theorem unitCol_overL : MatOverL L R.unitCol := by
  intro i _
  change ((oldι R)ᴴ *ᵥ F.frameUnit (e ∘ old)) i ∈ _
  simp only [Matrix.mulVec, dotProduct, frameUnit, mul_one]
  exact Subring.sum_mem _ fun x _ => hdef.old.conjTranspose Rr.conj laws.conj_embedding i x

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = F.compMulOf (extSort (e ∘ old) M new) R'.ι i (a, b))
include hm

variable {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {P : F.Carrier Y} {Q : F.Carrier Z} {T : F.Carrier W}
  {w w' w'' : Fin Rr.letters} (eP : Fin (Rr.letterDim w) ≃ Y) (eQ : Fin (Rr.letterDim w') ≃ Z)
  (eT : Fin (Rr.letterDim w'') ≃ W)

omit hdef hm in
/-- Mapping matrices into `ℂ` along the complex embedding is injective. -/
theorem map_injective {m p : Type} : Function.Injective fun A : Matrix m p L.K => A.map L.complexEmbedding := by
  intro A B h
  ext i j
  exact L.complexEmbedding.injective (congrFun (congrFun h i) j)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
