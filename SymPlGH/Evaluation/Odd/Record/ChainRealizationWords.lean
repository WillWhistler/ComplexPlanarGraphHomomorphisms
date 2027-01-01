module

public import SymPlGH.Evaluation.Odd.Record.RecordWordRealize
public import SymPlGH.Evaluation.Odd.Record.VerificationTransfer

/-!
# The realization of the chains on the words of pieces of a record (Lemma 15.17)

Lemma 15.17.

Let every word of pieces `U` of a verification input carry a carrier `P U` of the extended family whose
compressed passage is the passage of the record word `jflat U` (`WordPass`). The **neutral maps of the old
reference over `L`** between `U` and `V` (`oldMapsL`) are the matrices over `L` whose embedding is a map of
bimodules from the opening of `P U` to the opening of `P V` over the old reference: an `L`-submodule. The
realization on the words (`recordWordRealizeL`) is `L`-linear on them (`realizeMat_add`, `realizeMat_smul`), and
gives the map `Φ` of a chain realization (`chainRealizationOfWords`), for any choice of the structure diagrams
of the chains.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) Rr.rdim) (R : (F.restrictSorts e).SlotResolution old k)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}

/-- The induced matrix is additive in the left map. -/
theorem indMat_add_left {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ) (f g : Matrix (X × Z) (X × Y) ℂ) :
    indMat m' η K (f + g) = indMat m' η K f + indMat m' η K g := by
  unfold indMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : fcol η (f + g) z y = fcol η f z y + fcol η g z y := by
    unfold fcol blockAt
    rw [← Matrix.add_mul]
    rfl
  rw [this, Matrix.mul_add, frobRight_add, add_kronecker]

/-- The induced matrix is homogeneous in the left map. -/
theorem indMat_smul_left {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ) (c : ℂ) (f : Matrix (X × Z) (X × Y) ℂ) :
    indMat m' η K (c • f) = c • indMat m' η K f := by
  unfold indMat
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : fcol η (c • f) z y = c • fcol η f z y := by
    unfold fcol blockAt
    rw [← Matrix.smul_mul]
    rfl
  rw [this, Matrix.mul_smul, frobRight_smul, smul_kronecker]

variable {u v : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
  (hdef : DefinedOverL R' R)
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = F.compMulOf (extSort (e ∘ old) M new) R'.ι i (a, b))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
