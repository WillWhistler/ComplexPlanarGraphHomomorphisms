module

public import SymPlGH.Evaluation.Odd.Record.RealizedTwist
public import SymPlGH.Evaluation.Odd.Record.RecordChainRealize

/-!
# The slot twist of a realization is the realization of the conjugate (Lemmas 13.27 and 15.17)

Lemma 15.17 (the slot arrows act on the maps by conjugation with `α_g`), Lemma 15.17 (the transported `X^c` at the
position pairs of the extended reference), Lemma 13.27.

Along a column chain `K` from the reference of a slot resolution into the reference of the record, let a slot
permutation `g` of the record act on the regular coordinates as a unitary automorphism `A'` with `A' K = K A` for a
unitary automorphism `A` of the old reference. The slot twist by `g` of the realization of a map `f` commuting with the
left multiplications is the realization of the conjugate `A f Aᴴ` (`RecordDatum.otwist_recordWordRealizeAtL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

/-- **The slot twist of a realization is the realization of the conjugate** (Lemma 13.27): if the slot permutation
`gr` of the record acts on the regular coordinates as a unitary automorphism `A'` and `A' K = K A` for a unitary
automorphism `A` of the old reference, the slot twist by `gr` of the realization of a map `f` commuting with the left
multiplications is the realization of `A f Aᴴ`. -/
theorem otwist_recordWordRealizeAtL (gr : Rr.Perms) {A' : Matrix (Fin Rr.rdim) (Fin Rr.rdim) ℂ}
    (hα : ∀ i j, L.complexEmbedding (Rr.slotAction gr i j) = A' i j) (hB : A'ᴴ * A' = 1) (hB' : A' * A'ᴴ = 1)
    (hBm : A' * m' = m' * (A' ⊗ₖ A')) {A : Matrix (Fin k) (Fin k) ℂ} (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1)
    (hAm : A * F.compMulOf sort R.ι = F.compMulOf sort R.ι * (A ⊗ₖ A)) (hAK : A' * C.K = C.K * A)
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hfl : LeftLin (F.compMulOf sort R.ι) f) (hf : MatOverL L f)
    (hf' : MatOverL L (kronConj A f)) :
    otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf) =
      recordWordRealizeAtL laws C hm eu ev hK hu hf' := by
  have hX : (atUnit (Rr.regAlgebra laws) (otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf))).map
      L.complexEmbedding = recordWordRealizeMatAt C eu ev (kronConj A f) := by
    rw [atUnit_otwist]
    unfold slotTwist
    rw [Matrix.map_mul, Matrix.map_mul, atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf, kronOne_map,
      kronOne_map, ← Rr.adj_slotAction laws, laws.map_adj, slotAction_map_eq gr hα]
    have hind : kronConj A' (C.realizeMat f) = C.realizeMat (kronConj A f) := by
      unfold RefChain.realizeMat
      rw [indMat_kronConj R.specialDaggerFrobenius C.laws C.K C.mul C.unit hA hA' hAm hB hB' hBm hAK hfl]
    have hw1 := wordWire_left ev A'
    have hw2 := wordWire_adj_left eu A'ᴴ
    unfold recordWordRealizeMatAt
    rw [← hind]
    unfold kronConj
    rw [kronOne_adj]
    calc (A' ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim v) (WordIdx Rr.letterDim v) ℂ)) *
          (wordWire ev * C.realizeMat f * (wordWire eu)ᴴ) *
          (A'ᴴ ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ))
        = ((A' ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim v) (WordIdx Rr.letterDim v) ℂ)) * wordWire ev) *
            C.realizeMat f * ((wordWire eu)ᴴ *
              (A'ᴴ ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (wordWire ev * (A' ⊗ₖ (1 : Matrix Z Z ℂ))) * C.realizeMat f *
            ((A'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (wordWire eu)ᴴ) := by
          rw [hw1, hw2]
      _ = wordWire ev * ((A' ⊗ₖ (1 : Matrix Z Z ℂ)) * C.realizeMat f * (A'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (wordWire eu)ᴴ := by simp only [Matrix.mul_assoc]
  calc otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf)
      = leftExtend (Rr.regAlgebra laws)
          (atUnit (Rr.regAlgebra laws) (otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf))) := by
        rw [atUnit_otwist]
        rfl
    _ = _ := (recordWordRealizeAtL_eq laws C hm eu ev hK hu hf' _ hX).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
