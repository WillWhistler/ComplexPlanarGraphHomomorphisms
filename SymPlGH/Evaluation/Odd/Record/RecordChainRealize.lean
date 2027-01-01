module

public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Record.RecordWordRealize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization on the opened words of a record datum along a column chain (Lemmas 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17 (the opening of a carrier, its passage the cable of the letters).

Let the reference of the record datum `Rr` be the target of a column chain `C` from the reference of a slot resolution
(`Fine.RefChain`): the product and the unit of `Rr` are those of the target (`hm`, `hη`). Let the passage of a record
word `u` be a passage `c` through the target reference in coordinates `eu : WordIdx u ≃ Y` (`WordPassAt`). Then the
record's right action on the opened word is the opened right action through `c`, reindexed
(`openedRight_word_eq_at`). A map of openings over the reference of the slot resolution, commuting with its left
multiplications and natural for the passages through the target (`Fine.RefChain.Natural`), is realized on the opened
words as the induced map conjugated by the word wires (`recordWordRealizeAt`), a map of bimodules over the reference
of the record; realization is multiplicative, unital, preserves adjoints and is faithful.

Over the field of the record: when the column map and the unit column of the chain are over `L`, the realization of a
map over `L` is over `L` (`recordWordRealizeMatAt_overL`), its entries being polynomials in those of the chain, the
product of the record and the map; as an opened map of the record (`recordWordRealizeAtL`) it is multiplicative
(`ocomp_recordWordRealizeAtL`), preserves adjoints (`oadj_recordWordRealizeAtL`) and is faithful
(`recordWordRealizeAtL_injective`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {u v w : List (Fin Rr.letters)}

/-- **The passage of a record word is a passage through the target reference**, in the coordinates `eu`. -/
def WordPassAt (c : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ) (u : List (Fin Rr.letters))
    (eu : WordIdx Rr.letterDim u ≃ Y) : Prop :=
  (Rr.wordPassC laws u).c = c.submatrix (Equiv.prodCongr eu (Equiv.refl _)) (wordOpenEquiv eu)

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (hη : ∀ i, η' i () = Rr.unitVecC i)

include hm hη in
/-- **The record right action on the opened word is the opened right action through the target passage.** -/
theorem openedRight_word_eq_at {c : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ} (eu : WordIdx Rr.letterDim u ≃ Y)
    (hc : WordPassAt laws c u eu) (a : Matrix Rr.Reg Rr.Reg ℂ) :
    Rr.openedRight laws u a = (Fine.openedRight m' η' c a).submatrix (wordOpenEquiv eu) (wordOpenEquiv eu) := by
  have hz : (Matrix.of fun k (_ : Unit) => (a *ᵥ Rr.unitVecC) k) = a * η' := by
    ext k u
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hη]
  have hcinv : (Rr.wordPassC laws u).cinv = ((Rr.wordPassC laws u).c)ᴴ := by
    change (wordPassage (Rr.refPassage laws) u).cinv.map L.complexEmbedding =
      ((wordPassage (Rr.refPassage laws) u).c.map L.complexEmbedding)ᴴ
    rw [Rr.unitary_word laws u, laws.map_adj]
  change (Rr.wordPassC laws u).cinv * ((1 : Matrix _ _ ℂ) ⊗ₖ rightMulR (Rr.regC laws) (a *ᵥ Rr.unitVecC)) *
    (Rr.wordPassC laws u).c = _
  rw [hcinv, hc, rightMulR_regC_eq laws hm, hz, one_kron_word eu, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

include hm hη in
/-- The word wire intertwines the opened right actions of the record and of the chain. -/
theorem wordWire_right_at {c : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ} (eu : WordIdx Rr.letterDim u ≃ Y)
    (hc : WordPassAt laws c u eu) (a : Matrix Rr.Reg Rr.Reg ℂ) :
    (wordWire eu)ᴴ * Rr.openedRight laws u a = Fine.openedRight m' η' c a * (wordWire eu)ᴴ := by
  rw [openedRight_word_eq_at laws hm hη eu hc, submatrix_eq_wordWire, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    wordWire_iso, Matrix.one_mul]

variable (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) (ew : WordIdx Rr.letterDim w ≃ W)

/-- **The realization on the opened words along the chain**: the induced map conjugated by the word wires. -/
def recordWordRealizeMatAt (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) ℂ :=
  wordWire ev * C.realizeMat f * (wordWire eu)ᴴ

variable {cY : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ} {cZ : Matrix (Z × Fin Rr.rdim) (Fin Rr.rdim × Z) ℂ}
  {cW : Matrix (W × Fin Rr.rdim) (Fin Rr.rdim × W) ℂ}

include hm hη in
/-- **The realization on the opened words along the chain** of a map natural for the passages through the target: a
map of bimodules over the reference of the record. -/
def recordWordRealizeAt {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (h : C.Natural cY cZ f) (hcY : WordPassAt laws cY u eu)
    (hcZ : WordPassAt laws cZ v ev) :
    Rr.openedObj laws u ⟶ Rr.openedObj laws v where
  mat := recordWordRealizeMatAt C eu ev f
  left_comm a := by
    have ha := refAlgebra_le laws C.laws hm a.2
    have hL := IntertwinesRightProduct.eq_leftAction C.laws.leftUnit (Matrix.mul_one _) ha
    change recordWordRealizeMatAt C eu ev f *
        ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ)) =
      ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim v) (WordIdx Rr.letterDim v) ℂ)) *
        recordWordRealizeMatAt C eu ev f
    have hR : C.realizeMat f * ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix Z Z ℂ)) * C.realizeMat f := by
      rw [hL]; exact C.leftLin_realizeMat f _
    unfold recordWordRealizeMatAt
    calc wordWire ev * C.realizeMat f * (wordWire eu)ᴴ *
          ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ))
        = wordWire ev * (C.realizeMat f * ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (wordWire eu)ᴴ := by
          rw [Matrix.mul_assoc _ (wordWire eu)ᴴ, wordWire_adj_left eu]; simp only [Matrix.mul_assoc]
      _ = (wordWire ev * ((a : Matrix Rr.Reg Rr.Reg ℂ) ⊗ₖ (1 : Matrix Z Z ℂ))) * C.realizeMat f *
            (wordWire eu)ᴴ := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [wordWire_left ev]; simp only [Matrix.mul_assoc]
  right_comm b := by
    have hb := refAlgebra_le laws C.laws hm (unop b).2
    change recordWordRealizeMatAt C eu ev f *
        Rr.openedRight laws u ((unop b : Rr.refAlgebra laws) : Matrix Rr.Reg Rr.Reg ℂ) =
      Rr.openedRight laws v ((unop b : Rr.refAlgebra laws) : Matrix Rr.Reg Rr.Reg ℂ) * recordWordRealizeMatAt C eu ev f
    have hn := h ⟨_, hb⟩
    have hq : wordWire ev * Fine.openedRight m' η' cZ ((unop b : Rr.refAlgebra laws) : Matrix Rr.Reg Rr.Reg ℂ) =
        Rr.openedRight laws v ((unop b : Rr.refAlgebra laws) : Matrix Rr.Reg Rr.Reg ℂ) * wordWire ev := by
      rw [openedRight_word_eq_at laws hm hη ev hcZ, submatrix_eq_wordWire, Matrix.mul_assoc, Matrix.mul_assoc,
        wordWire_iso, Matrix.mul_one]
    unfold recordWordRealizeMatAt
    rw [Matrix.mul_assoc, wordWire_right_at laws hm hη eu hcY, ← Matrix.mul_assoc, Matrix.mul_assoc (wordWire ev)]
    change wordWire ev * (C.realizeMat f * Fine.openedRight m' η' cY
      ((⟨_, hb⟩ : regularAlg m' C.laws) : Matrix (Fin Rr.rdim) (Fin Rr.rdim) ℂ)) * (wordWire eu)ᴴ = _
    rw [hn]
    change wordWire ev * (Fine.openedRight m' η' cZ ((unop b : Rr.refAlgebra laws) : Matrix Rr.Reg Rr.Reg ℂ) *
        C.realizeMat f) * (wordWire eu)ᴴ = _
    rw [← Matrix.mul_assoc, hq]
    simp only [Matrix.mul_assoc]

/-- The word realisation matrix is multiplicative. -/
theorem recordWordRealizeMatAt_mul {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} {g : Matrix (Fin k × W) (Fin k × Z) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) (hg : LeftLin (F.compMulOf sort R.ι) g) :
    recordWordRealizeMatAt C eu ew (g * f) = recordWordRealizeMatAt C ev ew g * recordWordRealizeMatAt C eu ev f := by
  unfold recordWordRealizeMatAt
  rw [C.realizeMat_mul hf hg]
  calc wordWire ew * (C.realizeMat g * C.realizeMat f) * (wordWire eu)ᴴ
      = wordWire ew * C.realizeMat g * ((wordWire ev)ᴴ * wordWire ev) * C.realizeMat f * (wordWire eu)ᴴ := by
        rw [wordWire_iso]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The word realisation of the identity is the identity. -/
theorem recordWordRealizeMatAt_one : recordWordRealizeMatAt C eu eu (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) = 1 := by
  unfold recordWordRealizeMatAt
  rw [C.realizeMat_one, Matrix.mul_one, wordWire_coiso]

/-- The word realisation commutes with conjugate transposition. -/
theorem recordWordRealizeMatAt_conjTranspose {f : Matrix (Fin k × Z) (Fin k × Y) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) :
    recordWordRealizeMatAt C ev eu fᴴ = (recordWordRealizeMatAt C eu ev f)ᴴ := by
  unfold recordWordRealizeMatAt
  rw [C.realizeMat_conjTranspose hf, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The word realisation is injective. -/
theorem recordWordRealizeMatAt_injective {f g : Matrix (Fin k × Z) (Fin k × Y) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) (hg : LeftLin (F.compMulOf sort R.ι) g)
    (h : recordWordRealizeMatAt C eu ev f = recordWordRealizeMatAt C eu ev g) : f = g := by
  apply C.realizeMat_injective hf hg
  have conj : ∀ X : Matrix (Fin Rr.rdim × Z) (Fin Rr.rdim × Y) ℂ,
      (wordWire ev)ᴴ * (wordWire ev * X * (wordWire eu)ᴴ) * wordWire eu = X := by
    intro X
    rw [← Matrix.mul_assoc (wordWire ev)ᴴ, ← Matrix.mul_assoc (wordWire ev)ᴴ, wordWire_iso, Matrix.one_mul,
      Matrix.mul_assoc, wordWire_iso, Matrix.mul_one]
  have h' := congrArg (fun X => (wordWire ev)ᴴ * X * wordWire eu) h
  simp only [recordWordRealizeMatAt] at h'
  rwa [conj, conj] at h'

/-! ### Over the field of the record -/

include hm in
/-- The Frobenius right multiplication by a column over `L` is over `L`. -/
theorem frobRight_overL_at {b : Matrix (Fin Rr.rdim) Unit ℂ} (hb : MatOverL L b) : MatOverL L (frobRight m' b) := by
  intro i j
  simp only [frobRight, Matrix.of_apply]
  refine Subring.sum_mem _ fun t _ => Subring.mul_mem _ ?_ (hb t ())
  rw [← hm]
  exact ⟨_, rfl⟩

variable (hK : MatOverL L C.K) (hu : MatOverL L R.unitCol)

include hm hK hu in
/-- **The realization along a chain over `L` is over `L`**: its entries are polynomials in those of `K`, the
unit column, the product of the record and the map. -/
theorem realizeMat_overL_at {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) :
    MatOverL L (C.realizeMat f) := by
  unfold RefChain.realizeMat indMat
  refine MatOverL.sum _ fun y _ => MatOverL.sum _ fun z _ => MatOverL.kron ?_ (MatOverL.single _ _)
  exact frobRight_overL_at hm (hK.mul (MatOverL.mul (fun i j => hf (i, z) (j, y)) hu))

include laws hm hK hu in
/-- The word realisation of a matrix over `L` is over `L`. -/
theorem recordWordRealizeMatAt_overL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) :
    MatOverL L (recordWordRealizeMatAt C eu ev f) :=
  ((wordWire_overL ev).mul (realizeMat_overL_at C hm hK hu hf)).mul
    ((wordWire_overL eu).conjTranspose Rr.conj laws.conj_embedding)

/-- **The realization on the opened words along the chain, over `L`**, as an opened map. -/
def recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) : Rr.OMap u v :=
  leftExtend (Rr.regAlgebra laws)
    (Matrix.of fun i j => (recordWordRealizeMatAt_overL laws C hm eu ev hK hu hf i j).choose)

/-- The complex image of the unit reading of the word realisation over `L` is the realisation
matrix. -/
theorem atUnit_recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) :
    (atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eu ev hK hu hf)).map L.complexEmbedding =
      recordWordRealizeMatAt C eu ev f := by
  rw [recordWordRealizeAtL, atUnit_leftExtend]
  ext i j
  exact (recordWordRealizeMatAt_overL laws C hm eu ev hK hu hf i j).choose_spec

/-- The word realisation over `L` is the left extension of its unit reading. -/
theorem recordWordRealizeAtL_eq {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f)
    (X : Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) L.K)
    (hX : X.map L.complexEmbedding = recordWordRealizeMatAt C eu ev f) :
    recordWordRealizeAtL laws C hm eu ev hK hu hf = leftExtend (Rr.regAlgebra laws) X := by
  rw [recordWordRealizeAtL]
  congr 1
  apply map_injective
  simp only
  rw [hX]
  ext i j
  exact (recordWordRealizeMatAt_overL laws C hm eu ev hK hu hf i j).choose_spec

/-- **The realization over `L` is multiplicative.** -/
theorem ocomp_recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} {g : Matrix (Fin k × W) (Fin k × Z) ℂ}
    (hfl : LeftLin (F.compMulOf sort R.ι) f) (hgl : LeftLin (F.compMulOf sort R.ι) g) (hf : MatOverL L f)
    (hg : MatOverL L g) (hgf : MatOverL L (g * f)) :
    ocomp laws (recordWordRealizeAtL laws C hm ev ew hK hu hg) (recordWordRealizeAtL laws C hm eu ev hK hu hf) =
      recordWordRealizeAtL laws C hm eu ew hK hu hgf := by
  conv_lhs => unfold ocomp
  rw [recordWordRealizeAtL, recordWordRealizeAtL, compNode_leftExtend_leftExtend]
  refine (recordWordRealizeAtL_eq laws C hm eu ew hK hu hgf _ ?_).symm
  rw [Matrix.map_mul, recordWordRealizeMatAt_mul C eu ev ew hfl hgl]
  congr 1
  · ext i j
    exact (recordWordRealizeMatAt_overL laws C hm ev ew hK hu hg i j).choose_spec
  · ext i j
    exact (recordWordRealizeMatAt_overL laws C hm eu ev hK hu hf i j).choose_spec

/-- **The realization over `L` preserves adjoints.** -/
theorem oadj_recordWordRealizeAtL {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hfl : LeftLin (F.compMulOf sort R.ι) f)
    (hf : MatOverL L f) (hfa : MatOverL L fᴴ) :
    oadj laws (recordWordRealizeAtL laws C hm eu ev hK hu hf) = recordWordRealizeAtL laws C hm ev eu hK hu hfa := by
  conv_lhs => unfold oadj
  rw [recordWordRealizeAtL, atUnit_leftExtend]
  refine (recordWordRealizeAtL_eq laws C hm ev eu hK hu hfa _ ?_).symm
  rw [laws.map_adj, recordWordRealizeMatAt_conjTranspose C eu ev hfl]
  congr 1
  ext i j
  exact (recordWordRealizeMatAt_overL laws C hm eu ev hK hu hf i j).choose_spec

/-- **The realization over `L` is faithful.** -/
theorem recordWordRealizeAtL_injective {f g : Matrix (Fin k × Z) (Fin k × Y) ℂ}
    (hfl : LeftLin (F.compMulOf sort R.ι) f) (hgl : LeftLin (F.compMulOf sort R.ι) g) (hf : MatOverL L f)
    (hg : MatOverL L g)
    (h : recordWordRealizeAtL laws C hm eu ev hK hu hf = recordWordRealizeAtL laws C hm eu ev hK hu hg) : f = g := by
  apply recordWordRealizeMatAt_injective C eu ev hfl hgl
  rw [← atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf, ← atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hg,
    h]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
