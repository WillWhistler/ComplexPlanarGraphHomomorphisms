module

public import SymPlGH.Evaluation.Odd.Record.SandwichRowMoves
public import SymPlGH.Evaluation.Odd.Record.PlacePinHostMoves

/-!
# The intertwining square of the row coefficients through the host word (Lemmas 15.17 and 13.19)

Lemma 15.17 (the transported index is used at the far end of a passage; for a word, the later whole factors pass all
preceding physical letters before acting at their reached supports), Lemma 13.19.

Let the pins move through a passage by `K_(t p)` (from `t` to `p`) and the images of the points of a code by
`M_(k h)` (from `h` to `k`). The row coefficients `T_t(ℓ, h)` intertwine the two passages when
`∑_h T_t(ℓ, h) M_(k h) = ∑_r T_r(ℓ, k) K_(t r)`, the square of a passage-natural map from the pins to the code
(`MatrixPassNatural`, with the coefficients at fixed `ℓ` as the map). With the orthogonality of the blocks of one
source pin, `K_(t p) K_(t r) = [p = r] K_(t p)`, the square gives the diagonal and scalar form of the sandwiched moves,
`∑_h T_t(ℓ, h) K_(t p) M_(k h) K_(t w) = [p = w] T_p(ℓ, k) K_(t p)` (`RecordDatum.rowComb_keep_of_square`), the
premise of `RecordDatum.rightCutMat_rowComb_keep`. The square composes along a concatenation of words, `movesAppend`
(`RecordDatum.movesAppend_square`), and the moves of a product of two pins through a concatenation are the
concatenated moves of the products (`RecordDatum.movesAppend_mul_movesAppend`). At the host of four wire pairs the
square at one wire pair therefore gives the square at the host (`ResolvedChargedData.hostPairMoves_square`), and the
sandwiched factors of the place pins and the images of a code, combined along the row coefficients, cross the host
keeping `ℓ` and moving the pin by the host moves of the place pair
(`ResolvedChargedData.rightCutMat_host_rowComb_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

section Generic

variable {Y Pt H L : Type} [Fintype Y] [DecidableEq Y] [Fintype Pt] [DecidableEq Pt] [Fintype H]

/-- **The square of the row coefficients gives the diagonal scalar sandwiched moves**: from
`∑_h T_t(ℓ, h) M_(k h) = ∑_r T_r(ℓ, k) K_(t r)` and `K_(t p) K_(t r) = [p = r] K_(t p)`,
`∑_h T_t(ℓ, h) K_(t p) M_(k h) K_(t w) = [p = w] T_p(ℓ, k) K_(t p)`. -/
theorem rowComb_keep_of_square (K : Pt → Pt → Matrix Y Y ℂ) (M : H → H → Matrix Y Y ℂ) (T : Pt → L → H → ℂ)
    (hA : ∀ t l k, (∑ h, T t l h • M k h) = ∑ r, T r l k • K t r)
    (hK : ∀ t p r, K t p * K t r = if p = r then K t p else 0) (t : Pt) (l : L) (k : H) (p w : Pt) :
    (∑ h, T t l h • (K t p * M k h * K t w)) = if p = w then T p l k • K t p else 0 := by
  have e1 : (∑ h, T t l h • (K t p * M k h * K t w)) = K t p * (∑ h, T t l h • M k h) * K t w := by
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e1, hA, Matrix.mul_sum, Finset.sum_mul]
  have e2 : ∀ r, K t p * (T r l k • K t r) * K t w = (if p = r then T p l k • (K t p * K t w) else 0) := by
    intro r
    rw [Matrix.mul_smul, Matrix.smul_mul, hK t p r]
    by_cases h : p = r
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h, Matrix.zero_mul, smul_zero]
  simp only [e2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hK t p w]
  by_cases h : p = w
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

end Generic

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- A coefficient sum of renumbered matrices is the renumbered coefficient sum. -/
theorem sum_smul_submatrix {m n : Type} {ι : Type} [Fintype ι] (c : ι → ℂ) (A : ι → Matrix m m ℂ) (e : n ≃ m) :
    (∑ i, c i • (A i).submatrix e e) = (∑ i, c i • A i).submatrix e e := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]

/-- **The square composes along a concatenation** (Lemma 15.17): if the row coefficients intertwine
the moves through `u`
and through `w`, they intertwine the moves through `u ++ w`. -/
theorem movesAppend_square {u w : List (Fin R.letters)} {Pt H Lr : Type} [Fintype Pt] [Fintype H]
    (T : Pt → Lr → H → ℂ)
    (Mu : H → H → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (Ku : Pt → Pt → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (Mw : H → H → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ)
    (Kw : Pt → Pt → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ)
    (hu : ∀ t l k, (∑ h, T t l h • Mu k h) = ∑ r, T r l k • Ku r t)
    (hw : ∀ t l k, (∑ h, T t l h • Mw k h) = ∑ r, T r l k • Kw r t) (t : Pt) (l : Lr) (k : H) :
    (∑ h, T t l h • R.movesAppend Mu Mw k h) = ∑ r, T r l k • R.movesAppend Ku Kw r t := by
  unfold movesAppend
  rw [sum_smul_submatrix, sum_smul_submatrix]
  congr 1
  calc (∑ h, T t l h • ∑ z, Mu k z ⊗ₖ Mw z h)
      = ∑ z, Mu k z ⊗ₖ (∑ h, T t l h • Mw z h) := by
        simp only [Finset.smul_sum, kronecker_finsum_right, Matrix.kronecker_smul]
        exact Finset.sum_comm
    _ = ∑ z, Mu k z ⊗ₖ (∑ p, T p l z • Kw p t) := by simp only [hw]
    _ = ∑ p, (∑ z, T p l z • Mu k z) ⊗ₖ Kw p t := by
        simp only [kronecker_finsum_right, kronecker_finsum_left, Matrix.kronecker_smul, Matrix.smul_kronecker]
        exact Finset.sum_comm
    _ = ∑ p, (∑ r, T r l k • Ku r p) ⊗ₖ Kw p t := by simp only [hu]
    _ = ∑ r, T r l k • ∑ p, Ku r p ⊗ₖ Kw p t := by
        simp only [kronecker_finsum_left, Matrix.smul_kronecker, Finset.smul_sum]
        exact Finset.sum_comm

/-- **Products of moves through a concatenation are the concatenated moves of the products.** -/
theorem movesAppend_mul_movesAppend {u w : List (Fin R.letters)} {Λ Λ' : Type} [Fintype Λ] [Fintype Λ']
    (Au : Λ → Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (Aw : Λ → Λ → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ)
    (Bu : Λ' → Λ' → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (Bw : Λ' → Λ' → Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ) (p t : Λ) (p' t' : Λ') :
    R.movesAppend Au Aw p t * R.movesAppend Bu Bw p' t' =
      R.movesAppend (fun a b : Λ × Λ' => Au a.1 b.1 * Bu a.2 b.2) (fun a b : Λ × Λ' => Aw a.1 b.1 * Bw a.2 b.2)
        (p, p') (t, t') := by
  unfold movesAppend
  rw [Matrix.submatrix_mul_equiv, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine congrArg (fun M => Matrix.submatrix M _ _) ?_
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  exact (Matrix.mul_kronecker_mul _ _ _ _).symm

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders) (lawsb : (X.bendWireDatum E false).Laws)

/-- **The square at one wire pair gives the square at the host** (Lemma 15.17): if the row coefficients intertwine the
moves of the images of the code `sJ` through one wire pair with the products of the moves of the two place images,
they intertwine the host moves. -/
theorem hostPairMoves_square (sL sR sJ : σ) {Lr : Type} (T : (F.code sL).H × (F.code sR).H → Lr → (F.code sJ).H → ℂ)
    (hA : ∀ t l k, (∑ h, T t l h • X.wirePairMoves R E sJ k h) =
      ∑ r, T r l k • (X.wirePairMoves R E sL r.1 t.1 * X.wirePairMoves R E sR r.2 t.2))
    (t : (F.code sL).H × (F.code sR).H) (l : Lr) (k : (F.code sJ).H) :
    (∑ h, T t l h • X.hostPairMoves R E sJ k h) =
      ∑ r, T r l k • (X.hostPairMoves R E sL r.1 t.1 * X.hostPairMoves R E sR r.2 t.2) := by
  have hm : ∀ r : (F.code sL).H × (F.code sR).H, X.hostPairMoves R E sL r.1 t.1 * X.hostPairMoves R E sR r.2 t.2 =
      (X.bendWireDatum E false).movesAppend (fun a b => X.wirePairMoves R E sL a.1 b.1 * X.wirePairMoves R E sR a.2 b.2)
        ((X.bendWireDatum E false).movesAppend
          (fun a b => X.wirePairMoves R E sL a.1 b.1 * X.wirePairMoves R E sR a.2 b.2)
          ((X.bendWireDatum E false).movesAppend
            (fun a b => X.wirePairMoves R E sL a.1 b.1 * X.wirePairMoves R E sR a.2 b.2)
            (fun a b => X.wirePairMoves R E sL a.1 b.1 * X.wirePairMoves R E sR a.2 b.2))) r t := by
    intro r
    unfold hostPairMoves
    rw [RecordDatum.movesAppend_mul_movesAppend]
    congr 1
    funext a b
    rw [RecordDatum.movesAppend_mul_movesAppend]
    congr 1
    funext a' b'
    exact RecordDatum.movesAppend_mul_movesAppend _ _ _ _ _ _ _ _ _
  simp only [hm]
  unfold hostPairMoves
  exact RecordDatum.movesAppend_square _ T _ _ _ _ hA
    (RecordDatum.movesAppend_square _ T _ _ _ _ hA (RecordDatum.movesAppend_square _ T _ _ _ _ hA hA)) t l k

/-- **The sandwiched place-pin factors combined along intertwining row coefficients cross the host keeping the row
index** (Lemmas 15.17 and 13.19): with `Π_t = R(u y_L t₁) R(u y_R t₂)` and `J_h = R(c y_J h)` for
`c` central and passing
the embedded letters, if the row coefficients `T` intertwine the moves of the images of `sJ` through one wire pair
with the products of the moves of the place images, and the renumbered products of the host moves of the place
images with a common source are orthogonal idempotents, then
`rightCut(∑_h T_t(ℓ, h) Π_t J_h Π_t) = ∑_z (∑_h T_(z.1)(z.2, h) Π_(z.1) J_h Π_(z.1)) ⊗ [z.2 = ℓ] K_(t z.1)`, with
`K_(t p)` the product of the host moves of the place images from `t` to `p` reindexed along the word. -/
theorem rightCutMat_host_rowComb_keep (sL sR sJ : σ) (jL jR jJ : Cd.PlaceQ)
    {c : (X.bendWireDatum E false).Reg → X.L.K}
    (hc : (X.bendWireDatum E false).LetterCentralOn lawsb (Set.range RecordDatum.wemb) c)
    (yL : (F.code sL).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R.image ⟨sL, h⟩ jL t ())
    (yR : (F.code sR).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R.image ⟨sR, h⟩ jR t ())
    (yJ : (F.code sJ).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R.image ⟨sJ, h⟩ jJ t ())
    {hw : List (Fin (X.bendWireDatum E false).letters)}
    (hhw : hw = [RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
      ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])))
    {Lr : Type} [Fintype Lr] [DecidableEq Lr] (T : (F.code sL).H × (F.code sR).H → Lr → (F.code sJ).H → ℂ)
    (hA : ∀ t l k, (∑ h, T t l h • X.wirePairMoves R E sJ k h) =
      ∑ r, T r l k • (X.wirePairMoves R E sL r.1 t.1 * X.wirePairMoves R E sR r.2 t.2))
    (hK : ∀ t p r : (F.code sL).H × (F.code sR).H,
      (X.hostPairMoves R E sL p.1 t.1 * X.hostPairMoves R E sR p.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)) *
        (X.hostPairMoves R E sL r.1 t.1 * X.hostPairMoves R E sR r.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)) =
      if p = r then (X.hostPairMoves R E sL p.1 t.1 * X.hostPairMoves R E sR p.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)) else 0)
    (x : ((F.code sL).H × (F.code sR).H) × Lr) :
    RecordDatum.rightCutMat ((X.bendWireDatum E false).wordPassC lawsb hw)
        (∑ h, T x.1 x.2 h •
          ((((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yL x.1.1))).map X.L.complexEmbedding *
            ((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yR x.1.2))).map X.L.complexEmbedding) *
          ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (yJ h))).map X.L.complexEmbedding *
          (((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yL x.1.1))).map X.L.complexEmbedding *
            ((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yR x.1.2))).map X.L.complexEmbedding))) =
      ∑ z : ((F.code sL).H × (F.code sR).H) × Lr, (∑ h, T z.1 z.2 h •
          ((((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yL z.1.1))).map X.L.complexEmbedding *
            ((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yR z.1.2))).map X.L.complexEmbedding) *
          ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (yJ h))).map X.L.complexEmbedding *
          (((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yL z.1.1))).map X.L.complexEmbedding *
            ((X.bendWireDatum E false).rightMul
              ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yR z.1.2))).map X.L.complexEmbedding))) ⊗ₖ
        (if z.2 = x.2 then
          (X.hostPairMoves R E sL z.1.1 x.1.1 * X.hostPairMoves R E sR z.1.2 x.1.2).submatrix
            (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
            (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)) else 0) := by
  have hunit := (RecordDatum.letterCentral_unit (R := X.bendWireDatum E false) (laws := lawsb)
    (ls := Set.range RecordDatum.wemb))
  have hPin := fun t : (F.code sL).H × (F.code sR).H =>
    X.rightCutMat_host_placePin R E lawsb sL sR jL jR hunit hunit yL hyL yR hyR hhw t.1 t.2
  have hJ := fun h => X.rightCutMat_host_image R E lawsb sJ jJ hc yJ hyJ hhw h
  have hsq := X.hostPairMoves_square R E sL sR sJ T hA
  let e := Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)
  refine RecordDatum.rightCutMat_rowComb_keep _
    (fun t : (F.code sL).H × (F.code sR).H =>
      ((X.bendWireDatum E false).rightMul
        ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yL t.1))).map X.L.complexEmbedding *
      ((X.bendWireDatum E false).rightMul
        ((X.bendWireDatum E false).prod (X.bendWireDatum E false).unit (yR t.2))).map X.L.complexEmbedding)
    (fun h => ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (yJ h))).map X.L.complexEmbedding)
    (fun t p => (X.hostPairMoves R E sL p.1 t.1 * X.hostPairMoves R E sR p.2 t.2).submatrix e e)
    (fun k h => (X.hostPairMoves R E sJ k h).submatrix e e) T ?_ hJ ?_ x
  · intro t
    rw [hPin t]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.submatrix_mul_equiv]
  · refine RecordDatum.rowComb_keep_of_square _ _ T (fun t l k => ?_) (fun t p r => ?_)
    · rw [RecordDatum.sum_smul_submatrix, RecordDatum.sum_smul_submatrix, hsq t l k]
    · exact hK t p r

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
