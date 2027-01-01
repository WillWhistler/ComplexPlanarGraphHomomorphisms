module

public import SymPlGH.Even.Direct.Table.TableTransportVacuum
public import SymPlGH.Problem.Native.NativeCurrentContainment
public import SymPlGH.Even.Direct.Even.EvenReplayTable
public import SymPlGH.Even.Direct.IslandGram

/-!
# The chart of a bank current is the projector onto its range

Lemma 14.13 (the orthonormal chart of a saturated current, isometric onto
`Rect`), Lemma 14.20 (Lemma 14.20), Lemma 14.22 (Lemma 14.22: `Π_M`). The matrix coordinates of
the letter of a current `M` of the bank, read in `ℂ`, span the range of `M`: the sum over the coordinates of the
products `M_a(u, v) conj(M_a(u', v'))` is the orthogonal projector onto the occupied range of the selected placement
of `M` (`bankCoordL_gram`, `bankCoordR_gram`). So on the replay table the chart projection of the vacuum of `M` is the
occupied projector of `M` (`readChart_gram`), and the range test of an island state at the vacuum of `M` holds when
the occupied projector fixes its reader read in `ℂ` (`rangeConj_of_occupied`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The coordinates of a current of `Bank_L` span its range** (Lemmas 14.13 and 14.22): in `ℂ`, the sum over the
coordinates of `M_a(u, v) conj(M_a(u', v'))` is the occupied projector of the selected placement of `M`. -/
theorem bankCoordL_gram (M : TableBank DL DR false) (u v u' v' : Fin q) :
    ∑ a : Fin (E.dim (E.bankN false M)),
        E.K.complexEmbedding (E.bankCoordL M a.val u v) * star (E.K.complexEmbedding (E.bankCoordL M a.val u' v')) =
      (show DL.Label from M).selected.occupiedProjector (u, v) (u', v') := by
  simp only [E.bankCoordL_read]
  refine (Fintype.sum_equiv (E.coordEquiv (bankKey DL DR false M)) _
    (fun k => (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root * (E.bankBL M)ᴴ) (u, v) k *
      star ((L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root * (E.bankBL M)ᴴ)
        (u', v') k)) (fun _ => rfl)).trans ?_
  set J := L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root
  have e : (J * (E.bankBL M)ᴴ) * (J * (E.bankBL M)ᴴ)ᴴ = J * Jᴴ := by
    generalize hB : E.bankBL M = B
    have iso : Bᴴ * B = 1 := hB ▸ E.bankBL_iso M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc J, ← Matrix.mul_assoc Bᴴ B,
      iso, Matrix.one_mul]
  have := congrFun (congrFun e (u, v)) (u', v')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
  unfold NativeBasedCurrentPlacement.occupiedProjector
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← this]

/-- **The coordinates of a current of `Bank_R` span its range** (Lemmas 14.13 and 14.22). -/
theorem bankCoordR_gram (M : TableBank DL DR true) (u v u' v' : Fin q) :
    ∑ a : Fin (E.dim (E.bankN true M)),
        E.K.complexEmbedding (E.bankCoordR M a.val u v) * star (E.K.complexEmbedding (E.bankCoordR M a.val u' v')) =
      (show DR.Label from M).selected.occupiedProjector (u, v) (u', v') := by
  simp only [E.bankCoordR_read]
  refine (Fintype.sum_equiv (E.coordEquiv (bankKey DL DR true M)) _
    (fun k => (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root * (E.bankBR M)ᴴ) (u, v) k *
      star ((T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root * (E.bankBR M)ᴴ)
        (u', v') k)) (fun _ => rfl)).trans ?_
  set J := T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root
  have e : (J * (E.bankBR M)ᴴ) * (J * (E.bankBR M)ᴴ)ᴴ = J * Jᴴ := by
    generalize hB : E.bankBR M = B
    have iso : Bᴴ * B = 1 := hB ▸ E.bankBR_iso M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc J, ← Matrix.mul_assoc Bᴴ B,
      iso, Matrix.one_mul]
  have := congrFun (congrFun e (u, v)) (u', v')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
  unfold NativeBasedCurrentPlacement.occupiedProjector
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← this]

/-- The occupied projector of the selected placement of a current of the bank of the shore `s`. -/
def bankProjector : (s : Bool) → TableBank DL DR s → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ
  | false, M => (show DL.Label from M).selected.occupiedProjector
  | true, M => (show DR.Label from M).selected.occupiedProjector

/-- The Gram sums of the bank coordinates give the projector entries. -/
theorem bankCoord_gram (s : Bool) (M : TableBank DL DR s) (u v u' v' : Fin q) :
    ∑ a : Fin (E.dim (E.bankN s M)),
        E.K.complexEmbedding (E.bankCoord s M a.val u v) * star (E.K.complexEmbedding (E.bankCoord s M a.val u' v')) =
      bankProjector s M (u, v) (u', v') := by
  cases s
  · exact E.bankCoordL_gram M u v u' v'
  · exact E.bankCoordR_gram M u v u' v'

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The chart projection of a vacuum is the occupied projector of its current** (Lemmas 14.20 and 14.22): on the
replay table, read in `ℂ`. -/
theorem readChart_gram (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (X : (I.replayTable FD typing).FoldedExtraction)
    (letter : ∀ s (M : TableBank DL DR s),
      X.vacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M)
    (star_emb : ∀ z : E.K.K, E.K.complexEmbedding (star z) = star (E.K.complexEmbedding z))
    (s : Bool) (M : TableBank DL DR s) :
    let B := (IslandGram.readChart (I.replayTable FD typing) X s
      (I.replayTable_islandCompletion FD typing X letter s).chart
      (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat))).map E.K.complexEmbedding
    Bᴴ * B = EvenTableLetters.bankProjector s M := by
  intro B
  ext ⟨x, z⟩ ⟨x', z'⟩
  have fit := I.replayTable_fit FD typing
  have hN := letter s M
  simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, IslandGram.readChart]
  have entry : ∀ t : ℕ, (I.replayTable FD typing).old.coupon
      ((I.replayTable_islandCompletion FD typing X letter s).chart
        (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)))
      [] (chartWord (I.replayTable FD typing) X s (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)))
      [t, z.val, x.val] [] = star (E.bankCoord s M t x z) := by
    intro t
    rw [← I.tableCoupon_chart s M t x z]
    simp only [replayTable_islandCompletion, islandCompletion, atVacuum_number, chartWord, hN, fit.strand]
    rfl
  have entry' : ∀ t : ℕ, (I.replayTable FD typing).old.coupon
      ((I.replayTable_islandCompletion FD typing X letter s).chart
        (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)))
      [] (chartWord (I.replayTable FD typing) X s (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)))
      [t, z'.val, x'.val] [] = star (E.bankCoord s M t x' z') := by
    intro t
    rw [← I.tableCoupon_chart s M t x' z']
    simp only [replayTable_islandCompletion, islandCompletion, atVacuum_number, chartWord, hN, fit.strand]
    rfl
  simp only [entry, entry', star_emb, star_star]
  refine Eq.trans ?_ (E.bankCoord_gram s M x z x' z')
  exact Fintype.sum_equiv (finCongr (congrArg E.dim hN)) _ _ fun _ => rfl

/-- The reader of an island state on the replay table, read in `ℂ`. -/
def readerC (FD : I.FieldDecoderSquares) (typing : RouteTyping) (s : Bool) (Y : Word) (ψ : List ℕ → E.K.K) :
    Matrix (Fin q × Fin q) (WordAssign E.dim Y) ℂ :=
  (IslandGram.reader (I.replayTable FD typing) s Y ψ).map E.K.complexEmbedding

/-- **The range test at the vacuum of a current** (Lemma 14.22): the individual range of an island state lies in the
current of the vacuum of `M` when the occupied projector of `M` fixes its reader read in `ℂ`. -/
theorem rangeConj_of_occupied (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (X : (I.replayTable FD typing).FoldedExtraction)
    (letter : ∀ s (M : TableBank DL DR s),
      X.vacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M)
    (star_emb : ∀ z : E.K.K, E.K.complexEmbedding (star z) = star (E.K.complexEmbedding z))
    (s : Bool) (M : TableBank DL DR s) (Y : Word) (ψ : List ℕ → E.K.K)
    (fixes : EvenTableLetters.bankProjector s M * I.readerC FD typing s Y ψ = I.readerC FD typing s Y ψ) :
    IslandRangeConj (I.replayTable FD typing) X s (I.replayTable_islandCompletion FD typing X letter s).chart
      (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) Y ψ := by
  rw [IslandGram.range_iff]
  dsimp only
  apply Matrix.map_injective E.K.complexEmbedding.injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map _ star_emb]
  erw [I.readChart_gram FD typing X letter star_emb s M]
  exact fixes

end EvenTableInputs

end SymPlGH.Record.Direct
