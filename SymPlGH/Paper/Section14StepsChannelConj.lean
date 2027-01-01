module

public import SymPlGH.Paper.Section14StepsChannelLeft
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# The conjugate of a channel is a channel on the same side (Section 14.6; Lemma 6.6)

The conjugate of the value of a gadget is the value of the conjugate gadget at the same terminals in the same
order (Lemma 6.6): the native edges and marks are complemented and the cut is kept
(`MarkedRectangularOperator.conjugate`). So the conjugate `conj T` of a realisable map is realisable between the same
strings, in the conjugate charts (`bank_map_star`); a framed wire has its conjugate wire (`FramedWire.conjWire'`),
and on a colour wire with a real chart the conjugate family `conj G_l` of a channel is a channel with its auxiliary
wire on the same side (`IsChannel.conjSame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r

/-- **The conjugate of a realisable map is realisable** between the same strings, in the conjugate charts. -/
theorem bank_map_star (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (mirror.period - 1)) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
    (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
    (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))
    {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {T : Matrix J I ℂ}
    (h : T ∈ D.neutralCodeMapBank u v A B) : T.map star ∈ D.neutralCodeMapBank u v (A.map star) (B.map star) := by
  obtain ⟨G, s, hs, tab⟩ := h
  let G' : MarkedRectangularOperator D.residuePalette u v (fun _ => 0) (fun _ => 0) :=
    (G.conjugate mirror).castWordsAndCurrents rfl rfl (by funext i; simp) (by funext i; simp)
  refine ⟨G', star s, star_ne_zero.mpr hs, ?_⟩
  have e : G'.table.map D.presentation.field.complexEmbedding =
      (G.table.map D.presentation.field.complexEmbedding).map star := by
    ext y x
    simp only [G', table_castWordsAndCurrents, Matrix.map_apply]
    exact G.gadget.conjugateMarked_tensor mirror D.presentation.field.complexEmbedding
      ((starRingEnd ℂ).comp D.presentation.field.complexEmbedding) edges left right (operatorContour x y)
  rw [e, tab]
  ext y x
  simp [Matrix.mul_apply, star_sum, conjTranspose_apply]

section Wires

variable (mirror : MarkedMirrorPlacement D.residuePalette)
  (edges : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (mirror.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
  (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (mirror.leftLabel m) x) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
  (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (mirror.rightLabel m) y) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))

include edges left right in
/-- **The conjugate wire**: the same string, the conjugate chart. -/
def FramedWire.conjWire' {M : Type} [Fintype M] [DecidableEq M] (K : FramedWire D M) : FramedWire D M where
  len := K.len
  word := K.word
  chart := K.chart.map star
  iso := by
    ext a b
    have := congrArg star (congrFun (congrFun K.iso a) b)
    simp only [Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star,
      Matrix.one_apply, apply_ite star, star_one, star_zero] at this ⊢
    rw [← this]
  unit := by
    have h := bank_map_star mirror edges left right K.unit
    rwa [Matrix.map_one star (star_zero ℂ) (star_one ℂ)] at h

theorem oPC_map_star {n m : ℕ} {A' B' : Type} (U : Matrix (Fin n → Colour) A' ℂ) (W : Matrix (Fin m → Colour) B' ℂ) :
    (orderedProductChart U W).map star = orderedProductChart (U.map star) (W.map star) := by
  ext pins ⟨i, j⟩
  simp only [Matrix.map_apply, oPC_apply, star_mul']

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

include edges left right in
/-- **The conjugate of a channel is a channel on the same side** (Lemma 6.6: the conjugate gadget at the
same terminals in the same order), on a colour wire with a real chart. -/
theorem IsChannel.conjSame {V : FramedWire D ι} (hV : V.chart.map star = V.chart) {G : L → Matrix ι ι ℂ}
    (h : IsChannel D V G) : IsChannel D V (fun l => (G l).map star) := by
  obtain ⟨M, _, _, H, K, hS, hk⟩ := h.aux
  have S := bank_map_star mirror edges left right hS
  refine ⟨⟨M, inferInstance, inferInstance, fun m => (H m).map star,
    FramedWire.conjWire' mirror edges left right K, ?_, ?_⟩, unital_map_star h.unital, tp_map_star h.tp, ?_⟩
  · unfold Realisable
    have e : (stinespring H).map star = stinespring (fun m => (H m).map star) := by
      ext p x; simp [stinespring]
    rw [← e]
    have hc : (V.prodWire K).chart.map star = (V.prodWire (FramedWire.conjWire' mirror edges left right K)).chart := by
      show (orderedProductChart V.chart K.chart).map star = orderedProductChart V.chart (K.chart.map star)
      rw [oPC_map_star, hV]
    unfold Realisable at S
    rw [hV, hc] at S
    exact S
  · intro X
    rw [kraus_map_star, kraus_map_star, hk]
  · rw [kraus_map_star, ones_map_star, h.ones, ones_map_star]

end Wires

end SymPlGH.Paper.StepsFiveWire
