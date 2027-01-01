module

public import SymPlGH.Paper.Section14StepsRealisable
public import SymPlGH.Evaluation.Odd.Record.PaletteMates

/-!
# Channels with the auxiliary wire on the left (Section 14.6, "Channels and displacement wires")

A channel closes its auxiliary wire on one side of the colour wire. `IsChannel` is the side on the right; a channel
whose auxiliary wire lies on the left (`IsChannelL`) has the Stinespring isometry `x ↦ ∑_m e_m ⊗ H_m e_x`
(`stinespringL`) realisable from `V` to `K ⊗ V`.

* `IsChannel.conj`: on a self-dual colour wire, the conjugate family `conj G_l` of a channel with the auxiliary wire
  on the right is a channel with the auxiliary wire on the left (the mirror image);
* `IsChannelL.conj`: and conversely.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The Stinespring isometry with the auxiliary wire on the left**, `x ↦ ∑_m e_m ⊗ H_m e_x`. -/
def stinespringL {ι L : Type} (G : L → Matrix ι ι ℂ) : Matrix (L × ι) ι ℂ :=
  Matrix.of fun p x => G p.1 p.2 x

/-- **A channel whose auxiliary wire is closed on the left of the colour wire** (Section 14.6, "Channels and
displacement wires": the auxiliary wire on one side). -/
structure IsChannelL (D : FramedProductData P R) {ι : Type} [Fintype ι] [DecidableEq ι] (V : FramedWire D ι)
    {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ) : Prop where
  aux : ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (H : M → Matrix ι ι ℂ) (K : FramedWire D M),
    Realisable V (K.prodWire V) (stinespringL H) ∧ ∀ X, kraus H X = kraus G X
  unital : ∑ l, G l * (G l)ᴴ = 1
  tp : ∑ l, (G l)ᴴ * G l = 1
  ones : kraus G ones = ones

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

theorem kraus_map_star (G : L → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    kraus (fun l => (G l).map star) X = (kraus G (X.map star)).map star := by
  ext a b
  simp [kraus, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul']

theorem ones_map_star : (ones : Matrix ι ι ℂ).map star = ones := by
  ext a b; simp [ones]

theorem unital_map_star {G : L → Matrix ι ι ℂ} (h : ∑ l, G l * (G l)ᴴ = 1) :
    ∑ l, (G l).map star * ((G l).map star)ᴴ = 1 := by
  ext a b
  have := congrArg star (congrFun (congrFun h a) b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star,
    Matrix.one_apply, apply_ite star, star_one, star_zero, Matrix.map_apply] at this ⊢
  rw [← this]

theorem tp_map_star {G : L → Matrix ι ι ℂ} (h : ∑ l, (G l)ᴴ * G l = 1) :
    ∑ l, ((G l).map star)ᴴ * (G l).map star = 1 := by
  ext a b
  have := congrArg star (congrFun (congrFun h a) b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star,
    Matrix.one_apply, apply_ite star, star_one, star_zero, Matrix.map_apply] at this ⊢
  rw [← this]

theorem append_rev_cast'' {S : Type} {n m : ℕ} (x : Fin n → S) (y : Fin m → S) :
    (Fin.append x y ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm m n) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The mirror of a channel**: on a self-dual colour wire, the conjugate family of a channel with the auxiliary
wire on the right is a channel with the auxiliary wire on the left. -/
theorem IsChannel.conj {V : FramedWire D ι} (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart)
    {G : L → Matrix ι ι ℂ} (h : IsChannel D V G) : IsChannelL D V (fun l => (G l).map star) := by
  obtain ⟨M, _, _, H, K, hS, hk⟩ := h.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have S := realisable_conj mirror edges left right hS
  unfold Realisable at S
  have S2 := bank_recast S rfl (Nat.add_comm K.len V.len) (by
      show V.dualWord ∘ Fin.cast rfl = V.word
      rw [selfWord]; rfl) (by
      show (Fin.append V.word K.word ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm K.len V.len) =
        Fin.append (K.word ∘ Fin.rev) V.word
      rw [append_rev_cast'']
      congr 1)
    (Equiv.refl ι) (Equiv.prodComm M ι) (u' := V.word) (A' := V.chart)
    (v' := Fin.append K.dualWord V.word) (B' := orderedProductChart K.dualChart V.chart) (by
      ext pins x
      show V.dualChart (pins ∘ Fin.cast rfl) x = V.chart pins x
      rw [selfChart]; rfl) (by
      have e := MarkedRectangularOperator.reverseDualProbeChart_orderedProductChart V.chart K.chart
      have hV : reverseDualProbeChart V.chart = V.chart := selfChart
      rw [hV] at e
      exact e)
  refine ⟨⟨M, inferInstance, inferInstance, fun m => (H m).map star, K.dual, ?_, ?_⟩,
    unital_map_star h.unital, tp_map_star h.tp, ?_⟩
  · unfold Realisable
    convert S2 using 1
    · rfl
    refine Matrix.ext fun p x => ?_
    obtain ⟨m, z⟩ := p
    simp [stinespringL, stinespring]
  · intro X
    rw [kraus_map_star, kraus_map_star, hk]
  · rw [kraus_map_star, ones_map_star, h.ones, ones_map_star]

include positive periodic in
/-- **The mirror of a channel with the auxiliary wire on the left** is a channel with the auxiliary wire on the
right, on a self-dual colour wire. -/
theorem IsChannelL.conj {V : FramedWire D ι} (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart)
    {G : L → Matrix ι ι ℂ} (h : IsChannelL D V G) : IsChannel D V (fun l => (G l).map star) := by
  obtain ⟨M, _, _, H, K, hS, hk⟩ := h.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have S := realisable_conj mirror edges left right hS
  unfold Realisable at S
  have S2 := bank_recast S rfl (Nat.add_comm V.len K.len) (by
      show V.dualWord ∘ Fin.cast rfl = V.word
      rw [selfWord]; rfl) (by
      show (Fin.append K.word V.word ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm V.len K.len) =
        Fin.append V.word (K.word ∘ Fin.rev)
      rw [append_rev_cast'']
      congr 1)
    (Equiv.refl ι) (Equiv.prodComm ι M) (u' := V.word) (A' := V.chart)
    (v' := Fin.append V.word K.dualWord) (B' := orderedProductChart V.chart K.dualChart) (by
      ext pins x
      show V.dualChart (pins ∘ Fin.cast rfl) x = V.chart pins x
      rw [selfChart]; rfl) (by
      have e := MarkedRectangularOperator.reverseDualProbeChart_orderedProductChart K.chart V.chart
      have hV : reverseDualProbeChart V.chart = V.chart := selfChart
      rw [hV] at e
      exact e)
  refine ⟨⟨M, inferInstance, inferInstance, fun m => (H m).map star, K.dual, ?_, ?_⟩,
    unital_map_star h.unital, tp_map_star h.tp, ?_⟩
  · unfold Realisable
    convert S2 using 1
    · rfl
    refine Matrix.ext fun p x => ?_
    obtain ⟨z, m⟩ := p
    simp [stinespringL, stinespring]
  · intro X
    rw [kraus_map_star, kraus_map_star, hk]
  · rw [kraus_map_star, ones_map_star, h.ones, ones_map_star]

end SymPlGH.Paper.StepsFiveWire
