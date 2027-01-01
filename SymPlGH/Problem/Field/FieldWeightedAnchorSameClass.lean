module

public import SymPlGH.Core.Checkerboard.CheckerboardComponentMatchedAnchor
public import SymPlGH.Problem.Field.FieldWeightedAnchorStochastic

/-!
# The weighted anchor on one original reader class

Two colours in the same reader class have proportional full columns.
On each occupied mixed-kernel entry these phases transport their
source ratios. Summing along the two shores gives the corresponding
source-block identity at the original masses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open scoped Matrix Classical

variable {q mass : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "U" => (A.map embed)
local notation "V" => (B.map embed)
local notation "rows" => fieldCurrentHost conj A B f
local notation "T" => fieldCurrentMiddle U V (embed ∘ f)
local notation "anchor" => fieldWeightedAnchor (mass := mass) A B f

/-- The calibrated phase of two original colours in the same class
gives the ratio on every occupied mixed entry. -/
theorem fieldSameClass_sourceRatio
    (chart : FieldReaderClassChart conj rows mass)
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (hA : (U).IsHadamard) (hB : (V).IsHadamard) (k i : Fin q)
    (same : fieldReaderClass rows i = fieldReaderClass rows k) :
    ∃ phase : ℂ, star phase * phase = 1 ∧ ∀ x z, (T) x z ≠ 0 →
      V z i * star (V z k) = phase * (U x i * star (U x k)) := by
  let t (y : Fin q) := embed (fieldReaderPhase conj rows mass y)
  let phase := t i * star (t k)
  have tUnit (y : Fin q) : t y * star (t y) = 1 := by
    simpa only [t,map_mul,compatible,map_one] using congrArg embed (chart.unit y)
  refine ⟨phase,?_,?_⟩
  · calc
      star phase * phase = (t i * star (t i)) * (t k * star (t k)) := by
        simp only [phase,star_mul,star_star]
        ring
      _ = 1 := by rw [tUnit,tUnit,mul_one]
  intro x z live
  have read (y : Fin q) : embed (rows y (x,z)) = star (U x y) * (T) x z * V z y := by
    change embed (fieldCurrent conj A B f y x z) = _
    rw [fieldCurrent_embed embed conj compatible,fieldCurrent_apply]
  have col (y : Fin q) : embed (rows y (x,z)) =
      t y * embed (rows (fieldReaderRepresentative rows (fieldReaderClass rows y)) (x,z)) := by
    simpa only [t,map_mul] using congrArg embed (chart.row y (x,z))
  have phaseRead : embed (rows i (x,z)) = phase * embed (rows k (x,z)) := by
    let r := embed (rows (fieldReaderRepresentative rows (fieldReaderClass rows k)) (x,z))
    rw [col i,col k,same]
    change t i * r = (t i * star (t k)) * (t k * r)
    calc
      _ = (t i * r) * (t k * star (t k)) := by rw [tUnit,mul_one]
      _ = _ := by ring
  rw [read i,read k] at phaseRead
  have ratios : star (U x i) * V z i = phase * (star (U x k) * V z k) := by
    apply mul_right_cancel₀ live
    calc
      _ = star (U x i) * (T) x z * V z i := by ring
      _ = phase * (star (U x k) * (T) x z * V z k) := phaseRead
      _ = _ := by ring
  calc
    _ = (U x i * star (V z k)) * (star (U x i) * V z i) := by
      rw [show (U x i * star (V z k)) * (star (U x i) * V z i) =
        (U x i * star (U x i)) * (V z i * star (V z k)) by ring,
        Unitary.mul_star_self_of_mem (hA.apply_mem x i),one_mul]
    _ = (U x i * star (V z k)) * (phase * (star (U x k) * V z k)) := by rw [ratios]
    _ = (V z k * star (V z k)) * (phase * (U x i * star (U x k))) := by ring
    _ = _ := by rw [Unitary.mul_star_self_of_mem (hB.apply_mem z k),one_mul]

/-- The original weighted anchor transports a same-class pair of
source ratios in both directions with conjugate phases. -/
theorem fieldWeightedAnchor_sameClass_images
    (chart : FieldReaderClassChart conj rows mass)
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q) (positive : 0 < mass)
    (hA : (U).IsHadamard) (hB : (V).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (k i : Fin q) (same : fieldReaderClass rows i = fieldReaderClass rows k) :
    ∃ phase : ℂ, star phase * phase = 1 ∧
      anchor *ᵥ (fun z => V z i * star (V z k)) = phase • (fun x => U x i * star (U x k)) ∧
      anchorᴴ *ᵥ (fun x => U x i * star (U x k)) = star phase • (fun z => V z i * star (V z k)) := by
  obtain ⟨phase,unit,onSupport⟩ := fieldSameClass_sourceRatio conj A B f chart compatible hA hB k i same
  obtain ⟨row,col⟩ := fieldWeightedAnchor_rowCol A B f order positive hA hB norm
  let u (x : Fin q) := U x i * star (U x k)
  let v (z : Fin q) := V z i * star (V z k)
  have onAnchor (x z : Fin q) (live : anchor x z ≠ 0) : v z = phase * u x :=
    onSupport x z ((fieldWeightedAnchor_entry_ne_zero_iff A B f order positive x z).mp live)
  refine ⟨phase,unit,?_,?_⟩
  · change anchor *ᵥ v = phase • u
    funext x
    change (∑ z, anchor x z * v z) = phase * u x
    calc
      _ = ∑ z, anchor x z * (phase * u x) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases zero : anchor x z = 0
        · rw [zero,zero_mul,zero_mul]
        · rw [onAnchor x z zero]
      _ = _ := by first | rw [← Finset.sum_mul,row,one_mul] | (rw [← Finset.sum_mul, row]; dsimp only; rw [one_mul])
  · change anchorᴴ *ᵥ u = star phase • v
    funext z
    change (∑ x, star (anchor x z) * u x) = star phase * v z
    have real (x : Fin q) : star (anchor x z) = anchor x z := by
      rw [fieldWeightedAnchor_realEntry]
      exact Complex.conj_ofReal _
    simp only [real]
    calc
      _ = ∑ x, anchor x z * (star phase * v z) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases zero : anchor x z = 0
        · rw [zero,zero_mul,zero_mul]
        · have paired : star phase * v z = u x := by
            rw [onAnchor x z zero,← mul_assoc,unit,one_mul]
          rw [paired]
      _ = _ := by rw [← Finset.sum_mul,col,one_mul]

/-- The actual unequal-source blocks intertwine on two colours
occupying the same original reader class. -/
theorem fieldWeightedAnchor_intertwines_sameClass
    (chart : FieldReaderClassChart conj rows mass)
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q) (positive : 0 < mass)
    (hA : (U).IsHadamard) (hB : (V).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (k i : Fin q) (same : fieldReaderClass rows i = fieldReaderClass rows k) :
    passageBlock (checkerboardSourceCrossing U) k i * anchor =
      anchor * passageBlock (checkerboardSourceCrossing V) k i := by
  obtain ⟨phase,_,forward,backward⟩ :=
    fieldWeightedAnchor_sameClass_images conj A B f chart compatible order positive hA hB norm k i same
  exact checkerboardSourceBlock_intertwines_of_ratioImages U V anchor k i phase forward backward

end SymPlGH.TwoSorted.FieldReaderCycle
