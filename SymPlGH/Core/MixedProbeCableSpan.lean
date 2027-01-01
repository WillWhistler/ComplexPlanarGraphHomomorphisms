module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.KrausColumnProjection
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Kraus span under a mixed probe cable

The common probe unit recovers each original column by averaging
its mixed coefficients. If the mixed channel has the same upper
rank bound as the saturated current, their spans coincide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D Z : Type*} [Fintype I] [Fintype D]
  (A B : Matrix (I×D) (D×I) ℂ)

/-- The coefficient from input probe label `i` to output label `j`
in the mixed action on a two-site matrix host. -/
def mixedProbeBlock (i j : D) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ k, (mulRightLinearMap I ℂ (passageBlock B k j)).comp
    (mulLeftLinearMap I ℂ (passageBlock A k i))

/-- The mixed probe block at `(i, j)` sends `X` to `∑ₖ A(k, i) X B(k, j)`. -/
theorem mixedProbeBlock_apply (i j : D) (X : Matrix I I ℂ) :
    mixedProbeBlock A B i j X = ∑ k, passageBlock A k i * X * passageBlock B k j := by
  simp only [mixedProbeBlock,LinearMap.sum_apply,LinearMap.comp_apply,
    mulRightLinearMap_apply,mulLeftLinearMap_apply]

/-- A normalized channel whose Kraus operators are the coefficients
of the mixed probe cable. Its natural mass is multiplied by the
probe size. -/
def mixedProbeFactor (U : Matrix (I×I) Z ℂ) : Matrix (I×I) (Z×D×D) ℂ :=
  Matrix.of fun p z => mixedProbeBlock A B z.2.1 z.2.2 (adjacentKraus U z.1) p.2 p.1

/-- The adjacent Kraus operator of the mixed probe factor at `(z, i, j)` is the mixed probe block
    at `(i, j)` applied to the adjacent Kraus operator of `U` at `z`. -/
theorem adjacentKraus_mixedProbeFactor (U : Matrix (I×I) Z ℂ) (z : Z×D×D) :
    adjacentKraus (mixedProbeFactor A B U) z = mixedProbeBlock A B z.2.1 z.2.2 (adjacentKraus U z.1) := rfl

variable [DecidableEq I]

omit [DecidableEq I] in
private def probeBlockOnEntries (i j : D) : ((I×I) → ℂ) →ₗ[ℂ] ((I×I) → ℂ) where
  toFun f := entries (mixedProbeBlock A B i j (Matrix.of fun x y => f (x,y)))
  map_add' f g := by
    change entries (mixedProbeBlock A B i j ((Matrix.of fun x y => f (x,y)) + (Matrix.of fun x y => g (x,y)))) = _
    rw [map_add]
    rfl
  map_smul' c f := by
    change entries (mixedProbeBlock A B i j (c • (Matrix.of fun x y => f (x,y)))) = _
    rw [map_smul]
    rfl

/-- Averaging the probe coefficients with its uniform unit gives
back the original matrix with multiplicity the probe size. -/
theorem sum_mixedProbeBlock (unitA : ∀ k, ∑ i, passageBlock A k i = 1)
    (unitB : ∀ k, ∑ j, passageBlock B k j = 1) (X : Matrix I I ℂ) :
    ∑ i, ∑ j, mixedProbeBlock A B i j X = (Fintype.card D : ℂ) • X := by
  simp only [mixedProbeBlock_apply]
  calc
    _ = ∑ i, ∑ k, ∑ j, passageBlock A k i * X * passageBlock B k j := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, passageBlock A k i * X * passageBlock B k j := Finset.sum_comm
    _ = ∑ k, ((∑ i, passageBlock A k i) * X) * (∑ j, passageBlock B k j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_sum]
      simp only [Matrix.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      ext i j
      simp [unitA,unitB,Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul]

variable (U : Matrix (I×I) Z ℂ)

/-- Span of the Kraus matrices in physical row-column coordinates. -/
def krausColumnSpan {J : Type*} (K : Matrix (I×I) J ℂ) : Submodule ℂ ((I×I) → ℂ) :=
  Submodule.span ℂ (Set.range (krausColumnFactor K).col)

local notation "S[" K "]" => krausColumnSpan K

/-- The source columns lie in the mixed Kraus span whenever
both passages keep the uniform probe unit. -/
theorem krausColumnSpan_le_mixedProbe [Nonempty D]
    (unitA : ∀ k, ∑ i, passageBlock A k i = 1)
    (unitB : ∀ k, ∑ j, passageBlock B k j = 1) :
    S[U] ≤ S[mixedProbeFactor A B U] := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  have member (i j : D) : entries (mixedProbeBlock A B i j (adjacentKraus U z)) ∈
      S[mixedProbeFactor A B U] := Submodule.subset_span ⟨(z,i,j),rfl⟩
  have sumMem : entries (∑ i, ∑ j, mixedProbeBlock A B i j (adjacentKraus U z)) ∈
      S[mixedProbeFactor A B U] := by
    have eq : entries (∑ i, ∑ j, mixedProbeBlock A B i j (adjacentKraus U z)) =
        ∑ i, ∑ j, entries (mixedProbeBlock A B i j (adjacentKraus U z)) := by
      funext x
      simp only [entries,Matrix.sum_apply,Finset.sum_apply]
    rw [eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => member i j))
  rw [sum_mixedProbeBlock A B unitA unitB] at sumMem
  change (Fintype.card D : ℂ) • entries (adjacentKraus U z) ∈ S[mixedProbeFactor A B U] at sumMem
  have live : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scale := Submodule.smul_mem _ ((Fintype.card D : ℂ)⁻¹) sumMem
  have col : (krausColumnFactor U).col z = entries (adjacentKraus U z) := by
    funext ⟨i,j⟩
    rfl
  rw [col]
  change entries (adjacentKraus U z) ∈ S[mixedProbeFactor A B U]
  rwa [smul_smul,inv_mul_cancel₀ live,one_smul] at scale

/-- Saturation identifies the two occupied spans from the rank
bound on the mixed channel. -/
theorem krausColumnSpan_eq_mixedProbe [Nonempty D] [Fintype Z]
    (unitA : ∀ k, ∑ i, passageBlock A k i = 1)
    (unitB : ∀ k, ∑ j, passageBlock B k j = 1)
    (rank : (krausColumnFactor (mixedProbeFactor A B U)).rank ≤ (krausColumnFactor U).rank) :
    S[U] = S[mixedProbeFactor A B U] := by
  apply Submodule.eq_of_le_of_finrank_le (krausColumnSpan_le_mixedProbe A B U unitA unitB)
  unfold krausColumnSpan
  rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col]
  exact rank

omit [DecidableEq I] in
/-- Each constituent action sends the whole source span into
the mixed Kraus span. The two current spans can differ. -/
theorem mixedProbeBlock_mem_mixedKrausSpan
    (i j : D) (X : Matrix I I ℂ) (mem : entries X ∈ S[U]) :
    entries (mixedProbeBlock A B i j X) ∈ S[mixedProbeFactor A B U] := by
  let L := probeBlockOnEntries A B i j
  change entries X ∈ (S[mixedProbeFactor A B U]).comap L
  apply (Submodule.span_le.mpr ?_) mem
  rintro _ ⟨z,rfl⟩
  exact Submodule.subset_span (Set.mem_range_self (z,i,j))

/-- Each constituent mixed host action preserves the saturated
current, including its arbitrary linear combinations. -/
theorem mixedProbeBlock_preserves_krausColumnSpan [Nonempty D] [Fintype Z]
    (unitA : ∀ k, ∑ i, passageBlock A k i = 1)
    (unitB : ∀ k, ∑ j, passageBlock B k j = 1)
    (rank : (krausColumnFactor (mixedProbeFactor A B U)).rank ≤ (krausColumnFactor U).rank)
    (i j : D) (X : Matrix I I ℂ) (mem : entries X ∈ S[U]) :
    entries (mixedProbeBlock A B i j X) ∈ S[U] := by
  rw [krausColumnSpan_eq_mixedProbe A B U unitA unitB rank]
  exact mixedProbeBlock_mem_mixedKrausSpan A B U i j X mem

end SymPlGH.CopyPartition
