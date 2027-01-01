module

public import SymPlGH.Hardness.Ordinary.CompilerAssemble
public import SymPlGH.Core.ProjectiveCoefficientExtension
public import SymPlGH.Paper.Section38TagsNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record bank from the residual inputs (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

See Section 38.

For compiler data `D`, the record of a word `w` of tags of length `k` is
`W(w) = Π (m c_{w_l}) · [matching] · Tr(R-word) σ(Tr(R-word))`, with
`m c_a = Tr(G_a σ(G_a)ᵀ)` (one where this vanishes), the residual traces
taken in `K'` and `σ` the conjugation of `K'` (`chartRecord_neutral`). These are the
entries of the cyclic word of the record coupon `K` of C7(b) up to the
fixed factor `κ_K^k`. The record bank of `D.F` follows from three inputs on
these records (`RecordInputs_neutral`): finitely many rays of their pointwise powers
(read in `ℂ`), closed sums of pointwise powers that are units of one
finitely generated ring, and torsion ratios of the tag tables along partial
sums (`recordBank_of_neutral`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization
open scoped BigOperators Matrix Classical ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r)

/-- `m c_a = Tr(G_a σ(G_a)ᵀ)`, and one where this vanishes. -/
def recordWeight_neutral (a : D.F.Tag) : D.F.K' :=
  if Matrix.trace (D.F.G a * ((D.F.G a).map D.σ).transpose) = 0 then 1
  else Matrix.trace (D.F.G a * ((D.F.G a).map D.σ).transpose)

/-- Every record weight is nonzero. -/
theorem recordWeight_ne_zero_neutral (a : D.F.Tag) : recordWeight_neutral D a ≠ 0 := by
  unfold recordWeight_neutral
  split_ifs with h
  · exact one_ne_zero
  · exact h

/-- **The record** of a word of tags. -/
def chartRecord_neutral (k : ℕ) (w : Fin k → D.F.Tag) : D.F.K' :=
  if D.F.Matching w then
    (∏ t, recordWeight_neutral D (w t)) *
      (Matrix.trace (wordProd D.F.R k w) * D.σ (Matrix.trace (wordProd D.F.R k w)))
  else 0

/-- **The residual inputs of the record bank.** -/
structure RecordInputs_neutral where
  T0 : Finset D.F.K'
  rays : ∀ k, (projectiveRay ℂ '' Set.range (fun j : ℕ =>
    fun w : Fin k → D.F.Tag => D.F.φ (chartRecord_neutral D k w) ^ (j + 1))).Finite
  closed : ∀ k (j : ℕ), (∑ w : Fin k → D.F.Tag, chartRecord_neutral D k w ^ (j + 1)) ≠ 0 →
    IsRingUnit (Subring.closure (T0 : Set D.F.K')) (∑ w : Fin k → D.F.Tag, chartRecord_neutral D k w ^ (j + 1))
  tableTorsion : ∀ k, ChainTorsion k (D.F.traceTable k)

/-- A ring homomorphism commutes with traces of word products. -/
theorem trace_map_wordProd_neutral (σ : D.F.K' →+* D.F.K') (k : ℕ) (w : Fin k → D.F.Tag) :
    σ (Matrix.trace (wordProd D.F.R k w)) = Matrix.trace (wordProd (fun a => (D.F.R a).map σ) k w) := by
  simp only [Matrix.trace, Matrix.diag, map_sum]
  rw [← map_wordProd]
  rfl

/-- **The record bank** (for Lemma 38.5) from the residual inputs. -/
def recordBank_of_neutral (I : RecordInputs_neutral D) : RecordBank D.F := by
  let T2 : Finset D.F.K' := I.T0 ∪ {1} ∪
    Finset.univ.image (fun x : D.F.Tag × Fin C.s × Fin C.s => D.F.R x.1 x.2.1 x.2.2) ∪
    Finset.univ.image (fun x : D.F.Tag × Fin C.s × Fin C.s => D.σ (D.F.R x.1 x.2.1 x.2.2)) ∪
    Finset.univ.image (recordWeight_neutral D) ∪ Finset.univ.image (fun a => (recordWeight_neutral D a)⁻¹)
  let S := Subring.closure (T2 : Set D.F.K')
  have mem : ∀ z ∈ T2, z ∈ S := fun z hz => Subring.subset_closure hz
  have hT0 : Subring.closure (I.T0 : Set D.F.K') ≤ S :=
    Subring.closure_mono (fun z hz => by simp [T2, Finset.mem_coe.mp hz])
  have hR : ∀ a p p', D.F.R a p p' ∈ S := fun a p p' => mem _ (by
    simp only [T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, p, p'), rfl⟩))))
  have hRσ : ∀ a p p', D.σ (D.F.R a p p') ∈ S := fun a p p' => mem _ (by
    simp only [T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨(a, p, p'), rfl⟩)))
  have hmc : ∀ a, IsRingUnit S (recordWeight_neutral D a) := fun a =>
    ⟨recordWeight_ne_zero_neutral D a, mem _ (by
      simp only [T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨a, rfl⟩)), mem _ (by
      simp only [T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨a, rfl⟩)⟩
  have hone : (1 : D.F.K') ∈ T2 := by simp [T2]
  exact {
    T2 := T2
    σ := D.σ
    σ_conj := D.σ_conj
    R_mem := hR
    R_conj_mem := hRσ
    κ := 1
    κ_unit := ⟨one_ne_zero, mem _ hone, by rw [inv_one]; exact mem _ hone⟩
    mc := recordWeight_neutral D
    mc_unit := hmc
    W := chartRecord_neutral D
    W_eq := fun k w hm => by simp only [chartRecord_neutral, hm, ↓reduceIte, one_pow, one_mul]
    W_mem := fun k w => by
      unfold chartRecord_neutral
      split_ifs
      · refine S.mul_mem (S.prod_mem fun t _ => (hmc _).2.1) (S.mul_mem ?_ ?_)
        · exact trace_wordProd_mem D.F.R S hR k w
        · rw [trace_map_wordProd_neutral D D.σ]
          exact trace_wordProd_mem _ S (fun a p p' => hRσ a p p') k w
      · exact S.zero_mem
    rays := fun k => by
      refine SymPlGH.finite_projectiveRays_of_coefficientMap D.F.φ _ ?_
      refine (I.rays k).subset ?_
      rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      refine ⟨fun w => D.F.φ (chartRecord_neutral D k w) ^ (j + 1), ⟨j, rfl⟩, ?_⟩
      congr 1
      funext w
      simp [map_pow]
    closed := fun k j hne => isRingUnit_mono hT0 (I.closed k j hne)
    tableTorsion := I.tableTorsion }

end SymPlGH.Hardness.Ordinary
