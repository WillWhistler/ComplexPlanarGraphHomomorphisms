module

public import SymPlGH.Paper.Classification.B3Parts
public import SymPlGH.Paper.Classification.B3PartsBipartite
public import SymPlGH.Paper.Classification.B3Chain
public import SymPlGH.Paper.Classification.B3Reduces
public import SymPlGH.Paper.Classification.TheoremsBasic

/-!
# Every Hadamard part of the normal form of the proof, in both directions

The chain of the proof of Theorem B gives a normal form `F` of the block and
a Hadamard part `D₀` of it whose problem and that of the block reduce to each
other. Every Hadamard part `D` of `F` has power sums proportional to those of
`D₀` at every degree, with a nonzero constant: both are a factor times the
multipliers of the profile law, the factor nonzero off the vanishing degrees,
and both vanish at a vanishing degree. So the problems of `D` and of `D₀`
reduce to each other (the identity after Lemma 3.2), and by composition so do
those of `D` and of the block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper

/-- Off the vanishing degrees, the multipliers of the twins of a side and
those of any profile law of the same phases and magnitudes differ by one
nonzero factor. -/
theorem Twins.multiplier_proportional {bits order : ℕ} (T : Twins bits order)
    (hP : ProfileLaw T.phase T.magnitude) (d : ℕ) (hv : ¬ T.Vanishes d) :
    ∃ γ : Qbar, γ ≠ 0 ∧ ∀ b, T.multiplier d b = γ * hP.multiplier b d := by
  obtain ⟨a₀, ha₀⟩ := not_forall.1 (mt (T.vanishes_iff d).2 hv)
  have e : ∀ a, T.multiplier d a • T.profileVector d = hP.multiplier a d • hP.vector d :=
    fun a => (T.phaseProfile_zero a d).symm.trans (hP.profile_eq a d)
  have hT0 : T.multiplier d a₀ ≠ 0 := fun h0 => ha₀ (by rw [T.phaseProfile_zero, h0, zero_smul])
  have hπ : T.profileVector d ≠ 0 := fun h0 => ha₀ (by rw [T.phaseProfile_zero, h0, smul_zero])
  have hP0 : hP.multiplier a₀ d ≠ 0 := fun h0 => ha₀ (by rw [hP.profile_eq, h0, zero_smul])
  refine ⟨T.multiplier d a₀ / hP.multiplier a₀ d, div_ne_zero hT0 hP0, fun b => ?_⟩
  have hv' : hP.vector d = (T.multiplier d a₀ / hP.multiplier a₀ d) • T.profileVector d := by
    rw [div_eq_mul_inv, mul_comm, mul_smul, e a₀, smul_smul, inv_mul_cancel₀ hP0, one_smul]
  have hb := e b
  rw [hv', smul_smul] at hb
  exact (smul_left_injective Qbar hπ hb).trans (mul_comm _ _)

/-- The power sums of a Hadamard part of a side and those of a Hadamard part
in the sense of the proof are proportional at every degree, with a nonzero
constant. -/
theorem Twins.proportional_of_moments {bits order : ℕ} (T : Twins bits order) {t : ℕ}
    {ψ : Fin order → Fin t → Qbar} {p : ℕ → Qbar} (h : T.HasPowerSums ψ p)
    (hP : ProfileLaw T.phase T.magnitude) {c : ℕ → Qbar} {μ : Fin order → ℕ → Qbar}
    (hc : ∀ d, d ∉ vanishingDegrees T.phase T.magnitude → c d ≠ 0)
    (hμZ : ∀ d ∈ vanishingDegrees T.phase T.magnitude, ∀ b, μ b d = 0)
    (hμ : ∀ b d, μ b d = c d * hP.multiplier b d) (d : ℕ) :
    ∃ κ : Qbar, κ ≠ 0 ∧ ∀ b, μ b d = κ * ∑ k, ψ b k ^ d := by
  have hZ : d ∈ vanishingDegrees T.phase T.magnitude ↔ T.Vanishes d := (T.vanishes_iff d).symm
  by_cases hv : T.Vanishes d
  · refine ⟨1, one_ne_zero, fun b => ?_⟩
    rw [hμZ d (hZ.2 hv) b, h.2 d b, T.multiplier_vanishing d hv b, mul_zero, mul_zero]
  · obtain ⟨γ, hγ, hm⟩ := T.multiplier_proportional hP d hv
    have hcd : c d ≠ 0 := hc d (fun hd => hv (hZ.1 hd))
    have hpd : p d ≠ 0 := h.1 d hv
    refine ⟨c d / (p d * γ), div_ne_zero hcd (mul_ne_zero hpd hγ), fun b => ?_⟩
    rw [hμ b d, h.2 d b, hm b]
    field_simp

/-- **A Hadamard part and a Hadamard part in the sense of the proof reduce to
each other**, nonbipartite blocks: `Q` a Hadamard part of a normal form `F`,
`D` a Hadamard part of the same normal form read in the working definitions. -/
theorem HadamardPart.nonempty_queries_of_isHadamardPartOf {X : Type}
    {A : X → X → Qbar} {F : SymPlGH.Classification.NormalForm A} {n m : ℕ} {Q : Presentation n}
    {D : Presentation m} (S : HadamardPart F Q.denotation.table)
    (hD : F.toPaper.IsHadamardPartOf (Matrix.of D.denotation.table)) :
    Nonempty (PublicFiniteQuery Q D) ∧ Nonempty (PublicFiniteQuery D Q) := by
  obtain ⟨T, c, hc, hZ, hμ⟩ := hD
  refine nonempty_expansionQueries Q D S.twinned.toExpansion T fun d => ?_
  obtain ⟨κ, hκ, h⟩ := F.twins.proportional_of_moments S.powerSums F.twins.profileLaw hc hZ hμ d
  exact ⟨κ, hκ, fun b => (h b).trans (congrArg (κ * ·)
    (S.twinned.powerSum_toExpansion b d).symm)⟩

/-- **A Hadamard part and a Hadamard part in the sense of the proof reduce to
each other**, bipartite blocks, through the problems of their bipartite
doubles. -/
theorem BipartiteHadamardPart.nonempty_queries_of_isHadamardPartOf {L R : Type}
    {B : L → R → Qbar} {Fb : SymPlGH.Classification.BipartiteNormalForm B}
    {l r l₀ r₀ : ℕ} (F F₀ : ExactFieldPresentation) (D : Fin l → Fin r → F.K)
    (B₀ : Fin l₀ → Fin r₀ → F₀.K)
    (S : BipartiteHadamardPart Fb fun x y => F.intoQbar (D x y))
    (hD : Fb.toPaper.IsHadamardPartOf (Matrix.of fun x y => F₀.intoQbar (B₀ x y))) :
    Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F D)
        (SymPlGH.Paper.bipartiteDouble F₀ B₀)) ∧
      Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F₀ B₀)
        (SymPlGH.Paper.bipartiteDouble F D)) := by
  obtain ⟨T, c, c', ⟨hc, hZ, hμ⟩, ⟨hc', hZ', hμ'⟩⟩ := hD
  have propR := fun d => Fb.rows.proportional_of_moments S.rowPowerSums Fb.rows.profileLaw
    hc hZ hμ d
  have propC := fun d => Fb.cols.proportional_of_moments S.colPowerSums Fb.cols.profileLaw
    hc' hZ' hμ' d
  refine ⟨nonempty_blockExpansionQuery F F₀ D B₀ S.twinned.toExpansion T (fun d => ?_) (fun d => ?_),
    nonempty_blockExpansionQuery F₀ F B₀ D T S.twinned.toExpansion (fun d => ?_) (fun d => ?_)⟩
  · obtain ⟨κ, hκ, h⟩ := propR d
    refine ⟨κ⁻¹, fun i => ?_⟩
    refine (S.twinned.rowPowerSum_toExpansion i d).trans ?_
    refine Eq.trans ?_ (congrArg (κ⁻¹ * ·) (h i)).symm
    rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  · obtain ⟨κ, hκ, h⟩ := propC d
    refine ⟨κ⁻¹, fun j => ?_⟩
    refine (S.twinned.colPowerSum_toExpansion j d).trans ?_
    refine Eq.trans ?_ (congrArg (κ⁻¹ * ·) (h j)).symm
    rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  · obtain ⟨κ, -, h⟩ := propR d
    exact ⟨κ, fun i => (h i).trans (congrArg (κ * ·) (S.twinned.rowPowerSum_toExpansion i d).symm)⟩
  · obtain ⟨κ, -, h⟩ := propC d
    exact ⟨κ, fun j => (h j).trans (congrArg (κ * ·) (S.twinned.colPowerSum_toExpansion j d).symm)⟩

end SymPlGH.Classification
