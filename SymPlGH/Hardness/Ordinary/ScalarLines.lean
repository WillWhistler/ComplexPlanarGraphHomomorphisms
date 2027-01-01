module

public import SymPlGH.Hardness.Ordinary.ScalarFrame
public import SymPlGH.Hardness.Ordinary.GradedPump

/-!
# Corollary 31.5 for every irreducible set, and its use in (Corollary 31.5)

Lemma 10.8 (last paragraph) and Corollary 31.5,
item 2.

* `jFlat_zeroOrTorsion`: every irreducible set through `J` of matrices with
  a zero entry or root-of-unity ratios lies on the line `kJ` (the argument
  of `allOnesComponent_subset_scalar` applies to any irreducible set, not
  only to one chosen component).
* `actual_marked`: an actual binary is a nonzero multiple of an ordered
  two-mark value.
* `evenInFlat_of_torsion`: by Lemma 31.4, the scalar multiples of the
  even class matrices have a zero or torsion ratios.
* `ordinary_item_two`: Corollary 31.5 at a nonhard ordinary sheet with
  normalized diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.TwoSorted SymPlGH
open scoped BigOperators Matrix

section Flat

variable {X K : Type} [Fintype X] [Field K]

/-- **(Lemma 10.8), last paragraph**, for every irreducible set: an irreducible
set through `J` of `ZeroOrTorsion` matrices lies on `kJ`. -/
theorem irreducible_zeroOrTorsion_scalar [NumberField K] (S : Set (Matrix X X K))
    (hirr : @IsIrreducible _ (matrixFrameTopology X K) S) (hJ : frameOnes ∈ S)
    (hF : ∀ T ∈ S, ZeroOrTorsion T) : S ⊆ scalarLine frameOnes := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  have hsub : S ⊆ (⋃ p : X × X, hyperplane p) ∪ ⋃ N ∈ rootMatrices K X, lineThrough N := by
    rw [← zeroOrTorsion_eq]
    exact fun T hT => hF T hT
  let fin := rootMatrices_finite (K := K) (X := X)
  classical
  let t : Finset (Set (Matrix X X K)) :=
    (Finset.univ.image fun p : X × X => hyperplane p) ∪ fin.toFinset.image lineThrough
  have hcl : ∀ z ∈ t, IsClosed z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
      exact isClosed_hyperplane p
    · obtain ⟨N, -, rfl⟩ := Finset.mem_image.mp h
      exact isClosed_lineThrough N
  have hcov : S ⊆ ⋃₀ ↑t := by
    intro T hT
    rcases hsub hT with h | h
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
      exact ⟨hyperplane p, by simp [t], hp⟩
    · obtain ⟨N, hN⟩ := Set.mem_iUnion.mp h
      obtain ⟨hN, hT'⟩ := Set.mem_iUnion.mp hN
      refine ⟨lineThrough N, ?_, hT'⟩
      simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      exact Or.inr ⟨N, fin.mem_toFinset.mpr hN, rfl⟩
  obtain ⟨z, hz, hSz⟩ := isIrreducible_iff_sUnion_isClosed.mp hirr t hcl hcov
  rcases Finset.mem_union.mp hz with h | h
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
    have := hSz hJ
    simp [hyperplane, frameOnes] at this
  · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp h
    have hN' : N ∈ rootMatrices K X := by simpa using hN
    have hNne : ∀ i j, N i j ≠ 0 := by
      intro i j h0
      obtain ⟨k, hk, hp⟩ := hN' i j
      rw [h0, zero_pow hk.ne'] at hp
      exact zero_ne_one hp
    have hJN := hSz hJ
    intro T hT
    by_cases hX : Nonempty X
    · obtain ⟨x0⟩ := hX
      refine ⟨T x0 x0, ?_⟩
      ext i j
      have h1 := hSz hT (i, j) (x0, x0)
      have h2 := hJN (i, j) (x0, x0)
      simp only [frameOnes, one_mul] at h2
      simp only [Matrix.smul_apply, frameOnes, smul_eq_mul, mul_one]
      rw [← h2] at h1
      exact mul_right_cancel₀ (hNne x0 x0) h1
    · exact ⟨0, by ext i; exact absurd ⟨i⟩ hX⟩

/-- The zero-or-torsion locus is `J`-flat over a number field. -/
theorem jFlat_zeroOrTorsion [NumberField K] : JFlat {T : Matrix X X K | ZeroOrTorsion T} :=
  ⟨isClosed_zeroOrTorsion, fun T hT hJ hsub => irreducible_zeroOrTorsion_scalar T hT hJ hsub⟩

end Flat

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- An actual binary is a nonzero multiple of an ordered two-mark value of
the edge. -/
theorem actual_marked {T : Matrix (Fin q) (Fin q) P.field.K} (hT : Actual P T) :
    ∃ f ∈ ordinaryMarkedTensors (edge P) 2, ∃ u : P.field.Kˣ,
      ∀ x y, T x y = (u : P.field.K) * f ![x, y] := by
  obtain ⟨V, E, _, _, G, plane, W, hW, u, rfl⟩ := hT
  have hW' : W = fun _ => edge P := funext fun e => hW e
  subst hW'
  let A : Gad := ⟨V, E, G, plane⟩
  refine ⟨fun v => boundaryGraphValue A.toGraph (fun _ => edge P) (fun _ => 1) v,
    ⟨A.I, A.E, inferInstance, inferInstance, A.toGraph, A.toGraph_drawing, fun _ => edge P,
      fun _ => rfl, rfl⟩, u, ?_⟩
  intro x y
  have hv := Gad.toGraph_value A (edge P) ![x, y]
  simp only [Matrix.smul_apply, smul_eq_mul, TwoTerminal.coloredSignature_const]
  exact congrArg _ hv.symm

/-- The zero-free binary torsion of Lemma 31.4, at a presentation. -/
def BinaryTorsion (P : Presentation q) : Prop :=
  ∀ t ∈ ordinaryMarkedTensors (edge P) 2, (∀ x, t x ≠ 0) → HasTorsionRatios t

/-- **(for Corollary 31.5) ⇒ Corollary 31.5 input**: the scalar multiples of the
even class matrices have a zero entry or torsion ratios, and that set is
`J`-flat. -/
theorem evenInFlat_of_torsion (tors : BinaryTorsion P) :
    EvenInFlat (L := L) {T | ZeroOrTorsion T} := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  refine ⟨jFlat_zeroOrTorsion, ?_⟩
  intro E hE c
  by_cases hz : ∃ i j, (c • res P L E) i j = 0
  · exact Or.inl hz
  push Not at hz
  right
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hE.1
  have hc : c ≠ 0 := by
    intro h0
    exact hz ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩ (by simp [h0])
  have hEz : ∀ x y, E x y ≠ 0 := by
    intro x y h0
    apply hz (L.rowClass x) (L.rowClass y)
    rw [Matrix.smul_apply, ← eq_res_of_even hE.2.1 hE.2.2 x y, h0, smul_zero]
  have hfz : ∀ v, f v ≠ 0 := by
    intro v h0
    have e := hfu (v 0) (v 1)
    have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    rw [hv, h0, mul_zero] at e
    exact hEz _ _ e
  have htor := tors f hf hfz
  intro p p' _ _
  simp only [Matrix.smul_apply, smul_eq_mul, res]
  rw [hfu, hfu, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ u.ne_zero]
  exact htor _ _ (hfz _) (hfz _)

/-- **(Corollary 31.5)** at a nonhard ordinary sheet with normalized
diagonal, from Corollary 31.5: odd and even invertible class matrices lie
on finitely many lines, and the class matrix of an actual pump is
singular. -/
theorem ordinary_item_two (hdiag : ∀ a, L.core a a = 1) (tors : BinaryTorsion P) :
    (∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ Y ∈ oddMonoid P L, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G) ∧
    (∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ X ∈ evenMonoid P L, IsUnit X → ∃ G ∈ F, X ∈ scalarLine G) ∧
    (∀ t ∈ ordinaryExactTables (edge P) L.period, ∀ (N : Matrix (Fin q) (Fin q) ℝ) (c : ℂ),
      c ≠ 0 → IsPump N → t.map P.field.complexEmbedding = c • N.map Complex.ofRealHom →
        ¬ IsUnit (res P L t)) :=
  ⟨oddMonoid_finite_lines (evenInFlat_of_torsion tors),
    evenMonoid_finite_lines hdiag (evenInFlat_of_torsion tors),
    fun _ ht _ _ hc hN htN => res_not_isUnit_of_pump hdiag (evenInFlat_of_torsion tors) ht hc hN htN⟩

/-- Lemma 31.4 supplies `BinaryTorsion` at a nonhard presentation. -/
theorem binaryTorsion_of (L : OrdLift P) (ins : ScalarInsertion) (p96 : P96Binary) (p97 : P97)
    (grid : SymPlGH.Assembly.GridStructure) (nh : ¬ IsTuringHard P) : BinaryTorsion P :=
  fun t ht hz => scalar_binary_torsion ins p96 p97 (gridTheorem_of_gridStructure grid) P L nh t ht hz

end SymPlGH.Hardness.Ordinary
