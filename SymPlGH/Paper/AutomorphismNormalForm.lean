module

public import SymPlGH.Paper.Automorphism
public import SymPlGH.Paper.NormalForm.Basic

/-!
# The criterion of Theorem A is a property of the code

An isomorphism of fields `τ : K ≃+* K'`, applied to every entry, carries a normal form of a block to
a normal form of its image, with the same bits, indices and twins, `τ` of the scalar, the couplings,
the Hadamard factor, the magnitudes and the phases (`NormalForm.mapEquiv`,
`BipartiteNormalForm.mapEquiv`). Each clause is kept: `τ` maps roots of unity to roots of unity and
nonzero numbers to nonzero numbers; the Hadamard identity, the profiles and the two laws are
identities of field operations; a ratio of magnitudes is a root of unity exactly when its image is.
The Hadamard part of the image is `τ` of the Hadamard part, with the same multiplicities, and finite
type is kept by `τ` (`SymPlGH.Paper.finiteType_map_iff`). Hence a block has a normal form whose
Hadamard part has finite type exactly when its image has one, and the criterion of Theorem A holds
for a matrix exactly when it holds for its image (`satisfiesCriterion_map_iff`). For `K = K' = Qbar`
this is invariance under the automorphisms of `Qbar`, which are the restrictions of the
automorphisms of `ℂ` (`exists_qbarEquiv_restrict`); so whether the criterion holds depends only on
the matrix code of a presentation (`criterionHolds_iff_of_matrixCode_eq`).

The condition that two magnitudes differ by a root of unity only if they are equal is what makes the
statement true: with positive real magnitudes in its place the criterion would not be invariant.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Structure.Grid
open SymPlGH.Paper (NormalForm BipartiteNormalForm IsRootHadamard phaseProfile ProfileLaw SignLaw
  MagnitudesReduced HasNormalForm HasBipartiteNormalForm HasFiniteTypeNormalForm
  HasFiniteTypeBipartiteNormalForm supportAdjacency supportBlock IsIsolatedColour BlockCriterion
  SatisfiesCriterion CriterionHolds)

section FieldEquiv

variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K')

/-! ### One direction of each invariance -/

theorem hasNormalForm_map {X : Type} {A : X → X → K} (h : HasNormalForm A) :
    HasNormalForm fun x y => τ (A x y) :=
  let ⟨F⟩ := h; ⟨F.mapEquiv τ⟩

theorem hasBipartiteNormalForm_map {L R : Type} {B : L → R → K} (h : HasBipartiteNormalForm B) :
    HasBipartiteNormalForm fun x y => τ (B x y) :=
  let ⟨F⟩ := h; ⟨F.mapEquiv τ⟩

theorem hasFiniteTypeNormalForm_map {X : Type} {A : X → X → K} (h : HasFiniteTypeNormalForm A) :
    HasFiniteTypeNormalForm fun x y => τ (A x y) := by
  obtain ⟨F, n, hn, hft⟩ := h
  refine ⟨F.mapEquiv τ, n, F.admissible_mapEquiv τ hn, ?_⟩
  rw [F.hadamardPart_mapEquiv τ n]
  exact (SymPlGH.Paper.finiteType_map_iff _ (τ : K →+* K')).2 hft

theorem hasFiniteTypeBipartiteNormalForm_map {L R : Type} {B : L → R → K}
    (h : HasFiniteTypeBipartiteNormalForm B) :
    HasFiniteTypeBipartiteNormalForm fun x y => τ (B x y) := by
  obtain ⟨F, n, n', hn, hn', hft⟩ := h
  refine ⟨F.mapEquiv τ, n, n', F.rowAdmissible_mapEquiv τ hn, F.colAdmissible_mapEquiv τ hn', ?_⟩
  rw [F.hadamardPart_mapEquiv τ n n']
  exact (SymPlGH.Paper.finiteTypeBlock_map_iff _ (τ : K →+* K')).2 hft

theorem supportAdjacency_map {X : Type} (M : X → X → K) :
    supportAdjacency (fun x y => τ (M x y)) = supportAdjacency M := by
  ext x y
  simp only [supportAdjacency, SimpleGraph.fromRel_adj, ne_eq, map_eq_zero]

theorem supportBlock_map {X : Type} (M : X → X → K) (x : X) :
    supportBlock (fun x y => τ (M x y)) x = supportBlock M x := by
  simp only [supportBlock, supportAdjacency_map]

theorem blockCriterion_map {X : Type} {M : X → X → K} {C : Set X} (h : BlockCriterion M C) :
    BlockCriterion (fun x y => τ (M x y)) C := by
  rcases h with ⟨x, hC, h0⟩ | h | ⟨side, hside, h⟩
  · exact .inl ⟨x, hC, show τ (M x x) = 0 by rw [h0, map_zero]⟩
  · exact .inr (.inl (hasFiniteTypeNormalForm_map τ h))
  · exact .inr (.inr ⟨side, fun x y hxy => show τ (M x y) = 0 by rw [hside x y hxy, map_zero],
      hasFiniteTypeBipartiteNormalForm_map τ h⟩)

theorem satisfiesCriterion_map {X : Type} {M : X → X → K} (h : SatisfiesCriterion M) :
    SatisfiesCriterion fun x y => τ (M x y) := fun x => by
  rw [supportBlock_map]
  exact blockCriterion_map τ (h x)

end FieldEquiv

/-! ### Invariance -/

section Invariance

variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K')

theorem symm_comp_eq {X Y : Type} (A : X → Y → K) : (fun x y => τ.symm (τ (A x y))) = A := by
  funext x y
  simp

/-- **A block has a normal form exactly when its image under an isomorphism of fields has one.** -/
theorem hasNormalForm_map_iff {X : Type} (A : X → X → K) :
    HasNormalForm (fun x y => τ (A x y)) ↔ HasNormalForm A :=
  ⟨fun h => symm_comp_eq τ A ▸ hasNormalForm_map τ.symm h, hasNormalForm_map τ⟩

/-- The same for bipartite blocks. -/
theorem hasBipartiteNormalForm_map_iff {L R : Type} (B : L → R → K) :
    HasBipartiteNormalForm (fun x y => τ (B x y)) ↔ HasBipartiteNormalForm B :=
  ⟨fun h => symm_comp_eq τ B ▸ hasBipartiteNormalForm_map τ.symm h, hasBipartiteNormalForm_map τ⟩

/-- **A block has a normal form whose Hadamard part has finite type exactly when its image under an
isomorphism of fields has one.** -/
theorem hasFiniteTypeNormalForm_map_iff {X : Type} (A : X → X → K) :
    HasFiniteTypeNormalForm (fun x y => τ (A x y)) ↔ HasFiniteTypeNormalForm A :=
  ⟨fun h => symm_comp_eq τ A ▸ hasFiniteTypeNormalForm_map τ.symm h, hasFiniteTypeNormalForm_map τ⟩

/-- The same for bipartite blocks. -/
theorem hasFiniteTypeBipartiteNormalForm_map_iff {L R : Type} (B : L → R → K) :
    HasFiniteTypeBipartiteNormalForm (fun x y => τ (B x y)) ↔ HasFiniteTypeBipartiteNormalForm B :=
  ⟨fun h => symm_comp_eq τ B ▸ hasFiniteTypeBipartiteNormalForm_map τ.symm h,
    hasFiniteTypeBipartiteNormalForm_map τ⟩

/-- **The criterion of Theorem A is invariant under isomorphisms of fields**: it holds for a matrix
exactly when it holds for the image of the matrix. -/
theorem satisfiesCriterion_map_iff {X : Type} (M : X → X → K) :
    SatisfiesCriterion (fun x y => τ (M x y)) ↔ SatisfiesCriterion M :=
  ⟨fun h => symm_comp_eq τ M ▸ satisfiesCriterion_map τ.symm h, satisfiesCriterion_map τ⟩

end Invariance

/-- **The criterion of Theorem A is invariant under the automorphisms of `ℂ`**: for an automorphism
`τ` of `ℂ` and its restriction `τ'` to the algebraic numbers along the fixed embedding, a matrix of
algebraic numbers satisfies the criterion exactly when its image under `τ'` does. -/
theorem satisfiesCriterion_complexEquiv_iff (τ : ℂ ≃+* ℂ) :
    ∃ τ' : Qbar ≃+* Qbar,
      (∀ x, SymPlGH.Bridge.qbarComplexEmbedding (τ' x) =
        τ (SymPlGH.Bridge.qbarComplexEmbedding x)) ∧
      ∀ {X : Type} (M : X → X → Qbar),
        SatisfiesCriterion (fun x y => τ' (M x y)) ↔ SatisfiesCriterion M := by
  obtain ⟨τ', hτ'⟩ := exists_qbarEquiv_restrict τ
  exact ⟨τ', hτ', fun M => satisfiesCriterion_map_iff τ' M⟩

/-- **The criterion of Theorem A is a property of the matrix code**: two presentations with the same
code both satisfy it or both fail it. -/
theorem criterionHolds_iff_of_matrixCode_eq {q : ℕ} {P Q : Presentation q}
    (h : matrixCode P = matrixCode Q) : CriterionHolds P ↔ CriterionHolds Q :=
  iff_of_matrixCode_eq (fun M => SatisfiesCriterion M) (fun τ M => satisfiesCriterion_map_iff τ M) h

/-- **The criterion of Theorem A does not depend on the embedding of the field**: re-embedding a
presentation along any embedding of its field into `Qbar` keeps it. -/
theorem criterionHolds_reembed {q : ℕ} (P : Presentation q) (σ : P.field.K →+* Qbar) :
    SatisfiesCriterion (fun x y => σ (P.interaction.table x y)) ↔ CriterionHolds P := by
  obtain ⟨τ, hτ⟩ := exists_qbarEquiv_of_field P.field σ
  have e : (fun x y => σ (P.interaction.table x y)) = fun x y => τ (P.denotation.table x y) :=
    funext fun x => funext fun y => (hτ _).symm
  rw [e]
  exact satisfiesCriterion_map_iff τ _

end SymPlGH.Paper
