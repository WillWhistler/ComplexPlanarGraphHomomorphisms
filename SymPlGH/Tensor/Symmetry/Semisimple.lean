module

public import SymPlGH.Tensor.Symmetry.Spectral
public import SymPlGH.Literature.CompactOpeningOrthogonalSum
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks

/-!
# Orthogonal decomposition into scalar-simple objects

Section 13 and Theorem 13.32: the identity splits into minimal projections in its endomorphism algebra, and
each corresponding range has scalar endomorphisms, since a nonscalar self-adjoint matrix would split it
further by spectral projections; so there are orthonormal systems of inclusions for each simple type.

For a complex dagger category with faithful positive row states, finite-dimensional
endomorphism spaces and ranges of self-adjoint idempotents, every object is a finite
direct sum of scalar-simple objects with isometric inclusions
(`exists_orthogonalDecomposition`). The proof is by induction on the dimension of the
endomorphism space: an object whose endomorphisms are not all scalars has a non-scalar
self-adjoint endomorphism (`exists_selfAdjoint_nonscalar`), hence a nontrivial
self-adjoint spectral projection (`exists_projection_of_nonscalar`), and both ranges have
smaller endomorphism spaces (`finrank_range_lt`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- Ranges of self-adjoint idempotents exist. -/
def HasProjectionRanges (d : ComplexDagger C) : Prop :=
  ∀ (X : C) (q : X ⟶ X), q ≫ q = q → d.adjoint q = q →
    ∃ (Y : C) (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧ p ≫ i = q

/-- In an idempotent-complete category every idempotent has a range. -/
theorem hasProjectionRanges_of_isIdempotentComplete [IsIdempotentComplete C] :
    HasProjectionRanges d := by
  intro X q idem _
  obtain ⟨Y, i, p, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X q idem
  exact ⟨Y, i, p, h₁, h₂⟩

/-- A split summand whose projection is not the identity has a smaller endomorphism space. -/
theorem finrank_range_lt {X Y : C} [FiniteDimensional ℂ (X ⟶ X)] (i : Y ⟶ X) (p : X ⟶ Y)
    (ip : i ≫ p = 𝟙 Y) (ne : p ≫ i ≠ 𝟙 X) :
    FiniteDimensional ℂ (Y ⟶ Y) ∧
      Module.finrank ℂ (Y ⟶ Y) < Module.finrank ℂ (X ⟶ X) := by
  let φ : (Y ⟶ Y) →ₗ[ℂ] (X ⟶ X) :=
    { toFun := fun g => p ≫ g ≫ i
      map_add' := fun g h => by simp only [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c g => by simp only [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
  have key : ∀ g : Y ⟶ Y, i ≫ (p ≫ g ≫ i) ≫ p = g := by
    intro g
    simp only [Category.assoc, ip, Category.comp_id]
    rw [← Category.assoc, ip, Category.id_comp]
  have inj : Function.Injective φ := by
    intro g h eq
    rw [← key g, ← key h]
    exact congrArg (fun k => i ≫ k ≫ p) eq
  have notTop : LinearMap.range φ ≠ ⊤ := by
    intro top
    obtain ⟨g, hg⟩ := (LinearMap.range_eq_top.mp top) (𝟙 X)
    apply ne
    have e1 : p ≫ g ≫ i = 𝟙 X := hg
    calc p ≫ i = (p ≫ g ≫ i) ≫ p ≫ i := by rw [e1, Category.id_comp]
      _ = p ≫ g ≫ (i ≫ p) ≫ i := by simp only [Category.assoc]
      _ = 𝟙 X := by rw [ip, Category.id_comp, e1]
  have fd : FiniteDimensional ℂ (Y ⟶ Y) := Module.Finite.of_injective φ inj
  refine ⟨fd, ?_⟩
  rw [← LinearMap.finrank_range_of_inj inj]
  exact Submodule.finrank_lt notTop

omit [Linear ℂ C] in
/-- Two complementary split summands with finite decompositions decompose the whole object. -/
theorem FiniteDecomposition.ofSplit {I : Type*} {L : I → C} {X Y₁ Y₂ : C}
    (i₁ : Y₁ ⟶ X) (p₁ : X ⟶ Y₁) (i₂ : Y₂ ⟶ X)
    (p₂ : X ⟶ Y₂) (h₁ : i₁ ≫ p₁ = 𝟙 Y₁) (h₂ : i₂ ≫ p₂ = 𝟙 Y₂) (h₁₂ : i₁ ≫ p₂ = 0)
    (h₂₁ : i₂ ≫ p₁ = 0) (htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) {n₁ n₂ : ℕ}
    (D₁ : FiniteDecomposition L Y₁ n₁) (D₂ : FiniteDecomposition L Y₂ n₂) :
    Nonempty (FiniteDecomposition L X (n₁ + n₂)) := by
  classical
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let lab : Fin n₁ ⊕ Fin n₂ → I := Sum.elim D₁.label D₂.label
  let inS : ∀ s, L (lab s) ⟶ X
    | .inl a => D₁.into a ≫ i₁
    | .inr b => D₂.into b ≫ i₂
  let outS : ∀ s, X ⟶ L (lab s)
    | .inl a => p₁ ≫ D₁.out a
    | .inr b => p₂ ≫ D₂.out b
  have diag : ∀ s, inS s ≫ outS s = 𝟙 _
    | .inl a => by
      change (D₁.into a ≫ i₁) ≫ p₁ ≫ D₁.out a = _
      rw [Category.assoc, ← Category.assoc i₁, h₁, Category.id_comp]
      exact D₁.diagonal a
    | .inr b => by
      change (D₂.into b ≫ i₂) ≫ p₂ ≫ D₂.out b = _
      rw [Category.assoc, ← Category.assoc i₂, h₂, Category.id_comp]
      exact D₂.diagonal b
  have off : ∀ s s', s ≠ s' → inS s ≫ outS s' = 0
    | .inl a, .inl a', h => by
      change (D₁.into a ≫ i₁) ≫ p₁ ≫ D₁.out a' = 0
      rw [Category.assoc, ← Category.assoc i₁, h₁, Category.id_comp,
        D₁.offDiagonal a a' (fun eq => h (congrArg Sum.inl eq))]
    | .inr b, .inr b', h => by
      change (D₂.into b ≫ i₂) ≫ p₂ ≫ D₂.out b' = 0
      rw [Category.assoc, ← Category.assoc i₂, h₂, Category.id_comp,
        D₂.offDiagonal b b' (fun eq => h (congrArg Sum.inr eq))]
    | .inl a, .inr b', _ => by
      change (D₁.into a ≫ i₁) ≫ p₂ ≫ D₂.out b' = 0
      rw [Category.assoc, ← Category.assoc i₁, h₁₂, Limits.zero_comp, Limits.comp_zero]
    | .inr b, .inl a', _ => by
      change (D₂.into b ≫ i₂) ≫ p₁ ≫ D₁.out a' = 0
      rw [Category.assoc, ← Category.assoc i₂, h₂₁, Limits.zero_comp, Limits.comp_zero]
  have tot : ∑ s, outS s ≫ inS s = 𝟙 X := by
    rw [Fintype.sum_sum_type]
    change (∑ a, (p₁ ≫ D₁.out a) ≫ D₁.into a ≫ i₁) + ∑ b, (p₂ ≫ D₂.out b) ≫ D₂.into b ≫ i₂ = _
    have r₁ : (∑ a, (p₁ ≫ D₁.out a) ≫ D₁.into a ≫ i₁) = p₁ ≫ i₁ := by
      have e : p₁ ≫ (∑ a, D₁.out a ≫ D₁.into a) ≫ i₁ =
          ∑ a, (p₁ ≫ D₁.out a) ≫ D₁.into a ≫ i₁ := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [← e, D₁.total, Category.id_comp]
    have r₂ : (∑ b, (p₂ ≫ D₂.out b) ≫ D₂.into b ≫ i₂) = p₂ ≫ i₂ := by
      have e : p₂ ≫ (∑ b, D₂.out b ≫ D₂.into b) ≫ i₂ =
          ∑ b, (p₂ ≫ D₂.out b) ≫ D₂.into b ≫ i₂ := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [← e, D₂.total, Category.id_comp]
    rw [r₁, r₂, htot]
  refine ⟨{ label := fun k => lab (e.symm k)
            into := fun k => inS (e.symm k)
            out := fun k => outS (e.symm k)
            diagonal := fun k => diag (e.symm k)
            offDiagonal := fun k k' h => off _ _ (fun eq => h (e.symm.injective eq))
            total := ?_ }⟩
  rw [← tot]
  exact Equiv.sum_comp e.symm (fun s => outS s ≫ inS s)

/-- The scalar-simple objects, as labels of decompositions. -/
abbrev simpleLabel (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] :=
  fun Y : {Y : C // ScalarSimple Y} => Y.val

/-- The empty decomposition of a zero object. -/
def emptyDecomposition {I : Type*} {L : I → C} {X : C} (z : 𝟙 X = 0) :
    FiniteDecomposition L X 0 where
  label := Fin.elim0
  into i := i.elim0
  out i := i.elim0
  diagonal i := i.elim0
  offDiagonal i := i.elim0
  total := by simp [z]

/-- A scalar-simple object decomposes as itself. -/
def singleDecomposition (X : C) (hs : ScalarSimple X) : FiniteDecomposition (simpleLabel C) X 1 where
  label _ := ⟨X, hs⟩
  into _ := 𝟙 X
  out _ := 𝟙 X
  diagonal _ := Category.comp_id _
  offDiagonal i j h := absurd (Subsingleton.elim i j) h
  total := by simp

/-- **Decomposition into scalar simples** (Opening, introduction). -/
theorem exists_decomposition (rows : ∀ A : C, d.RowState A)
    (fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A)) (ranges : HasProjectionRanges d) (X : C) :
    ∃ n, Nonempty (FiniteDecomposition (simpleLabel C) X n) := by
  suffices H : ∀ N : ℕ, ∀ X : C, Module.finrank ℂ (X ⟶ X) ≤ N →
      ∃ n, Nonempty (FiniteDecomposition (simpleLabel C) X n) from H _ X le_rfl
  intro N
  induction N with
  | zero =>
    intro X hX
    have : Module.finrank ℂ (X ⟶ X) = 0 := Nat.le_zero.mp hX
    have := fin X
    have z : 𝟙 X = 0 := by
      have := Module.finrank_zero_iff.mp ‹Module.finrank ℂ (X ⟶ X) = 0›
      exact Subsingleton.elim _ _
    exact ⟨0, ⟨emptyDecomposition z⟩⟩
  | succ N ih =>
    intro X hX
    have := fin X
    by_cases zero : 𝟙 X = 0
    · exact ⟨0, ⟨emptyDecomposition zero⟩⟩
    by_cases scalar : ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X
    · have hs : ScalarSimple X := ⟨zero, scalar⟩
      exact ⟨1, ⟨singleDecomposition X hs⟩⟩
    push Not at scalar
    obtain ⟨f, hf⟩ := scalar
    obtain ⟨h, sa, nonscalar⟩ := exists_selfAdjoint_nonscalar (d := d) f hf
    obtain ⟨q, idem, qsa, q0, q1⟩ := exists_projection_of_nonscalar (rows X) h sa nonscalar
    have cidem : (𝟙 X - q) ≫ (𝟙 X - q) = 𝟙 X - q := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, idem, sub_self, sub_zero]
    have csa : d.adjoint (𝟙 X - q) = 𝟙 X - q := by rw [map_sub, d.adjoint_id, qsa]
    obtain ⟨Y₁, i₁, p₁, ip₁, pi₁⟩ := ranges X q idem qsa
    obtain ⟨Y₂, i₂, p₂, ip₂, pi₂⟩ := ranges X (𝟙 X - q) cidem csa
    have lt₁ := finrank_range_lt i₁ p₁ ip₁ (by rw [pi₁]; exact q1)
    have lt₂ := finrank_range_lt i₂ p₂ ip₂ (by
      rw [pi₂]; intro e; apply q0
      have := congrArg (fun g => 𝟙 X - g) e
      simpa using this)
    obtain ⟨n₁, ⟨D₁⟩⟩ := ih Y₁ (Nat.lt_succ_iff.mp (lt_of_lt_of_le lt₁.2 hX))
    obtain ⟨n₂, ⟨D₂⟩⟩ := ih Y₂ (Nat.lt_succ_iff.mp (lt_of_lt_of_le lt₂.2 hX))
    have iq : i₁ ≫ q = i₁ := by rw [← pi₁, ← Category.assoc, ip₁, Category.id_comp]
    have iq' : i₂ ≫ q = 0 := by
      have e : i₂ ≫ (𝟙 X - q) = i₂ := by rw [← pi₂, ← Category.assoc, ip₂, Category.id_comp]
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_self] at e
      exact e
    have h₁₂ : i₁ ≫ p₂ = 0 := by
      calc i₁ ≫ p₂ = i₁ ≫ (p₂ ≫ i₂) ≫ p₂ := by rw [Category.assoc, ip₂, Category.comp_id]
        _ = 0 := by
          rw [pi₂, ← Category.assoc, Preadditive.comp_sub, Category.comp_id, iq, sub_self,
            Limits.zero_comp]
    have h₂₁ : i₂ ≫ p₁ = 0 := by
      calc i₂ ≫ p₁ = i₂ ≫ (p₁ ≫ i₁) ≫ p₁ := by rw [Category.assoc, ip₁, Category.comp_id]
        _ = 0 := by rw [pi₁, ← Category.assoc, iq', Limits.zero_comp]
    exact ⟨n₁ + n₂, FiniteDecomposition.ofSplit i₁ p₁ i₂ p₂ ip₁ ip₂ h₁₂ h₂₁
      (by rw [pi₁, pi₂, add_sub_cancel]) D₁ D₂⟩

/-- **Orthogonal decomposition into scalar simples**: the inclusions are isometries and the
projections their adjoints (Opening, introduction: "orthonormal systems of inclusions"). -/
theorem exists_orthogonalDecomposition (rows : ∀ A : C, d.RowState A)
    (fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A)) (ranges : HasProjectionRanges d) (X : C) :
    ∃ (n : ℕ) (D : FiniteDecomposition (simpleLabel C) X n),
      ∀ j, D.out j = d.adjoint (D.into j) := by
  obtain ⟨n, ⟨D⟩⟩ := exists_decomposition rows fin ranges X
  obtain ⟨E, -, orth⟩ := D.exists_orthogonal (fun k => k.property) rows
  exact ⟨n, E, orth⟩

end SymPlGH.Tensor.Symmetry
