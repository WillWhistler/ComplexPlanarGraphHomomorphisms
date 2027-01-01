module

public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Evaluation.Odd.Realization

/-!
# Typed realization of one alphabet in another, and finite type

Theorem 15.22 (the collection of the record: an actual tensor is a member up to a nonzero scalar,
and every finite sublist has whole finite type), Lemma 15.6 (supported actual maps: restrictions of actual maps
to ranges of actual projections).

A typed realization of an alphabet `A` in an alphabet `B` sends each letter `a` of `A` to a word
`letterWord a` of `B` with an isometry `ι_a` from the coordinates of `a` into those of the word,
whose range projection is a multiple of the reading of a `B`-diagram, and each specified map of
`A` to a multiple of a compression `ι^* F ι` of a `B`-diagram `F`. Then:

* `realize`, `chart`: the realized word and the chart of a word, letter by letter;
* `chart_isometry`, `chart_range`: the chart of every word is an isometry whose range projection
  is a multiple of a `B`-diagram;
* `TypedRealization.compress`: every `A`-diagram reads as a multiple of the compression of a
  `B`-diagram;
* `TypedRealization.rays_finite`: if the `B`-diagrams between two realized words lie on finitely
  many rays, so do the `A`-diagrams between the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
  SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {L M : Type} (A : Alphabet L) (B : Alphabet M)

/-- **A typed realization** of `A` in `B`. -/
structure TypedRealization where
  letterWord : L → Word M
  iota : ∀ a, Matrix (Index B.dim (letterWord a)) (Fin (A.dim a)) ℂ
  iso : ∀ a, (iota a)ᴴ * iota a = 1
  range : ∀ a, ∃ (F : Diagram B.Gen (letterWord a) (letterWord a)) (c : ℂ),
    iota a * (iota a)ᴴ = c • B.read' F

namespace TypedRealization

variable {A B} (T : TypedRealization A B)

/-- The realized word. -/
def realize : Word L → Word M
  | .empty => .empty
  | .letter a => T.letterWord a
  | .tensor X Y => .tensor (realize X) (realize Y)

/-- The chart of a word. -/
def chart : (X : Word L) → Matrix (Index B.dim (T.realize X)) (Index A.dim X) ℂ
  | .empty => (1 : Matrix Unit Unit ℂ)
  | .letter a => T.iota a
  | .tensor X Y => chart X ⊗ₖ chart Y

/-- The chart of every word is an isometry. -/
theorem chart_isometry : ∀ X : Word L, (T.chart X)ᴴ * T.chart X = 1
  | .empty => by
    change (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ)
    simp
  | .letter a => T.iso a
  | .tensor X Y => by
    change (T.chart X ⊗ₖ T.chart Y)ᴴ * (T.chart X ⊗ₖ T.chart Y) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, chart_isometry X, chart_isometry Y,
      one_kronecker_one]

/-- The range projection of the chart of every word is a multiple of the reading of a diagram. -/
theorem chart_range : ∀ X : Word L, ∃ (F : Diagram B.Gen (T.realize X) (T.realize X)) (c : ℂ),
    T.chart X * (T.chart X)ᴴ = c • B.read' F
  | .empty => ⟨.id _, 1, by
      change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
      simp⟩
  | .letter a => T.range a
  | .tensor X Y => by
    obtain ⟨F, c, hF⟩ := chart_range X
    obtain ⟨G, d, hG⟩ := chart_range Y
    refine ⟨.tensor F G, c * d, ?_⟩
    change (T.chart X ⊗ₖ T.chart Y) * (T.chart X ⊗ₖ T.chart Y)ᴴ = (c * d) • (B.read' F ⊗ₖ B.read' G)
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hF, hG, smul_kronecker, kronecker_smul, smul_smul]

/-- The specified maps of `A` are compressions. -/
def Realizes : Prop :=
  ∀ {X Y : Word L} (g : A.Gen X Y), ∃ (F : Diagram B.Gen (T.realize X) (T.realize Y)) (c : ℂ),
    A.read g = c • ((T.chart Y)ᴴ * B.read' F * T.chart X)

/-- The reassociation permutation intertwines triple Kronecker products. -/
theorem ofEquiv_assoc_kronecker {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (P : Matrix α' α ℂ) (Q : Matrix β' β ℂ) (R : Matrix γ' γ ℂ) :
    ofEquiv (Equiv.prodAssoc α' β' γ') * ((P ⊗ₖ Q) ⊗ₖ R) =
      (P ⊗ₖ (Q ⊗ₖ R)) * ofEquiv (Equiv.prodAssoc α β γ) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- The unit-on-the-left permutation intertwines `1 ⊗ₖ P` with `P`. -/
theorem ofEquiv_uniqueProd_kronecker {α α' : Type} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (P : Matrix α' α ℂ) :
    ofEquiv (Equiv.uniqueProd α' Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) =
      P * ofEquiv (Equiv.uniqueProd α Unit) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext a ⟨u, a'⟩
  simp [kroneckerMap_apply]

/-- The unit-on-the-right permutation intertwines `P ⊗ₖ 1` with `P`. -/
theorem ofEquiv_prodUnique_kronecker {α α' : Type} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (P : Matrix α' α ℂ) :
    ofEquiv (Equiv.prodUnique α' Unit) * (P ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      P * ofEquiv (Equiv.prodUnique α Unit) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext a ⟨a', u⟩
  simp [kroneckerMap_apply]

/-- A coherence map `K_B` natural for the charts reads back as `K_A`. -/
theorem compress_natural {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq m] [DecidableEq m'] {ιX : Matrix n' n ℂ} {ιY : Matrix m' m ℂ} (iso : ιYᴴ * ιY = 1)
    {KA : Matrix m n ℂ} {KB : Matrix m' n' ℂ} (nat : KB * ιX = ιY * KA) :
    KA = (1 : ℂ) • (ιYᴴ * KB * ιX) := by
  rw [one_smul, Matrix.mul_assoc, nat, ← Matrix.mul_assoc, iso, Matrix.one_mul]

/-- **Every `A`-diagram reads as a multiple of a compression of a `B`-diagram.** -/
theorem compress (real : T.Realizes) : ∀ {X Y : Word L} (D : Diagram A.Gen X Y),
    ∃ (F : Diagram B.Gen (T.realize X) (T.realize Y)) (c : ℂ),
      A.read' D = c • ((T.chart Y)ᴴ * B.read' F * T.chart X)
  | _, _, .gen g => real g
  | _, _, .id X => by
    obtain ⟨F, c, hF⟩ := T.chart_range X
    refine ⟨F, c, ?_⟩
    change (1 : Matrix _ _ ℂ) = c • ((T.chart X)ᴴ * B.read' F * T.chart X)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hF,
      show (T.chart X)ᴴ * (T.chart X * (T.chart X)ᴴ) * T.chart X =
        ((T.chart X)ᴴ * T.chart X) * ((T.chart X)ᴴ * T.chart X) by simp only [Matrix.mul_assoc],
      chart_isometry, Matrix.one_mul]
  | _, _, .assoc X Y Z => ⟨.assoc _ _ _, 1, by
      simp only [Alphabet.read']
      exact compress_natural (T.chart_isometry (.tensor X (.tensor Y Z)))
        (ofEquiv_assoc_kronecker (T.chart X) (T.chart Y) (T.chart Z))⟩
  | _, _, .unitL X => ⟨.unitL _, 1, by
      simp only [Alphabet.read']
      exact compress_natural (T.chart_isometry X) (ofEquiv_uniqueProd_kronecker (T.chart X))⟩
  | _, _, .unitR X => ⟨.unitR _, 1, by
      simp only [Alphabet.read']
      exact compress_natural (T.chart_isometry X) (ofEquiv_prodUnique_kronecker (T.chart X))⟩
  | _, _, .comp (Y := Y) g h => by
    obtain ⟨Fg, c, hg⟩ := compress real g
    obtain ⟨Fh, d, hh⟩ := compress real h
    obtain ⟨P, e, hP⟩ := T.chart_range Y
    refine ⟨.comp Fg (.comp P Fh), d * c * e, ?_⟩
    change A.read' h * A.read' g = _
    rw [hg, hh]
    change (d • _) * (c • _) = (d * c * e) • (_ * (B.read' Fh * B.read' P * B.read' Fg) * _)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_smul (d * c) e]
    congr 1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (T.chart Y), hP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  | _, _, .tensor (X := X) (Y := Y) (Z := Z) (W := W) g h => by
    obtain ⟨Fg, c, hg⟩ := compress real g
    obtain ⟨Fh, d, hh⟩ := compress real h
    refine ⟨.tensor Fg Fh, c * d, ?_⟩
    change A.read' g ⊗ₖ A.read' h = (c * d) • ((T.chart Y ⊗ₖ T.chart W)ᴴ *
      (B.read' Fg ⊗ₖ B.read' Fh) * (T.chart X ⊗ₖ T.chart Z))
    rw [hg, hh, smul_kronecker, kronecker_smul, smul_smul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
  | _, _, .adjoint g => by
    obtain ⟨F, c, hF⟩ := compress real g
    refine ⟨.adjoint F, star c, ?_⟩
    simp only [Alphabet.read', hF, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- **Finite type through a typed realization.** -/
theorem rays_finite (real : T.Realizes) {X Y : Word L}
    (finite : (projectiveRay ℂ '' Set.range
      (B.read' : Diagram B.Gen (T.realize X) (T.realize Y) → _)).Finite) :
    (projectiveRay ℂ '' Set.range (A.read' : Diagram A.Gen X Y → _)).Finite := by
  apply rays_finite_of_compression (T.chart Y) (T.chart X) finite
  rintro _ ⟨D, rfl⟩
  obtain ⟨F, c, h⟩ := T.compress real D
  exact ⟨_, ⟨F, rfl⟩, c, h⟩

end TypedRealization

end SymPlGH.Evaluation.Odd
