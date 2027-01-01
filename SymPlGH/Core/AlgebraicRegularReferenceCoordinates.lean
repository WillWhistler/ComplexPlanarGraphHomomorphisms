module

public import SymPlGH.Core.SupportedRegularCoefficientAdjointSplit
public import SymPlGH.Core.SupportedRegularCoefficientMatrixUnits
public import SymPlGH.Core.SupportedRegularCoefficientMetric
public import SymPlGH.Core.RegularReferenceSectorCoordinates
public import SymPlGH.Core.OpenedBaseColumn

/-!
# Algebraic normalized coordinates for the regular reference sector

Choose an adjoint-compatible coefficient split. Its physical point
pairing has the block size as its trace weight, so each matrix-unit
column is divided by the positive square root of its block size.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

namespace EmbeddedRegularMatrixUnits

variable {K X : Type*} [Field K] [Fintype X]
  {emb : K →+* ℂ} {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (U : EmbeddedRegularMatrixUnits emb P m η)

local notation "read[" a "," i "," j "]" => Matrix.map (U.column a i j) emb

/-- The physical pairing of two matrix units in the same simple block. -/
def HasBlockSizePairing : Prop :=
  ∀ a (i j u v : Fin (U.width a)), (read[a,i,j]ᴴ * read[a,u,v]) () () =
    if (i,j)=(u,v) then (U.width a : ℂ) else 0

/-- Distinct simple blocks are orthogonal in the physical pairing. -/
def HasCrossBlockOrthogonality : Prop :=
  ∀ a b, a ≠ b → ∀ (i j : Fin (U.width a)) (u v : Fin (U.width b)),
    (read[a,i,j]ᴴ * read[b,u,v]) () () = 0

variable (a : Fin U.blocks) (root : K)

local notation "I" => Fin (U.width a)
local notation "scale" => balancedCopyScale (U.width a)

/-- Divide the literal matrix-unit columns by the chosen scalar. -/
def normalizedReferenceColumns : Matrix X (I × I) K :=
  Matrix.of fun x ij => root⁻¹ * U.column a ij.1 ij.2 x ()

local notation "J" => Matrix.map (U.normalizedReferenceColumns a root) emb

end EmbeddedRegularMatrixUnits

variable {K X H : Type*} [Field K] [Algebra K ℂ] [IsAlgClosed K]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

local notation "emb" => algebraMap K ℂ

variable {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (laws : SupportedUnitalProduct P m η)
variable (E : Matrix X H ℂ) (iso : Eᴴ*E=1) (range : E*Eᴴ=P)
variable (m₀ : Matrix X (X × X) K) (mRead : m₀.map (algebraMap K ℂ) = m)
  (η₀ : Matrix X Unit K) (ηRead : η₀.map (algebraMap K ℂ) = η)

local notation "point" => laws.pointChart E iso range

include laws E iso range m₀ mRead η₀ ηRead in
set_option backward.isDefEq.respectTransparency false in
/-- An algebraic physical regular product and its exact projection admit
matrix units with the actual block-size physical pairing. -/
theorem exists_embeddedRegularMatrixUnits_withOrthogonality
    (P₀ : Matrix X X K) (readP : P₀.map emb = P) (idem : P₀*P₀=P₀)
    (dagger : SpecialDaggerFrobeniusMatrix m η P)
    (unitNorm : (ηᴴ*η) () () = P.trace)
    (conjugate : K →+* K) (readConj : ∀ c, emb (conjugate c) = star (emb c)) :
    ∃ U : EmbeddedRegularMatrixUnits emb P m η,
      U.HasBlockSizePairing ∧ U.HasCrossBlockOrthogonality := by
  obtain ⟨r,d,positive,chart,compatible⟩ :=
    supportedRegularCoefficientAlgebra_compatibleSplit laws E iso range m₀ mRead
      η₀ ηRead conjugate readConj dagger
  let U := embeddedRegularMatrixUnitsOfSplit laws E iso range m₀ mRead η₀ ηRead
    P₀ readP d positive chart
  have decode (a : Fin r) (i j : Fin (d a)) (c : Fin r) :
      ((Pi.single a (Matrix.single i j 1) : ∀ k, Matrix (Fin (d k)) (Fin (d k)) K) c).map emb =
        blockMatrixUnit d a i j c := by
    by_cases equal : c=a
    · subst c
      simp [blockMatrixUnit,Matrix.map_single]
    · simp [blockMatrixUnit,Pi.single_eq_of_ne equal]
  have gram (a b : Fin r) (i j : Fin (d a)) (u v : Fin (d b)) :
      (((U.column a i j).map emb)ᴴ * (U.column b u v).map emb) () () =
        ∑ c, (d c : ℂ) * (((blockMatrixUnit d a i j c)ᴴ * blockMatrixUnit d b u v c).trace) := by
    rw [embeddedRegularMatrixUnits_of_split_column,
      embeddedRegularMatrixUnits_of_split_column]
    rw [supportedRegularCoefficientPoint_pairing_split laws E iso range m₀ mRead η₀ ηRead
      P₀ readP idem d chart dagger unitNorm conjugate readConj compatible]
    simp only [chart.apply_symm_apply,decode]
  refine ⟨U,?_,?_⟩
  · intro a i j u v
    exact (gram a a i j u v).trans (blockMatrixUnit_weightedPairing d a i j u v)
  · intro a b off i j u v
    rw [gram]
    apply Finset.sum_eq_zero
    intro c _
    by_cases same : c=a
    · subst c
      simp [blockMatrixUnit,Pi.single_eq_of_ne off]
    · simp [blockMatrixUnit,Pi.single_eq_of_ne same]

end SymPlGH.CopyPartition
