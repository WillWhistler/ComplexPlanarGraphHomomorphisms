module

public import SymPlGH.Core.Physical.PhysicalRegularBalancedChildProduct
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Exact-field coordinates for the balanced child product

One presentation supplies the base projection and product,
the passages and all labelled columns. Its exact conjugation
gives the two physical tensorators and the positive message
without choosing another field at any child.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition
open scoped Kronecker Matrix

variable (L : ExactFieldPresentation) (conjugate : L.K →+* L.K)

/-- The adjoint in a supplied conjugation-closed exact presentation. -/
def exactOpeningAdjoint {I J : Type*} (M : Matrix I J L.K) : Matrix J I L.K :=
  M.transpose.map conjugate

/-- A compatible complex embedding reads the exact adjoint. -/
theorem exactOpeningAdjoint_map
    (compatible : ∀ z, L.complexEmbedding (conjugate z) = star (L.complexEmbedding z))
    {I J : Type*} (M : Matrix I J L.K) :
    (exactOpeningAdjoint L conjugate M).map L.complexEmbedding = (M.map L.complexEmbedding)ᴴ := by
  ext i j
  exact compatible (M j i)

/-- The complex embedding commutes with the Kronecker product. -/
theorem exactOpening_map_kronecker {I J K T : Type*}
    (F : Matrix I J L.K) (G : Matrix K T L.K) :
    (F ⊗ₖ G).map L.complexEmbedding = F.map L.complexEmbedding ⊗ₖ G.map L.complexEmbedding := by
  ext a b
  exact map_mul L.complexEmbedding _ _

/-- The complex embedding commutes with reindexing. -/
theorem exactOpening_map_submatrix {I J K T : Type*}
    (F : Matrix I J L.K) (rows : K → I) (cols : T → J) :
    (F.submatrix rows cols).map L.complexEmbedding = (F.map L.complexEmbedding).submatrix rows cols :=
  rfl

/-- The complex embedding preserves the matrix identity. -/
theorem exactOpening_map_one {I : Type*} [DecidableEq I] :
    (1 : Matrix I I L.K).map L.complexEmbedding = 1 :=
  Matrix.map_one _ (map_zero L.complexEmbedding) (map_one L.complexEmbedding)

variable {U X Y : Type*} [Fintype U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

abbrev fourFactors_fixedFieldBalancedChildProduct {A B C D : Type*} (t : (A × B) × (C × D)) : (A × (B × C)) × D :=
  ((t.1.1,(t.1.2,t.2.1)),t.2.2)

/-- The actual matrix formula for the physical tensorator
using the supplied exact entries of its basic maps. -/
def exactOpeningTensorator (P : Matrix U U L.K) (m : Matrix U (U × U) L.K)
    (pass : Matrix (X × U) (U × X) L.K) : Matrix (U × (X × Y)) ((U × X) × (U × Y)) L.K :=
  let passage := ((1 : Matrix X X L.K) ⊗ₖ P) * pass
  let slide := ((P ⊗ₖ exactOpeningAdjoint L conjugate passage) ⊗ₖ (1 : Matrix Y Y L.K)).submatrix
      (fourFactors_fixedFieldBalancedChildProduct (A := U) (B := U) (C := X) (D := Y))
      (fourFactors_fixedFieldBalancedChildProduct (A := U) (B := X) (C := U) (D := Y))
  (m ⊗ₖ (1 : Matrix (X × Y) (X × Y) L.K)) * slide

variable {C X' : Type*} [Fintype C] [DecidableEq C] [Fintype X'] [DecidableEq X'] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n+2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

variable {I J Gamma Port : Type*}
variable (P : Matrix (Fin (n+2) → C) (Fin (n+2) → C) L.K)
variable (multiply : Matrix (Fin (n+2) → C) ((Fin (n+2) → C) × (Fin (n+2) → C)) L.K)
variable (source : Matrix (X × (Fin (n+2) → C)) ((Fin (n+2) → C) × X) L.K)
variable (target : Matrix (X' × (Fin (n+2) → C)) ((Fin (n+2) → C) × X') L.K)
variable (first : I → Matrix X' X L.K) (second : J → Matrix X' Y L.K)
variable (parent : Matrix ((Fin (n+2) → C) × (X × Y)) (Port × Gamma) L.K)

local notation "emb" => L.complexEmbedding
local notation "dag[" M "]" => exactOpeningAdjoint L conjugate M
local notation "A" => exactOpeningTensorator (Y := Y) L conjugate P multiply source
local notation "B" => exactOpeningTensorator (Y := X') L conjugate P multiply target

end SymPlGH.Record
