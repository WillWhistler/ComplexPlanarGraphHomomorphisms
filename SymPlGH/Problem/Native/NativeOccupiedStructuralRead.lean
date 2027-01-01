module

public import SymPlGH.Problem.Native.NativeOccupiedCutCategory

/-!
# Reindex the original occupied native charts

Reassociation and insertion of the empty chart preserve the
current-marked word. Their reads are only coordinate permutations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut.Chart

open SymPlGH SymPlGH.CopyPartition CategoryTheory CategoryTheory.Idempotents MonoidalCategory OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "C" => NativeOccupiedCut.Category R embed
local notation "Ix[" A "]" => MixedMatrixWord.Index (Fin l ⊕ Fin r) Unit (MixedMatrixCategory.word (Karoubi.X A))

/-- The scalar coordinates are the one empty physical basis word. -/
abbrev unit : Chart R embed (𝟙_ C) Unit where
  matrix := (1 : Matrix Unit Unit ℂ)
  isometry := show (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = 1 by
    rw [Matrix.conjTranspose_one,Matrix.one_mul]
  projector := show (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ by
    rw [Matrix.conjTranspose_one,Matrix.one_mul]

variable {A B D : NativeOccupiedCut.Category R embed} {I J K : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

private theorem read_reindexed (a : Chart R embed A I) (b : Chart R embed B J) (f : A ⟶ B)
    (e : Ix[A] ≃ Ix[B]) (d : I ≃ J)
    (full : fullRead R embed f = ofEquiv e * fullRead R embed (𝟙 A))
    (coordinates : ofEquiv e * a.matrix = b.matrix * ofEquiv d) : a.read b f = ofEquiv d := by
  have action : (ofEquiv e * (a.matrix * a.matrixᴴ)) * a.matrix = ofEquiv e * a.matrix := by
    simp only [Matrix.mul_assoc,a.isometry,Matrix.mul_one]
  rw [read,full,a.projector,Matrix.mul_assoc b.matrixᴴ,action,coordinates,
    ← Matrix.mul_assoc b.matrixᴴ b.matrix,b.isometry,Matrix.one_mul]

private theorem read_inv (a : Chart R embed A I) (b : Chart R embed B J) (f : A ≅ B) (d : I ≃ J)
    (forward : a.read b f.hom = ofEquiv d) : b.read a f.inv = ofEquiv d.symm := by
  have cancel := a.read_comp b a f.hom f.inv
  rw [Iso.hom_inv_id,read_id,forward] at cancel
  have inverse : ofEquiv d * ofEquiv d.symm = 1 := by rw [ofEquiv_trans,Equiv.symm_trans_self,ofEquiv_refl]
  calc
    _ = (b.read a f.inv * ofEquiv d) * ofEquiv d.symm := by rw [Matrix.mul_assoc,inverse,Matrix.mul_one]
    _ = _ := by rw [← cancel,Matrix.one_mul]

/-- The occupied coordinates rebracket in the same physical order. -/
theorem read_associator (a : Chart R embed A I) (b : Chart R embed B J) (d : Chart R embed D K) :
    ((a.tensor b).tensor d).read (a.tensor (b.tensor d)) (α_ A B D).hom =
      ofEquiv (Equiv.prodAssoc I J K) := by
  refine read_reindexed ((a.tensor b).tensor d) (a.tensor (b.tensor d)) (α_ A B D).hom
    (Equiv.prodAssoc Ix[A] Ix[B] Ix[D]) (Equiv.prodAssoc I J K) rfl ?_
  change ofEquiv (Equiv.prodAssoc Ix[A] Ix[B] Ix[D]) * ((a.matrix ⊗ₖ b.matrix) ⊗ₖ d.matrix) =
    (a.matrix ⊗ₖ (b.matrix ⊗ₖ d.matrix)) * ofEquiv (Equiv.prodAssoc I J K)
  rw [ofEquiv_mul,mul_ofEquiv]
  ext ⟨x,y,z⟩ ⟨⟨i,j⟩,k⟩
  exact mul_assoc _ _ _

/-- The read of the inverse associator is the reassociation permutation matrix. -/
theorem read_associator_inv (a : Chart R embed A I) (b : Chart R embed B J) (d : Chart R embed D K) :
    (a.tensor (b.tensor d)).read ((a.tensor b).tensor d) (α_ A B D).inv =
      ofEquiv (Equiv.prodAssoc I J K).symm :=
  read_inv _ _ _ _ (read_associator a b d)

/-- The read of the left unitor is the unit permutation matrix. -/
theorem read_leftUnitor (a : Chart R embed A I) :
    ((unit : Chart R embed (𝟙_ C) Unit).tensor a).read a (λ_ A).hom = ofEquiv (Equiv.uniqueProd I Unit) := by
  refine read_reindexed ((unit : Chart R embed (𝟙_ C) Unit).tensor a) a (λ_ A).hom
    (Equiv.uniqueProd Ix[A] Unit) (Equiv.uniqueProd I Unit) rfl ?_
  change ofEquiv (Equiv.uniqueProd Ix[A] Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ a.matrix) =
    a.matrix * ofEquiv (Equiv.uniqueProd I Unit)
  rw [ofEquiv_mul,mul_ofEquiv]
  ext x ⟨⟨⟩,i⟩
  change (1 : Matrix Unit Unit ℂ) () () * a.matrix x i = a.matrix x i
  rw [Matrix.one_apply_eq,one_mul]

/-- The read of the right unitor is the unit permutation matrix. -/
theorem read_rightUnitor (a : Chart R embed A I) :
    (a.tensor (unit : Chart R embed (𝟙_ C) Unit)).read a (ρ_ A).hom = ofEquiv (Equiv.prodUnique I Unit) := by
  refine read_reindexed (a.tensor (unit : Chart R embed (𝟙_ C) Unit)) a (ρ_ A).hom
    (Equiv.prodUnique Ix[A] Unit) (Equiv.prodUnique I Unit) rfl ?_
  change ofEquiv (Equiv.prodUnique Ix[A] Unit) * (a.matrix ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
    a.matrix * ofEquiv (Equiv.prodUnique I Unit)
  rw [ofEquiv_mul,mul_ofEquiv]
  ext x ⟨i,⟨⟩⟩
  change a.matrix x i * (1 : Matrix Unit Unit ℂ) () () = a.matrix x i
  rw [Matrix.one_apply_eq,mul_one]

/-- The read of the inverse left unitor is the unit permutation matrix. -/
theorem read_leftUnitor_inv (a : Chart R embed A I) :
    a.read ((unit : Chart R embed (𝟙_ C) Unit).tensor a) (λ_ A).inv = ofEquiv (Equiv.uniqueProd I Unit).symm :=
  read_inv _ _ _ _ (read_leftUnitor a)

/-- The read of the inverse right unitor is the unit permutation matrix. -/
theorem read_rightUnitor_inv (a : Chart R embed A I) :
    a.read (a.tensor (unit : Chart R embed (𝟙_ C) Unit)) (ρ_ A).inv = ofEquiv (Equiv.prodUnique I Unit).symm :=
  read_inv _ _ _ _ (read_rightUnitor a)

/-- Passing two consecutive marked words reads the same ordered
cable on the two literal occupied coordinate sets. -/
theorem read_crossPair (a : Chart R embed A I) (b : Chart R embed B J) (d : Chart R embed D K)
    (first : A ⊗ D ⟶ D ⊗ A) (second : B ⊗ D ⟶ D ⊗ B) :
    ((a.tensor b).tensor d).read (d.tensor (a.tensor b)) (FixedReference.crossPair first second) =
      successiveCablePassage ((a.tensor d).read (d.tensor a) first) ((b.tensor d).read (d.tensor b) second) := by
  let p := (a.tensor d).read (d.tensor a) first
  let q := (b.tensor d).read (d.tensor b) second
  let i : Matrix I I ℂ := 1
  let j : Matrix J J ℂ := 1
  unfold FixedReference.crossPair
  rw [read_comp _ (a.tensor (b.tensor d)),read_comp _ (a.tensor (d.tensor b)),read_comp _ ((a.tensor d).tensor b),
    read_comp _ ((d.tensor a).tensor b),read_associator,read_associator_inv,read_associator,
    ← id_tensorHom,← tensorHom_id,read_tensor,read_tensor,read_id,read_id]
  change ((((ofEquiv (Equiv.prodAssoc K I J) * (p ⊗ₖ j)) * ofEquiv (Equiv.prodAssoc I K J).symm) *
    (i ⊗ₖ q)) * ofEquiv (Equiv.prodAssoc I J K)) = successiveCablePassage p q
  rw [Matrix.mul_assoc _ (i ⊗ₖ q),successiveCablePassage_eq_placements,ofEquiv_mul,mul_ofEquiv,mul_ofEquiv]
  rfl

end SymPlGH.TwoSorted.NativeOccupiedCut.Chart
