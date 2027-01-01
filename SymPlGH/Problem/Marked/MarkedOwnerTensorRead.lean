module

public import SymPlGH.Problem.Marked.MarkedOwnerCut
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# Faithful reads at ordered tensor cuts

Tensoring the occupied charts transports the usual rebracketing
matrices. Consequently the original two word passages and vacuum
equations certify the corresponding morphisms of bank entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH CategoryTheory Idempotents MonoidalCategory SymPlGH.CopyPartition OrderedCoordinateMatrix
    SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {X Y : MixedMatrixWord}

local notation "Colour" => Fin l ⊕ Fin r
local notation "Coord[" A "]" => MixedMatrixWord.Index Colour Unit (MixedMatrixCategory.word (Karoubi.X A))

/-- Reindexing the original two numbered groups gives the
Kronecker product of their separate charts. -/
theorem orderedProductChart_numbering {U V : Type}
    (a : MarkedOwnerCut X) (b : MarkedOwnerCut Y)
    (J : Matrix (Fin a.length → Colour) U ℂ) (K : Matrix (Fin b.length → Colour) V ℂ) :
    (orderedProductChart J K).submatrix ((a.pair b).numbering Colour) id =
      J.submatrix (a.numbering Colour) id ⊗ₖ K.submatrix (b.numbering Colour) id := by
  ext ⟨x,y⟩ ⟨u,v⟩
  change (J ⊗ₖ K) ((Fin.appendEquiv a.length b.length).symm
    (Fin.appendEquiv a.length b.length (a.numbering Colour x,b.numbering Colour y))) (u,v) = _
  rw [Equiv.symm_apply_apply]
  rfl

namespace Chart

variable {A B C : MarkedOwnerCut.Category R embed}

/-- Recover the coordinates of a supported map from its
action on the source chart columns. -/
theorem read_of_columns (J : Chart R embed A) (K : Chart R embed B) (f : A ⟶ B)
    (M : Matrix K.Index J.Index ℂ) (onColumns : fullRead R embed f * J.matrix = K.matrix * M) :
    J.read K f = M := by
  unfold Chart.read
  rw [Matrix.mul_assoc, onColumns, ← Matrix.mul_assoc, K.isometry, Matrix.one_mul]

/-- The readout of the associator is the matrix of `Equiv.prodAssoc` on the chart indices. -/
theorem read_associator (J : Chart R embed A) (K : Chart R embed B) (L : Chart R embed C) :
    ((J.tensor K).tensor L).read (J.tensor (K.tensor L)) (α_ A B C).hom =
      ofEquiv (Equiv.prodAssoc J.Index K.Index L.Index) := by
  let source := (J.tensor K).tensor L
  let target := J.tensor (K.tensor L)
  let e := Equiv.prodAssoc Coord[A] Coord[B] Coord[C]
  let a := Equiv.prodAssoc J.Index K.Index L.Index
  let sourceId : Matrix ((Coord[A] × Coord[B]) × Coord[C]) ((Coord[A] × Coord[B]) × Coord[C]) ℂ :=
    fullRead R embed (𝟙 ((A ⊗ B) ⊗ C))
  have h : fullRead R embed (α_ A B C).hom = ofEquiv e * sourceId := rfl
  let W : Matrix ((Coord[A] × Coord[B]) × Coord[C]) ((J.Index × K.Index) × L.Index) ℂ :=
    (J.matrix ⊗ₖ K.matrix) ⊗ₖ L.matrix
  have sourceProjection : sourceId = W * Wᴴ := source.projector
  have WIso : Wᴴ * W = 1 := source.isometry
  change source.read target (α_ A B C).hom = ofEquiv a
  apply read_of_columns
  rw [h]
  change (ofEquiv e * sourceId) * W = (J.matrix ⊗ₖ (K.matrix ⊗ₖ L.matrix)) * ofEquiv a
  rw [sourceProjection, Matrix.mul_assoc (ofEquiv e), Matrix.mul_assoc W, WIso, Matrix.mul_one]
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨i,j,k⟩ ⟨⟨x,y⟩,z⟩
  exact mul_assoc _ _ _

/-- The read of the inverse associator is the reassociation permutation matrix. -/
theorem read_associator_inv (J : Chart R embed A) (K : Chart R embed B) (L : Chart R embed C) :
    (J.tensor (K.tensor L)).read ((J.tensor K).tensor L) (α_ A B C).inv =
      ofEquiv (Equiv.prodAssoc J.Index K.Index L.Index).symm := by
  let source := (J.tensor K).tensor L
  let target := J.tensor (K.tensor L)
  let a := Equiv.prodAssoc J.Index K.Index L.Index
  have composite := source.read_comp target source (α_ A B C).hom (α_ A B C).inv
  rw [Iso.hom_inv_id, read_id, read_associator] at composite
  change target.read source (α_ A B C).inv = ofEquiv a.symm
  have right : ofEquiv a * ofEquiv a.symm = 1 := by
    rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
  calc
    _ = (target.read source (α_ A B C).inv * ofEquiv a) * ofEquiv a.symm := by
      rw [Matrix.mul_assoc, right, Matrix.mul_one]
    _ = _ := by rw [← composite, Matrix.one_mul]

/-- The word passage acts first on the right slot in both
the category of placed cuts and the numbered cable. -/
theorem read_crossPair (J : Chart R embed A) (K : Chart R embed B) (L : Chart R embed C)
    (f : A ⊗ C ⟶ C ⊗ A) (g : B ⊗ C ⟶ C ⊗ B) :
    ((J.tensor K).tensor L).read (L.tensor (J.tensor K)) (FixedReference.crossPair f g) =
      successiveCablePassage ((J.tensor L).read (L.tensor J) f) ((K.tensor L).read (L.tensor K) g) := by
  let p := (J.tensor L).read (L.tensor J) f
  let q := (K.tensor L).read (L.tensor K) g
  let i : Matrix J.Index J.Index ℂ := 1
  let j : Matrix K.Index K.Index ℂ := 1
  let a := Equiv.prodAssoc J.Index K.Index L.Index
  let c := Equiv.prodAssoc J.Index L.Index K.Index
  let d := Equiv.prodAssoc L.Index J.Index K.Index
  unfold FixedReference.crossPair
  rw [read_comp _ (J.tensor (K.tensor L)), read_comp _ (J.tensor (L.tensor K)),
    read_comp _ ((J.tensor L).tensor K), read_comp _ ((L.tensor J).tensor K)]
  rw [read_associator, read_associator_inv, read_associator, ← id_tensorHom, ← tensorHom_id,
    read_tensor, read_tensor, read_id, read_id]
  change ((((ofEquiv d * (p ⊗ₖ j)) * ofEquiv c.symm) * (i ⊗ₖ q)) * ofEquiv a) =
    successiveCablePassage p q
  rw [Matrix.mul_assoc _ (i ⊗ₖ q), successiveCablePassage_eq_placements]
  rw [ofEquiv_mul, mul_ofEquiv, mul_ofEquiv]
  rfl

end Chart
end SymPlGH.TwoSorted.MarkedOwnerCut
