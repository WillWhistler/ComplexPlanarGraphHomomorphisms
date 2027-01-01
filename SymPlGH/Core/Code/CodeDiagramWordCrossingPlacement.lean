module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingNaturality
public import SymPlGH.Core.Code.CodeDiagramWordMonoidal

/-!
# The adjacent placements of an ordered word crossing

The matrix passage across two consecutive words is the composite
of the two adjacent crossings. The reassociations here retain the
literal order of the original three sets of coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramWord

open CategoryTheory CopyPartition
open scoped Matrix Kronecker

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

local notation "W" => (CodeDiagramWord.mk (S := S))
local notation "K" => (CodeWordIndex I)

private def leftGrouping (a b c : ℕ) : (K a × K b) × K c ≃ K ((a + b) + c) :=
  ((Fin.appendEquiv a b).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv (a + b) c)

private def rightGrouping (a b c : ℕ) : K a × (K b × K c) ≃ K (a + (b + c)) :=
  ((Equiv.refl _).prodCongr (Fin.appendEquiv b c)).trans (Fin.appendEquiv a (b + c))

omit [Fintype I] [DecidableEq I] in
private theorem coe_associated_append {a b c : ℕ}
    (x : K a) (y : K b) (z : K c) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm =
      Fin.append x (Fin.append y z) := by
  funext i
  rw [Function.comp_apply, Fin.append_assoc, Function.comp_apply]
  exact congrArg _ (Fin.ext rfl)

private theorem rightPlacement_read {a b n : ℕ}
    (r : W (b + n) ⟶ W (n + b))
    (reads : matrixRead S _ _ r = S.crossingMatrix b n) :
    (matrixRead S _ _ ((assocIso S (W a) (W b) (W n)).hom ≫
      tensorHom S (𝟙 (W a)) r)).submatrix (rightGrouping (I := I) a n b) (leftGrouping (I := I) a b n) =
      (((1 : CodeWordMatrix I a a) ⊗ₖ S.wordCrossing b n).submatrix id
        (Equiv.prodAssoc (K a) (K b) (K n))) := by
  ext ⟨x, y, z⟩ ⟨⟨u, v⟩, w⟩
  change matrixRead S _ _ ((assocIso S (W a) (W b) (W n)).hom ≫
    tensorHom S (𝟙 (W a)) r) (Fin.append x (Fin.append y z)) (Fin.append (Fin.append u v) w) =
      (1 : CodeWordMatrix I a a) x u * S.wordCrossing b n (y, z) (v, w)
  refine (matrixRead_eqToHom_comp S (congrArg W (Nat.add_assoc a b n)) _ _ _).trans ?_
  change codeWordKronecker (1 : CodeWordMatrix I a a) (matrixRead S _ _ r)
    (Fin.append x (Fin.append y z))
    (Fin.append (Fin.append u v) w ∘ Fin.cast (Nat.add_assoc a b n).symm) = _
  rw [coe_associated_append, reads, codeWordKronecker_append, CodeDiagramSeed.crossingMatrix_append]

private theorem leftPlacement_read {a b n : ℕ}
    (l : W (a + n) ⟶ W (n + a))
    (reads : matrixRead S _ _ l = S.crossingMatrix a n) :
    (matrixRead S _ _ ((assocIso S (W a) (W n) (W b)).inv ≫
      tensorHom S l (𝟙 (W b)) ≫ (assocIso S (W n) (W a) (W b)).hom)).submatrix
        (rightGrouping (I := I) n a b) (rightGrouping (I := I) a n b) =
      (S.wordCrossing a n ⊗ₖ (1 : CodeWordMatrix I b b)).submatrix
        (Equiv.prodAssoc (K n) (K a) (K b)).symm (Equiv.prodAssoc (K a) (K n) (K b)).symm := by
  ext ⟨x, y, z⟩ ⟨u, v, w⟩
  change matrixRead S _ _ ((assocIso S (W a) (W n) (W b)).inv ≫
    tensorHom S l (𝟙 (W b)) ≫ (assocIso S (W n) (W a) (W b)).hom)
    (Fin.append x (Fin.append y z)) (Fin.append u (Fin.append v w)) =
      S.wordCrossing a n (x, y) (u, v) * (1 : CodeWordMatrix I b b) z w
  refine (matrixRead_eqToHom_comp S (congrArg W (Nat.add_assoc a n b).symm) _ _ _).trans ?_
  refine (matrixRead_comp_eqToHom S (congrArg W (Nat.add_assoc n a b)) _ _ _).trans ?_
  change codeWordKronecker (matrixRead S _ _ l) (1 : CodeWordMatrix I b b)
    (Fin.append x (Fin.append y z) ∘ Fin.cast (Nat.add_assoc n a b))
    (Fin.append u (Fin.append v w) ∘ Fin.cast (Nat.add_assoc a n b)) = _
  rw [← Fin.append_assoc x y z, ← Fin.append_assoc u v w, reads, codeWordKronecker_append,
    CodeDiagramSeed.crossingMatrix_append]

/-- The ordered composite of the two adjacent crossings across the
left word split has the exact full-word crossing matrix. -/
theorem crossing_left_tensor_read {a b n : ℕ}
    (l : W (a + n) ⟶ W (n + a)) (r : W (b + n) ⟶ W (n + b))
    (readsL : matrixRead S _ _ l = S.crossingMatrix a n)
    (readsR : matrixRead S _ _ r = S.crossingMatrix b n) :
    matrixRead S _ _ ((assocIso S (W a) (W b) (W n)).hom ≫
      tensorHom S (𝟙 (W a)) r ≫ (assocIso S (W a) (W n) (W b)).inv ≫
      tensorHom S l (𝟙 (W b)) ≫ (assocIso S (W n) (W a) (W b)).hom) =
      S.crossingMatrix (a + b) n := by
  let row := rightGrouping (I := I) n a b
  let column := leftGrouping (I := I) a b n
  let middle := rightGrouping (I := I) a n b
  let R : W ((a + b) + n) ⟶ W (a + (n + b)) := (assocIso S (W a) (W b) (W n)).hom ≫ tensorHom S (𝟙 (W a)) r
  let L : W (a + (n + b)) ⟶ W (n + (a + b)) := (assocIso S (W a) (W n) (W b)).inv ≫ tensorHom S l (𝟙 (W b)) ≫
    (assocIso S (W n) (W a) (W b)).hom
  have whole : (matrixRead S _ _ (R ≫ L)).submatrix row column =
      successiveCablePassage (S.wordCrossing a n) (S.wordCrossing b n) := by
    let A := matrixRead S _ _ L
    let B := matrixRead S _ _ R
    calc
      _ = (A * B).submatrix row column :=
        congrArg (fun M => M.submatrix row column) (matrixRead_comp S R L)
      _ = A.submatrix row middle * B.submatrix middle column :=
        (Matrix.submatrix_mul_equiv A B row middle column).symm
      _ = _ :=
        (congrArg₂ (· * ·) (leftPlacement_read S l readsL) (rightPlacement_read S r readsR)).trans
          (successiveCablePassage_eq_placements _ _).symm
  have target : (S.crossingMatrix (a + b) n).submatrix row column =
      successiveCablePassage (S.wordCrossing a n) (S.wordCrossing b n) := by
    ext ⟨x, y, z⟩ ⟨⟨u, v⟩, w⟩
    change S.crossingMatrix (a + b) n (Fin.append x (Fin.append y z))
      (Fin.append (Fin.append u v) w) = _
    rw [CodeDiagramSeed.crossingMatrix_append, CodeDiagramSeed.wordCrossing_add_left]
    change successiveCablePassage (S.wordCrossing a n) (S.wordCrossing b n)
      (x, (Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (y, z)))
      ((Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (u, v)), w) = _
    simp only [Equiv.symm_apply_apply]
  rw [← Category.assoc]
  change matrixRead S _ _ (R ≫ L) = S.crossingMatrix (a + b) n
  apply Matrix.ext
  intro y x
  obtain ⟨i, rfl⟩ := row.surjective y
  obtain ⟨j, rfl⟩ := column.surjective x
  exact congrArg (fun (M : Matrix _ _ ℂ) => M i j) (whole.trans target.symm)

end SymPlGH.CodeDiagramWord
