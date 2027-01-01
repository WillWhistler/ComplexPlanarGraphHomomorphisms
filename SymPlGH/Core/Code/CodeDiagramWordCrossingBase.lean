module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingPlacement

/-!
# Admission of the ordered word crossings

The empty crossing is made of the two unitors. The single-wire
crossing is the given exchange. Adjacent placement and reflection
build every other crossing from those morphisms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramWord

open CategoryTheory CopyPartition
open scoped Matrix

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

local notation "W" => (CodeDiagramWord.mk (S := S))
local notation "K" => (CodeWordIndex I)

/-- The crossing with the empty word is the unit crossing. -/
theorem matrixRead_emptyCrossing (n : ℕ) :
    matrixRead S (W (0 + n)) (W (n + 0))
      ((leftUnitIso S (W n)).hom ≫ (rightUnitIso S (W n)).inv) =
    S.crossingMatrix 0 n := by
  ext y x
  obtain ⟨⟨a, v⟩, rfl⟩ := (Fin.appendEquiv 0 n).surjective x
  obtain ⟨⟨u, b⟩, rfl⟩ := (Fin.appendEquiv n 0).surjective y
  have ha : a = Fin.elim0 := funext fun i => i.elim0
  have hb : b = Fin.elim0 := funext fun i => i.elim0
  subst a b
  change matrixRead S _ _ ((leftUnitIso S (W n)).hom ≫ (rightUnitIso S (W n)).inv)
      (Fin.append u Fin.elim0) (Fin.append Fin.elim0 v) =
    S.crossingMatrix 0 n (Fin.append u Fin.elim0) (Fin.append Fin.elim0 v)
  rw [CodeDiagramSeed.crossingMatrix_append]
  refine (matrixRead_eqToHom_comp S (congrArg W (Nat.zero_add n)) _ _ _).trans ?_
  have readId := congrArg (fun f : W n ⟶ W (n + 0) =>
    matrixRead S _ _ f (Fin.append u Fin.elim0)
      (Fin.append Fin.elim0 v ∘ Fin.cast (Nat.zero_add n).symm))
        (Category.id_comp (rightUnitIso S (W n)).inv)
  refine readId.symm.trans ?_
  refine (matrixRead_comp_eqToHom S (congrArg W (Nat.add_zero n).symm) _ _ _).trans ?_
  change (1 : CodeWordMatrix I n n)
      (Fin.append u Fin.elim0 ∘ Fin.cast (Nat.add_zero n).symm)
      (Fin.append Fin.elim0 v ∘ Fin.cast (Nat.zero_add n).symm) = _
  rw [Fin.append_elim0, Fin.elim0_append]
  have read : S.wordCrossing 0 n =
      reindexMatrixPassage (Equiv.ofUnique (K 0) Unit)
        (unitCarrierPassage (H := K n)) :=
    orderedCablePassage_zero_eq _
  rw [read]
  rfl

/-- For a self-adjoint exchange, the matrix readout of the exchange on two single letters is the
    crossing matrix of widths `1` and `1`. -/
theorem matrixRead_singleCrossing (selfAdjoint : S.exchangeᴴ = S.exchange) :
    matrixRead S (W (1 + 1)) (W (1 + 1)) (exchange S) = S.crossingMatrix 1 1 := by
  have conjugate : (S.exchangePassage)ᴴ = S.exchangePassage := by
    simp only [CodeDiagramSeed.exchangePassage, Matrix.conjTranspose_submatrix, selfAdjoint]
  ext y x
  obtain ⟨⟨c, d⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective y
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective x
  change S.exchange (Fin.append c d) (Fin.append a b) =
    S.crossingMatrix 1 1 (Fin.append c d) (Fin.append a b)
  rw [CodeDiagramSeed.crossingMatrix_append, CodeDiagramSeed.wordCrossing,
    orderedCablePassage_one_reindex (orderedCablePassage S.exchangePassage 1)ᴴ,
    orderedCablePassage_one_reindex S.exchangePassage]
  simp only [reindexMatrixPassage, Matrix.conjTranspose_submatrix, conjugate]
  let e := Equiv.funUnique (Fin 1) I
  change S.exchange (Fin.append c d) (Fin.append a b) =
    S.exchange (Fin.append (e.symm (e c)) (e.symm (e d)))
      (Fin.append (e.symm (e a)) (e.symm (e b)))
  simp only [Equiv.symm_apply_apply]

/-- The crossing matrix belongs to the generated Hom span on the
given pair of ordered words. -/
theorem exists_crossing (selfAdjoint : S.exchangeᴴ = S.exchange) (m n : ℕ) :
    ∃ f : W (m + n) ⟶ W (n + m), matrixRead S _ _ f = S.crossingMatrix m n := by
  have extend {a b k : ℕ}
      (l : W (a + k) ⟶ W (k + a)) (r : W (b + k) ⟶ W (k + b))
      (hl : matrixRead S _ _ l = S.crossingMatrix a k)
      (hr : matrixRead S _ _ r = S.crossingMatrix b k) :
      ∃ f : W ((a + b) + k) ⟶ W (k + (a + b)),
        matrixRead S _ _ f = S.crossingMatrix (a + b) k :=
    ⟨_, crossing_left_tensor_read S l r hl hr⟩
  have oneRight (k : ℕ) :
      ∃ f : W (k + 1) ⟶ W (1 + k), matrixRead S _ _ f = S.crossingMatrix k 1 := by
    induction k with
    | zero => exact ⟨_, matrixRead_emptyCrossing S 1⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih
      exact extend l (exchange S) hl (matrixRead_singleCrossing S selfAdjoint)
  induction m with
  | zero => exact ⟨_, matrixRead_emptyCrossing S n⟩
  | succ m ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨r, hr⟩ := oneRight n
    have reflected : matrixRead S _ _ (adjoint S r) = S.crossingMatrix 1 n :=
      (congrArg Matrix.conjTranspose hr).trans (S.crossingMatrix_adjoint selfAdjoint n 1)
    exact extend l (adjoint S r) hl reflected

end SymPlGH.CodeDiagramWord
