module

public import SymPlGH.Core.Checkerboard.CheckerboardLeafReturn
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Insert an old state between the controls of a leaf

Only the packet outputs are added. Both controls keep
their original pins and currents. The whole physical
table is the supported read of state insertion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {packet : Fin b → Bool}
  {h : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emptyWord" => (Fin.elim0 : Fin 0 → Bool)

/-- Place a state immediately to the right of the retained wire. -/
def insertStateRight (wire : MarkedRectangularOperator R host host h h)
    (state : MarkedRectangularOperator R emptyWord packet 0 p) :
    MarkedRectangularOperator R host (Fin.append host packet) h (Fin.append h p) :=
  (wire.parallel state).castWordsAndCurrents ((Fin.append_elim0 host).trans rfl) rfl
    (by
      rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
      exact (Fin.append_elim0 h).trans rfl) rfl

variable {C X : Type} [Fintype C] [Fintype X] [DecidableEq C]

private def stateColumn (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun x _ => v x

omit [Fintype C] [DecidableEq C] in
private theorem orderedProductChart_emptyRight (H : Matrix (Fin a → Colour) C ℂ) :
    orderedProductChart H emptyPacketChart = H.submatrix id (Equiv.prodUnique C Unit) := by
  ext u ⟨i,⟨⟩⟩
  have read : orderedProductChart H emptyPacketChart (Fin.append u Fin.elim0) (i,()) = H u i := by
    change (H ⊗ₖ emptyPacketChart) ((Fin.appendEquiv a 0).symm ((Fin.appendEquiv a 0) (u,Fin.elim0)))
      (i,()) = H u i
    rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
    simp only [emptyPacketChart, Matrix.of_apply, mul_one]
  rw [(Fin.append_elim0 u).trans (show u ∘ _ = u from rfl)] at read
  exact read

/-- Its supported table has the original wire matrix and state column. -/
theorem table_map_insertStateRight
    (wire : MarkedRectangularOperator R host host h h)
    (state : MarkedRectangularOperator R emptyWord packet 0 p)
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin a → Colour) C ℂ) (J : Matrix (Fin b → Colour) X ℂ)
    (v : X → ℂ) (s t : P.field.K)
    (readW : wire.table.map embed = embed s • (H * (1 : Matrix C C ℂ) * Hᴴ))
    (readS : state.table.map embed = embed t •
      (J * (Matrix.of (fun x (_ : Unit) => v x) : Matrix X Unit ℂ) * emptyPacketChartᴴ)) :
    let N : Matrix (C × X) C ℂ := Matrix.of fun (i,x) j => (1 : Matrix C C ℂ) i j * v x
    (insertStateRight wire state).table.map embed = embed (s*t) • (orderedProductChart H J * N * Hᴴ) := by
  intro N
  rw [insertStateRight, table_castWordsAndCurrents,
    table_map_parallel_supported wire state embed H H emptyPacketChart J (1 : Matrix C C ℂ)
      (stateColumn v) s t readW readS, orderedProductChart_emptyRight, Matrix.conjTranspose_submatrix]
  let O : Matrix (Fin (a+b) → Colour) (C × X) ℂ := orderedProductChart H J
  let M : Matrix (C × X) (C × Unit) ℂ := (1 : Matrix C C ℂ) ⊗ₖ stateColumn v
  let u : C × Unit ≃ C := Equiv.prodUnique C Unit
  have reduced : (O*M) * Hᴴ.submatrix u id = (O*N) * Hᴴ := by
    have join := Matrix.submatrix_mul_equiv (O*M) (Hᴴ.submatrix u id) id u.symm id
    have trim := Matrix.submatrix_mul_equiv O M id (Equiv.refl (C × X)) u.symm
    change O * N = (O*M).submatrix id u.symm at trim
    calc
      _ = (O*M).submatrix id u.symm * Hᴴ := by
        simpa only [Matrix.submatrix_submatrix, Function.comp_id, Equiv.self_comp_symm,
          Matrix.submatrix_id_id] using join.symm
      _ = _ := by rw [← trim]
  exact congrArg (fun M : Matrix (Fin (a+b) → Colour) (Fin a → Colour) ℂ => embed (s*t) • M) reduced

end SymPlGH.TwoSorted.MarkedRectangularOperator
