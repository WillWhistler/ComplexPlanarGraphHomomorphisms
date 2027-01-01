module

public import SymPlGH.Core.OrderedCablePassageUnitarity
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Core.Physical.PhysicalRegularProduct

/-!
# The COPY and exchange squares in the original ordered code word
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

/-- A one-site word has its sole original coordinate. -/
def oneCodeIndex (C : Type*) : (Fin 1 → C) ≃ C :=
  Equiv.funUnique (Fin 1) C

/-- The two-site word keeps the original first and second coordinates. -/
def twoCodeIndex (C : Type*) : (Fin 2 → C) ≃ (C × C) where
  toFun x := (x 0,x 1)
  invFun p := ![p.1,p.2]
  left_inv x := funext fun i => by fin_cases i <;> rfl
  right_inv p := by cases p; rfl

omit [Fintype C] [DecidableEq C] in
/-- The ordered passage through a one-letter cable is the passage reindexed to one-letter code
    words. -/
theorem orderedCablePassage_one (p : Matrix (X × C) (C × X) ℂ) :
    orderedCablePassage p 1 = reindexMatrixPassage (oneCodeIndex C) p := by
  ext ⟨x,u⟩ ⟨v,y⟩
  change (List.ofFn (fun i : Fin 1 => passageBlock p (u i) (v i))).prod x y =
    p (x,u 0) (v 0,y)
  rw [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,Matrix.mul_one]
  rfl

omit [Fintype C] [DecidableEq C] in
/-- The ordered cable passage of width `2` is the successive passage of `p` with itself, reindexed
    by two-code indices. -/
theorem orderedCablePassage_two (p : Matrix (X × C) (C × X) ℂ) :
    orderedCablePassage p 2 = reindexMatrixPassage (twoCodeIndex C) (successiveCablePassage p p) := by
  ext ⟨x,u⟩ ⟨v,y⟩
  change (List.ofFn (fun i : Fin 2 => passageBlock p (u i) (v i))).prod x y =
    (passageBlock p (u 0) (v 0) * passageBlock p (u 1) (v 1)) x y
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_cons,List.prod_nil,Matrix.mul_one]
  rfl

omit [Fintype C] [Fintype X] [DecidableEq X] in
/-- The interleaved cable copy of width `1` is the coordinate copy reindexed from one-code to
    two-code indices. -/
theorem interleavedCableCopy_one_codes :
    interleavedCableCopy (C := C) 1 = (coordinateCopy (C := C)).submatrix (twoCodeIndex C) (oneCodeIndex C) := by
  ext u v
  rw [interleavedCableCopy_apply]
  have index : u = Core.interleavedCableCopyRow 1 v ↔ (u 0,u 1) = (v 0,v 0) := by
    constructor
    · rintro rfl
      rfl
    · intro equal
      funext i
      fin_cases i
      · exact congrArg Prod.fst equal
      · exact congrArg Prod.snd equal
  change (if u = Core.interleavedCableCopyRow 1 v then (1 : ℂ) else 0) =
    if (u 0,u 1) = (v 0,v 0) then 1 else 0
  simp only [index]

/-- The actual COPY and its adjoint in the one- and two-code words. -/
theorem CheckerboardBlockProjections.ordered_copy_squares {p : Matrix (X × C) (C × X) ℂ}
    (laws : CheckerboardBlockProjections p) :
    MatrixPassNatural (orderedCablePassage p 1) (orderedCablePassage p 2) (interleavedCableCopy (C := C) 1) ∧
    MatrixPassNatural (orderedCablePassage p 2) (orderedCablePassage p 1) (interleavedCableCopy (C := C) 1)ᴴ := by
  have merge := (matrixPassNatural_copyProduct_iff p).mpr laws.rowProduct
  rw [orderedCablePassage_one,orderedCablePassage_two,interleavedCableCopy_one_codes]
  have mate := merge.reindex (twoCodeIndex C) (oneCodeIndex C)
  rw [← Matrix.conjTranspose_submatrix] at mate
  have first := reindexMatrixPassage_unitary (oneCodeIndex C) p laws.unitary.1 laws.unitary.2
  have secondUnit := successiveCablePassage_unitary p p laws.unitary.1 laws.unitary.2 laws.unitary.1 laws.unitary.2
  have second := reindexMatrixPassage_unitary (twoCodeIndex C) (successiveCablePassage p p) secondUnit.1 secondUnit.2
  exact ⟨by simpa only [Matrix.conjTranspose_conjTranspose] using mate.adjoint second.2 first.1,mate⟩

omit [DecidableEq C] in
/-- The original two-site exchange is natural in ordered code
coordinates whenever it is the self half-braid of this passage. -/
theorem ProbeHalfBraid.ordered_exchange_square {p : Matrix (X × C) (C × X) ℂ}
    {exchange : Matrix (C × C) (C × C) ℂ} (braid : ProbeHalfBraid exchange p p) :
    MatrixPassNatural (orderedCablePassage p 2) (orderedCablePassage p 2)
      (exchange.submatrix (twoCodeIndex C) (twoCodeIndex C)) := by
  rw [orderedCablePassage_two]
  exact ((probeHalfBraid_iff_cableNatural exchange p p).mp braid).reindex _ _

end SymPlGH.CopyPartition
