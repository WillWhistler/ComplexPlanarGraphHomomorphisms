module

public import SymPlGH.Problem.Native.NativePaidReferenceComparison

/-!
# The empty original carrier

The two ways of grouping the scalar cut leave the same
marked projector on the reference. Its formula on supported
coordinates is the unit identification and is natural for
every linear comparison of references.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

local notation "Colour" => Fin l ⊕ Fin r
local notation "Void" => empty R emb

omit [Fintype U] in
/-- The two unit identifications give this complete matrix. -/
def referenceEmptySwap : Matrix (Unit × U) (U × Unit) ℂ :=
  (1 : Matrix U U ℂ).submatrix (Equiv.uniqueProd U Unit) (Equiv.prodUnique U Unit)

omit [Fintype U] [DecidableEq U] in
theorem right_empty_chart (J : Matrix (Fin a → Colour) U ℂ) :
    orderedProductChart J emptyPacketChart = J.submatrix id (Equiv.prodUnique U Unit) := by
  ext pins ⟨x,⟨⟩⟩
  have appended : Fin.append pins (Fin.elim0 : Fin 0 → Colour) = pins := by
    rw [Fin.append_elim0]
    rfl
  have read : orderedProductChart J emptyPacketChart
      (Fin.append pins (Fin.elim0 : Fin 0 → Colour)) (x,()) = J pins x := by
    change (J ⊗ₖ emptyPacketChart)
      ((Fin.appendEquiv a 0).symm (Fin.appendEquiv a 0 (pins,Fin.elim0))) (x,()) = J pins x
    rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
    exact mul_one _
  rwa [appended] at read

omit [Fintype U] [DecidableEq U] in
theorem left_empty_chart (J : Matrix (Fin a → Colour) U ℂ) :
    orderedProductChart emptyPacketChart J =
      J.submatrix (fun pins => pins ∘ Fin.cast (Nat.zero_add a).symm) (Equiv.uniqueProd U Unit) := by
  ext row ⟨⟨⟩,x⟩
  obtain ⟨⟨e,pins⟩,rfl⟩ := (Fin.appendEquiv 0 a).surjective row
  have emptyAt : e = Fin.elim0 := Subsingleton.elim _ _
  subst e
  have join : Fin.append (Fin.elim0 : Fin 0 → Colour) pins ∘ Fin.cast (Nat.zero_add a).symm = pins := by
    rw [Fin.elim0_append]
    rfl
  change orderedProductChart emptyPacketChart J
      (Fin.append (Fin.elim0 : Fin 0 → Colour) pins) ((),x) =
    J (Fin.append (Fin.elim0 : Fin 0 → Colour) pins ∘ Fin.cast (Nat.zero_add a).symm) x
  rw [join]
  change (emptyPacketChart ⊗ₖ J) ((Fin.appendEquiv 0 a).symm
    (Fin.appendEquiv 0 a (Fin.elim0,pins))) ((),x) = J pins x
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  exact one_mul _

/-- The scalar passage is the actual marked identity of the
same occupied reference, repackaged at the empty intervals. -/
def referenceThroughEmpty (A : NativePacketCut R emb u p U) :
    (A.tensor Void).PaidMap ((empty R emb).tensor A) (referenceEmptySwap (U := U)) := by
  have inWord : u = Fin.append u (Fin.elim0 : Fin 0 → Bool) := by
    rw [Fin.append_elim0]
    rfl
  have inCurrent : p = Fin.append p (0 : Fin 0 → R.PortCurrent) := by
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _,
      Fin.append_elim0]
    rfl
  have outWord : u ∘ Fin.cast (Nat.zero_add a) = Fin.append (Fin.elim0 : Fin 0 → Bool) u :=
    (Fin.elim0_append u).symm
  have outCurrent : p ∘ Fin.cast (Nat.zero_add a) = Fin.append (0 : Fin 0 → R.PortCurrent) p := by
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
    exact (Fin.elim0_append p).symm
  let G := (A.projector.castOutputArity (Nat.zero_add a)).castWordsAndCurrents
    inWord outWord inCurrent outCurrent
  refine ⟨G,A.projectorScale,?_⟩
  let rows := fun pins : Fin (0+a) → Colour => pins ∘ Fin.cast (Nat.zero_add a).symm
  have table : G.table.map emb = (A.projector.table.map emb).submatrix rows id := by
    ext y x
    change emb (G.table y x) = emb (A.projector.table (rows y) x)
    rw [table_castWordsAndCurrents,table_castOutputArity]
  have coefficient : (A.tensor Void).multiplier ((empty R emb).tensor A) A.projectorScale = emb (A.projectorScale : P.field.K) := by
    simp [multiplier,tensor,empty]
  rw [table,A.projectorRead,coefficient]
  change emb (A.projectorScale : P.field.K) • (A.chart * A.chartᴴ).submatrix rows id = _
  apply congrArg (emb (A.projectorScale : P.field.K) • ·)
  change (A.chart * A.chartᴴ).submatrix rows id =
    orderedProductChart emptyPacketChart A.chart * referenceEmptySwap *
      (orderedProductChart A.chart emptyPacketChart)ᴴ
  let E := Equiv.uniqueProd U Unit
  let F := Equiv.prodUnique U Unit
  rw [right_empty_chart,left_empty_chart,Matrix.conjTranspose_submatrix]
  change _ = A.chart.submatrix rows E * (1 : Matrix U U ℂ).submatrix E F *
    A.chartᴴ.submatrix F id
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_one,Matrix.submatrix_mul_equiv]

/-- The empty reference passage satisfies the comparison even
when the comparison is used only as a fixed linear read. -/
theorem referenceEmptySwap_natural (compare : Matrix V U ℂ) :
    MatrixPassNatural (referenceEmptySwap (U := U)) (referenceEmptySwap (U := V)) compare := by
  unfold MatrixPassNatural referenceEmptySwap
  ext ⟨⟨⟩,y⟩ ⟨x,⟨⟩⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,eq_comm]

end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.TwoSorted.MarkedReferenceComparison

open SymPlGH.TwoSorted.NativePacketCut SymPlGH.NativeOwner

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  (A : NativePacketCut R emb u p U) (B : NativePacketCut R emb v q V)
  (compare : Matrix V U ℂ)

/-- Start the paid comparison at the literal empty carrier. -/
def emptyWord : MarkedReferenceComparison A B compare where
  width := 0
  shore := Fin.elim0
  currents := 0
  Label := Unit
  finite := inferInstance
  discrete := inferInstance
  cut := NativePacketCut.empty R emb
  first := referenceEmptySwap
  second := referenceEmptySwap
  source := referenceThroughEmpty A
  target := referenceThroughEmpty B
  natural := referenceEmptySwap_natural compare

variable {A B compare} {Letter : Type*}

end SymPlGH.TwoSorted.MarkedReferenceComparison
