module

public import SymPlGH.Problem.Marked.MarkedOwnerPayment
public import SymPlGH.Problem.Marked.MarkedParallelSupportedCut
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Compose literal paid rectangles on the original cuts
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "Colour" => Fin l ⊕ Fin r

/-- A map paid by one actual rectangle on these typed cuts. -/
structure LiteralPayment {A B : MarkedOwnerCut.Category R embed}
    (a : MeasuredCut A) (b : MeasuredCut B) (f : A ⟶ B) where
  marked : MarkedRectangularOperator R a.ports.shores b.ports.shores 0 0
  payment : P.field.Kˣ
  read : (alphabet R embed).read (⟨a.ports,b.ports,marked⟩ : Placement R A.X.word B.X.word) =
    a.multiplier b payment • fullRead R embed f

namespace LiteralPayment

variable {A B C A' B' : MarkedOwnerCut.Category R embed} {a : MeasuredCut A} {b : MeasuredCut B} {c : MeasuredCut C}
  {a' : MeasuredCut A'} {b' : MeasuredCut B'} {f : A ⟶ B} {g : B ⟶ C} {h : A' ⟶ B'}

/-- Forget the single-rectangle witness while retaining its
exact generator and field payment. -/
def toPaid (x : LiteralPayment a b f) : PaidMap a b f :=
  PaidMap.generator ⟨a.ports,b.ports,x.marked⟩ rfl rfl x.payment x.read

set_option backward.isDefEq.respectTransparency.types false in
/-- Sewing two literal rectangles is the categorical composition
and carries the product of their original field payments. -/
def comp (x : LiteralPayment a b f) (y : LiteralPayment b c g) : LiteralPayment a c (f ≫ g) := by
  let G : MarkedRectangularOperator R a.ports.shores c.ports.shores 0 0 := x.marked.series y.marked
  let pay := x.toPaid.comp y.toPaid
  refine ⟨G,pay.payment,?_⟩
  have contract : (alphabet R embed).read (⟨a.ports,c.ports,G⟩ : Placement R A.X.word C.X.word) =
      (alphabet R embed).diagramRead pay.recipe := by
    change (G.table.map embed).submatrix (c.ports.numbering Colour) (a.ports.numbering Colour) =
      (y.marked.table.map embed).submatrix (c.ports.numbering Colour) (b.ports.numbering Colour) *
      (x.marked.table.map embed).submatrix (b.ports.numbering Colour) (a.ports.numbering Colour)
    rw [show G = x.marked.series y.marked from rfl,table_series,Matrix.map_mul,Matrix.submatrix_mul_equiv]
  exact contract.trans pay.read

theorem MarkedOwnerLiteralPayment.appendZero (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
    simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]
open MarkedOwnerLiteralPayment

set_option backward.isDefEq.respectTransparency.types false in
/-- Disjoint placement of the original rectangles is their
ordered tensor product, with their exact paid cut lengths. -/
def tensor (x : LiteralPayment a b f) (y : LiteralPayment a' b' h) :
    LiteralPayment (a.tensor a') (b.tensor b') (f ⊗ₘ h) := by
  let G : MarkedRectangularOperator R (a.tensor a').ports.shores (b.tensor b').ports.shores 0 0 :=
    (x.marked.parallel y.marked).castWordsAndCurrents rfl rfl
      (appendZero (R := R) a.ports.length a'.ports.length) (appendZero (R := R) b.ports.length b'.ports.length)
  let pay := x.toPaid.tensor y.toPaid
  refine ⟨G,pay.payment,?_⟩
  have disjoint : (alphabet R embed).read
      (⟨a.ports.pair a'.ports,b.ports.pair b'.ports,G⟩ : Placement R (.tensor A.X.word A'.X.word) (.tensor B.X.word B'.X.word)) =
        (alphabet R embed).diagramRead pay.recipe := by
    change (G.table.map embed).submatrix ((b.ports.pair b'.ports).numbering Colour)
      ((a.ports.pair a'.ports).numbering Colour) = _
    rw [show G.table = (x.marked.parallel y.marked).table from table_castWordsAndCurrents _ _ _ _ _]
    exact table_map_parallel_submatrix x.marked y.marked embed
      (b.ports.numbering Colour) (a.ports.numbering Colour) (b'.ports.numbering Colour) (a'.ports.numbering Colour)
  exact disjoint.trans pay.read

end LiteralPayment
end SymPlGH.TwoSorted.MarkedOwnerCut
