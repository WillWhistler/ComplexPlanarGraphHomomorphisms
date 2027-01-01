module

public import SymPlGH.Core.FiveRailNestedCup
public import SymPlGH.Problem.NeutralCodeMapBankParallel

/-!
# Lay out the exterior crossings on the fixed five-strand word

Each of the two exterior intervals keeps its original ordered
cuts. The host identity lies between their placements. Native
adjoints supply the reversal on the final pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

/-- The blocked physical word for the original pair of probes,
the host, and the reversed pair. Each strand can have its own
fixed number of physical ports. -/
def fiveRailWord {a b n : ℕ} (p : Fin a → Bool) (q : Fin b → Bool) (x : Fin n → Bool) :
    Fin ((a+b)+(n+(b+a))) → Bool :=
  Fin.append (Fin.append p q) (Fin.append x (Fin.append q p))

/-- Isometric support is specified separately for each of the
three strands and retained in their exact physical order. -/
def fiveRailChart {l r a b n : ℕ} {A B X : Type}
    (P : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ) (Q : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ)
    (H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) :
    Matrix (Fin ((a+b)+(n+(b+a))) → Fin l ⊕ Fin r) (FiveRail A B X) ℂ :=
  orderedProductChart (orderedProductChart P Q) (orderedProductChart H (orderedProductChart Q P))

namespace FramedProductData

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

local notation "read" => D.presentation.field.complexEmbedding

/-- The actual exterior exchange comes from the original
crossing, its native adjoint and the intervening host wire. -/
theorem native_five_rail_switch (C : Matrix (B×A) (A×B) ℂ)
    (actual : C ∈ D.neutralCodeMapBank (Fin.append p q) (Fin.append q p)
      (orderedProductChart J K) (orderedProductChart K J))
    (wire : (1 : Matrix X X ℂ) ∈ D.neutralCodeMapBank x x H H)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ i a, read (D.presentation.leftFields.get (mirror.leftLabel i) a) =
      star (read (D.presentation.leftFields.get i a)))
    (right : ∀ i b, read (D.presentation.rightFields.get (mirror.rightLabel i) b) =
      star (read (D.presentation.rightFields.get i b))) :
    fiveRailSwitch (X := X) C ∈ D.neutralCodeMapBank (fiveRailWord p q x) (fiveRailWord q p x)
      (fiveRailChart J K H) (fiveRailChart K J H) :=
  D.neutralCodeMapBank_parallel actual
    (D.neutralCodeMapBank_parallel wire (D.neutralCodeMapBank_adjoint mirror edges left right actual))

end FramedProductData
end SymPlGH.TwoSorted
