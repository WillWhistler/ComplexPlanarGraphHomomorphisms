module

public import SymPlGH.Core.Native.NativeOccupiedEvaluationMate
public import SymPlGH.Problem.Marked.MarkedOwnerTracePairing

/-!
# The placed evaluation square from a literal mate read
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH SymPlGH.NativeOwner OrderedCoordinateMatrix CopyPartition
open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A M H : MarkedOwnerCut.Category R embed}

local notation "U" => (Chart.unit (R := R) (embed := embed))

/-- The readout of the left unitor followed by the inverse right unitor is the matrix of
    `Equiv.prodComm`. -/
theorem read_unitPassage (J : Chart R embed H) :
    ((U).tensor J).read (J.tensor U) ((λ_ H).hom ≫ (ρ_ H).inv) =
      ofEquiv (Equiv.prodComm Unit J.Index) := by
  rw [read_comp _ J,read_leftUnitor,read_rightUnitorInv,ofEquiv_trans]
  apply congrArg ofEquiv
  ext ⟨⟨⟩,h⟩
  rfl

/-- A paid cap whose matrix is the occupied trace commutes with
the actual two carrier passages once their returned blocks are
mates for this same trace. -/
theorem evaluation_natural_of_mate (J : Chart R embed A) (K : Chart R embed M) (L : Chart R embed H)
    (pa : A ⊗ H ⟶ H ⊗ A) (pm : M ⊗ H ⟶ H ⊗ M)
    (cap : (M ⊗ A) ⟶ (𝟙_ (MarkedOwnerCut.Category R embed)))
    (S : Matrix K.Index J.Index ℂ)
    (back : Matrix (J.Index × L.Index) (L.Index × J.Index) ℂ)
    (capRead : (K.tensor J).read U cap = pairingRow S)
    (cancels : back * (J.tensor L).read (L.tensor J) pa = 1)
    (mate : ∀ m a, (∑ n : K.Index, S n a • passageBlock ((K.tensor L).read (L.tensor K) pm) n m) =
      ∑ b : J.Index, S m b • returningBlock back b a) :
    (cap ▷ H) ≫ (λ_ H).hom ≫ (ρ_ H).inv = FixedReference.crossPair pm pa ≫ H ◁ cap := by
  apply (K.tensor J).passage_natural_of_read U L (FixedReference.crossPair pm pa)
    ((λ_ H).hom ≫ (ρ_ H).inv) cap
  rw [read_crossPair,read_unitPassage,capRead]
  exact pairingRow_natural_of_mates S _ back _ cancels mate

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
