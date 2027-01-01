module

public import SymPlGH.Problem.Marked.MarkedOwnerCoevaluationMate

/-!
# Both oriented trace mates on one original bank shore
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH SymPlGH.NativeOwner CopyPartition
open CategoryTheory MonoidalCategory
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A M H : MarkedOwnerCut.Category R embed}

local notation "U" => (Chart.unit (R := R) (embed := embed))

/-- The two ordered mate reads retain the same pairing matrix and
the actual normalized forward and reverse port orders. -/
structure TraceMateRead (J : Chart R embed A) (K : Chart R embed M) (L : Chart R embed H)
    (pa : A ⊗ H ⟶ H ⊗ A) (pm : M ⊗ H ⟶ H ⊗ M) (S : Matrix K.Index J.Index ℂ) : Prop where
  aUnitary : let p := (J.tensor L).read (L.tensor J) pa; pᴴ * p = 1 ∧ p * pᴴ = 1
  mUnitary : let p := (K.tensor L).read (L.tensor K) pm; pᴴ * p = 1 ∧ p * pᴴ = 1
  evaluation : ∀ m a, (∑ n : K.Index, S n a • passageBlock ((K.tensor L).read (L.tensor K) pm) n m) =
    ∑ b : J.Index, S m b • returningBlock ((J.tensor L).read (L.tensor J) pa)ᴴ b a
  coevaluation : ∀ a m, (∑ b : J.Index, Sᵀ b m • passageBlock ((J.tensor L).read (L.tensor J) pa) b a) =
    ∑ n : K.Index, Sᵀ a n • returningBlock ((K.tensor L).read (L.tensor K) pm)ᴴ n m

variable {J : Chart R embed A} {K : Chart R embed M} {L : Chart R embed H}
    {pa : A ⊗ H ⟶ H ⊗ A} {pm : M ⊗ H ⟶ H ⊗ M} {S : Matrix K.Index J.Index ℂ}

/-- The paid trace passes the physical host through the original
ordered inverse and current. -/
theorem TraceMateRead.evaluation_natural (mates : TraceMateRead J K L pa pm S)
    (cap : (M ⊗ A) ⟶ (𝟙_ (MarkedOwnerCut.Category R embed)))
    (capRead : (K.tensor J).read U cap = pairingRow S) :
    (cap ▷ H) ≫ (λ_ H).hom ≫ (ρ_ H).inv = FixedReference.crossPair pm pa ≫ H ◁ cap :=
  evaluation_natural_of_mate J K L pa pm cap S _ capRead mates.aUnitary.1 mates.evaluation

/-- The paid opposite-order adjoint trace passes this same
physical host through the original current and inverse. -/
theorem TraceMateRead.coevaluation_natural (mates : TraceMateRead J K L pa pm S)
    (cup : (𝟙_ (MarkedOwnerCut.Category R embed)) ⟶ (A ⊗ M))
    (cupRead : (U).read (J.tensor K) cup = (pairingRow Sᵀ)ᴴ) :
    (cup ▷ H) ≫ FixedReference.crossPair pa pm = ((λ_ H).hom ≫ (ρ_ H).inv) ≫ H ◁ cup :=
  coevaluation_natural_of_mate J K L pa pm cup Sᵀ cupRead mates.aUnitary mates.mUnitary mates.coevaluation

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
