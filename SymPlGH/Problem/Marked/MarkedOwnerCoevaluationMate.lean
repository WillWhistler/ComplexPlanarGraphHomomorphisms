module

public import SymPlGH.Problem.Marked.MarkedOwnerEvaluationMate
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The placed cup square from the opposite ordered trace
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH SymPlGH.NativeOwner OrderedCoordinateMatrix CopyPartition
open CategoryTheory MonoidalCategory
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A M H : MarkedOwnerCut.Category R embed}

local notation "U" => (Chart.unit (R := R) (embed := embed))

/-- The actual adjoint trace cup passes through the unitary
carrier pair by the mate law in the reversed order. -/
theorem coevaluation_natural_of_mate (J : Chart R embed A) (K : Chart R embed M) (L : Chart R embed H)
    (pa : A ⊗ H ⟶ H ⊗ A) (pm : M ⊗ H ⟶ H ⊗ M)
    (cup : (𝟙_ (MarkedOwnerCut.Category R embed)) ⟶ (A ⊗ M))
    (S : Matrix J.Index K.Index ℂ)
    (cupRead : (U).read (J.tensor K) cup = (pairingRow S)ᴴ)
    (aUnitary : let p := (J.tensor L).read (L.tensor J) pa; pᴴ * p = 1 ∧ p * pᴴ = 1)
    (mUnitary : let p := (K.tensor L).read (L.tensor K) pm; pᴴ * p = 1 ∧ p * pᴴ = 1)
    (mate : ∀ a m, (∑ b : J.Index, S b m • passageBlock ((J.tensor L).read (L.tensor J) pa) b a) =
      ∑ n : K.Index, S a n • returningBlock ((K.tensor L).read (L.tensor K) pm)ᴴ n m) :
    (cup ▷ H) ≫ FixedReference.crossPair pa pm = ((λ_ H).hom ≫ (ρ_ H).inv) ≫ H ◁ cup := by
  apply (U).passage_natural_of_read (J.tensor K) L
    ((λ_ H).hom ≫ (ρ_ H).inv) (FixedReference.crossPair pa pm) cup
  rw [read_crossPair,read_unitPassage,cupRead]
  let P := (J.tensor L).read (L.tensor J) pa
  let Q := (K.tensor L).read (L.tensor K) pm
  let e := Equiv.prodComm Unit L.Index
  have coupled := successiveCablePassage_unitary P Q aUnitary.1 aUnitary.2 mUnitary.1 mUnitary.2
  have unitIso : (ofEquiv e)ᴴ * ofEquiv e = 1 := by
    rw [ofEquiv_adj,ofEquiv_trans,Equiv.self_trans_symm,ofEquiv_refl]
  exact (pairingRow_natural_of_mates S Q Qᴴ P mUnitary.1 mate).adjoint coupled.2 unitIso

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
