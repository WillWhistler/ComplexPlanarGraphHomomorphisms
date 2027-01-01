module

public import SymPlGH.Problem.Odd.OddDerivativeCubeWholeWord
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryMarkTranspose
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor

/-!
# The same discarded-word cube on the opposite shore
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.TwoPrimaryMarkLift SymPlGH.Core

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R} {O : TwoPrimaryOriginalBlock D}

/-- Exchange the original gauges and the two orders of the discarded
interaction. The projected chart has the same numbered colours. -/
def TwoPrimaryOriginalBlock.transpose (O : TwoPrimaryOriginalBlock D) :
    TwoPrimaryOriginalBlock D.transpose where
  oddBlock j i := O.oddBlock i j
  gauge side := O.gauge (!side)
  entry_read j i := by
    change P.block i j = O.gauge true j *
      (O.oddBlock (D.discarded false i) (D.discarded true j) *
        D.powered.core (D.retained false i) (D.retained true j)) * O.gauge false i
    rw [O.entry_read i j]
    ac_rfl
  gauge_root side i := O.gauge_root (!side) i
  gauge_projection side i := by
    cases side
    · exact O.gauge_projection true i
    · exact O.gauge_projection false i

/-- The same word products at the transposed physical vertices. -/
def TwoPrimaryMarkLift.WholeWordOddFields.transpose (F : WholeWordOddFields O) :
    WholeWordOddFields O.transpose where
  localWeight := fun side =>
    match side with
    | false => F.localWeight true
    | true => F.localWeight false
  factor := by
    intro side word degree i legal live
    cases side
    · exact F.factor true word degree i legal live
    · exact F.factor false word degree i legal live

namespace DerivativeCube.Tied

set_option backward.isDefEq.respectTransparency false in
/-- The fixed left word is quadratic on its odd support by the
ordered transpose of the physical cube. -/
theorem easyMark_of_leftDephasedWholeOddWord {A L : Type*} [AddCommGroup A] [Fintype A] [Fintype L]
    (F : WholeWordOddFields O) (embed : P.field.K →+* ℂ)
    (wide : 1 < D.period.oddPart) (odd : Odd D.period.oddPart)
    (cardPrimes : ∀ p, p.Prime → p ∣ Nat.card A → p ∣ D.period.oddPart)
    (entryRoots : ∀ i j, P.block i j ^ D.period.fullPeriod = 1)
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod)
    (gauge : ∀ side i, O.gauge side i = 1)
    (right : Fin q ≃ AddChar A ℂ × L) (chart : Fin m ≃ A)
    (entry : ∀ i j, embed (P.block i j ^ D.period.twoPeriod) = (right j).1 (chart (D.discarded false i)))
    (word : List (Fin P.leftFields.length))
    (oddRoot : ∀ degree a, F.weight false word degree a = 0 ∨
      F.weight false word degree a ^ D.period.oddPart = 1)
    (coset : ∀ x : Fin n,
      let read (a : A) := embed (gradedProductTable P.leftFields word
        ((D.powered.onShore false).rowNumber.symm (chart.symm a,x)))
      (∀ a, read a = 0) ∨ ∃ shift : A, ∃ K : AddSubgroup A, ∀ a, read a ≠ 0 ↔ a-shift ∈ K)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    GroupCopyEasyMark (fun a : A => embed (F.weight false word (word.map R.left_grade).sum (chart.symm a))) := by
  have sourceRoots : ∀ side, ShoreMarkRoots P.transpose side D.transpose.period.fullPeriod := by
    intro side
    cases side
    · exact shoreMarkRoots_left (fun mark j => roots true mark ⟨.inr j,rfl⟩)
    · exact shoreMarkRoots_right (fun mark i => roots false mark ⟨.inl i,rfl⟩)
  exact easyMark_of_dephasedWholeOddWord F.transpose embed wide odd cardPrimes
    (fun j i => entryRoots i j) sourceRoots (fun side i => gauge (!side) i)
    right chart (fun j i => entry i j) word oddRoot coset
    (ResidueBoundaryGadget.finite_rays_transpose R _ _ (fun _ => rfl) finite)

end DerivativeCube.Tied
end SymPlGH.TwoSorted
