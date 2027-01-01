module

public import SymPlGH.Paper.ProcedureOrdinary
public import SymPlGH.Paper.ProcedurePurifiedTheorem

/-!
# The steps on the purified block, nonbipartite blocks

For a symmetric block `A` and a purification `B` of it, `B` is symmetric too
(`symmetric_of_sameRelations`: the quotient `A(x, y)/A(y, x) = 1` is a root of
unity, so `B(x, y)/B(y, x)` equals it). The steps are those of the bipartite
case with the data of the columns equal to those of the rows
(`Labelling.Symmetric`); Step 6 is omitted, and Steps 4, 5 and 7 are read on
the rows (`Labelling.PurifiedRowSpec`). The normal form returned has a
symmetric Hadamard factor and one family of phases
(`purifiedOrdinaryOutput`).

**Soundness** (`hasNormalForm_of_purifiedSteps`), **completeness**
(`purifiedSteps_pass_of_normalForm`), and the theorem
(`hasNormalForm_iff_purifiedSteps`): a symmetric block has a normal form
exactly when the steps on a purification of it succeed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ}

/-- A zero-free table with the relations of a symmetric table is symmetric. -/
theorem symmetric_of_sameRelations {A B : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0)
    (hB : ∀ x y, B x y ≠ 0) (h : SameRelations A B) (hs : ∀ x y, A x y = A y x) (x y : Fin q) :
    B x y = B y x := by
  set v := unitVector x y - unitVector y x
  have eA : entryProduct A v = 1 := by
    rw [entryProduct_sub hA, entryProduct_unitVector, entryProduct_unitVector, hs x y,
      div_self (hA y x)]
  have t : IsOfFinOrder (entryProduct A v) := by rw [eA]; exact IsOfFinOrder.one
  have e := (h v).2 t
  rw [eA, entryProduct_sub hB, entryProduct_unitVector, entryProduct_unitVector] at e
  exact (div_eq_one_iff_eq (hB y x)).mp e.symm

namespace Labelling

variable {B : Fin q → Fin q → ℂ} (L : Labelling B) (Ed : ExponentData L.K)

/-- **Steps 4, 5 and 7 on the rows of the purified block**, for a nonbipartite
block. -/
structure PurifiedRowSpec : Prop where
  rowWord_iff : ∀ x x', L.rowWord x = L.rowWord x' ↔ SameTableRows Ed.table x x'
  rowAdj_iff : ∀ x x', hammingDist (L.rowWord x) (L.rowWord x') = 1 ↔ IntervalAdj Ed.table x x'
  rowIndex_iff : ∀ x x', L.rowIndex x = L.rowIndex x' ↔ SameCoreRows L.K L.o' x x'

end Labelling

section Ordinary

variable {B : Fin q → Fin q → ℂ} (hB : IsPurifiedTable B) (hB0 : ∀ x y, B x y ≠ 0) [NeZero q]

include hB hB0 in
/-- **Completeness, nonbipartite.** On a purified block with a normal form,
for every symmetric labelling found by Steps 1 to 7 from any data of Step 4
and every choice of the square roots, the tests of Steps 3, 5, 8 and 9 pass. -/
theorem purifiedSteps_pass_of_normalForm (F : NormalForm B) (L : Labelling B) (hS : L.Symmetric)
    (hC : L.ClassPass) (Ed : ExponentData L.K) (hR : L.PurifiedRowSpec Ed)
    (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) :
    L.PurifiedTests Ed ∧ L.Step8Pass ∧ L.Step9Pass := by
  set Fb := F.toBipartite
  obtain ⟨c, ν, hN⟩ := exists_cubeProduct_of_form hB hB0 Fb L hC Ed
  set R := rowScale Fb L hC
  set R' := colScale Fb L hC
  obtain ⟨π, t, hL⟩ := exists_cube_relabel (rw Fb) L.rowWord (rw_surjective Fb) L.rowWord_surjective
    (fun x x' => (sameTableRows_iff hN (cw_surjective Fb) x x').symm.trans
      (hR.rowWord_iff x x').symm)
    (fun x x' => (intervalAdj_iff hN (rw_surjective Fb) (cw_surjective Fb) (card_cw_fibre Fb)
      x x').symm.trans
      (hR.rowAdj_iff x x').symm)
  obtain ⟨α, hα⟩ := exists_index_relabel (ri Fb) L.rowIndex (ri_surjective Fb) L.rowIndex_surjective
    (fun x x' => (sameCoreRows_quotient_iff Fb R R' L.o' x x').symm.trans
      (hR.rowIndex_iff x x').symm)
  have ρel : Relabel Fb L :=
    { perm := π, rowShift := t, colShift := t, rowIdx := α, colIdx := α
      rowWord := hL
      colWord := fun y => by rw [hS.word]; exact hL y
      rowIndex := hα
      colIndex := fun y => by rw [hS.index]; exact hα y }
  set P := presentedByOfRelabel Fb L hC ρel
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩ := colourLaws_of_relabel Fb L hC ρel
  exact ⟨purifiedTests_of_form hB hB0 Fb L hC Ed,
    Labelling.step8Pass_of_presented P hsq, Labelling.step9Pass_of_presented P hsq r1 r2 c1 c2⟩

include hB hB0 in
/-- **The steps can be run**, nonbipartite: on a purified block with a normal
form there are data of Step 4 and a symmetric labelling meeting the
specifications of Steps 1 to 7, with square roots of the cross ratios. -/
theorem exists_purifiedSymmetricLabelling (F : NormalForm B) :
    ∃ (L : Labelling B) (Ed : ExponentData L.K), L.Symmetric ∧ L.ClassPass ∧ L.PurifiedRowSpec Ed ∧
      ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν := by
  set Fb := F.toBipartite
  set G := quotientPresentation Fb (MagScale.refl (rm Fb)) (MagScale.refl (cm Fb))
  have hU := uniformClasses_quotient Fb (MagScale.refl (rm Fb)) (MagScale.refl (cm Fb))
  obtain ⟨Ed⟩ := exists_exponentData (K := quotientTable B (rm Fb) (cm Fb)) G.table_ne_zero
    (G.pathRatio_ne_zero hU)
  obtain ⟨c, ν, hN⟩ := exists_cubeProduct_of_form hB hB0 Fb (labellingOfForm Fb)
    (classPass_ofForm Fb) Ed
  refine ⟨labellingOfForm Fb, Ed, ⟨rfl, rfl, rfl, rfl, rfl⟩, classPass_ofForm _, ⟨fun x x' =>
    (sameTableRows_iff hN (cw_surjective Fb) x x').symm, fun x x' =>
    (intervalAdj_iff hN (rw_surjective Fb) (cw_surjective Fb) (card_cw_fibre Fb) x x').symm,
    (quotientSpec_ofForm Fb).rowIndex_iff⟩, coupling_sq_ofForm _⟩

end Ordinary

section Theorem

variable {A B : Fin q → Fin q → ℂ}

/-- **The output of the steps, nonbipartite**: the normal form computed on the
purification `B`, carried back to `A`. -/
def purifiedOrdinaryOutput [NeZero q] (hA : ∀ x y, A x y ≠ 0) (hs : ∀ x y, A x y = A y x)
    (hP : IsPurification A B) (L : Labelling B) (hS : L.Symmetric) (hC : L.ClassPass)
    (h8 : L.Step8Pass) (h9 : L.Step9Pass) : NormalForm A :=
  (L.toNormalForm hS (symmetric_of_sameRelations hA hP.1 hP.2.2 hs) hC h8 h9).transferForm hP.1 hA
    hP.2.2.symm

/-- **Soundness, nonbipartite.** -/
theorem hasNormalForm_of_purifiedSteps [NeZero q] (hA : ∀ x y, A x y ≠ 0)
    (hs : ∀ x y, A x y = A y x)
    (hP : IsPurification A B) (L : Labelling B) (hS : L.Symmetric) (hC : L.ClassPass)
    (h8 : L.Step8Pass) (h9 : L.Step9Pass) : HasNormalForm A :=
  ⟨purifiedOrdinaryOutput hA hs hP L hS hC h8 h9⟩

/-- **Theorem (the explicit steps on the purified block), nonbipartite.** A
symmetric block has a normal form exactly when the steps on a purification of
it succeed; then they return one (`purifiedOrdinaryOutput`). -/
theorem hasNormalForm_iff_purifiedSteps [NeZero q] (hA : ∀ x y, A x y ≠ 0)
    (hs : ∀ x y, A x y = A y x)
    (hP : IsPurification A B) :
    HasNormalForm A ↔ ∃ (L : Labelling B) (Ed : ExponentData L.K), L.Symmetric ∧ L.ClassPass ∧
      L.PurifiedRowSpec Ed ∧ (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.PurifiedTests Ed ∧
        L.Step8Pass ∧ L.Step9Pass := by
  constructor
  · rintro ⟨F⟩
    set FB := F.transferForm hA hP.1 hP.2.2
    have hpur := isPurified_of_isPurification hP
    obtain ⟨L, Ed, hS, hC, hR, hsq⟩ := exists_purifiedSymmetricLabelling hpur hP.1 FB
    exact ⟨L, Ed, hS, hC, hR, hsq, purifiedSteps_pass_of_normalForm hpur hP.1 FB L hS hC Ed hR hsq⟩
  · rintro ⟨L, -, hS, hC, -, -, -, h8, h9⟩
    exact hasNormalForm_of_purifiedSteps hA hs hP L hS hC h8 h9

end Theorem

end SymPlGH.Paper.Procedure
