module

public import SymPlGH.Paper.Section13AdjoiningNumbering
public import SymPlGH.Paper.Section13OneRestriction

/-!
# Lemma 15.63, the clause on equality structures in signed coordinates: the wires that they pass

In signed coordinates an even equality structure is the copying structure of a finite set of coordinates
(`CodeFamily`): its product is `μ = (coordinateCopy)ᴴ` and its unit the vector `𝟙` of the coordinates. Nothing in a
code family, its carriers or the statements of Section 13 on them asks for these coordinates to be realisable
vectors. A wire `Y` passed by the structures through unitaries `c_s` that are passages for their products and their
units, `c (m ⊗ 1) = (1 ⊗ m)(c ⊗ 1)(1 ⊗ c)` and `c (u ⊗ y) = y ⊗ u`, and satisfy the Yang–Baxter relation with the
passages of the structures, is a carrier of the family (`CodeFamily.carrierOfPassageLaws`): the magic array of
projections follows from these laws (`checkerboardBlockProjections_of_copyNatural`). So the adjoining of a
numbering holds for every such wire (`lemma_15_63_numbering`), and the renumbering tree and the one restriction,
stated for invertible passages, hold for it as well (`passageOfUnitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.GradeZeroSigned

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **A wire passed by the structures with the printed laws is a carrier of the family**: unitary passages `c_s`
natural for the product `μ` of each structure, carrying its unit across, `c(u ⊗ y) = y ⊗ u`, and satisfying the
Yang–Baxter relation with the passages of the structures. -/
def _root_.SymPlGH.Evaluation.Frames.CodeFamily.carrierOfPassageLaws {Y : Type} [Fintype Y] [DecidableEq Y]
    (pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ)
    (iso : ∀ s, (pass s)ᴴ * pass s = 1) (coiso : ∀ s, pass s * (pass s)ᴴ = 1)
    (mul : ∀ s, MatrixPassNatural (successiveCablePassage (pass s) (pass s)) (pass s)
      (coordinateCopy (C := F.X s))ᴴ)
    (unit : ∀ s a, ∑ x, passageBlock (pass s) a x = 1)
    (braid : ∀ s t, ProbeHalfBraid (F.cross s t) (pass s) (pass t)) : F.Carrier Y where
  pass := pass
  unitary s := ⟨iso s, coiso s⟩
  magic s := checkerboardBlockProjections_of_copyNatural (pass s) (iso s) (coiso s) (mul s) (unit s)
  braid := braid

/-- **Lemma 15.63, the equality structures in signed coordinates: adjoining a numbering** (Lemma 13.19). For every
family of equality structures read in signed coordinates, every wire `Y` that they pass by unitaries with the
printed laws, every structure `s` and every number `n + 2` of slots: the passage of the list wire commutes with the
regular projection `O`; its restriction is a unitary from the range of `O ⊗ 1` onto that of `1 ⊗ O`, carries the
unit of the algebra of numberings across and is natural for its product; and a map `f` of two such wires that
commutes with the passages commutes, tensored with the identity of the numberings, with the left and the right
actions of the algebra of numberings. -/
theorem lemma_15_63_numbering {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ)
    (iso : ∀ s, (pass s)ᴴ * pass s = 1) (coiso : ∀ s, pass s * (pass s)ᴴ = 1)
    (mul : ∀ s, MatrixPassNatural (successiveCablePassage (pass s) (pass s)) (pass s)
      (coordinateCopy (C := F.X s))ᴴ)
    (unit : ∀ s a, ∑ x, passageBlock (pass s) a x = 1)
    (braid : ∀ s t, ProbeHalfBraid (F.cross s t) (pass s) (pass t))
    (pass' : ∀ s, Matrix (Y' × F.X s) (F.X s × Y') ℂ)
    (iso' : ∀ s, (pass' s)ᴴ * pass' s = 1) (coiso' : ∀ s, pass' s * (pass' s)ᴴ = 1)
    (mul' : ∀ s, MatrixPassNatural (successiveCablePassage (pass' s) (pass' s)) (pass' s)
      (coordinateCopy (C := F.X s))ᴴ)
    (unit' : ∀ s a, ∑ x, passageBlock (pass' s) a x = 1)
    (braid' : ∀ s t, ProbeHalfBraid (F.cross s t) (pass' s) (pass' t)) (s : σ) (n : ℕ) :
    type_of% (AdjoiningNumbering.numbering_passage F s n
      (F.carrierOfPassageLaws pass iso coiso mul unit braid)) ∧
    ∀ (f : Matrix Y' Y ℂ) (nat : pass' s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ f) =
        (f ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * pass s) (w : (Fin (n + 2) → F.X s) → ℂ),
      type_of% (AdjoiningNumbering.numbering_carrierMap F s n
        (F.carrierOfPassageLaws pass iso coiso mul unit braid)
        (F.carrierOfPassageLaws pass' iso' coiso' mul' unit' braid') f nat w) :=
  ⟨AdjoiningNumbering.numbering_passage F s n _,
    fun f nat w => AdjoiningNumbering.numbering_carrierMap F s n _ _ f nat w⟩

/-- **An invertible passage for the renumbering tree and the one restriction** (Lemmas 13.17–13.19): a unitary
passage `c` of a structure through a wire, with `c⁻¹ = cᴴ`. -/
def passageOfUnitary {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (c : Matrix (Y × Λ) (Λ × Y) ℂ) (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1) : RefPassage Λ Y ℂ where
  c := c
  cinv := cᴴ
  c_cinv := coiso
  cinv_c := iso

end SymPlGH.Paper.GradeZeroSigned
