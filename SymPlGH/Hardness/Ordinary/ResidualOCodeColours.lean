module

public import SymPlGH.Hardness.Ordinary.ResidualSeedGadget

/-!
# Classes and pair colours for the crossed test of width two

For equivalences `X` (classes of `a` colours) and `E` (classes of `e`
colours) on a finite colour type:

* `setoidIndex`, `setoidRep`: an enumeration of the classes of `E`, with
  `setoidRep_rel` and `setoidIndex_setoidRep`;
* `pairColour`: the lifted colours, pairs (base, outer) of colours, numbered;
* `outerClass`: the class of the outer strand of a lifted colour;
* `card_outerClass_fibre`: among the lifted colours whose base strand lies in
  a fixed class of `X`, every class of `E` is the outer class of exactly
  `a e` of them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open scoped BigOperators Classical

variable {ι : Type} [Fintype ι]

/-- The number of classes of an equivalence. -/
abbrev setoidCount (E : Setoid ι) : ℕ := Fintype.card (Quotient E)

/-- The index of the class of a colour. -/
def setoidIndex (E : Setoid ι) (z : ι) : Fin (setoidCount E) :=
  Fintype.equivFin (Quotient E) (Quotient.mk E z)

/-- A representative of a class. -/
def setoidRep (E : Setoid ι) (k : Fin (setoidCount E)) : ι :=
  ((Fintype.equivFin (Quotient E)).symm k).out

/-- The index of the representative of the `k`-th class is `k`. -/
theorem setoidIndex_setoidRep (E : Setoid ι) (k : Fin (setoidCount E)) :
    setoidIndex E (setoidRep E k) = k := by
  unfold setoidIndex setoidRep
  rw [Quotient.out_eq, Equiv.apply_symm_apply]

/-- Every point is related to the representative of its class. -/
theorem setoidRep_rel (E : Setoid ι) (z : ι) : E.r z (setoidRep E (setoidIndex E z)) := by
  unfold setoidIndex setoidRep
  rw [Equiv.symm_apply_apply]
  exact E.symm (Quotient.mk_out z)

/-- Two points have the same class index exactly when they are related. -/
theorem setoidIndex_eq_iff (E : Setoid ι) (z z' : ι) : setoidIndex E z = setoidIndex E z' ↔ E.r z z' := by
  unfold setoidIndex
  rw [(Fintype.equivFin (Quotient E)).apply_eq_iff_eq]
  exact Quotient.eq

/-- The lifted colours: pairs (base, outer), numbered. -/
def pairColour (ι : Type) [Fintype ι] : Fin (Fintype.card (Fin 2 → ι)) ≃ (Fin 2 → ι) :=
  (Fintype.equivFin (Fin 2 → ι)).symm

/-- The class of the outer strand. -/
def outerClass (E : Setoid ι) (x : Fin (Fintype.card (Fin 2 → ι))) : Fin (setoidCount E) :=
  setoidIndex E (pairColour ι x 1)

/-- The lifted colours whose base strand lies in the class of `X` of `c₀`. -/
abbrev blockColours (X : Setoid ι) (c₀ : ι) : Type :=
  {x : Fin (Fintype.card (Fin 2 → ι)) // Quotient.mk X (pairColour ι x 0) = Quotient.mk X c₀}

/-- The numbering of the block colours. -/
def blockEquiv (X : Setoid ι) (c₀ : ι) : Fin (Fintype.card (blockColours X c₀)) ≃ blockColours X c₀ :=
  (Fintype.equivFin _).symm

/-- Every class of a relation of width `w` has `w` elements. -/
theorem card_class (S : Setoid ι) (w : ℕ) (wS : SymPlGH.TwoSorted.ClassAverageWidth S w) (z : ι) :
    Fintype.card {y // S.r z y} = w := by
  rw [← wS z, Fintype.card_subtype]
  rfl

/-- **The fibres of the outer class on a block have `a e` colours.** -/
theorem card_outerClass_fibre (X E : Setoid ι) (a e : ℕ) (wX : SymPlGH.TwoSorted.ClassAverageWidth X a)
    (wE : SymPlGH.TwoSorted.ClassAverageWidth E e) (c₀ : ι) (k : Fin (setoidCount E)) :
    Fintype.card {i // outerClass E (blockEquiv X c₀ i).val = k} = a * e := by
  have e0 : {i // outerClass E (blockEquiv X c₀ i).val = k} ≃
      {x : blockColours X c₀ // outerClass E x.val = k} :=
    Equiv.subtypeEquiv (blockEquiv X c₀) (fun _ => Iff.rfl)
  have e1 : {x : blockColours X c₀ // outerClass E x.val = k} ≃
      {p : Fin 2 → ι // X.r c₀ (p 0) ∧ E.r (setoidRep E k) (p 1)} :=
    { toFun := fun x => ⟨pairColour ι x.1.1, by
        refine ⟨X.symm (Quotient.exact x.1.2), ?_⟩
        have h : setoidIndex E (pairColour ι x.1.1 1) = k := x.2
        exact E.symm ((setoidIndex_eq_iff E _ _).mp (h.trans (setoidIndex_setoidRep E k).symm))⟩
      invFun := fun p => ⟨⟨(pairColour ι).symm p.1, by
          show Quotient.mk X ((pairColour ι) ((pairColour ι).symm p.1) 0) = Quotient.mk X c₀
          rw [Equiv.apply_symm_apply]; exact Quotient.sound (X.symm p.2.1)⟩, by
        show setoidIndex E ((pairColour ι) ((pairColour ι).symm p.1) 1) = k
        rw [Equiv.apply_symm_apply]
        exact ((setoidIndex_eq_iff E _ _).mpr (E.symm p.2.2)).trans (setoidIndex_setoidRep E k)⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        simp
      right_inv := fun p => by
        apply Subtype.ext
        simp }
  have e2 : {p : Fin 2 → ι // X.r c₀ (p 0) ∧ E.r (setoidRep E k) (p 1)} ≃
      {y // X.r c₀ y} × {y // E.r (setoidRep E k) y} :=
    { toFun := fun p => (⟨p.1 0, p.2.1⟩, ⟨p.1 1, p.2.2⟩)
      invFun := fun t => ⟨![t.1.1, t.2.1], t.1.2, t.2.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [Fintype.card_congr (e0.trans (e1.trans e2)), Fintype.card_prod, card_class X a wX, card_class E e wE]

end SymPlGH.Hardness.Ordinary.Outer
