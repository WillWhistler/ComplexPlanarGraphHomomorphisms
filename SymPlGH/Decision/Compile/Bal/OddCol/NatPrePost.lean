module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatWord
public import SymPlGH.Decision.Compile.Bal.OddCol.NatGraded
public import SymPlGH.Decision.Compile.Bal.OddCol.DecPrePost

/-!
# The maps before and after the tested blocks of the decoding lie in every closed class with the components

See Section 44. The components of a graded table in the balanced data
with outer letters are its cups `d_s` and second cups `c_s`, the presenting maps of the wraps of the unit and of the
letters, the presenting maps of the objects `B_r` and the rule maps `R`, the presenting maps of the objects `A_Z` and
the embeddings `e_Z`, and the bridges `a_i` (`GradTab.CompIn`). For every class of maps of the balanced word category
closed under its operations (`MapClosed`, among them the realized maps `NatB`) that contains the components, the map
before the tested block of the decoding (`GradTab.preMap_closed`) and the map after it (`GradTab.postMap_closed`) lie
in the class: both are built from the components by compositions, tensor products, adjoints, scalars, identifications
of equal objects and the coherence maps.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

/-- **A closed class of maps of the balanced word category is closed for its monoidal dagger.** -/
theorem MapClosed.dag_closed {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    {A : ℕ → BimCat F} {P : ∀ {X Y : BalObj A}, (X ⟶ Y) → Prop} (hP : MapClosed P) :
    DagClosed (BalObj.monoidalDagger A) P :=
  ⟨hP.comp, hP.id, hP.add, hP.smul, hP.zero, hP.adjoint, hP.tensor, hP.associator, hP.leftUnitor,
    hP.rightUnitor⟩

section Maps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

/-- **The components of a graded table lie in a class of maps** (Section 44): the cup `d_s` and the second
cup `c_s` of every grading letter, the presenting maps of the presented wraps of the unit and of the letters, the
presenting maps of every object `B_r` and every rule `R`, the presenting maps of every object `A_Z` and every embedding
`e_Z`, and every bridge `a_i`. -/
structure CompIn (T : GradTab G R D z O Gs) (P : ∀ {X Y : BalObj (extA G R D z O)}, (X ⟶ Y) → Prop) : Prop where
  cup : ∀ a, P (T.gc.ltr a).g.cup
  cupR : ∀ a, P (T.gc.ltr a).cupR
  wrapU : ∀ a i, P ((T.gc.ltr a).W.unit.j i)
  wrapL : ∀ a l i, P (((T.gc.ltr a).W.letter l).j i)
  B : ∀ r h i, P ((T.gc.Rs.B r h).j i)
  R : ∀ r h, P (T.gc.Rs.R r h)
  A : ∀ x i, P ((T.inp.A x).j i)
  e : ∀ x, P (T.inp.e x)
  a : ∀ i, P (T.br.a i)

variable {T : GradTab G R D z O Gs} {P : ∀ {X Y : BalObj (extA G R D z O)}, (X ⟶ Y) → Prop}
  (hP : DagClosed (BalObj.monoidalDagger (extA G R D z O)) P) (hT : T.CompIn P)
include hP hT

/-- The strands of the grading letters of a table with components in the class. -/
theorem CompIn.strand_in (x : GLetter T.gc.Φ.n) : StrandIn P (GStrand.letter (T.gc.ltr x)) :=
  strandIn_letter hP _ (hT.cup x) (hT.cupR x) (hT.wrapU x) (hT.wrapL x)

/-- **The summands of the source of the bent normal form** (the flat presentations of the source word and of its
reduction). -/
theorem CompIn.sumIn_ansSrc {es es' : List T.inp.ι} (Pa : T.AnsPaths es es') : SumIn P (T.ansSrc Pa) :=
  sumIn_tensor hP (sumIn_flatNobj hP T.gc T.inp hT.cup hT.wrapU hT.wrapL hT.A es)
    (sumIn_flatPath hP T.gc.ltr hT.cup hT.wrapU hT.wrapL T.gc.Rs hT.B Pa.PM)

/-- **The summands of the target of the bent normal form** (the flat presentations of the target word, of its
reduction and of `V V̄` of the common string). -/
theorem CompIn.sumIn_ansTgt {es es' : List T.inp.ι} (Pa : T.AnsPaths es es') : SumIn P (T.ansTgt Pa) :=
  sumIn_tensor hP (sumIn_tensor hP (sumIn_flatNobj hP T.gc T.inp hT.cup hT.wrapU hT.wrapL hT.A es')
    (sumIn_flatPath hP T.gc.ltr hT.cup hT.wrapU hT.wrapL T.gc.Rs hT.B Pa.PL))
    (sumIn_flatPv hP T.gc.ltr hT.cup hT.wrapU hT.wrapL Pa.PM.last)

end GradTab

end Maps

section Decoding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

attribute [local instance] Bridges.fin

/-- **The map before the tested block of the decoding lies in every closed class containing the components** (Section 44
and Theorem 44.4): the word of the column read through its letters, the bridges at the two ends, the inner
insertions, the normal shape, the reduction and the weighted summand of the source. -/
theorem preMap_closed (T : GradTab G R D z O Gs) (hci : T.CutIns)
    {P : ∀ {X Y : BalObj (extA G R D z O)}, (X ⟶ Y) → Prop} (hP : MapClosed P) (hT : T.CompIn P)
    (lx : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p : List T.br.I) {es' : List T.inp.ι}
    (Pa : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc) es')
    (u : (T.ansSrc Pa).ι) (c : ℝ) : P (T.preMap hci lx i k p Pa u c) := by
  have hD := hP.dag_closed
  have hl := hT.strand_in hD
  unfold GradTab.preMap
  exact hD.comp (phiW_in hD _) (hD.comp (ambG_in hD (hT.a i) (hT.a k)) (hD.comp (hD.whiskerLeft _
    (hD.whiskerRight (hD.comp (JI_in hD T.br hT.a _ i k p) (hD.comp (hD.eqToHom _)
      (hD.comp (nmap_in hD T.gc T.inp hl hT.e _) (hD.comp (hD.whiskerLeft _ (mapTo_in hD T.gc.Rs hl hT.R Pa.PM rfl))
        (hD.comp (hD.associator_inv _ _ _) (hD.whiskerRight (hD.smul _ (hT.sumIn_ansSrc hD Pa u)) _)))))) _))
    (hD.whiskerLeft _ (hD.associator _ _ _))))

/-- **The map after the tested block of the decoding lies in every closed class containing the
components** (Section 44 and
Theorem 44.4): the unbending of the weighted summand of the target, the reduction, the normal shape and the
inner insertions read back, the bridges at the two ends read back and the tested word read through its letters. -/
theorem postMap_closed (T : GradTab G R D z O Gs) (hci : T.CutIns)
    {P : ∀ {X Y : BalObj (extA G R D z O)}, (X ⟶ Y) → Prop} (hP : MapClosed P) (hT : T.CompIn P)
    (ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (q : List T.br.I) {es : List T.inp.ι}
    (Pa : T.AnsPaths es ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (v : (T.ansTgt Pa).ι) (c : ℝ) : P (T.postMap hci ly i k q Pa v c) := by
  have hD := hP.dag_closed
  have hl := hT.strand_in hD
  unfold GradTab.postMap
  exact hD.comp (hD.whiskerLeft _ (hD.associator_inv _ _ _)) (hD.comp (hD.whiskerLeft _ (hD.whiskerRight
    (hD.comp (unbend_in hD (strandIn_strS hD T.gc.ltr hl Pa.PM.last).ev
      (hD.adjoint (hD.smul _ (hT.sumIn_ansTgt hD Pa v)))) (hD.comp (hD.associator _ _ _)
        (hD.comp (hD.whiskerLeft _ (hD.adjoint (mapTo_in hD T.gc.Rs hl hT.R Pa.PL Pa.hl)))
          (hD.comp (hD.adjoint (nmap_in hD T.gc T.inp hl hT.e _)) (hD.comp (hD.eqToHom _)
            (hD.adjoint (JI_in hD T.br hT.a _ i k q))))))) _))
    (hD.comp (hD.adjoint (ambG_in hD (hT.a i) (hT.a k))) (hD.adjoint (phiW_in hD _))))

end GradTab

end Decoding

end SymPlGH.Decision.Compile.Bal.OddCol
