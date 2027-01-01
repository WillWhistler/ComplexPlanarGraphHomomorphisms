module

public import SymPlGH.Evaluation.Odd.Chains.JointCrossingLaws
public import SymPlGH.Evaluation.Odd.Chains.MateCable

/-!
# Two letters of a probe passing the joint crossing, moved from the corners (Section 15)

See Lemma 15.16 (the crossing `C : P Q -> Q P` with `e`-corner `e F(tau)`), Lemmas 17.15 and 15.17
(the middle interchange of the
two factor products of the grades).

For a crossing `c : P ⊗ Q → Q ⊗ P`, its cable through the two letters of `P ⊗ P` (`passCable c c`, the second letter
first) and the cable of `c^* : Q ⊗ P → P ⊗ Q` through the two letters of `Q ⊗ Q`:

* `CrossCut.passCable_corner`: if `c` restricts to `t` on the corners `A ⊗ B`, the cable of `c` restricts to the
  cable of `t` on `(A ⊗ A) ⊗ B`;
* `CrossCut.slotPP_of_corner`: **a map of the two letters restricting on the corners to a map passing the cable of
  `t` passes the cable of `c` on the corners** (the two-letter form of `CrossCut.slotP_of_corner`);
* `JointCrossing.natural_slotPP`, `JointCrossing.natural_slotQQ`: for a joint crossing restricting to the crossing
  of a joint corner, a map of `P ⊗ P` natural for the chain through `W` whose restriction to the corner passes the
  cable of `τ` passes the cable of `C`, and a map of `Q ⊗ Q` with the same property for `τ^*` passes the cable of
  `C^*`;
* `Passage.tensorLeft_carrier_comm`: a map of the carrier commuting with the passages of two objects commutes with
  the passage of their tensor product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

namespace CrossCut

section Corners

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P Q A B : C}

/-- **The cable of a crossing restricts to the cable of its restriction to the corners.** -/
theorem passCable_corner (iA : A ⟶ P) (iB : B ⟶ Q) (c : P ⊗ Q ⟶ Q ⊗ P) (t : A ⊗ B ⟶ B ⊗ A)
    (hc : (iA ⊗ₘ iB) ≫ c = t ≫ (iB ⊗ₘ iA)) :
    ((iA ⊗ₘ iA) ⊗ₘ iB) ≫ passCable c c = passCable t t ≫ (iB ⊗ₘ (iA ⊗ₘ iA)) := by
  have h1 : (iA ⊗ₘ (iA ⊗ₘ iB)) ≫ (P ◁ c) = (A ◁ t) ≫ (iA ⊗ₘ (iB ⊗ₘ iA)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : ((iA ⊗ₘ iB) ⊗ₘ iA) ≫ (c ▷ P) = (t ▷ A) ≫ ((iB ⊗ₘ iA) ⊗ₘ iA) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hc, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]
  unfold passCable
  rw [associator_naturality_assoc, reassoc_of% h1, associator_inv_naturality_assoc, reassoc_of% h2,
    associator_naturality]
  simp only [Category.assoc]

/-- **Two letters of the left factor passing the crossing, moved from the corners**: if `c` restricts to `t` on the
corners and `f` restricts to `g` on `A ⊗ A`, with `g` passing the cable of `t`, then `f` passes the cable of `c` on the
corners. -/
theorem slotPP_of_corner (iA : A ⟶ P) (iB : B ⟶ Q) (c : P ⊗ Q ⟶ Q ⊗ P) (t : A ⊗ B ⟶ B ⊗ A)
    (hc : (iA ⊗ₘ iB) ≫ c = t ≫ (iB ⊗ₘ iA)) (f : P ⊗ P ⟶ P ⊗ P) (g : A ⊗ A ⟶ A ⊗ A)
    (hf : (iA ⊗ₘ iA) ≫ f = g ≫ (iA ⊗ₘ iA)) (ht : (g ▷ B) ≫ passCable t t = passCable t t ≫ (B ◁ g)) :
    ((iA ⊗ₘ iA) ⊗ₘ iB) ≫ (f ▷ Q) ≫ passCable c c = ((iA ⊗ₘ iA) ⊗ₘ iB) ≫ passCable c c ≫ (Q ◁ f) := by
  have e1 : ((iA ⊗ₘ iA) ⊗ₘ iB) ≫ (f ▷ Q) = (g ▷ B) ≫ ((iA ⊗ₘ iA) ⊗ₘ iB) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
      Category.comp_id, Category.id_comp]
  have e2 : (iB ⊗ₘ (iA ⊗ₘ iA)) ≫ (Q ◁ f) = (B ◁ g) ≫ (iB ⊗ₘ (iA ⊗ₘ iA)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
      Category.comp_id, Category.id_comp]
  rw [reassoc_of% e1, passCable_corner iA iB c t hc, reassoc_of% ht, ← e2,
    reassoc_of% (passCable_corner iA iB c t hc)]

end Corners

end CrossCut

/-! ### The passage of a tensor product and maps of the carrier -/

section Carrier

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map of the carrier commuting with the passages of two objects commutes with the passage of their tensor
product.** -/
theorem Passage.tensorLeft_carrier_comm {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (π : Z ⟶ Z)
    (hp : (A ◁ π) ≫ p.map = p.map ≫ (π ▷ A)) (hq : (B ◁ π) ≫ q.map = q.map ≫ (π ▷ B)) :
    ((A ⊗ B) ◁ π) ≫ (p.tensorLeft q).map = (p.tensorLeft q).map ≫ (π ▷ (A ⊗ B)) := by
  unfold Passage.tensorLeft
  dsimp only
  calc (A ⊗ B) ◁ π ≫ (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ p.map ▷ B ≫ (α_ Z A B).hom
      = (α_ A B Z).hom ≫ A ◁ ((B ◁ π) ≫ q.map) ≫ (α_ A Z B).inv ≫ p.map ▷ B ≫ (α_ Z A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ A ◁ (q.map ≫ (π ▷ B)) ≫ (α_ A Z B).inv ≫ p.map ▷ B ≫ (α_ Z A B).hom := by
        rw [hq]
    _ = (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ ((A ◁ π) ≫ p.map) ▷ B ≫ (α_ Z A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ (p.map ≫ (π ▷ A)) ▷ B ≫ (α_ Z A B).hom := by
        rw [hp]
    _ = _ := by monoidal

end Carrier

/-! ### Two letters of a probe passing the joint crossing -/

section Words

open SymPlGH.Decision.Spaces

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}

namespace JointCrossing

variable {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (X : JointCrossing D)
  (J : D.JointCorner) (hX : (J.iA ⊗ₘ J.iB) ≫ X.C.hom = J.τ ≫ (J.iB ⊗ₘ J.iA))

/-- **The joint crossing as a passage** of the left probe through the right probe. -/
def passage : Passage (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.P.obj D.Q.obj :=
  ⟨X.C, X.unitary_left, X.unitary_right⟩

/-- The adjoint of the joint crossing as a passage of the right probe through the left probe. -/
def adjPassage : Passage (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.Q.obj D.P.obj :=
  ⟨(ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C,
    by rw [(ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint_adjoint]; exact X.unitary_right,
    by rw [(ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint_adjoint]; exact X.unitary_left⟩

/-- The range projection of two corners of the left probe is the cut of the square of the probe. -/
theorem range_iA₂ :
    (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iA ⊗ₘ J.iA) ≫ (J.iA ⊗ₘ J.iA) =
      lact J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.P.obj) :=
  CrossCut.range_tensor J.e.hom J.e_idem_hom J.e_P_hom J.iA_range J.iA_range

/-- The range projection of two corners of the right probe is the cut of the square of the probe. -/
theorem range_iB₂ :
    (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iB ⊗ₘ J.iB) ≫ (J.iB ⊗ₘ J.iB) =
      lact J.e.hom (Words.real read D.Q.obj ⊗ Words.real read D.Q.obj) :=
  CrossCut.range_tensor J.e.hom J.e_idem_hom J.e_Q_hom J.iB_range J.iB_range

/-- The cut commutes with the square of the left probe. -/
theorem e_PP_hom : lact J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.P.obj) =
    ract J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.P.obj) := by
  rw [← CornerCross.whiskerLeft_lact_of_comm J.e.hom J.e_P_hom (Words.real read D.P.obj), J.e_P_hom,
    ract_tensor]

/-- The cut commutes with the square of the right probe. -/
theorem e_QQ_hom : lact J.e.hom (Words.real read D.Q.obj ⊗ Words.real read D.Q.obj) =
    ract J.e.hom (Words.real read D.Q.obj ⊗ Words.real read D.Q.obj) := by
  rw [← CornerCross.whiskerLeft_lact_of_comm J.e.hom J.e_Q_hom (Words.real read D.Q.obj), J.e_Q_hom,
    ract_tensor]

include hX in
/-- **Two letters of the left probe passing the joint crossing** (Lemmas 15.16 and 17.15): a map of `P ⊗ P` natural
for the chain through `W`, whose restriction to the corners passes the cable of `τ`, passes the cable of `C`. -/
theorem natural_slotPP {f : D.P.obj ⊗ D.P.obj ⟶ D.P.obj ⊗ D.P.obj}
    (hf : ObjNatural (D.R.tensorLeft D.R) (D.R.tensorLeft D.R) f)
    {g : J.A.obj ⊗ J.A.obj ⟶ J.A.obj ⊗ J.A.obj} (hfg : (J.iA ⊗ₘ J.iA) ≫ f.hom = g ≫ (J.iA ⊗ₘ J.iA))
    (hg : (g ▷ J.B.obj) ≫ passCable J.τ J.τ = passCable J.τ J.τ ≫ (J.B.obj ◁ g)) :
    (f ▷ D.Q.obj) ≫ (X.passage.tensorLeft X.passage).map =
      (X.passage.tensorLeft X.passage).map ≫ (D.Q.obj ◁ f) := by
  have hC : ObjNatural ((D.R.tensorLeft D.R).tensorLeft D.S) (D.S.tensorLeft (D.R.tensorLeft D.R))
      (X.passage.tensorLeft X.passage).map :=
    (ObjNatural.associator D.R D.R D.S).comp ((ObjNatural.whiskerLeft D.R X.natural_W).comp
      ((ObjNatural.associator_inv D.R D.S D.R).comp ((ObjNatural.whiskerRight D.R X.natural_W).comp
        (ObjNatural.associator D.S D.R D.R))))
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem ((ObjNatural.whiskerRight D.S hf).comp hC)
    (hC.comp (ObjNatural.whiskerLeft D.S hf)) ?_
  refine CrossCut.lact_eq_of_range (M := (D.P.obj ⊗ D.P.obj) ⊗ D.Q.obj) J.e ((J.iA ⊗ₘ J.iA) ⊗ₘ J.iB)
    (CrossCut.range_tensor J.e.hom J.e_idem_hom (e_PP_hom J) (range_iA₂ J) J.iB_range) ?_
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom]
  exact CrossCut.slotPP_of_corner J.iA J.iB X.C.hom J.τ hX f.hom g hfg hg

include hX in
/-- **Two letters of the right probe passing the adjoint of the joint crossing** (Lemmas 15.16 and 17.15): a map of
`Q ⊗ Q` natural for the chain through `W`, whose restriction to the corners passes the cable of `τ^*`, passes the
cable of `C^*`. -/
theorem natural_slotQQ {f : D.Q.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.Q.obj}
    (hf : ObjNatural (D.S.tensorLeft D.S) (D.S.tensorLeft D.S) f)
    {g : J.B.obj ⊗ J.B.obj ⟶ J.B.obj ⊗ J.B.obj} (hfg : (J.iB ⊗ₘ J.iB) ≫ f.hom = g ≫ (J.iB ⊗ₘ J.iB))
    (hg : (g ▷ J.A.obj) ≫ passCable ((BimCat.bimMonoidalDagger (F := F)).adjoint J.τ)
        ((BimCat.bimMonoidalDagger (F := F)).adjoint J.τ) =
      passCable ((BimCat.bimMonoidalDagger (F := F)).adjoint J.τ)
        ((BimCat.bimMonoidalDagger (F := F)).adjoint J.τ) ≫ (J.A.obj ◁ g)) :
    (f ▷ D.P.obj) ≫ (X.adjPassage.tensorLeft X.adjPassage).map =
      (X.adjPassage.tensorLeft X.adjPassage).map ≫ (D.P.obj ◁ f) := by
  have hW := X.natural_W.adjoint
  have hC : ObjNatural ((D.S.tensorLeft D.S).tensorLeft D.R) (D.R.tensorLeft (D.S.tensorLeft D.S))
      (X.adjPassage.tensorLeft X.adjPassage).map :=
    (ObjNatural.associator D.S D.S D.R).comp ((ObjNatural.whiskerLeft D.S hW).comp
      ((ObjNatural.associator_inv D.S D.R D.S).comp ((ObjNatural.whiskerRight D.S hW).comp
        (ObjNatural.associator D.R D.S D.S))))
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem ((ObjNatural.whiskerRight D.R hf).comp hC)
    (hC.comp (ObjNatural.whiskerLeft D.R hf)) ?_
  refine CrossCut.lact_eq_of_range (M := (D.Q.obj ⊗ D.Q.obj) ⊗ D.P.obj) J.e ((J.iB ⊗ₘ J.iB) ⊗ₘ J.iA)
    (CrossCut.range_tensor J.e.hom J.e_idem_hom (e_QQ_hom J) (range_iB₂ J) J.iA_range) ?_
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom]
  exact CrossCut.slotPP_of_corner J.iB J.iA _ _ (X.adjoint_corner J hX) f.hom g hfg hg

end JointCrossing

end Words

end SymPlGH.Evaluation.Odd.Chains
