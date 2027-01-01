module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairVecL
public import SymPlGH.Evaluation.Ordinary.NeutralFrame
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor

/-!
# Actions of the fibre of a global point are the fibres of the actions of the point

Lemma 17.16 (morphisms act on the
regular fibre by postcomposition, the tensor structure is the join). In the regular fibre of a reading over pointed
labels, the left action through a read action `N ⊗ X → X` by the component at a label of a global point `g : 𝟙 → N`
is the fibre of the left action `λ⁻¹ ≫ (g ▷ X) ≫ act` of `g` (`regular_vecL_evenHom`); on the fibre over the pairs it
is the lift of that fibre to the pairs (`pair_vecL_evenComp`), and the same holds for right multiplication
(`regular_vecR_evenHom`, `pair_vecR_evenComp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {N : Word L}

/-- The fibre of an arrow acts on the coordinates of an arrow of a fibre by postcomposition. -/
theorem fibreMor_cv {X Y : Word L} (w : R.w X ⟶ R.w Y) {a c : J₀ × Bool} (h : P.obj a ⟶ R.w X ⊗ P.obj c) :
    R.fibreMor P w a c *ᵥ R.cv h = R.cv (h ≫ (w ▷ P.obj c)) := by
  rw [fibreMor_mulVec, decode_cv]
  rfl

/-- **The left action of a global point** through a read action `N ⊗ X → X`. -/
abbrev pointLMul {X : Word L} (act : F.homSpan (.tensor N X) X) (g : 𝟙_ Q ⟶ R.w N) : R.w X ⟶ R.w X :=
  (λ_ (R.w X)).inv ≫ (g ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act

/-- The join of the component of a point with an arrow, followed by the read product, is the arrow followed by the left
multiplication by the point. -/
theorem joinHom_evenHom_mul {X : Word L} (act : F.homSpan (.tensor N X) X) (g : 𝟙_ Q ⟶ R.w N)
    {a c : J₀ × Bool} (h : P.obj a ⟶ R.w X ⊗ P.obj c) :
    (P.joinHom (LeftFermion.evenHom (P := P) g a) h ≫ ((R.e N X).inv ▷ P.obj c)) ≫ (R.G act ▷ P.obj c) =
      h ≫ (R.pointLMul act g ▷ P.obj c) := by
  simp only [PointedLabels.joinHom, LeftFermion.evenHom, pointLMul, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc]
  monoidal

/-- **The right action of a global point** through a read action `X ⊗ N → X`. -/
abbrev pointRMul {X : Word L} (act : F.homSpan (.tensor X N) X) (g : 𝟙_ Q ⟶ R.w N) : R.w X ⟶ R.w X :=
  (ρ_ (R.w X)).inv ≫ (R.w X ◁ g) ≫ (R.e X N).inv ≫ R.G act

/-- The join of an arrow with the component of a point, followed by the read product, is the arrow followed by the
right multiplication by the point. -/
theorem joinHom_mul_evenHom {X : Word L} (act : F.homSpan (.tensor X N) X) (g : 𝟙_ Q ⟶ R.w N)
    {a c : J₀ × Bool} (h : P.obj a ⟶ R.w X ⊗ P.obj c) :
    (P.joinHom h (LeftFermion.evenHom (P := P) g c) ≫ ((R.e X N).inv ▷ P.obj c)) ≫ (R.G act ▷ P.obj c) =
      h ≫ (R.pointRMul act g ▷ P.obj c) := by
  simp only [PointedLabels.joinHom, LeftFermion.evenHom, pointRMul, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

include Mv in
/-- **Right multiplication by the component of a global point is the fibre of the right multiplication by the
point.** -/
theorem regular_vecR_evenHom {X : Word L} (act : F.homSpan (.tensor X N) X) (g : 𝟙_ Q ⟶ R.w N)
    (a x : J₀ × Bool) :
    (R.regularFibre P).vecR (fun a c => (R.regularFibre P).map act a c) (b := x) (c := x)
        (R.cv (LeftFermion.evenHom (P := P) g x)) a =
      R.fibreMor P (R.pointRMul act g) a x := by
  refine Matrix.ext_iff_mulVec.mpr fun (v : P.Idx a (R.w X ⊗ P.obj x) → ℂ) => ?_
  rw [← R.cv_decode (P := P) v]
  refine (RegularFibre.vecR_mulVec (R := R.regularFibre P) _ _ _ _).trans ?_
  change R.fibreMap P act a x *ᵥ (R.fibreJ P X N a x *ᵥ relTensorVec x (R.cv _) (R.cv _)) = _
  rw [fibreJ_cv, fibreMap_cv]
  exact (congrArg R.cv (R.joinHom_mul_evenHom act g _)).trans (R.fibreMor_cv _ _).symm

include Mv in
/-- **Left multiplication by the component of a global point is the fibre of the left multiplication by the
point.** -/
theorem regular_vecL_evenHom {X : Word L} (act : F.homSpan (.tensor N X) X) (g : 𝟙_ Q ⟶ R.w N)
    (a c : J₀ × Bool) :
    (R.regularFibre P).vecL (fun a c => (R.regularFibre P).map act a c) (a := a) (b := a)
        (R.cv (LeftFermion.evenHom (P := P) g a)) c =
      R.fibreMor P (R.pointLMul act g) a c := by
  refine Matrix.ext_iff_mulVec.mpr fun (v : P.Idx a (R.w X ⊗ P.obj c) → ℂ) => ?_
  rw [← R.cv_decode (P := P) v]
  refine (RegularFibre.vecL_mulVec (R := R.regularFibre P) _ _ _ _).trans ?_
  change R.fibreMap P act a c *ᵥ (R.fibreJ P N X a c *ᵥ relTensorVec a (R.cv _) (R.cv _)) = _
  rw [fibreJ_cv, fibreMap_cv]
  exact (congrArg R.cv (R.joinHom_evenHom_mul act g _)).trans (R.fibreMor_cv _ _).symm

/-- **On the fibre over the pairs, left multiplication by the component of a global point is the lift of the fibre of
the left multiplication by the point** (Lemma 17.16). -/
theorem pair_vecL_evenComp {X : Word L} (act : F.homSpan (.tensor N X) X) (g : 𝟙_ Q ⟶ R.w N) (b c : J₀) :
    (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
        (R.evenComp Mv g b) c =
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P (R.pointLMul act g) a c) b c :=
  RegularFermionFibre.pair_vecL_even _ act _ _ c fun u => R.regular_vecL_evenHom Mv act g (b, false) (c, u)

/-- **On the fibre over the pairs, right multiplication by the component of a global point is the lift of the fibre
of the right multiplication by the point** (Lemma 17.16): on the exponent `1` the component is moved by the
fermion, and the move of the component of a point is its component at the partner label. -/
theorem pair_vecR_evenComp {X : Word L} (act : F.homSpan (.tensor X N) X) (g : 𝟙_ Q ⟶ R.w N) (a c : J₀) :
    (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
        (R.evenComp Mv g c) a =
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P (R.pointRMul act g) a c) a c := by
  have hm : (R.fermionFibre Mv).move N (c, false) (c, false) *ᵥ R.pcv Mv (LeftFermion.evenHom (P := P) g (c, false)) =
      R.pcv Mv (LeftFermion.evenHom (P := P) g (c, true)) :=
    (R.moveMat_cv Mv N _).trans (congrArg R.cv (LeftFermion.moveHom_evenHom g (c, false)))
  refine RegularFermionFibre.pair_vecR_even _ act _ _ a (R.regular_vecR_evenHom Mv act g (a, false) (c, false)) ?_
  rw [hm]
  exact R.regular_vecR_evenHom Mv act g (a, false) (c, true)

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
