module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralOddMul

/-!
# Right multiplication by the component of an odd point

See Lemma 17.16. On the fibre over the pairs, the right action of a vector of
exponent `1` at `(c, c)` through an action `X ⊗ N → X` sends each exponent of the fibre of `X` at `(a, c)` to the
other one. On the exponent `1` it acts regularly by the vector; on the exponent `0` it acts by the vector moved by
the fermion (`pair_vecR_odd_true`, `pair_vecR_odd_false`). Take an endomorphism `k` of `X` that commutes with the
right multiplication by an odd point `q : f → N`. Right multiplication by an arrow `l⁻¹ ≫ (q ▷ e')`, through an
isomorphism `l : f ⊗ e' ≅ e` of labels, then intertwines the fibres of `k` at `e` and `e'`
(`regular_vecR_oddArrow_comm`). The component of `q` and its move are arrows of this form. So on the fibre over the
pairs, the lift of the fibre of `k` commutes with the right multiplication by the component of `q`
(`pair_vecR_oddComp_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **Right multiplication by a vector of exponent one on the exponent `1`**: the regular right action of the vector
on the exponent `0`. -/
theorem pair_vecR_odd_true {N X : Word L} (act : F.homSpan (.tensor X N) X) {c : J₀}
    (x₁ : R.Idx N (c, false) (c, true) → ℂ) (a : J₀) (v : R.fermionIdx X a c → ℂ) (o : R.Idx X (a, false) (c, true)) :
    (R.pairFibre.vecR (fun a c => R.pairFibre.map act a c) (R.pairMk 0 x₁) a *ᵥ v) ⟨true, o⟩ =
      (R.toRegularFibre.vecR (fun a c => R.toRegularFibre.map act a c) x₁ (a, false) *ᵥ fun i => v ⟨false, i⟩) o := by
  rw [RegularFibre.vecR_mulVec, RegularFibre.vecR_mulVec]
  have h1 := congrFun (R.fermionMap_mulVec act a c (R.fermionJ X N a c *ᵥ relTensorVec c v (R.pairMk 0 x₁)) true) o
  have h2 := R.fermionJ_mulVec' X N a c c v (R.pairMk 0 x₁) true
  refine h1.trans ?_
  rw [h2, Fintype.sum_bool, R.moveBy_true' (N := N), R.moveBlock_true' (N := N), pairMk_false, mulVec_zero,
    relTensorVec_zero_right, mulVec_zero, zero_add, R.moveBy_false' (N := N), pairMk_true]

/-- **Right multiplication by a vector of exponent one on the exponent `0`**: the regular right action of the moved
vector on the exponent `1`. -/
theorem pair_vecR_odd_false {N X : Word L} (act : F.homSpan (.tensor X N) X) {c : J₀}
    (x₁ : R.Idx N (c, false) (c, true) → ℂ) (a : J₀) (v : R.fermionIdx X a c → ℂ) (o : R.Idx X (a, false) (c, false)) :
    (R.pairFibre.vecR (fun a c => R.pairFibre.map act a c) (R.pairMk 0 x₁) a *ᵥ v) ⟨false, o⟩ =
      (R.toRegularFibre.vecR (fun a c => R.toRegularFibre.map act a c) (R.move N (c, false) (c, true) *ᵥ x₁)
        (a, false) *ᵥ fun i => v ⟨true, i⟩) o := by
  rw [RegularFibre.vecR_mulVec, RegularFibre.vecR_mulVec]
  have h1 := congrFun (R.fermionMap_mulVec act a c (R.fermionJ X N a c *ᵥ relTensorVec c v (R.pairMk 0 x₁)) false) o
  have h2 := R.fermionJ_mulVec' X N a c c v (R.pairMk 0 x₁) false
  refine h1.trans ?_
  rw [h2, Fintype.sum_bool, R.moveBy_true' (N := N), R.moveBlock_false' (N := N), pairMk_true,
    R.moveBy_false' (N := N), pairMk_false, relTensorVec_zero_right, mulVec_zero, add_zero]
  rfl

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary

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
  (Mv : FermionMove P f ε) {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N X : Word (Option ι)}

/-- **Right multiplication by an arrow through an odd point intertwines the fibres of an endomorphism commuting with
the right multiplication by the point** on the regular fibre. -/
theorem regular_vecR_oddArrow_comm (act : F.homSpan (.tensor X N) X) (q : f ⟶ R.w N) (k : R.w X ⟶ R.w X)
    (hk : (k ▷ f) ≫ (R.w X ◁ q) ≫ (R.e X N).inv ≫ R.G act = (R.w X ◁ q) ≫ (R.e X N).inv ≫ R.G act ≫ k)
    {e e' : J₀ × Bool} (l : f ⊗ P.obj e' ≅ P.obj e) (a : J₀ × Bool) (v : (R.regularFibre P).Idx X a e → ℂ) :
    R.fibreMor P k a e' *ᵥ ((R.regularFibre P).vecR (fun a c => (R.regularFibre P).map act a c) (b := e) (c := e')
        (R.cv (l.inv ≫ (q ▷ P.obj e'))) a *ᵥ v) =
      (R.regularFibre P).vecR (fun a c => (R.regularFibre P).map act a c) (b := e) (c := e')
        (R.cv (l.inv ≫ (q ▷ P.obj e'))) a *ᵥ (R.fibreMor P k a e *ᵥ v) := by
  have hcv : ∀ {e₁ e₂ : J₀ × Bool} (h : P.obj e₁ ⟶ R.w X ⊗ P.obj e₂),
      R.fibreMor P k e₁ e₂ *ᵥ R.cv h = R.cv (h ≫ (k ▷ P.obj e₂)) := by
    intro e₁ e₂ h
    rw [fibreMor_mulVec, decode_cv]
    rfl
  have hvec : ∀ h : P.obj a ⟶ R.w X ⊗ P.obj e,
      (R.regularFibre P).vecR (fun a c => (R.regularFibre P).map act a c) (b := e) (c := e')
        (R.cv (l.inv ≫ (q ▷ P.obj e'))) a *ᵥ R.cv h =
      R.cv ((P.joinHom h (l.inv ≫ (q ▷ P.obj e')) ≫ ((R.e X N).inv ▷ P.obj e')) ≫ (R.G act ▷ P.obj e')) := by
    intro h
    refine (RegularFibre.vecR_mulVec (R := R.regularFibre P) _ _ _ _).trans ?_
    change R.fibreMap P act a _ *ᵥ (R.fibreJ P X N a _ *ᵥ relTensorVec _ (R.cv _) (R.cv _)) = _
    rw [fibreJ_cv, fibreMap_cv]
  rw [← R.cv_decode (P := P) v]
  erw [hvec, hcv, hcv, hvec]
  congr 1
  have hk' := congrArg (· ▷ P.obj e') hk
  simp only [comp_whiskerRight] at hk'
  simp only [PointedLabels.joinHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc, associator_inv_naturality_middle_assoc,
    associator_inv_naturality_left_assoc, hk']

/-- **On the fibre over the pairs, the lift of the fibre of an endomorphism commuting with the right multiplication
by an odd point commutes with the right multiplication by the component of the point** (Lemma 17.16). -/
theorem pair_vecR_oddComp_comm (act : F.homSpan (.tensor X N) X) (q : f ⟶ R.w N) (k : R.w X ⟶ R.w X)
    (hk : (k ▷ f) ≫ (R.w X ◁ q) ≫ (R.e X N).inv ≫ R.G act = (R.w X ◁ q) ≫ (R.e X N).inv ≫ R.G act ≫ k)
    (a c : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c *
        (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.oddComp Mv Lf q c) a =
      (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.oddComp Mv Lf q c) a * (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨s, o⟩
  erw [RegularFermionFibre.liftPair_apply_mulVec]
  cases s
  · have hmv : (R.fermionFibre Mv).move N (c, false) (c, true) *ᵥ R.pcv Mv (Lf.oddHom q c) =
        R.cv ((Lf.l (c, false)).inv ≫ (q ▷ P.obj (c, false))) :=
      (R.moveMat_cv Mv N _).trans (congrArg R.cv (Lf.moveHom_oddHom q c))
    have e1 : (fun i => ((R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
        (R.oddComp Mv Lf q c) a *ᵥ v) ⟨false, i⟩) = (R.regularFibre P).vecR
          (fun a c => (R.regularFibre P).map act a c) (b := (c, true)) (c := (c, false))
          (R.cv ((Lf.l (c, false)).inv ≫ (q ▷ P.obj (c, false)))) (a, false) *ᵥ fun i => v ⟨true, i⟩ := by
      funext i
      erw [(R.fermionFibre Mv).pair_vecR_odd_false act (R.pcv Mv (Lf.oddHom q c)) a v i, hmv]
      rfl
    erw [(R.fermionFibre Mv).pair_vecR_odd_false act (R.pcv Mv (Lf.oddHom q c)) a _ o, hmv, e1,
      regular_vecR_oddArrow_comm R act q k hk (Lf.l (c, false)) (a, false), RegularFermionFibre.liftPair_mulVec]
    rfl
  · have e1 : (fun i => ((R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
        (R.oddComp Mv Lf q c) a *ᵥ v) ⟨true, i⟩) = (R.regularFibre P).vecR
          (fun a c => (R.regularFibre P).map act a c) (b := (c, false)) (c := (c, true))
          (R.cv ((Lf.l (c, true)).inv ≫ (q ▷ P.obj (c, true)))) (a, false) *ᵥ fun i => v ⟨false, i⟩ :=
      funext fun i => (R.fermionFibre Mv).pair_vecR_odd_true act (R.pcv Mv (Lf.oddHom q c)) a v i
    erw [(R.fermionFibre Mv).pair_vecR_odd_true act (R.pcv Mv (Lf.oddHom q c)) a _ o, e1,
      regular_vecR_oddArrow_comm R act q k hk (Lf.l (c, true)) (a, false), RegularFermionFibre.liftPair_mulVec]
    rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
