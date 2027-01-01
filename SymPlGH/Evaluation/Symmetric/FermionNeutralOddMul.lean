module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Evaluation.Symmetric.OpenedPointsMove
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreVectorUnits

/-!
# Left multiplication by the component of an odd point

See Lemma 17.16. On the fibre over the pairs,
the left action of a vector of exponent `1` at `(b, b)` through an action `N ⊗ X → X` sends each exponent of the
fibre of `X` at `(b, c)` to the other one: the second factor is moved by the fermion of the first, and then acted on
regularly (`pair_vecL_odd_false`, `pair_vecL_odd_true`). Take an odd point `q : f → N` and an endomorphism `k` of
`X` that commutes with the left multiplication by `q`. On the regular fibre, the left multiplication by the component
of `q` then intertwines the fibres of `k` at the two labels of a pair (`regular_vecL_oddHom_comm`). The fibres of
`k` commute with the move of the fermion. So on the fibre over the pairs, the lift of the fibre of `k` commutes with
the left multiplication by the component of `q` (`pair_vecL_oddComp_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **Left multiplication by a vector of exponent one on the exponent `0`**: the exponent `1` of the second factor,
moved by the fermion and acted on regularly. -/
theorem pair_vecL_odd_false {N X : Word L} (act : F.homSpan (.tensor N X) X) {b : J₀}
    (x₁ : R.Idx N (b, false) (b, true) → ℂ) (c : J₀) (v : R.fermionIdx X b c → ℂ) (o : R.Idx X (b, false) (c, false)) :
    (R.pairFibre.vecL (fun a c => R.pairFibre.map act a c) (R.pairMk 0 x₁) c *ᵥ v) ⟨false, o⟩ =
      (R.toRegularFibre.vecL (fun a c => R.toRegularFibre.map act a c) x₁ (c, false) *ᵥ
        (R.move X (b, false) (c, true) *ᵥ fun i => v ⟨true, i⟩)) o := by
  rw [RegularFibre.vecL_mulVec, RegularFibre.vecL_mulVec]
  have h1 := congrFun (R.fermionMap_mulVec act b c (R.fermionJ N X b c *ᵥ relTensorVec b (R.pairMk 0 x₁) v) false) o
  have h2 := R.fermionJ_mulVec' N X b b c (R.pairMk 0 x₁) v false
  refine h1.trans ?_
  rw [h2, Fintype.sum_bool, pairMk_true, pairMk_false, relTensorVec_zero_left, mulVec_zero, add_zero]
  rw [show (fun j => (R.moveBy X c (b, true) *ᵥ v) ⟨false, j⟩) = R.move X (b, false) (c, true) *ᵥ
    (fun i => v ⟨true, i⟩) from funext fun j => R.moveBlock_mulVec_false X c b v j]

/-- **Left multiplication by a vector of exponent one on the exponent `1`**: the exponent `0` of the second factor,
moved by the fermion and acted on regularly. -/
theorem pair_vecL_odd_true {N X : Word L} (act : F.homSpan (.tensor N X) X) {b : J₀}
    (x₁ : R.Idx N (b, false) (b, true) → ℂ) (c : J₀) (v : R.fermionIdx X b c → ℂ) (o : R.Idx X (b, false) (c, true)) :
    (R.pairFibre.vecL (fun a c => R.pairFibre.map act a c) (R.pairMk 0 x₁) c *ᵥ v) ⟨true, o⟩ =
      (R.toRegularFibre.vecL (fun a c => R.toRegularFibre.map act a c) x₁ (c, true) *ᵥ
        (R.move X (b, false) (c, false) *ᵥ fun i => v ⟨false, i⟩)) o := by
  rw [RegularFibre.vecL_mulVec, RegularFibre.vecL_mulVec]
  have h1 := congrFun (R.fermionMap_mulVec act b c (R.fermionJ N X b c *ᵥ relTensorVec b (R.pairMk 0 x₁) v) true) o
  have h2 := R.fermionJ_mulVec' N X b b c (R.pairMk 0 x₁) v true
  refine h1.trans ?_
  rw [h2, Fintype.sum_bool, pairMk_true, pairMk_false, relTensorVec_zero_left, mulVec_zero, add_zero]
  rw [show (fun j => (R.moveBy X c (b, true) *ᵥ v) ⟨true, j⟩) = R.move X (b, false) (c, false) *ᵥ
    (fun i => v ⟨false, i⟩) from funext fun j => R.moveBlock_mulVec_true X c b v j]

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

/-- The join of the component of an odd point with an arrow, followed by an action, is the arrow followed by the left
multiplication by the point, after the left action of the fermion. -/
theorem joinHom_oddHom_act (act : F.homSpan (.tensor N X) X) (q : f ⟶ R.w N) (b : J₀) {c : J₀ × Bool}
    (h : P.obj (b, true) ⟶ R.w X ⊗ P.obj c) :
    (P.joinHom (Lf.oddHom q b) h ≫ ((R.e N X).inv ▷ P.obj c)) ≫ (R.G act ▷ P.obj c) =
      (Lf.l (b, true)).inv ≫ (f ◁ h) ≫ (α_ f (R.w X) (P.obj c)).inv ≫
        (((q ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act) ▷ P.obj c) := by
  simp only [PointedLabels.joinHom, LeftFermion.oddHom, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- **Left multiplication by the component of an odd point intertwines the fibres of an endomorphism commuting with
it** on the regular fibre, at the two labels of a pair. -/
theorem regular_vecL_oddHom_comm (act : F.homSpan (.tensor N X) X) (q : f ⟶ R.w N) (k : R.w X ⟶ R.w X)
    (hk : (f ◁ k) ≫ (q ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act = (q ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act ≫ k)
    (b : J₀) (c : J₀ × Bool) (v : (R.regularFibre P).Idx X (b, true) c → ℂ) :
    R.fibreMor P k (b, false) c *ᵥ ((R.regularFibre P).vecL (fun a c => (R.regularFibre P).map act a c)
        (a := (b, false)) (b := (b, true)) (R.cv (Lf.oddHom q b)) c *ᵥ v) =
      (R.regularFibre P).vecL (fun a c => (R.regularFibre P).map act a c) (a := (b, false)) (b := (b, true))
        (R.cv (Lf.oddHom q b)) c *ᵥ (R.fibreMor P k (b, true) c *ᵥ v) := by
  have hcv : ∀ {e e' : J₀ × Bool} (h : P.obj e ⟶ R.w X ⊗ P.obj e'),
      R.fibreMor P k e e' *ᵥ R.cv h = R.cv (h ≫ (k ▷ P.obj e')) := by
    intro e e' h
    rw [fibreMor_mulVec, decode_cv]
    rfl
  have hvec : ∀ h : P.obj (b, true) ⟶ R.w X ⊗ P.obj c,
      (R.regularFibre P).vecL (fun a c => (R.regularFibre P).map act a c) (a := (b, false)) (b := (b, true))
        (R.cv (Lf.oddHom q b)) c *ᵥ R.cv h =
      R.cv ((P.joinHom (Lf.oddHom q b) h ≫ ((R.e N X).inv ▷ P.obj c)) ≫ (R.G act ▷ P.obj c)) := by
    intro h
    refine (RegularFibre.vecL_mulVec (R := R.regularFibre P) _ _ _ _).trans ?_
    change R.fibreMap P act _ c *ᵥ (R.fibreJ P N X _ c *ᵥ relTensorVec _ (R.cv _) (R.cv _)) = _
    rw [fibreJ_cv, fibreMap_cv]
  rw [← R.cv_decode (P := P) v]
  erw [hvec, hcv, hcv, hvec]
  congr 1
  rw [joinHom_oddHom_act, joinHom_oddHom_act, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight (f ◁ k), hk]
  simp only [comp_whiskerRight, Category.assoc]

/-- **On the fibre over the pairs, the lift of the fibre of an endomorphism commuting with the left multiplication by
an odd point commutes with the left multiplication by the component of the point** (Lemma 17.16). -/
theorem pair_vecL_oddComp_comm (act : F.homSpan (.tensor N X) X) (q : f ⟶ R.w N) (k : R.w X ⟶ R.w X)
    (hk : (f ◁ k) ≫ (q ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act = (q ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act ≫ k)
    (b c : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c *
        (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.oddComp Mv Lf q b) c =
      (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.oddComp Mv Lf q b) c * (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨s, o⟩
  have hm : ∀ (c' : J₀ × Bool) (w : P.Idx (b, false) (R.w X ⊗ P.obj c') → ℂ),
      R.fibreMor P k (flipLabel (b, false)) (flipLabel c') *ᵥ (R.fermionMoveMat Mv X (b, false) c' *ᵥ w) =
        R.fermionMoveMat Mv X (b, false) c' *ᵥ (R.fibreMor P k (b, false) c' *ᵥ w) := fun c' w => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, R.fibreMor_fermionMoveMat Mv k (b, false) c']
  erw [RegularFermionFibre.liftPair_apply_mulVec]
  cases s
  · have e1 : (fun i => ((R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
        (R.oddComp Mv Lf q b) c *ᵥ v) ⟨false, i⟩) = (R.regularFibre P).vecL
          (fun a c => (R.regularFibre P).map act a c) (a := (b, false)) (b := (b, true))
          (R.cv (Lf.oddHom q b)) (c, false) *ᵥ (R.fermionMoveMat Mv X (b, false) (c, true) *ᵥ fun i => v ⟨true, i⟩) :=
      funext fun i => (R.fermionFibre Mv).pair_vecL_odd_false act (R.pcv Mv (Lf.oddHom q b)) c v i
    erw [(R.fermionFibre Mv).pair_vecL_odd_false act (R.pcv Mv (Lf.oddHom q b)) c _ o, e1,
      regular_vecL_oddHom_comm Mv R Lf act q k hk b (c, false), hm (c, true),
      RegularFermionFibre.liftPair_mulVec]
    rfl
  · have e1 : (fun i => ((R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
        (R.oddComp Mv Lf q b) c *ᵥ v) ⟨true, i⟩) = (R.regularFibre P).vecL
          (fun a c => (R.regularFibre P).map act a c) (a := (b, false)) (b := (b, true))
          (R.cv (Lf.oddHom q b)) (c, true) *ᵥ (R.fermionMoveMat Mv X (b, false) (c, false) *ᵥ fun i => v ⟨false, i⟩) :=
      funext fun i => (R.fermionFibre Mv).pair_vecL_odd_true act (R.pcv Mv (Lf.oddHom q b)) c v i
    erw [(R.fermionFibre Mv).pair_vecL_odd_true act (R.pcv Mv (Lf.oddHom q b)) c _ o, e1,
      regular_vecL_oddHom_comm Mv R Lf act q k hk b (c, true), hm (c, false),
      RegularFermionFibre.liftPair_mulVec]
    rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
