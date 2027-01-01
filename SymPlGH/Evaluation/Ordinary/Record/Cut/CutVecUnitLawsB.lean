module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsX
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD

/-!
# The unit laws of the root, the counit and the cap for matrix units multiplying the letters

Lemma 17.27 (the counit is a trace on orthonormal homogeneous matrix units).

A coupon from the empty word to a word of one letter that reads as a point `u` of the letter is, as a matrix, the
inverse right unitor after `u`; an operator at the only position of the word passes the unitor as the operator of the
letter (`shapeAt_point_of_read`). A coupon from a word of one letter to the empty word that reads as the adjoint of `u`
is the adjoint of that map, so it sees two operators alike when their adjoints agree on `u` (`shapeAt_copoint_of_read`).
For the unit `η` of a unital product the left and the right multiplication by any vector agree on `η`
(`mulMat_unit_eq`): both give the vector. Hence the root emits the left and the right units alike (`cutF_unitRoot`,
`hmRoot`), and since the adjoint of a left or a right unit is the reversed unit, the counit sees them alike
(`cutF_unitCounit`, `hmCounit`). The trace property of the counit enters through the two stars of `VecUnits`, which
agree only when the counit is a trace. The cap is balanced (`balance_in`) and is the counit after the adjoint cup, a
map of modules, so it sees the left unit of its first letter and the right unit of its second alike
(`cap_rot_of_read`, `cutF_unitCap`, `hmCap`). With the adjoints of the units the reversed units, the module laws of
the copy, the split and the cup give `hmCopy`, `hmSplit`, `hmCup` (`cutF_unitCopySplitCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R : RegularFibre F Lab) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (H H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)

include Rd in
/-- **A coupon reading as a point of a letter is seen alike by two operators of the letter that agree on the
point.** -/
theorem shapeAt_point_of_read (w₀ w₁ : List (Fin n)) (x : Fin n) (hw₀ : w₀ = []) (hw₁ : w₁ = [x])
    (c : F.homSpan (ofList σ w₀) (ofList σ w₁)) (pt : F.homSpan .empty (.letter (σ x)))
    (un : 𝟙_ Q ⟶ Rd.w (.letter (σ x)))
    (hc : Rd.G c = (wordZero Rd σ w₀ hw₀).hom ≫ un ≫ (wordOne Rd σ w₁ x hw₁).inv)
    (hu : Rd.G pt = Rd.e₀.hom ≫ un) (h : ∀ a b, H x a b * R.map pt a b = H' x a b * R.map pt a b) (a b : Lab) :
    shapeAt Pp.fibre σ H w₁ 0 a b * R.map c a b = shapeAt Pp.fibre σ H' w₁ 0 a b * R.map c a b := by
  subst hw₀ hw₁
  have hv : c = ⟨(RegularFibre.unitRInv (F := F) (.letter (σ x))).1 * pt.1,
      F.comp_mem pt.2 (RegularFibre.unitRInv (F := F) (.letter (σ x))).2⟩ := by
    refine Palette.reading_G_injective Rd ?_
    rw [Rd.G_comp pt (RegularFibre.unitRInv (F := F) (.letter (σ x))), G_unitRInv, hc, hu]
    simp only [wordZero, wordOne, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]
  rw [hv, R.map_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.shapeAt_single_unitRInv σ Pp H,
    R.shapeAt_single_unitRInv σ Pp H', Matrix.mul_assoc, Matrix.mul_assoc, h]

include Rd in
/-- **A coupon reading as the adjoint of a point of a letter sees two operators of the letter alike when their
adjoints agree on the point.** -/
theorem shapeAt_copoint_of_read (w₀ w₁ : List (Fin n)) (x : Fin n) (hw₀ : w₀ = [x]) (hw₁ : w₁ = [])
    (c : F.homSpan (ofList σ w₀) (ofList σ w₁)) (pt : F.homSpan .empty (.letter (σ x)))
    (un : 𝟙_ Q ⟶ Rd.w (.letter (σ x)))
    (hc : Rd.G c = (wordOne Rd σ w₀ x hw₀).hom ≫ d.adjoint un ≫ (wordZero Rd σ w₁ hw₁).inv)
    (hu : Rd.G pt = Rd.e₀.hom ≫ un)
    (h : ∀ a b, (H x a b)ᴴ * R.map pt a b = (H' x a b)ᴴ * R.map pt a b) (a b : Lab) :
    R.map c a b * shapeAt Pp.fibre σ H w₀ 0 a b = R.map c a b * shapeAt Pp.fibre σ H' w₀ 0 a b := by
  subst hw₀ hw₁
  have hp := shapeAt_point_of_read Rd R Pp σ (fun y a b => (H y a b)ᴴ) (fun y a b => (H' y a b)ᴴ) [] [x] x rfl rfl
    ⟨c.1ᴴ, F.adjoint_mem c.2⟩ pt un (by
      rw [Rd.G_adjoint, hc]
      simp only [wordZero, wordOne, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        d.adjoint_comp, d.adjoint_adjoint, Rd.e_unitary, Rd.e₀_unitary, d.adjoint_whiskerLeft,
        d.adjoint_rightUnitor, adjoint_e₀_inv', Category.assoc]) hu h a b
  rw [← R.shapeAt_conjTranspose σ Pp H, ← R.shapeAt_conjTranspose σ Pp H', R.map_adjoint] at hp
  have hp' := congrArg conjTranspose hp
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hp'

/-- **On the unit of a unital product the left and the right multiplication by a vector agree.** -/
theorem mulMat_unit_eq {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (v : ∀ a, R.Idx N a a → ℂ) (a b : Lab) :
    R.leftMulMat μ (v a) b * R.map η a b = R.rightMulMat μ (v b) a * R.map η a b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  by_cases hab : a = b
  · subst hab
    have hj : j = R.unitPt a := Subsingleton.elim (h := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [R.unit_dim]; simp)) _ _
    subst hj
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    change R.leftMulMat μ (v a) a *ᵥ R.unitVec η a = R.rightMulMat μ (v a) a *ᵥ R.unitVec η a
    rw [R.leftMulMat_mulVec, R.rightMulMat_mulVec, R.leftMul_unitVec_right μ η hηR, R.rightMul_unitVec_left hηL]
  · have : IsEmpty (R.Idx .empty a b) := Fintype.card_eq_zero_iff.mp (by rw [R.unit_dim]; simp [hab])
    exact isEmptyElim j

include Rd in
/-- **A cap that is the counit after the adjoint cup sees the left unit of its first letter and the right unit of
its second alike** when the counit sees the left and the right unit of the strand alike: the adjoint cup carries the
two to the left and the right unit of the strand. -/
theorem cap_rot_of_read [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {N : Word L} (z y a₀ : Fin n)
    (w₁ w₂ w₃ w₄ w₅ w₆ : List (Fin n)) (h₁ : w₁ = [z, y]) (h₂ : w₂ = []) (h₃ : w₃ = [a₀]) (h₄ : w₄ = [z, y])
    (h₅ : w₅ = [a₀]) (h₆ : w₆ = []) (cap : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (cup : F.homSpan (ofList σ w₃) (ofList σ w₄)) (cou : F.homSpan (ofList σ w₅) (ofList σ w₆))
    (actL : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (actR : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (g : Rd.w (.letter (σ a₀)) ⟶ Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)))
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ 𝟙_ Q) (q : Rd.w (.letter (σ a₀)) ⟶ 𝟙_ Q)
    (lz : Rd.w N ⊗ Rd.w (.letter (σ z)) ⟶ Rd.w (.letter (σ z)))
    (la : Rd.w N ⊗ Rd.w (.letter (σ a₀)) ⟶ Rd.w (.letter (σ a₀)))
    (ry : Rd.w (.letter (σ y)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ y)))
    (ra : Rd.w (.letter (σ a₀)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ a₀)))
    (hcap : Rd.G cap = (wordTwo Rd σ w₁ z y h₁).hom ≫ k ≫ (wordZero Rd σ w₂ h₂).inv)
    (hcup : Rd.G cup = (wordOne Rd σ w₃ a₀ h₃).hom ≫ g ≫ (wordTwo Rd σ w₄ z y h₄).inv)
    (hcou : Rd.G cou = (wordOne Rd σ w₅ a₀ h₅).hom ≫ q ≫ (wordZero Rd σ w₆ h₆).inv)
    (hk : k = d.adjoint g ≫ q)
    (hlz : Rd.G (actL z) = (Rd.e _ _).hom ≫ lz) (hla : Rd.G (actL a₀) = (Rd.e _ _).hom ≫ la)
    (hry : Rd.G (actR y) = (Rd.e _ _).hom ≫ ry) (hra : Rd.G (actR a₀) = (Rd.e _ _).hom ≫ ra)
    (hh : (α_ _ _ _).inv ≫ (lz ▷ Rd.w (.letter (σ y))) ≫ d.adjoint g = (Rd.w N ◁ d.adjoint g) ≫ la)
    (ht : (α_ _ _ _).hom ≫ (Rd.w (.letter (σ z)) ◁ ry) ≫ d.adjoint g = (d.adjoint g ▷ Rd.w N) ≫ ra)
    (u : ∀ a, R.Idx N a a → ℂ) (hz : ∀ a b, H z a b = R.leftMulMat (actL z) (u a) b)
    (ha : ∀ a b, H a₀ a b = R.leftMulMat (actL a₀) (u a) b)
    (hy : ∀ a b, H' y a b = R.rightMulMat (actR y) (u b) a)
    (ha' : ∀ a b, H' a₀ a b = R.rightMulMat (actR a₀) (u b) a)
    (hcl : ∀ a b, R.map cou a b * shapeAt Pp.fibre σ H w₅ 0 a b = R.map cou a b * shapeAt Pp.fibre σ H' w₅ 0 a b)
    (a b : Lab) :
    R.map cap a b * shapeAt Pp.fibre σ H w₁ 0 a b = R.map cap a b * shapeAt Pp.fibre σ H' w₁ 1 a b := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  have hΦ : Rd.G (⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ : F.homSpan (ofList σ [z, y]) (ofList σ [a₀])) =
      (wordTwo Rd σ [z, y] z y rfl).hom ≫ d.adjoint g ≫ (wordOne Rd σ [a₀] a₀ rfl).inv := by
    rw [Rd.G_adjoint, hcup, d.adjoint_comp, d.adjoint_comp, adjoint_wordTwo_inv, adjoint_wordOne_hom,
      Category.assoc]
  have hge : cap.1 = cou.1 * cup.1ᴴ := eq_comp_of_read Rd cap ⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ cou (by
    rw [hcap, hΦ, hcou, hk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc])
  have hL := head_nat21 Rd σ a₀ z y _ _ rfl rfl ⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ actL la lz _ hla hlz hΦ hh
  have hR := tail_nat21 Rd σ a₀ z y _ _ rfl rfl ⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ actR ra ry _ hra hry hΦ ht
  have hcap' : cap = ⟨cou.1 * cup.1ᴴ, F.comp_mem (F.adjoint_mem cup.2) cou.2⟩ := Subtype.ext hge
  rw [hcap']
  erw [R.map_comp (⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ : F.homSpan (ofList σ [z, y]) (ofList σ [a₀])) cou a b]
  have e1 := R.head_comm σ Pp H actL u ⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ hL z a₀ [y] [] rfl rfl hz ha a b
  have e2 := R.tail_comm σ Pp H' actR u ⟨cup.1ᴴ, F.adjoint_mem cup.2⟩ hR y a₀ [z] [] rfl rfl hy ha' a b
  simp only [List.length_nil, List.length_singleton] at e2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← e1, ← e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcl]

end Generic

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural CodeLegs
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}

/-- **The left and the right units on `A` agree on the unit of the strand.** -/
theorem cutUnitF_unit (i : Blk) (p q : Fin B) (a b : J₀) :
    cutUnitLF pd R Mv x (cutL .even) i p q a b * (cutFibreF pd R Mv).map (unitF pd) a b =
      cutUnitRF pd R Mv x (cutL .even) i p q a b * (cutFibreF pd R Mv).map (unitF pd) a b := by
  rw [cutUnitLF_even, cutUnitRF_even, RegularFibre.vecL_mulFam, RegularFibre.vecR_mulFam]
  exact mulMat_unit_eq (cutFibreF pd R Mv) (mulF pd) (unitF pd) (cut_strandLawsF pd R).2.1
    (cut_strandLawsF pd R).2.2.1 (x i p q) a b

/-- **The unit law of the root for the units at the cut** (`hmRoot`). -/
theorem cutF_unitRoot : UnitLawRoot T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) := by
  intro extra Rf h i p q a c
  exact shapeAt_point_of_read (cutReadingB pd R) (cutFibreF pd R Mv) (cutPlainF pd R Mv) (someL (physLetterT T Rf))
    (fun z a b => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
    (fun z a b => cutUnitRF pd R Mv x (someL (physLetterT T Rf) z) i p q a b) _ _ ((physRoles T Rf).letter .even)
    (cutSigIn_root T Rf) (cutSigOut_root T Rf) _ (unitF pd) (unitCut pd R)
    (cutReadingB_G_root_one pd R T Rf h) (G_unitF pd R T Rf) (fun a b => cutUnitF_unit pd R Mv i p q a b) a c

variable {pd R Mv} in
/-- **The adjoints of the left and the right units on `A` agree on the unit of the strand.** -/
theorem cutUnitF_unit_adj
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x) (i : Blk) (p q : Fin B) (a b : J₀) :
    (cutUnitLF pd R Mv x (cutL .even) i p q a b)ᴴ * (cutFibreF pd R Mv).map (unitF pd) a b =
      (cutUnitRF pd R Mv x (cutL .even) i p q a b)ᴴ * (cutFibreF pd R Mv).map (unitF pd) a b := by
  have hA := cutF_matrixUnitActsA pd R Mv hx
  rw [hA.adjL a b i p q, hA.adjR a b i p q]
  exact cutUnitF_unit pd R Mv i q p a b

variable {pd R Mv} in
/-- **The unit law of the counit for the units at the cut** (`hmCounit`): the adjoints of the units are the reversed
units, which agree on the unit of the strand. -/
theorem cutF_unitCounit
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x) :
    UnitLawCounit T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) := by
  intro extra Rf h i p q a c
  exact shapeAt_copoint_of_read (cutReadingB pd R) (cutFibreF pd R Mv) (cutPlainF pd R Mv)
    (someL (physLetterT T Rf)) (fun z a b => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
    (fun z a b => cutUnitRF pd R Mv x (someL (physLetterT T Rf) z) i p q a b) _ _ ((physRoles T Rf).letter .even)
    (cutSigIn_counit T Rf) (cutSigOut_counit T Rf) _ (unitF pd) (unitCut pd R)
    (cutReadingB_G_counit_one pd R T Rf h) (G_unitF pd R T Rf)
    (fun a b => cutUnitF_unit_adj hx i p q a b) a c

variable {pd R Mv} in
/-- **The unit law of the cap for the units at the cut** (`hmCap`): the cap balances the right unit of its first
letter against the left unit of its second (`balance_in`), and, being the counit after the adjoint cup, sees the left
unit of its first letter and the right unit of its second alike (`cap_rot_of_read`, with the counit law). -/
theorem cutF_unitCap
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x) :
    UnitLawCap T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) := by
  intro extra Rf o h i p q a c
  have hM := (cut_cap_laws (pd := pd) (Rd := R) (T := T) (R := Rf) (actL := qActL pd) (actR := qActR pd)
    (qActL_even pd) (qActR_even pd) (qActL_odd pd) (qActR_odd pd) o h).1
  have hGLX : (cutReadingB pd R).G (qActL pd (cutL (.odd o))) = ((cutReadingB pd R).e _ _).hom ≫
      conjAt21 pd R _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) (Palette.leftReadX _ _ R o) := by
    rw [qActL_odd]; exact G_actLX pd R T Rf o
  have hGLA : (cutReadingB pd R).G (qActL pd (cutL .even)) = ((cutReadingB pd R).e _ _).hom ≫ mulCut pd R := by
    rw [qActL_even]; exact G_mulF pd R T Rf
  have hGRA : (cutReadingB pd R).G (qActR pd (cutL .even)) = ((cutReadingB pd R).e _ _).hom ≫ mulCut pd R := by
    rw [qActR_even]; exact G_mulF pd R T Rf
  have hGRY : (cutReadingB pd R).G (qActR pd (cutL (.odd (!o)))) = ((cutReadingB pd R).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd R _ _ (cutL_eq (.odd (!o))) _ _
        (cutL_eq (.odd (!o))) _ _ (cutL_eq .even) (Palette.splitReadX _ _ R (!o))) := by
    rw [qActR_odd]; exact G_actRX pd R T Rf (!o)
  refine ⟨RegularFibre.balance_in (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv) _
      (fun z => qActR pd (someL (physLetterT T Rf) z)) (fun z => qActL pd (someL (physLetterT T Rf) z)) (x i p q)
      (cutCoupon T Rf (.cap o) h) hM _ _ _ [] (cutSigIn_cap T Rf o)
      (vecUnitR_carrier (cutCarrier_odd o) i p q) (vecUnitL_carrier (cutCarrier_odd (!o)) i p q) a c, ?_⟩
  exact cap_rot_of_read (cutReadingB pd R) (cutFibreF pd R Mv) (cutPlainF pd R Mv) (someL (physLetterT T Rf))
    (fun z a b => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
    (fun z a b => cutUnitRF pd R Mv x (someL (physLetterT T Rf) z) i p q a b) _ _ _ _ _ _ _ _ _
    (cutSigIn_cap T Rf o) (cutSigOut_cap T Rf o) (cutSigIn_cup T Rf o) (cutSigOut_cup T Rf o) (cutSigIn_counit T Rf)
    (cutSigOut_counit T Rf) (cutCoupon (pd := pd) T Rf (.cap o) h)
    (cutCoupon (pd := pd) T Rf (.cup o) (cup_parity o)) (cutCoupon (pd := pd) T Rf .counit counit_parity)
    (fun z => qActL pd (someL (physLetterT T Rf) z)) (fun z => qActR pd (someL (physLetterT T Rf) z)) _ _ _ _ _ _ _
    (cutReadingB_G_cap_one pd R T Rf o h) (cutReadingB_G_cup_one pd R T Rf o (cup_parity o))
    (cutReadingB_G_counit_one pd R T Rf counit_parity)
    (cut_cap_factor_at pd R o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
    hGLX hGLA hGRY hGRA
    (cut_cupAdj_head_at pd R o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
    (cut_cupAdj_tail_at pd R o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
    (x i p q) (vecUnitL_carrier (cutCarrier_odd o) i p q) (vecUnitL_carrier cutCarrier_even i p q)
    (vecUnitR_carrier (cutCarrier_odd (!o)) i p q) (vecUnitR_carrier cutCarrier_even i p q)
    (fun a b => cutF_unitCounit T hx Rf counit_parity i p q a b) a c

variable {pd R Mv} in
/-- The adjoint of a left unit at the cut is the left multiplication by the reversed unit. -/
theorem cutF_adjL (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
    (y : PLetter Lf.period) (hy : CutCarrier y) (i : Blk) (p q : Fin B) (a b : J₀) :
    ((cutFibreF pd R Mv).leftMulMat (qActL pd y) (x i p q a) b)ᴴ =
      (cutFibreF pd R Mv).leftMulMat (qActL pd y) (x i q p a) b := by
  have e : ∀ i p q, (cutFibreF pd R Mv).leftMulMat (qActL pd y) (x i p q a) b = cutUnitLF pd R Mv x y i p q a b :=
    fun i p q => (vecUnitL_carrier hy i p q a b).symm
  rw [e, e]
  rcases hy with rfl | ⟨o, rfl⟩
  · exact (cutF_matrixUnitActsA pd R Mv hx).adjL a b i p q
  · exact (cutF_matrixUnitActsX pd R Mv hx hRP o).adjL a b i p q

variable {pd R Mv} in
/-- The adjoint of a right unit at the cut is the right multiplication by the reversed unit. -/
theorem cutF_adjR (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
    (y : PLetter Lf.period) (hy : CutCarrier y) (i : Blk) (p q : Fin B) (a b : J₀) :
    ((cutFibreF pd R Mv).rightMulMat (qActR pd y) (x i p q b) a)ᴴ =
      (cutFibreF pd R Mv).rightMulMat (qActR pd y) (x i q p b) a := by
  have e : ∀ i p q, (cutFibreF pd R Mv).rightMulMat (qActR pd y) (x i p q b) a = cutUnitRF pd R Mv x y i p q a b :=
    fun i p q => (vecUnitR_carrier hy i p q a b).symm
  rw [e, e]
  rcases hy with rfl | ⟨o, rfl⟩
  · exact (cutF_matrixUnitActsA pd R Mv hx).adjR a b i p q
  · exact (cutF_matrixUnitActsX pd R Mv hx hRP o).adjR a b i p q

variable {pd R Mv} in
/-- **The unit laws of the copy, the split and the cup for the units at the cut** (`hmCopy`, `hmSplit`, `hmCup`). -/
theorem cutF_unitCopySplitCup (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x) :
    UnitLawCopy T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) ∧
      UnitLawSplit T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) ∧
      UnitLawCup T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) := by
  obtain ⟨hC, hS, hU, -⟩ := cut_palette_copy_split_cup_cap pd R T
  exact ⟨vecUnit_copy T (cutPlainF pd R Mv) cutCarrier_even cutCarrier_odd (cutF_adjL hRP hx) (cutF_adjR hRP hx)
      (fun Rf h => (hC Rf h).1) (fun Rf h => (hC Rf h).2.1) (fun Rf h => (hC Rf h).2.2),
    vecUnit_split T (cutPlainF pd R Mv) cutCarrier_even cutCarrier_odd (cutF_adjL hRP hx) (cutF_adjR hRP hx)
      (fun Rf o h => (hS Rf o h).1) (fun Rf o h => (hS Rf o h).2.1) (fun Rf o h => (hS Rf o h).2.2),
    vecUnit_cup T (cutPlainF pd R Mv) cutCarrier_even cutCarrier_odd (cutF_adjL hRP hx) (cutF_adjR hRP hx)
      (fun Rf o h => (hU Rf o h).1) (fun Rf o h => (hU Rf o h).2.1) (fun Rf o h => (hU Rf o h).2.2)⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
