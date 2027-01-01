module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockLinkX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionCore
public import SymPlGH.Evaluation.Symmetric.FermionSuperCompLinear
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The links of the unit tags at the cut for the components of homogeneous matrix units

Lemma 17.27 (type M), Lemmas 17.16 and 17.19. Let the even points of
the strand at the cut be read points `u_n : 𝟙 → A` followed by the projection onto the range of `A`, and let matrix
units `c_lpq` of a finite super star algebra have diagonal sums `z_l` without odd coordinates. The diagonal sums of
the components of the `c_lpq` at the pairs are then the components of the block states `e_l = Σ_n s z_l(n) u_n`
(`cutSuperComp_diagSum`), so the diagonal sums of the left and right units on `A` and on the odd letters are the
lifted fibres of the multiplications and actions of `e_l` (`cutSuper_hlinkL`, `cutSuper_hlinkR`,
`cutSuper_hlinkL_odd`, `cutSuper_hlinkR_odd`). When the components of the controlled projectors of the typed `X` on
the plain code fibre lie under the units of the block states, their components over the pairs lie under the units of
the matrix units (`cutSuper_hRQXblk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.SuperStar
open Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) (Lc : LeftFermion Mv)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

variable {m m' : ℕ} (Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
  {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL))}
  (V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL)))
  (hU : ∀ k, U k = Ue k ≫ cutOutEven pd R _ cutL_even_eq)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} (c : Blk → Fin B → Fin B → Fin A.N → ℂ)
  (z : Blk → Fin A.N → ℂ) (hcz : ∀ l, ∑ p, c l p p = z l) (hodd : ∀ l j, z l (eqv (.inr j)) = 0)

set_option hygiene false in
local notation "xS" => fun (l : Blk) (p q : Fin B) (b : J₀) =>
  (cutReadingB pd R).superComp Mv Lc U V eqv s (c l p q) b

set_option hygiene false in
local notation "eS" => fun l : Blk => coordPt Ue (fun n => s * z l (eqv (.inl n)))

include hU hcz hodd in
/-- **The diagonal sums of the components of matrix units are the components of the block states**
(Lemma 17.16): when the diagonal sums `z_l` of the matrix units have no odd coordinates,
`Σ_p (c_lpp)_b` is the component
at `b` of `e_l = Σ_n s z_l(n) u_n`, read in the range of `A`. -/
theorem cutSuperComp_diagSum (l : Blk) (b : J₀) :
    ∑ p, (cutReadingB pd R).superComp Mv Lc U V eqv s (c l p p) b =
      (cutReadingB pd R).evenComp Mv (coordPt Ue (fun n => s * z l (eqv (.inl n))) ≫
        cutOutEven pd R _ cutL_even_eq) b := by
  have hsum : ∑ p, (cutReadingB pd R).superComp Mv Lc U V eqv s (c l p p) b =
      (cutReadingB pd R).superComp Mv Lc U V eqv s (∑ p, c l p p) b := by
    have h := map_sum ((cutReadingB pd R).superCompLin Mv Lc U V eqv s b) (fun p => c l p p) Finset.univ
    exact h.symm
  have hpt : coordPt Ue (fun n => s * z l (eqv (.inl n))) ≫ cutOutEven pd R _ cutL_even_eq =
      ∑ n, (s * z l (eqv (.inl n))) • U n := by
    rw [coordPt_apply, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun n _ => by rw [Linear.smul_comp, hU]
  rw [hsum, hcz, hpt, GeneratedReading.evenComp_sum, GeneratedReading.superComp, Fintype.sum_sum_type]
  simp only [GeneratedReading.basisComp, Sum.elim_inl, Sum.elim_inr, hodd, mul_zero, zero_smul,
    Finset.sum_const_zero, add_zero]

variable {extra : Finset ℂ} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (Rf : PhysRecordField P (physCover T extra))

include hU hcz hodd T Rf in
/-- **The diagonal sums of the left units on `A` of the components of matrix units are the lifted fibres of the left
multiplications by the block states** (Lemmas 17.16 and 17.19). -/
theorem cutSuper_hlinkL (i : Blk) (b c' : J₀) :
    ∑ p, cutUnitLF pd R Mv (xS) (cutL .even) i p p b c' =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL .even) i p p) b c' :=
  cut_hlinkL_of_states pd R Mv (xS) T Rf (eS)
    (fun l b => cutSuperComp_diagSum pd R Mv Lc Ue V hU eqv s c z hcz hodd l b) i b c'

include hU hcz hodd T Rf in
/-- **The diagonal sums of the right units on `A` of the components of matrix units are the lifted fibres of the
right multiplications by the block states** (Lemmas 17.16 and 17.19). -/
theorem cutSuper_hlinkR (i : Blk) (b c' : J₀) :
    ∑ p, cutUnitRF pd R Mv (xS) (cutL .even) i p p b c' =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL .even) i p p) b c' :=
  cut_hlinkR_of_states pd R Mv (xS) T Rf (eS)
    (fun l b => cutSuperComp_diagSum pd R Mv Lc Ue V hU eqv s c z hcz hodd l b) i b c'

include hU hcz hodd T Rf in
/-- **The diagonal sums of the left units on the odd letters of the components of matrix units are the lifted fibres
of the left actions of the block states** (Lemma 17.16). -/
theorem cutSuper_hlinkL_odd (o : Bool) (i : Blk) (b c' : J₀) :
    ∑ p, cutUnitLF pd R Mv (xS) (cutL (.odd o)) i p p b c' =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) i p p) b c' :=
  cut_hlinkL_odd_of_states pd R Mv (xS) T Rf (eS)
    (fun l b => cutSuperComp_diagSum pd R Mv Lc Ue V hU eqv s c z hcz hodd l b) o i b c'

include hU hcz hodd T Rf in
/-- **The diagonal sums of the right units on the odd letters of the components of matrix units are the lifted
fibres of the split actions of the block states** (Lemma 17.16). -/
theorem cutSuper_hlinkR_odd (o : Bool) (i : Blk) (b c' : J₀) :
    ∑ p, cutUnitRF pd R Mv (xS) (cutL (.odd o)) i p p b c' =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) i p p) b c' :=
  cut_hlinkR_odd_of_states pd R Mv (xS) T Rf (eS)
    (fun l b => cutSuperComp_diagSum pd R Mv Lc Ue V hU eqv s c z hcz hodd l b) o i b c'

open scoped Notation.RQX

include hU hcz hodd T Rf in
/-- **The components of the controlled projectors of the typed `X` over the pairs lie under the units of the matrix
units of their blocks** Lemmas 17.19 and 17.27 and Theorem 17.23, when on the plain code fibre over
the labels they lie under
the units of the block states: the components over the pairs are the lifts of the plain components
(`cutCodeFibreF_comp`), and the diagonal sums of the units are the lifts of the units of the block states. -/
theorem cutSuper_hRQXblk {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    (blk : Fin Dp → Blk × Blk)
    (hRQXblkR : ∀ (o : Bool) (v : Fin Dp) (a b : J₀ × Bool),
      codeCompOf (cutCodeFibreR pd R Pl O) RQX[o] a b v =
        (∑ p : Fin 1, cutUnitL pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).1 p p a b) *
          (∑ q : Fin 1, cutUnitR pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).2 q q a b) *
          codeCompOf (cutCodeFibreR pd R Pl O) RQX[o] a b v)
    (o : Bool) (v : Fin Dp) (b c' : J₀) :
    codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] b c' v =
      (∑ p, cutUnitLF pd R Mv (xS) (cutL (.odd o)) (blk v).1 p p b c') *
        (∑ q, cutUnitRF pd R Mv (xS) (cutL (.odd o)) (blk v).2 q q b c') *
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] b c' v := by
  rw [cutSuper_hlinkL_odd pd R Mv Lc Ue V hU eqv s c z hcz hodd T Rf o (blk v).1 b c',
    cutSuper_hlinkR_odd pd R Mv Lc Ue V hU eqv s c z hcz hodd T Rf o (blk v).2 b c',
    cutCodeFibreF_comp pd R Mv O RQX[o] b c' v]
  simp only [Fin.sum_univ_one]
  refine ((cutFermionFibre pd R Mv).liftPair_congr (fun a b => codeCompOf (cutCodeFibreR pd R Pl O) RQX[o] a b v)
    (fun a b => cutUnitL pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).1 0 0 a b *
      cutUnitR pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).2 0 0 a b *
      codeCompOf (cutCodeFibreR pd R Pl O) RQX[o] a b v) (fun a e => ?_) b c').trans
    (((cutFermionFibre pd R Mv).liftPair_mul
      (fun a b => cutUnitL pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).1 0 0 a b *
        cutUnitR pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).2 0 0 a b)
      (fun a b => codeCompOf (cutCodeFibreR pd R Pl O) RQX[o] a b v) b c').trans
      (congrArg (· * _) ((cutFermionFibre pd R Mv).liftPair_mul
        (fun a b => cutUnitL pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).1 0 0 a b)
        (fun a b => cutUnitR pd R Pl (fun i (_ _ : Fin 1) => (eS) i) (cutL (.odd o)) (blk v).2 0 0 a b) b c')))
  have h := hRQXblkR o v a e
  simp only [Fin.sum_univ_one] at h
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
