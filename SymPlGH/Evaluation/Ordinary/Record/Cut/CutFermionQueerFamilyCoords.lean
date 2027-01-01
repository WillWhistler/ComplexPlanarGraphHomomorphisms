module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerFamilyOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFamilyZero
public import SymPlGH.Evaluation.Ordinary.Record.EdgeAntiBlock
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairNeutralUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# A homogeneous spanning family of the strand from coordinates of the vacuum range

Lemmas 17.16, 17.19, 17.20 and 17.27.

Let a coordinate map `sc` carry a finite `*`-superalgebra `A` onto the range of the vacuum at every label, injectively,
with its product, unit and parity going to the product, unit and grading of the fibre. By the edge
identities at one label, `Ψ` and
`Φ` read on coordinates are unital even anti-homomorphisms up to signs there, so when the graded blocks of `A` have
one dimension they are onto every block (`exists_edge_mul_block`, `exists_edge_mul_block'`). The
images of the homogeneous
basis vectors are then a homogeneous spanning family of the strand with the components of the block units
(`StrandSpanFamily.ofCoords`): they lie in the range of the vacuum and pass the crossings with their parities by
hypothesis, and they span the range of the vacuum since `sc` is onto it.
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading recordZReading PLetter stateGenH
  codeFree RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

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
  (Mv : FermionMove Pl fo ε)

open scoped Notation.PD_PW

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
  (h : ∀ o, RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o))))
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)

/-- A vector is the combination of the images of the basis vectors under a linear map. -/
theorem mem_span_single_image {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →ₗ[ℂ] V)
    (x : Fin n → ℂ) : f x ∈ Submodule.span ℂ (Set.range fun k => f (Pi.single k 1)) := by
  rw [pi_eq_sum_univ' x, map_sum]
  exact Submodule.sum_mem _ fun k _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The fibre maps at the fermionic cut are even. -/
theorem cutF_hparMap {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : J₀) :
    (cutFibreF pd R Mv).map f a b * gradingOp ((cutFermionFibre pd R Mv).pairPar X a b) =
      gradingOp ((cutFermionFibre pd R Mv).pairPar Y a b) * (cutFibreF pd R Mv).map f a b := by
  rw [RegularFermionFibre.gradingOp_pairPar, RegularFermionFibre.gradingOp_pairPar]
  exact (cutFermionFibre pd R Mv).fermionMap_even f a b

/-- The tensor isometries at the fermionic cut are even. -/
theorem cutF_hparJ (X Y : Word (PLetter Lf.period)) (a c b : J₀) (x : (cutFibreF pd R Mv).Idx X a b → ℂ)
    (y : (cutFibreF pd R Mv).Idx Y b c → ℂ) (s t : ℂ)
    (hx : gradingOp ((cutFermionFibre pd R Mv).pairPar X a b) *ᵥ x = s • x)
    (hy : gradingOp ((cutFermionFibre pd R Mv).pairPar Y b c) *ᵥ y = t • y) :
    gradingOp ((cutFermionFibre pd R Mv).pairPar (.tensor X Y) a c) *ᵥ
        ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) =
      (s * t) • ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) := by
  rw [RegularFermionFibre.gradingOp_pairPar] at hx hy ⊢
  exact (cutFermionFibre pd R Mv).fermionJ_even X Y a c b x y s t hx hy

/-- The parity powers of an odd letter at the cut are its grading powers. -/
theorem cutParPowX_eq_gradPow (o b : Bool) (a c : J₀) :
    cutParPowX pd R Mv o (if b then 1 else 0) a c =
      (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c := by
  cases b <;> simp only [cutParPowX, RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte, one_ne_zero]

/-- **`Ψ` commutes with the grading** of the fibre of the strand at every label: it is the fibre of a map. -/
theorem cutPsiF_grading (o : Bool) (a : J₀) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) :
    cutPsiF pd R Mv o a *ᵥ (gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ v) =
      gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ (cutPsiF pd R Mv o a *ᵥ v) := by
  have h := ((Palette.stateZReading pd.Z R).fermionFibre Mv).pair_hparMap
    (strandZ pd _ (cutL_eq .even) (Palette.psiH (PD) (PW) o)) a a
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ v) h

/-- **`Φ` commutes with the grading** of the fibre of the strand at every label. -/
theorem cutPhiF_grading (o : Bool) (a : J₀) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) :
    cutPhiF pd R Mv o a *ᵥ (gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ v) =
      gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ (cutPhiF pd R Mv o a *ᵥ v) := by
  have h := ((Palette.stateZReading pd.Z R).fermionFibre Mv).pair_hparMap
    (strandZ pd _ (cutL_eq .even) (Palette.phiUH (PD) (PW) o)) a a
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ v) h

include hQ in
/-- **A homogeneous spanning family of the strand from coordinates of the range of the vacuum**
(Lemmas 17.16, 17.19 and 17.27): the images under `sc` of the homogeneous basis vectors, with the components of
the block units of `A`, when the blocks of `A` have one dimension. -/
def StrandSpanFamily.ofCoords {A : FinSuperStarAlgebra}
    (sc : ∀ a : J₀, (Fin A.N → ℂ) →ₗ[ℂ] ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ))
    (b : Fin A.N → Bool) (hb : ∀ k, A.γ *ᵥ Pi.single k 1 = if b k then -Pi.single k 1 else Pi.single k 1)
    (hgr : ∀ a x, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ sc a x = sc a (A.γ *ᵥ x))
    (hsurj : ∀ a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
      ∃ x, v = sc a x)
    (hinj : ∀ a x, sc a x = 0 → x = 0)
    (hΨr : ∀ o a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
      cutVacF pd R Mv Q₀ a *ᵥ (cutPsiF pd R Mv o a *ᵥ v) = cutPsiF pd R Mv o a *ᵥ v)
    (hΦr : ∀ o a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
      cutVacF pd R Mv Q₀ a *ᵥ (cutPhiF pd R Mv o a *ᵥ v) = cutPhiF pd R Mv o a *ᵥ v)
    (hvac : ∀ x a, cutVacF pd R Mv Q₀ a *ᵥ sc a x = sc a x)
    (hpass₀ : ∀ o x, A.γ *ᵥ x = x → CutPassesX pd R Mv o 0 fun a => sc a x)
    (hpass₁ : ∀ o x, A.γ *ᵥ x = -x → CutPassesX pd R Mv o 1 fun a => sc a x)
    (μ : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (η : (cutPalB pd).homSpan .empty (.letter (cutL .even)))
    (hmul : ∀ a x y, sc a (A.mul x y) = (cutFibreF pd R Mv).leftMul μ (sc a x) a (sc a y))
    (hunit : ∀ a, sc a A.u = (cutFibreF pd R Mv).unitVec η a)
    (hL : ∀ o, LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o))) μ η)
    (hRl : ∀ o, RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o))) μ η)
    {κ : Bool → ℂ} (hκ : ∀ o, κ o ≠ 0)
    (hEE : ∀ o a c, (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c *
      ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c)ᴴ =
        κ o • (cutFibreF pd R Mv).map (cutRPX pd o) a c)
    (hPE : ∀ o a c, (cutFibreF pd R Mv).map (cutRPX pd o) a c *
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c =
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c)
    (hEP : ∀ o a c, (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c *
      (cutFibreF pd R Mv).map (cutRPX pd o) a c = (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (Z : A.EvenBlocks) (hk : ∀ l l', Z.k l = Z.k l') :
    StrandSpanFamily pd R Mv Q₀ :=
  have hΨr' : ∀ o a x, ∃ x', cutPsiF pd R Mv o a *ᵥ sc a x = sc a x' := fun o a x =>
    hsurj a _ (hΨr o a _ (hvac x a))
  have hΦr' : ∀ o a x, ∃ x', cutPhiF pd R Mv o a *ᵥ sc a x = sc a x' := fun o a x =>
    hsurj a _ (hΦr o a _ (hvac x a))
  have hpassB : ∀ o x (t : Bool), A.γ *ᵥ x = (if t then -x else x) →
      CutPassesX pd R Mv o (if t then 1 else 0) fun a => sc a x := fun o x t ht => by
    cases t
    · exact hpass₀ o x (by simpa using ht)
    · exact hpass₁ o x (by simpa using ht)
  have hblkΨ : ∀ o a (l : Fin Z.r) x, ∃ n, (cutFibreF pd R Mv).leftMul μ (cutPsiF pd R Mv o a *ᵥ sc a n) a
      (sc a (Z.z l)) = (cutFibreF pd R Mv).leftMul μ (sc a x) a (sc a (Z.z l)) := fun o a l x =>
    RegularFibre.exists_edge_mul_block (R := cutFibreF pd R Mv) (μ := μ) (η := η) (Pr := cutRPX pd o)
      (act := actLX pd o) (hact := (hL o).1) (hηP := (hL o).2.1) (ν := actRX pd o) (hν := (hRl o).1)
      (hηPν := (hRl o).2.1) (par := (cutFermionFibre pd R Mv).pairPar) (hparMap := cutF_hparMap pd R Mv)
      (hparJ := cutF_hparJ pd R Mv)
      (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c)
      (κ := fun _ _ => κ o) (hκ := fun _ _ => hκ o) (hEE := hEE o) (hPE := hPE o) (hEP := hEP o) (sc := sc)
      (hmul := hmul) (hunit := hunit) (hgr := hgr) (hfaith := hfaithL o) a (hinj a) (cutPsiF pd R Mv o a)
      (hΨr' o a) (fun x => by rw [← hgr, cutPsiF_grading]) (fun x t ht c => by
        have e := cutFC_edge_right pd R Mv o T Rf (h o) Q₀ hQ (if t then 1 else 0) (fun a => sc a x)
          (fun a => hvac x a) (hpassB o x t ht) a c
        rw [cutParPowX_eq_gradPow] at e
        exact e) Z hk l x
  have hblkΦ : ∀ o c (l : Fin Z.r) x, ∃ n, (cutFibreF pd R Mv).leftMul μ (cutPhiF pd R Mv o c *ᵥ sc c n) c
      (sc c (Z.z l)) = (cutFibreF pd R Mv).leftMul μ (sc c x) c (sc c (Z.z l)) := fun o c l x =>
    RegularFibre.exists_edge_mul_block' (R := cutFibreF pd R Mv) (μ := μ) (η := η) (Pr := cutRPX pd o)
      (act := actLX pd o) (hact := (hL o).1) (hηP := (hL o).2.1) (ν := actRX pd o) (hν := (hRl o).1)
      (hηPν := (hRl o).2.1) (par := (cutFermionFibre pd R Mv).pairPar) (hparMap := cutF_hparMap pd R Mv)
      (hparJ := cutF_hparJ pd R Mv)
      (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o (h o)) a c)
      (κ := fun _ _ => κ o) (hκ := fun _ _ => hκ o) (hEE := hEE o) (hPE := hPE o) (hEP := hEP o) (sc := sc)
      (hmul := hmul) (hunit := hunit) (hgr := hgr) (hfaith' := hfaithR o) c (hinj c) (cutPhiF pd R Mv o c)
      (hΦr' o c) (fun x => by rw [← hgr, cutPhiF_grading]) (fun x t ht a => by
        have e := cutFC_edge_left pd R Mv o T Rf (h o) Q₀ hQ (if t then 1 else 0) (fun a => sc a x)
          (fun a => hvac x a) (hpassB o x t ht) a c
        rw [cutParPowX_eq_gradPow] at e
        exact e) Z hk l x
  StrandSpanFamily.ofBlocks pd R Mv Q₀ (Fin A.N) (fun k a => sc a (Pi.single k 1)) b
    (fun k a => hvac _ a)
    (fun k o => hpassB o _ (b k) (hb k))
    (fun k a => by
      rw [hgr, hb k]
      cases b k
      · simp
      · simp only [↓reduceIte]
        exact LinearMap.map_neg (sc a) _)
    (fun a w hw => by
      obtain ⟨x, rfl⟩ := hsurj a w hw
      exact mem_span_single_image (sc a) x)
    (Fin Z.r) (fun l a => sc a (Z.z l)) (fun l a => (cutFibreF pd R Mv).rightMulMat μ (sc a (Z.z l)) a)
    (fun o l a c x => by
      rw [RegularFibre.rightMulMat_self_mulVec]
      exact (RegularFibre.leftMulMat_act_mul (cutFibreF pd R Mv) μ (actLX pd o) (hL o).1 x _ c).symm)
    (fun o l a c x hx => by
      obtain ⟨x', rfl⟩ := hsurj a x hx
      rw [RegularFibre.leftMulMat_act_mul (cutFibreF pd R Mv) μ (actLX pd o) (hL o).1,
        RegularFibre.leftMulMat_act_mul (cutFibreF pd R Mv) μ (actLX pd o) (hL o).1, ← hmul, ← hmul,
        (Z.central l).2])
    (fun o l c a x hx => by
      obtain ⟨x', rfl⟩ := hsurj c x hx
      rw [RegularFibre.rightMulMat_self_mulVec,
        RegularFibre.rightMulMat_act_mul (cutFibreF pd R Mv) μ (actRX pd o) (hRl o).1, ← hmul, ← hmul,
        (Z.central l).2])
    (fun o l c a x hx => by
      obtain ⟨x', rfl⟩ := hsurj c x hx
      rw [RegularFibre.rightMulMat_act_mul (cutFibreF pd R Mv) μ (actRX pd o) (hRl o).1,
        RegularFibre.rightMulMat_act_mul (cutFibreF pd R Mv) μ (actRX pd o) (hRl o).1, ← hmul, ← hmul,
        (Z.central l).2])
    (fun a w hw => by
      obtain ⟨x, rfl⟩ := hsurj a w hw
      calc ∑ l, (cutFibreF pd R Mv).rightMulMat μ (sc a (Z.z l)) a *ᵥ sc a x = ∑ l, sc a (A.mul x (Z.z l)) :=
            Finset.sum_congr rfl fun l _ =>
              (RegularFibre.rightMulMat_self_mulVec (cutFibreF pd R Mv) μ _ _).trans (hmul a x _).symm
        _ = sc a x := by rw [← map_sum, ← FinSuperStarAlgebra.mul_sum, Z.sum, FinSuperStarAlgebra.mul_one'])
    (fun o a l w hw => by
      obtain ⟨x, rfl⟩ := hsurj a w hw
      obtain ⟨n, hn⟩ := hblkΨ o a l x
      exact ⟨sc a n, hvac n a, by
        rw [RegularFibre.rightMulMat_self_mulVec, RegularFibre.rightMulMat_self_mulVec]
        exact hn⟩)
    (fun o a l w hw => by
      obtain ⟨x, rfl⟩ := hsurj a w hw
      obtain ⟨n, hn⟩ := hblkΦ o a l x
      exact ⟨sc a n, hvac n a, by
        rw [RegularFibre.rightMulMat_self_mulVec, RegularFibre.rightMulMat_self_mulVec]
        exact hn⟩)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
