module

public import SymPlGH.Paper.Section17AdjointParity
public import SymPlGH.Paper.EdgeCalculusCut
public import SymPlGH.Paper.Section17ClosuresAtCut

/-!
# Lemma 17.18 (i) at the fermionic cut: the parity of `𝒜₀` is a map of the scalar calculus

The parity of `𝒜₀` is the passage of the strand through itself with its second wire closed by the cup of the strand
and its adjoint (`closeRight`), a map of the palette. On the coordinates of the elements of the coordinate
superalgebra of super points the closed passage is the parity (`closeRight_passage_superComp`, without a resolution of
the whole fibre). A standard cup of the regular fibre is standard on the fibre over the pairs (`pair_cup_standard`),
so the cup of the strand at the cut is standard on the fibre of the palette of the record (`cutCupR_standard_fibreZ`),
and at every face label the coordinates of the closed passage on `𝒜₀` are the parity (`parity_map_at_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre CupStandard)
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.GeneratedReading
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open SymPlGH.Paper.Section17 SymPlGH.Paper.CoordsMatrices
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  (B : FermionBraiding d f ε) {N Nb : Word L} (c : F.homSpan (.tensor N N) (.tensor N N))
  {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- **The closed passage on the coordinates of `𝒜₀`** (Lemma 17.18 (i)): with the passage `c` of `𝒜₀` through itself
passed by the points and a standard cup `ω`, the coordinates of `closeRight ω c` at `b` send the coordinates of every
element of the coordinate superalgebra to their image under the parity. -/
theorem closeRight_passage_superComp
    (hU : ∀ i, R.PointPasses (U i) (R.G c))
    (hV : ∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c))
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (ptPar (m := m) (m' := m') k) * x (eqv k))
    (ω : F.homSpan .empty (.tensor N Nb)) (hω : CupStandard (R.fermionFibre Mv).pairFibre ω)
    (b : J₀) (x : Fin A.N → ℂ) :
    (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b =
      gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b := by
  -- the passage in the sigma coordinates
  have pass : ∀ (x : Fin A.N → ℂ) (bx : Bool), A.γ *ᵥ x = (if bx then -x else x) →
      ∀ e (z : (R.fermionFibre Mv).pairFibre.Idx N b e → ℂ),
        (((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ * (R.fermionFibre Mv).pairFibre.map c b e * (R.fermionFibre Mv).pairFibre.J N N b e) *ᵥ
            relTensorVec (I₁ := fun m => (R.fermionFibre Mv).pairFibre.Idx N b m) (I₂ := fun m => (R.fermionFibre Mv).pairFibre.Idx N m e) b ((R.superComp Mv (B.leftFermion Mv) U V eqv s) x b) z =
          relTensorVec (I₁ := fun m => (R.fermionFibre Mv).pairFibre.Idx N b m) (I₂ := fun m => (R.fermionFibre Mv).pairFibre.Idx N m e) e
            ((if bx then gradingOp ((R.fermionFibre Mv).pairPar N b e) else 1) *ᵥ z) ((R.superComp Mv (B.leftFermion Mv) U V eqv s) x e) := by
    intro x bx hx e z
    have h := passage_superComp Mv R B c U V eqv s hU hV hγ x bx hx b e z
    have h2 := congrArg (fun w => ((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ *ᵥ w) h
    simp only at h2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine h2.trans ?_
    rw [Matrix.mulVec_mulVec, ((R.fermionFibre Mv).pairFibre.j_unitary N N b e).1, Matrix.one_mulVec]
  -- the closed map on the coordinates of a homogeneous element
  have hom : ∀ (x : Fin A.N → ℂ) (bx : Bool), A.γ *ᵥ x = (if bx then -x else x) →
      (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b =
        (if bx then gradingOp ((R.fermionFibre Mv).pairPar N b b) else 1) *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b := by
    intro x bx hx
    funext i'
    have entry : ∀ i, (R.fermionFibre Mv).pairFibre.map (closeRight ω c) b b i' i =
        ∑ e, ∑ k : (R.fermionFibre Mv).pairFibre.Idx N b e,
          (((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ * (R.fermionFibre Mv).pairFibre.map c b e * (R.fermionFibre Mv).pairFibre.J N N b e) ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ :=
      fun i => CupStandard.map_closeRight (R.fermionFibre Mv).pairFibre hω c b b i' i
    rw [mulVec_apply_sum, mulVec_apply_sum]
    refine (Finset.sum_congr rfl (fun i _ => congrArg (fun t => t * (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b i) (entry i))).trans ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have each : ∀ e, ∑ i, ∑ k : (R.fermionFibre Mv).pairFibre.Idx N b e,
        (((R.fermionFibre Mv).pairFibre.J N N b e)ᴴ * (R.fermionFibre Mv).pairFibre.map c b e * (R.fermionFibre Mv).pairFibre.J N N b e) ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ * (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b i =
        ∑ k : (R.fermionFibre Mv).pairFibre.Idx N b e, (relTensorVec (I₁ := fun m => (R.fermionFibre Mv).pairFibre.Idx N b m) (I₂ := fun m => (R.fermionFibre Mv).pairFibre.Idx N m e) e
            ((if bx then gradingOp ((R.fermionFibre Mv).pairPar N b e) else 1) *ᵥ Pi.single k 1)
            ((R.superComp Mv (B.leftFermion Mv) U V eqv s) x e)) ⟨b, (i', k)⟩ := by
      intro e
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pass x bx hx e, mulVec_relTensorVec_single]
    simp_rw [each]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [relTensorVec]
      rw [mulVec_apply_sum]
      simp [Pi.single_apply]
    · intro e _ he
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [relTensorVec, dite_eq_right_iff]
      exact fun h => absurd h (Ne.symm he)
    · simp
  have hγ2 : A.γ *ᵥ (A.γ *ᵥ x) = x := by
    funext j
    obtain ⟨k, rfl⟩ := eqv.surjective j
    rw [hγ, hγ, ← mul_assoc, SymPlGH.Algebra.Super.sgn_mul_self, one_mul]
  set xe : Fin A.N → ℂ := (1 / 2 : ℂ) • (x + A.γ *ᵥ x)
  set xo : Fin A.N → ℂ := (1 / 2 : ℂ) • (x - A.γ *ᵥ x)
  have hxe : A.γ *ᵥ xe = xe := by
    simp only [xe, Matrix.mulVec_smul, Matrix.mulVec_add, hγ2]; rw [add_comm]
  have hxo : A.γ *ᵥ xo = -xo := by
    simp only [xo, Matrix.mulVec_smul, Matrix.mulVec_sub, hγ2]
    rw [← smul_neg, neg_sub]
  have hsplit : x = xe + xo := by
    simp only [xe, xo, ← smul_add]
    rw [add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
    norm_num
  have lin : (R.superComp Mv (B.leftFermion Mv) U V eqv s) x b = (R.superComp Mv (B.leftFermion Mv) U V eqv s) xe b +
      (R.superComp Mv (B.leftFermion Mv) U V eqv s) xo b := by
    rw [hsplit]
    exact map_add (R.superCompLin Mv (B.leftFermion Mv) U V eqv s b) xe xo
  have he := hom xe false (by simpa using hxe)
  have ho := hom xo true (by simpa using hxo)
  simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.one_mulVec] at he ho
  have hgo : gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ (R.superComp Mv (B.leftFermion Mv) U V eqv s) xe b =
      (R.superComp Mv (B.leftFermion Mv) U V eqv s) xe b := by
    rw [R.superComp_gradingOp Mv (B.leftFermion Mv) U V eqv s hγ xe b, hxe]
  rw [lin, Matrix.mulVec_add, Matrix.mulVec_add, he, ho, hgo]

end SymPlGH.Paper.Section17Steps

namespace SymPlGH.Paper.EdgeCut

open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.EdgeCalculus SymPlGH.Paper.CoordsMatrices

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (hRP : ∀ x, pd.RP x = SymPlGH.Evaluation.Ordinary.Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀


/-- **The cup of the strand for closing it on the right is standard on the fibre of the palette of the record at the
cut**, where the COPY cup of the strand is standard in the regular fibre of the reading: it is standard in the regular
fibre at the cut (`cutCup_standard`), hence on the fibre over the pairs (`pair_cup_standard`), and the fibre of the
palette of the record has the same maps and tensor structure. -/
theorem cutCupR_standard_fibreZ
    (hA : CupStandard (R.regularFibre Pl) (SymPlGH.Evaluation.Ordinary.Palette.stateCupA (PD) (PW))) :
    CupStandard (fibreZ pd R Mv) (cutToZ pd (SymPlGH.Paper.Section17.cutCupR pd CompiledLetter.even)) := by
  have h0 : ∀ z : CompiledLetter Lf.period, CupStandard (cutFibre pd R Pl) (SymPlGH.Paper.Section17.cutCupR pd z) :=
    fun z => SymPlGH.Paper.Section17.CupStandard.cast_left _ (cutCup_standard pd R Pl hA (CompiledLetter.dualL z))
  have h1 := h0 CompiledLetter.even
  have h2 : CupStandard (cutFibreF pd R Mv) (SymPlGH.Paper.Section17.cutCupR pd CompiledLetter.even) :=
    RegularFermionFibre.pair_cup_standard (cutFermionFibre pd R Mv) _ h1
  intro l m
  have e : cupComp (fibreZ pd R Mv) (cutToZ pd (SymPlGH.Paper.Section17.cutCupR pd CompiledLetter.even)) l m =
      cupComp (cutFibreF pd R Mv) (SymPlGH.Paper.Section17.cutCupR pd CompiledLetter.even) l m := by
    unfold cupComp
    rw [cutF_J_eq]
    rfl
  rw [e]
  exact h2 l m

/-- **Lemma 17.18 (i) at the fermionic cut: the parity of `𝒜₀` is a map of the scalar calculus.** For super points
`Sp` of the strand at the cut resolving the range of the vacuum `Q₀` (the wire `𝒜₀`), whose even points pass the
passage of the strand through itself literally and whose odd points pass it with the half-braiding of the fermion,
where the COPY cup of the strand is standard: at every face label `a` the coordinates of the map of the palette
`closeRight ω P_{A₀A₀}`, the passage of the strand through itself with its second wire closed by the cup of the strand
and its adjoint, are the parity on the coordinate space `𝒜₀^a`. -/
theorem parity_map_at_cut
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hgA : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even))))
    (hqA : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even))))
    (hA : CupStandard (R.regularFibre Pl) (SymPlGH.Evaluation.Ordinary.Palette.stateCupA (PD) (PW)))
    (a : J₀) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) (hv : cutVacF pd R Mv Q₀ a *ᵥ v = v) :
    (fibreZ pd R Mv).map (SymPlGH.Paper.Section17.closeRight (cutToZ pd (SymPlGH.Paper.Section17.cutCupR pd
        CompiledLetter.even)) (crossAZ pd _ (cutL_eq .even))) a a *ᵥ v =
      gradingOp (((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).fermionFibre Mv).pairPar
        (.letter qStrandL) a a) *ᵥ v := by
  obtain ⟨x, rfl⟩ := superComp_onto_vacRange (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
    Sp.s Sp.hs Q₀ Sp.points.total.symm a v hv
  rw [superComp_cut_eq]
  exact SymPlGH.Paper.Section17Steps.closeRight_passage_superComp Mv
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R) B (crossAZ pd _ (cutL_eq .even)) Sp.U Sp.V
    (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hgA hqA (Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn)
    _ (cutCupR_standard_fibreZ pd R Mv hA) a x

end SymPlGH.Paper.EdgeCut
