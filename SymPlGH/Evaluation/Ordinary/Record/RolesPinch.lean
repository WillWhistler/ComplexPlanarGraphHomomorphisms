module

public import SymPlGH.Evaluation.Ordinary.Record.LineProjPinch
public import SymPlGH.Evaluation.Ordinary.Record.RolesOddAll

public import SymPlGH.Evaluation.Ordinary.Palette.LineExtraPinch

/-!
# The roles are passed by the aggregate probe

Lemma 17.9. The physical coupons of the odd and line roles of correct parity are composites of generated maps,
of the range projections of the presentation of the odd strand (`range_pinchPasses`,
`dualRange_pinchPasses`), of the projections onto the line states (`lineProj_pinchPasses`), and, for the
split on `X` and the odd weight on `X`, of the split tilde, and for the cup `A → Xᵛ X` of the left action
tilde on `Xᵛ`. So they are passed by the aggregate probe once these two odd extras are
(`rolesPassOdd_pinch`, with the exchanges from the passage of the extras).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

local notation "D₀" => triangleDataOfLift Lf hdiag
local notation "PK₀" => codePK (codeAtomsOf (liftCodeModel Lf frt))
local notation "E₀" => pinchChannel (liftAtoms Lf frt)

/-- **The split tilde on `X` is passed by the aggregate probe** (Lemma 17.7 for a state of the
five-strand word, read on the probe). -/
def SplitTildePinchPasses : Prop :=
  ProjPasses D₀ PK₀ E₀ (X := pair) (Y := .tensor pair strand)
    (splitTilde D₀ (refPhi Lf (r₀ := r₀)))

/-- **The left action tilde on `Xᵛ` is passed by the aggregate probe.** -/
def LeftActTildePinchPasses : Prop :=
  ProjPasses D₀ PK₀ E₀ (X := .tensor strand pair) (Y := pair)
    (leftActDualTilde D₀ (refPhi Lf (r₀ := r₀)))

/-- Scaling the left vector of a ket-bra scales it. -/
theorem ketBra_smul_left {α β : Type} (c : ℂ) (u : α → ℂ) (v : β → ℂ) :
    (Matrix.of fun y x => (c • u) y * star (v x)) = c • Matrix.of fun y x => u y * star (v x) := by
  ext y x
  simp [mul_assoc]

/-- A map is passed when its entries satisfy the passing condition. -/
theorem projPasses_of_entries {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} {X Y : Word Unit} {f g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : ProjPasses D PK E g) (e : ∀ z x, f z x = g z x) : ProjPasses D PK E f :=
  (Matrix.ext e : f = g) ▸ hg

include scale hr₀ hrh₀ hW₀

/-- Every generated map is passed by the pinching. -/
theorem pinch_hgen' {X Y : Word Unit} {g : Matrix (cI D₀ PK₀ Y) (cI D₀ PK₀ X) ℂ}
    (hg : g ∈ (codeAlphabet D₀ PK₀).homSpan X Y) : ProjPasses D₀ PK₀ E₀ g :=
  pinch_hgen Lf hdiag scale frt hg

/-- Passing by the pinching is preserved by adjoints. -/
theorem pinch_adjoint {X Y : Word Unit} {g : Matrix (cI D₀ PK₀ Y) (cI D₀ PK₀ X) ℂ}
    (hg : ProjPasses D₀ PK₀ E₀ g) : ProjPasses D₀ PK₀ E₀ gᴴ :=
  hg.adjoint (fun ℓ ℓ' => structuralCross_unitary _ ℓ ℓ') (pinch_orth (liftAtoms Lf frt)).hermitian
    (pinch_natE Lf hdiag scale frt X) (pinch_natE Lf hdiag scale frt Y)

/-- The range of the odd chart is passed by the pinching. -/
theorem range_pinch :
    ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair)
      (oddIso D₀ (refPhi Lf (r₀ := r₀)) * (oddIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ) :=
  range_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- The range of the dual odd chart is passed by the pinching. -/
theorem dualRange_pinch :
    ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair)
      (oddDualIso D₀ (refPhi Lf (r₀ := r₀)) * (oddDualIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ) :=
  dualRange_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- The split of an odd letter in physical coordinates is passed by the aggregate probe. -/
theorem splitMat_pinch (hS : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀)) (o : Bool) :
    ProjPasses D₀ PK₀ E₀ (X := pair) (Y := .tensor pair strand)
      ((oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) o ⊗ₖ (1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ)) *
        classCopy (n := Lf.order) * (oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) o)ᴴ) := by
  cases o
  · rw [oddMat_false, splitDual_range]
    exact (dualRange_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀).comp
      (pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ (structural_mem _ _ (splitDualTilde_mem D₀)))
  · rw [oddMat_true]
    exact hS

/-- The even weight in physical coordinates is passed by the aggregate probe. -/
theorem evenField_pinch_finish (r : Fin Lf.period) (hW : ∃ a, liftMoment Lf a ((r : ℕ) + Lf.period) ≠ 0)
    (hwt : ∀ C, liftWt (N := Lf.period) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)
      (r, false) C = liftMoment Lf C ((r : ℕ) + Lf.period))
    (LP : LetterPass Lf hdiag frt) {ch : Equiv.Perm (codeAtomsOf (liftCodeModel Lf frt)).A}
    {ps : StatePasses D₀ (codeAtomsOf (liftCodeModel Lf frt)) (Y := .letter ()) (evenLineT Lf ((r : ℕ) + Lf.period)) ch}
    (e : LP = { word := .letter (), state := evenLineT Lf ((r : ℕ) + Lf.period), charge := ch, passes := ps })
    (hQ : ProjPasses D₀ PK₀ E₀ (X := LP.word) (Y := LP.word) (Matrix.of fun y x => LP.state y * star (LP.state x))) :
    ProjPasses D₀ PK₀ E₀ (X := .tensor LP.word (.tensor strand .empty)) (Y := .tensor strand .empty)
      (Matrix.of fun z x => ∑ C, liftWt (N := Lf.period) P P.field.complexEmbedding P.field.complexEmbedding Lf
        (fun _ => 1) (r, false) C * ((1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) z.1 C * 1) *
        star (LP.state x.1 * ((1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) x.2.1 C * 1))) := by
  subst e
  have hpos := evenLineNorm_pos Lf hW
  have hs0 : ((Real.sqrt (evenLineNorm Lf ((r : ℕ) + Lf.period)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hs : ∀ z, ((Real.sqrt (evenLineNorm Lf ((r : ℕ) + Lf.period)) : ℝ) : ℂ) * evenLineT Lf ((r : ℕ) + Lf.period) z =
      liftWt (N := Lf.period) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1) (r, false) z := by
    intro z
    rw [hwt, evenLineT, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hcopy : ProjPasses D₀ PK₀ E₀ (X := .tensor strand strand) (Y := strand) (copyMatrix (Fin Lf.order))ᴴ :=
    pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ (structural_mem _ _
      ((structuralAlphabet D₀).adjoint_mem (copy_mem_s _)))
  have hg := ((hQ.tensor_right strand).comp hcopy).smul'
    ((Real.sqrt (evenLineNorm Lf ((r : ℕ) + Lf.period)) : ℝ) : ℂ)
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := .tensor strand strand) (Y := strand) (X' := .tensor strand (.tensor strand .empty))
    (Y' := .tensor strand .empty)
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    ((Equiv.refl (cI D₀ PK₀ strand)).prodCongr (Equiv.prodUnique (cI D₀ PK₀ strand) Unit))
    (Equiv.prodUnique (cI D₀ PK₀ strand) Unit)
    (unitR₂_mem_code strand strand)
    ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm (unitR_mem_code strand)) hg
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext ⟨z, u⟩ ⟨x₁, x₂, v⟩
  exact evenField_entry (evenLineT Lf ((r : ℕ) + Lf.period))
    (liftWt (N := Lf.period) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1) (r, false))
    _ hs z x₁ x₂

/-- An odd weight on a presented odd strand `J` is passed by the aggregate probe. -/
theorem oddField_pinch_finish (J : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order) ℂ) (hJ : Jᴴ * J = 1)
    (hS : ProjPasses D₀ PK₀ E₀ (X := pair) (Y := .tensor pair strand)
      ((J ⊗ₖ (1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ)) * classCopy (n := Lf.order) * Jᴴ))
    (W : Fin Lf.order → ℂ) (LP : LetterPass Lf hdiag frt) {t : Fin Lf.order × Fin Lf.order → ℂ}
    {ch : Equiv.Perm (codeAtomsOf (liftCodeModel Lf frt)).A}
    {ps : StatePasses D₀ (codeAtomsOf (liftCodeModel Lf frt)) (Y := pair) t ch}
    (e : LP = { word := pair, state := t, charge := ch, passes := ps })
    (hQ : ProjPasses D₀ PK₀ E₀ (X := LP.word) (Y := LP.word) (Matrix.of fun y x => LP.state y * star (LP.state x)))
    (c : ℂ) (hu : J *ᵥ W = c • t) :
    ProjPasses D₀ PK₀ E₀ (X := .tensor LP.word (.tensor strand .empty)) (Y := .tensor pair .empty)
      (Matrix.of fun z x => ∑ C, W C * (J z.1 C * 1) *
        star (LP.state x.1 * ((1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) x.2.1 C * 1))) := by
  subst e
  have hK : ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair) (Matrix.of fun y x => (c • t) y * star (t x)) := by
    exact (congrArg (ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair)) (ketBra_smul_left c t t)).mpr (hQ.smul' c)
  have hSa := pinch_adjoint P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS
  have hg := (hK.tensor_right strand).comp hSa
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := .tensor pair strand) (Y := pair) (X' := .tensor pair (.tensor strand .empty))
    (Y' := .tensor pair .empty)
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    ((Equiv.refl (cI D₀ PK₀ pair)).prodCongr (Equiv.prodUnique (cI D₀ PK₀ strand) Unit))
    (Equiv.prodUnique (cI D₀ PK₀ pair) Unit)
    (unitR₂_mem_code pair strand)
    ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm (unitR_mem_code pair)) hg
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext ⟨z, u⟩ ⟨x₁, x₂, v⟩
  exact oddField_entry J hJ W (c • t) hu t z x₁ x₂

/-- An odd leaf on a presented odd strand is passed by the aggregate probe. -/
theorem oddLeaf_pinch_finish (J J' : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order) ℂ)
    (W : Fin Lf.order → ℂ) (hrot : ∀ p : Fin Lf.order × Fin Lf.order, ∑ C, W C * star (J p C) = (J' *ᵥ W) (p.2, p.1))
    (LP : LetterPass Lf hdiag frt) {t : Fin Lf.order × Fin Lf.order → ℂ}
    {ch : Equiv.Perm (codeAtomsOf (liftCodeModel Lf frt)).A}
    {ps : StatePasses D₀ (codeAtomsOf (liftCodeModel Lf frt)) (Y := pair) t ch}
    (e : LP = { word := pair, state := t, charge := ch, passes := ps })
    (hQ : ProjPasses D₀ PK₀ E₀ (X := LP.word) (Y := LP.word) (Matrix.of fun y x => LP.state y * star (LP.state x)))
    (c : ℂ) (hu : J' *ᵥ W = c • t) :
    ProjPasses D₀ PK₀ E₀ (X := .tensor LP.word (.tensor pair .empty)) (Y := .empty)
      (Matrix.of fun _ x => ∑ C, W C * star (LP.state x.1 * (J x.2.1 C * 1))) := by
  subst e
  have hK : ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair) (Matrix.of fun y x => (c • t) y * star (t x)) := by
    exact (congrArg (ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair)) (ketBra_smul_left c t t)).mpr (hQ.smul' c)
  have hcap : ProjPasses D₀ PK₀ E₀ (X := .tensor pair pair) (Y := .empty) (capTilde (n := Lf.order)) :=
    pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ (structural_mem _ _ (capTilde_mem _))
  have hg := (hK.tensor_right pair).comp hcap
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := .tensor pair pair) (Y := .empty) (X' := .tensor pair (.tensor pair .empty)) (Y' := .empty)
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    ((Equiv.refl (cI D₀ PK₀ pair)).prodCongr (Equiv.prodUnique (cI D₀ PK₀ pair) Unit))
    (Equiv.refl Unit)
    (unitR₂_mem_code pair pair)
    ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm ((codeAlphabet D₀ PK₀).ofEquiv_refl_mem .empty)) hg
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext v ⟨x₁, x₂, w⟩
  exact oddLeaf_entry J W (c • t) (fun p => (hrot p).trans (congrFun hu _)) t v x₁ x₂

local notation "WT₀" => liftWt (N := Lf.period) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)
local notation "PV" => physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period)
local notation "PW" => physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period)
local notation "OM" => oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period)

/-- The even field role of an even residue is passed by the pinching. -/
theorem evenField_key_pinch (r : Fin Lf.period) (hr : Even r.val) :
    ∀ e' l' : CompiledLetter Lf.period, e' = .even → l' = .line r false →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW l') (.tensor (PW e') .empty)) (Y := .tensor (PW e') .empty)
        (Matrix.of fun z x => ∑ C, WT₀ (r, false) C * (PV e' C z.1 * 1) *
          star (PV l' ⟨0, Lf.order_pos⟩ x.1 * (PV e' C x.2.1 * 1))) := by
  rintro e' l' rfl rfl
  have hper := lift_rowPhase_pow_period Lf
  have hwt : ∀ C, WT₀ (r, false) C = liftMoment Lf C ((r : ℕ) + Lf.period) := fun C => by
    rw [liftWt_eq, liftMoment_add_period Lf hper r.val r.isLt]
  by_cases hW : ∃ a, liftMoment Lf a ((r : ℕ) + Lf.period) ≠ 0
  · have hd : Even ((r : ℕ) + Lf.period) := hr.add (lift_period_even Lf)
    obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, false) hW hd
    exact evenField_pinch_finish P Lf hdiag scale frt hr₀ hrh₀ hW₀ r hW hwt _ e
      (lineProj_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, false))
  · push Not at hW
    rw [weighted_zero _ (fun C => by rw [hwt, hW C])]
    exact projPasses_of_zero

/-- The odd field role is passed by the pinching. -/
theorem oddField_key_pinch (hS : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀))
    (r : Fin Lf.period) (o : Bool) (hr : Odd r.val) :
    ∀ a' l' e' : CompiledLetter Lf.period, a' = .odd o → l' = .line r (!o) → e' = .even →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW l') (.tensor (PW e') .empty)) (Y := .tensor (PW a') .empty)
        (Matrix.of fun z x => ∑ C, WT₀ (r, !o) C * (PV a' C z.1 * 1) *
          star (PV l' ⟨0, Lf.order_pos⟩ x.1 * (PV e' C x.2.1 * 1))) := by
  rintro a' l' e' rfl rfl rfl
  have hwt := liftWt_rep P Lf (lift_rowPhase_pow_period Lf) (r, !o)
  by_cases hW : ∃ a, liftMoment Lf a ((r : ℕ) + Lf.period) ≠ 0
  · have hd : ¬ Even ((r : ℕ) + Lf.period) := Nat.not_even_iff_odd.mpr (hr.add_even (lift_period_even Lf))
    cases o
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, !false) hW hd rfl
      obtain ⟨c, hc⟩ := oddDualIso_moment Lf hdiag hW₀ hW
      have hu : OM false *ᵥ (fun C => WT₀ (r, !false) C) = c • dualLineT Lf r₀ (dualRep Lf ((r : ℕ) + Lf.period)) := by
        rw [hwt, oddMat_false]; exact hc
      exact oddField_pinch_finish P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ (oddMat_isometry P Lf hdiag scale frt hr₀ hrh₀ hW₀ false)
        (splitMat_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS false) _ _ e
        (lineProj_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, !false)) c hu
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, !true) hW hd rfl
      obtain ⟨c, hc⟩ := oddIso_moment Lf hdiag hW₀ hW
      have hu : OM true *ᵥ (fun C => WT₀ (r, !true) C) = c • lineT Lf r₀ ((r : ℕ) + Lf.period) := by
        rw [hwt, oddMat_true]; exact hc
      exact oddField_pinch_finish P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ (oddMat_isometry P Lf hdiag scale frt hr₀ hrh₀ hW₀ true)
        (splitMat_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS true) _ _ e
        (lineProj_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, !true)) c hu
  · push Not at hW
    have hz : ∀ C, WT₀ (r, !o) C = 0 := fun C => (congrFun hwt C).trans (hW C)
    rw [weighted_zero _ hz]
    exact projPasses_of_zero

/-- The odd leaf role of an odd residue is passed by the pinching. -/
theorem oddLeaf_key_pinch (r : Fin Lf.period) (o : Bool) (hr : Odd r.val) :
    ∀ a' l' : CompiledLetter Lf.period, a' = .odd o → l' = .line r o →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW l') (.tensor (PW a') .empty)) (Y := .empty)
        (Matrix.of fun _ x => ∑ C, WT₀ (r, o) C *
          star (PV l' ⟨0, Lf.order_pos⟩ x.1 * (PV a' C x.2.1 * 1))) := by
  rintro a' l' rfl rfl
  have hwt := liftWt_rep P Lf (lift_rowPhase_pow_period Lf) (r, o)
  by_cases hW : ∃ a, liftMoment Lf a ((r : ℕ) + Lf.period) ≠ 0
  · have hd : ¬ Even ((r : ℕ) + Lf.period) := Nat.not_even_iff_odd.mpr (hr.add_even (lift_period_even Lf))
    cases o
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, false) hW hd rfl
      obtain ⟨c, hc⟩ := oddIso_moment Lf hdiag hW₀ hW
      have hu : OM true *ᵥ (fun C => WT₀ (r, false) C) = c • lineT Lf r₀ ((r : ℕ) + Lf.period) := by
        rw [hwt, oddMat_true]; exact hc
      refine oddLeaf_pinch_finish P Lf hdiag scale frt hr₀ hrh₀ hW₀ (OM false) (OM true) _ (fun p => ?_) _ e
        (lineProj_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, false)) c hu
      rw [oddMat_false, oddMat_true]; exact oddDualIso_rot _ _ _ p
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, true) hW hd rfl
      obtain ⟨c, hc⟩ := oddDualIso_moment Lf hdiag hW₀ hW
      have hu : OM false *ᵥ (fun C => WT₀ (r, true) C) = c • dualLineT Lf r₀ (dualRep Lf ((r : ℕ) + Lf.period)) := by
        rw [hwt, oddMat_false]; exact hc
      refine oddLeaf_pinch_finish P Lf hdiag scale frt hr₀ hrh₀ hW₀ (OM true) (OM false) _ (fun p => ?_) _ e
        (lineProj_pinchPasses Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, true)) c hu
      rw [oddMat_false, oddMat_true]; exact oddIso_rot _ _ _ p
  · push Not at hW
    have hz : ∀ C, WT₀ (r, o) C = 0 := fun C => (congrFun hwt C).trans (hW C)
    rw [weighted_zero₂ _ hz]
    exact projPasses_of_zero

/-- The split role is passed by the pinching. -/
theorem split_key_pinch (hS : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀)) (o : Bool) :
    ∀ a' e' : CompiledLetter Lf.period, a' = .odd o → e' = .even →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW a') .empty) (Y := .tensor (PW a') (.tensor (PW e') .empty))
        (Matrix.of fun z x => ∑ C, PV a' C z.1 * (PV e' C z.2.1 * 1) * star (PV a' C x.1 * 1)) := by
  rintro a' e' rfl rfl
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := pair) (Y := .tensor pair strand) (X' := .tensor pair .empty)
    (Y' := .tensor pair (.tensor strand .empty))
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    (Equiv.prodUnique (cI D₀ PK₀ pair) Unit)
    ((Equiv.refl (cI D₀ PK₀ pair)).prodCongr (Equiv.prodUnique (cI D₀ PK₀ strand) Unit))
    (unitR_mem_code pair)
    ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm (unitR₂_mem_code pair strand))
    (splitMat_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS o)
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext ⟨z₁, z₂, u⟩ ⟨x₁, v⟩
  exact (kron_copy_adj_apply (OM o) (OM o) z₁ x₁ z₂).symm

/-- The edge role is passed by the pinching. -/
theorem edge_key_pinch (o : Bool) :
    ∀ a' : CompiledLetter Lf.period, a' = .odd o →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW a') .empty) (Y := .tensor (PW a') .empty)
        (Matrix.of fun z x => ∑ C, (∑ D, liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1 D C *
          (PV a' D z.1 * 1)) * star (PV a' C x.1 * 1)) := by
  rintro a' rfl
  have hφ := liftPhi_unit Lf hW₀
  set J := OM o
  set U : Matrix (Fin Lf.order) (Fin Lf.order) ℂ :=
    Matrix.of fun D C => liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1 D C
  have hU : U = (Lf.scale / P.field.complexEmbedding 1) • (triangleDataOfLift Lf hdiag).H := by
    ext D C
    simp only [U, Matrix.of_apply, liftU, Matrix.smul_apply, smul_eq_mul, triangleDataOfLift]
    ring
  have hg : ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair) (J * U * Jᴴ) := by
    have hrange : ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair) (J * Jᴴ) := by
      cases o
      · rw [show J = _ from oddMat_false P Lf hdiag scale frt hr₀ hrh₀ hW₀]
        exact dualRange_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀
      · rw [show J = _ from oddMat_true P Lf hdiag scale frt hr₀ hrh₀ hW₀]
        exact range_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀
    obtain ⟨T, hT, hcomp⟩ : ∃ T : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ,
        ProjPasses D₀ PK₀ E₀ (X := pair) (Y := pair) T ∧ Jᴴ * T * J = ((triangleDataOfLift Lf hdiag).scale)⁻¹ • (triangleDataOfLift Lf hdiag).H := by
      cases o
      · refine ⟨edgeDualTilde D₀, pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀
          (structural_mem _ _ (edgeDualTilde_mem D₀)), ?_⟩
        rw [show J = _ from oddMat_false P Lf hdiag scale frt hr₀ hrh₀ hW₀]
        exact edgeDual_compress D₀ hφ
      · refine ⟨edgeTilde D₀, pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀
          (structural_mem _ _ (edgeTilde_mem D₀)), ?_⟩
        rw [show J = _ from oddMat_true P Lf hdiag scale frt hr₀ hrh₀ hW₀]
        exact edge_compress D₀ hφ
    have hs : (triangleDataOfLift Lf hdiag).scale ≠ 0 := (triangleDataOfLift Lf hdiag).scale_ne_zero
    have e : J * U * Jᴴ = ((Lf.scale / P.field.complexEmbedding 1) * (triangleDataOfLift Lf hdiag).scale) • ((J * Jᴴ) * (T * (J * Jᴴ))) := by
      have hH : (triangleDataOfLift Lf hdiag).H = (triangleDataOfLift Lf hdiag).scale • (Jᴴ * T * J) := by
        rw [hcomp, smul_smul, mul_inv_cancel₀ hs, one_smul]
      rw [hU, hH]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]
    rw [e]
    exact ((hrange.comp hT).comp hrange).smul' _
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := pair) (Y := pair) (X' := .tensor pair .empty) (Y' := .tensor pair .empty)
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    (Equiv.prodUnique (cI D₀ PK₀ pair) Unit) (Equiv.prodUnique (cI D₀ PK₀ pair) Unit)
    (unitR_mem_code pair) ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm (unitR_mem_code pair)) hg
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext ⟨z₁, u⟩ ⟨x₁, v⟩
  show ∑ C, (∑ D, U D C * (J z₁ D * 1)) * star (J x₁ C * 1) = (J * U * Jᴴ) z₁ x₁
  exact edgeRole_entry J U z₁ x₁

/-- The dual planar cup is passed by the pinching. -/
theorem cupDualPlane_pinch (hL : LeftActTildePinchPasses P Lf hdiag frt (r₀ := r₀)) :
    ProjPasses D₀ PK₀ E₀ (X := strand) (Y := .tensor pair pair) (cupDualPlane D₀ (refPhi Lf (r₀ := r₀))) := by
  have h1 : ProjPasses D₀ PK₀ E₀ (X := strand) (Y := .tensor strand .empty)
      (ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit))ᴴ :=
    pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ ((codeAlphabet D₀ PK₀).read_mem (.adjoint (.unitR strand)))
  have h2 : ProjPasses D₀ PK₀ E₀ (X := .tensor strand .empty) (Y := .tensor strand (.tensor pair pair))
      ((1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) ⊗ₖ nestedCupDual (n := Lf.order)) :=
    pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ ((codeAlphabet D₀ PK₀).tensor_mem
      ((codeAlphabet D₀ PK₀).one_mem strand) (structural_mem _ _ (nestedCupDual_mem D₀)))
  have h3 : ProjPasses D₀ PK₀ E₀ (X := .tensor strand (.tensor pair pair)) (Y := .tensor (.tensor strand pair) pair)
      (ofEquiv (Equiv.prodAssoc (Fin Lf.order) (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order)))ᴴ :=
    pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀
      ((codeAlphabet D₀ PK₀).read_mem (.adjoint (.assoc strand pair pair)))
  have h4 := hL.tensor_right pair
  convert ((h1.comp h2).comp h3).comp h4 using 1
  exact cupDualPlane_unbend (refPhi Lf (r₀ := r₀))

/-- The cup role is passed by the pinching. -/
theorem cup_key_pinch (hL : LeftActTildePinchPasses P Lf hdiag frt (r₀ := r₀)) (o : Bool) :
    ∀ a' a'' e' : CompiledLetter Lf.period, a' = .odd o → a'' = .odd (!o) → e' = .even →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW e') .empty) (Y := .tensor (PW a') (.tensor (PW a'') .empty))
        (Matrix.of fun z x => ∑ C, PV a' C z.1 * (PV a'' C z.2.1 * 1) * star (PV e' C x.1 * 1)) := by
  rintro a' a'' e' rfl rfl rfl
  have hφ := liftPhi_unit Lf hW₀
  have idem := pinch_idem Lf frt
  have hR := range_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀
  have hRv := dualRange_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀
  have hg : ProjPasses D₀ PK₀ E₀ (X := strand) (Y := .tensor pair pair)
      ((OM o ⊗ₖ OM (!o)) * classCopy (n := Lf.order)) := by
    cases o
    · have e : (OM false ⊗ₖ OM true) * classCopy (n := Lf.order) = cupDualPlane D₀ (refPhi Lf (r₀ := r₀)) := by
        rw [oddMat_false, oddMat_true]; rfl
      exact (congrArg (ProjPasses D₀ PK₀ E₀ (X := strand) (Y := .tensor pair pair)) e).mpr
        (cupDualPlane_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hL)
    · have e : (OM true ⊗ₖ OM false) * classCopy (n := Lf.order) =
          ((oddIso D₀ (refPhi Lf (r₀ := r₀)) * (oddIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ) ⊗ₖ
            (oddDualIso D₀ (refPhi Lf (r₀ := r₀)) * (oddDualIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ)) *
              cupTilde (n := Lf.order) := by
        rw [oddMat_false, oddMat_true]; exact cupTrue_eq _ hφ
      refine (congrArg (ProjPasses D₀ PK₀ E₀ (X := strand) (Y := .tensor pair pair)) e).mpr ?_
      exact (pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ (structural_mem _ _ (cupTilde_mem D₀))).comp
        (hR.kron hRv idem (pinch_natE Lf hdiag scale frt pair))
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := strand) (Y := .tensor pair pair) (X' := .tensor strand .empty)
    (Y' := .tensor pair (.tensor pair .empty))
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    (Equiv.prodUnique (cI D₀ PK₀ strand) Unit)
    ((Equiv.refl (cI D₀ PK₀ pair)).prodCongr (Equiv.prodUnique (cI D₀ PK₀ pair) Unit))
    (unitR_mem_code strand) ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm (unitR₂_mem_code pair pair)) hg
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext ⟨z₁, z₂, u⟩ ⟨x₁, v⟩
  exact cup_entry (OM o) (OM (!o)) z₁ z₂ x₁

/-- The cap role is passed by the pinching. -/
theorem cap_key_pinch (o : Bool) :
    ∀ a' a'' : CompiledLetter Lf.period, a' = .odd o → a'' = .odd (!o) →
      ProjPasses D₀ PK₀ E₀ (X := .tensor (PW a') (.tensor (PW a'') .empty)) (Y := .empty)
        (Matrix.of fun _ x => ∑ p : Fin Lf.order × Fin Lf.order, (if p.1 = p.2 then (1 : ℂ) else 0) *
          star (PV a' p.1 x.1 * (PV a'' p.2 x.2.1 * 1))) := by
  rintro a' a'' rfl rfl
  have hφ := liftPhi_unit Lf hW₀
  have idem := pinch_idem Lf frt
  have hR := range_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀
  have hRv := dualRange_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀
  have hg : ProjPasses D₀ PK₀ E₀ (X := .tensor pair pair) (Y := .empty)
      (classCap (n := Lf.order) * (OM o ⊗ₖ OM (!o))ᴴ) := by
    cases o
    · have e : classCap (n := Lf.order) * (OM false ⊗ₖ OM true)ᴴ =
          capDualTilde (n := Lf.order) * ((oddDualIso D₀ (refPhi Lf (r₀ := r₀)) *
              (oddDualIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ) ⊗ₖ
            (oddIso D₀ (refPhi Lf (r₀ := r₀)) * (oddIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ)) := by
        rw [oddMat_false, oddMat_true]; exact capFalse_eq _ hφ
      refine (congrArg (ProjPasses D₀ PK₀ E₀ (X := .tensor pair pair) (Y := .empty)) e).mpr ?_
      exact (hRv.kron hR idem (pinch_natE Lf hdiag scale frt pair)).comp
        (pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ (structural_mem _ _ (capDualTilde_mem D₀)))
    · have e : classCap (n := Lf.order) * (OM true ⊗ₖ OM false)ᴴ =
          capTilde (n := Lf.order) * ((oddIso D₀ (refPhi Lf (r₀ := r₀)) * (oddIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ) ⊗ₖ
            (oddDualIso D₀ (refPhi Lf (r₀ := r₀)) * (oddDualIso D₀ (refPhi Lf (r₀ := r₀)))ᴴ)) := by
        rw [oddMat_false, oddMat_true]; exact capTrue_eq _ hφ
      refine (congrArg (ProjPasses D₀ PK₀ E₀ (X := .tensor pair pair) (Y := .empty)) e).mpr ?_
      exact (hR.kron hRv idem (pinch_natE Lf hdiag scale frt pair)).comp
        (pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ (structural_mem _ _ (capTilde_mem D₀)))
  have h := projPasses_reindex (D := D₀) (PK := PK₀) (E := E₀)
    (X := .tensor pair pair) (Y := .empty) (X' := .tensor pair (.tensor pair .empty)) (Y' := .empty)
    (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    ((Equiv.refl (cI D₀ PK₀ pair)).prodCongr (Equiv.prodUnique (cI D₀ PK₀ pair) Unit))
    (Equiv.refl Unit) (unitR₂_mem_code pair pair)
    ((codeAlphabet D₀ PK₀).ofEquiv_mem_symm ((codeAlphabet D₀ PK₀).ofEquiv_refl_mem .empty)) hg
  refine (congrArg (ProjPasses D₀ PK₀ E₀) ?_).mpr h
  ext u ⟨x₁, x₂, v⟩
  exact cap_entry (OM o) (OM (!o)) u x₁ x₂

local notation "PR" => physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period)

/-- **The odd, line and exchange roles of correct parity are passed by the aggregate probe** (Lemma 17.8), given the
split tilde on `X` and the left action tilde on `Xᵛ` at the probe, and the exchanges of lines. -/
theorem rolesPassOdd_pinch (hS : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀))
    (hL : LeftActTildePinchPasses P Lf hdiag frt (r₀ := r₀))
    (hswap : ∀ ℓ ℓ' : LineLetter Lf.period, ProjPasses D₀ PK₀ E₀ (PR (.swap ℓ ℓ')))
    (hexch : ∀ (ℓ : LineLetter Lf.period) (o : Bool), ProjPasses D₀ PK₀ E₀ (PR (.exch ℓ o))) :
    RolesPassOdd P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) E₀ := by
  intro k h1 h2 h3 h4 hp
  cases k with
  | root => exact absurd rfl h1
  | copy => exact absurd rfl h2
  | counit => exact absurd rfl h3
  | split o =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_split P Lf hdiag scale frt hr₀ hrh₀ hW₀ o)).mpr
      (split_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS o _ _ ((compiledLetterIdx _).symm_apply_apply _)
        ((compiledLetterIdx _).symm_apply_apply _))
  | cup o =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_cup P Lf hdiag scale frt hr₀ hrh₀ hW₀ o)).mpr
      (cup_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hL o _ _ _ ((compiledLetterIdx _).symm_apply_apply _)
        ((compiledLetterIdx _).symm_apply_apply _) ((compiledLetterIdx _).symm_apply_apply _))
  | edge o =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_edge P Lf hdiag scale frt hr₀ hrh₀ hW₀ o)).mpr
      (edge_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ o _ ((compiledLetterIdx _).symm_apply_apply _))
  | cap o =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_cap P Lf hdiag scale frt hr₀ hrh₀ hW₀ o)).mpr
      (cap_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ o _ _ ((compiledLetterIdx _).symm_apply_apply _)
        ((compiledLetterIdx _).symm_apply_apply _))
  | evenField r =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_evenField P Lf hdiag scale frt hr₀ hrh₀ hW₀ r)).mpr
      (evenField_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ r hp _ _ ((compiledLetterIdx _).symm_apply_apply _)
        ((compiledLetterIdx _).symm_apply_apply _))
  | oddField r o =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_oddField P Lf hdiag scale frt hr₀ hrh₀ hW₀ r o)).mpr
      (oddField_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS r o hp _ _ _ ((compiledLetterIdx _).symm_apply_apply _)
        ((compiledLetterIdx _).symm_apply_apply _) ((compiledLetterIdx _).symm_apply_apply _))
  | oddLeaf r o =>
    exact (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_oddLeaf P Lf hdiag scale frt hr₀ hrh₀ hW₀ r o)).mpr
      (oddLeaf_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ r o hp _ _ ((compiledLetterIdx _).symm_apply_apply _)
        ((compiledLetterIdx _).symm_apply_apply _))
  | exch ℓ o => exact hexch ℓ o
  | swap ℓ ℓ' => exact hswap ℓ ℓ'
  | block w => exact absurd rfl (h4 w)

/-- **The roles of correct parity other than the blocks are passed by the aggregate probe.** -/
theorem rolesPass_pinch (hS : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀))
    (hL : LeftActTildePinchPasses P Lf hdiag frt (r₀ := r₀))
    (hswap : ∀ ℓ ℓ' : LineLetter Lf.period, ProjPasses D₀ PK₀ E₀ (PR (.swap ℓ ℓ')))
    (hexch : ∀ (ℓ : LineLetter Lf.period) (o : Bool), ProjPasses D₀ PK₀ E₀ (PR (.exch ℓ o))) :
    RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) E₀ :=
  rolesPass_of_odd P Lf hdiag scale frt hr₀ hrh₀ hW₀ (fun hg => pinch_hgen' P Lf hdiag scale frt hr₀ hrh₀ hW₀ hg)
    (rolesPassOdd_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS hL hswap hexch)

/-! ## The exchanges, from the passage of the extras of the palette -/

/-- The palette data of the lift and the reference residue. -/
def pinchPaletteData : Palette.PaletteData Lf where
  hdiag := hdiag
  scale := scale
  r₀ := r₀
  odd₀ := hr₀
  lt₀ := hrh₀
  live₀ := hW₀
  frt := frt

/-- The swap role is passed by the pinching. -/
theorem swap_key_pinch (ℓ ℓ' : LineLetter Lf.period) :
    ∀ b b' : CompiledLetter Lf.period, b = CompiledLetter.ofLine ℓ → b' = CompiledLetter.ofLine ℓ' →
      ProjPasses D₀ PK₀ E₀
        (X := .tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ b)
          (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ b') .empty))
        (Y := .tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ b')
          (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ b) .empty))
        (Matrix.of fun z x => physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ b' ⟨0, Lf.order_pos⟩ z.1 *
          (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ b ⟨0, Lf.order_pos⟩ z.2.1 * 1) *
          star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ b ⟨0, Lf.order_pos⟩ x.1 *
            (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ b' ⟨0, Lf.order_pos⟩ x.2.1 * 1))) := by
  rintro b b' rfl rfl
  have h := Palette.pinchPasses_swap (pinchPaletteData P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (fun _ : Unit => ([] : List (LineLetter Lf.period))) ℓ ℓ'
  refine projPasses_of_entries ((congrArg (ProjPasses D₀ PK₀ E₀) (Palette.lineExtraMat_swap
    (pinchPaletteData P Lf hdiag scale frt hr₀ hrh₀ hW₀) (fun _ : Unit => ([] : List (LineLetter Lf.period)))
    ℓ ℓ')).mp h) ?_
  rintro ⟨z₁, z₂, u⟩ ⟨x₁, x₂, v⟩
  rfl

/-- The exchange role is passed by the pinching. -/
theorem exch_key_pinch (ℓ : LineLetter Lf.period) (o : Bool) :
    ∀ a' b' : CompiledLetter Lf.period, a' = .odd o → b' = CompiledLetter.ofLine ℓ →
      ProjPasses D₀ PK₀ E₀
        (X := .tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ b')
          (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty))
        (Y := .tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a')
          (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ b') .empty))
        (Matrix.of fun z x => ∑ C, physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C z.1 *
          (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ b' ⟨0, Lf.order_pos⟩ z.2.1 * 1) *
          star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ b' ⟨0, Lf.order_pos⟩ x.1 *
            (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C x.2.1 * 1))) := by
  rintro a' b' rfl rfl
  have h := Palette.pinchPasses_exch (pinchPaletteData P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (fun _ : Unit => ([] : List (LineLetter Lf.period))) ℓ o
  refine projPasses_of_entries ((congrArg (ProjPasses D₀ PK₀ E₀) (Palette.lineExtraMat_exch
    (pinchPaletteData P Lf hdiag scale frt hr₀ hrh₀ hW₀) (fun _ : Unit => ([] : List (LineLetter Lf.period)))
    ℓ o)).mp h) ?_
  rintro ⟨z₁, z₂, u⟩ ⟨x₁, x₂, v⟩
  show ∑ C, physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C z₁ *
        ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state z₂ * 1) *
        star ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x₁ *
          (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C x₂ * 1)) =
      (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state z₂ *
        star ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x₁) *
        ∑ C, Palette.iota (pinchPaletteData P Lf hdiag scale frt hr₀ hrh₀ hW₀) (some (CompiledLetter.odd o)) z₁ C *
          star (Palette.iota (pinchPaletteData P Lf hdiag scale frt hr₀ hrh₀ hW₀) (some (CompiledLetter.odd o)) x₂ C)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [star_mul', star_mul', star_one]
  cases o
  · show oddDualIso D₀ (refPhi Lf (r₀ := r₀)) z₁ C * _ * (_ * (star (oddDualIso D₀ (refPhi Lf (r₀ := r₀)) x₂ C) * 1)) =
      _ * (oddDualIso D₀ (refPhi Lf (r₀ := r₀)) z₁ C * star (oddDualIso D₀ (refPhi Lf (r₀ := r₀)) x₂ C))
    ring
  · show oddIso D₀ (refPhi Lf (r₀ := r₀)) z₁ C * _ * (_ * (star (oddIso D₀ (refPhi Lf (r₀ := r₀)) x₂ C) * 1)) =
      _ * (oddIso D₀ (refPhi Lf (r₀ := r₀)) z₁ C * star (oddIso D₀ (refPhi Lf (r₀ := r₀)) x₂ C))
    ring

/-- **The aggregate probe passes the exchange of two lines** (Lemma 17.9, from `pinchPasses_swap`). -/
theorem projPasses_swap_pinch (ℓ ℓ' : LineLetter Lf.period) : ProjPasses D₀ PK₀ E₀ (PR (.swap ℓ ℓ')) :=
  (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_swap P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ℓ')).mpr
    (swap_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ℓ' _ _ ((compiledLetterIdx _).symm_apply_apply _)
      ((compiledLetterIdx _).symm_apply_apply _))

/-- **The aggregate probe passes the exchange of a line past an odd strand** (Lemma 17.9,
from `pinchPasses_exch`). -/
theorem projPasses_exch_pinch (ℓ : LineLetter Lf.period) (o : Bool) : ProjPasses D₀ PK₀ E₀ (PR (.exch ℓ o)) :=
  (congrArg (ProjPasses D₀ PK₀ E₀) (physRole_exch P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ o)).mpr
    (exch_key_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ o _ _ ((compiledLetterIdx _).symm_apply_apply _)
      ((compiledLetterIdx _).symm_apply_apply _))

/-- **The roles of correct parity other than the blocks are passed by the aggregate probe**, given the
split tilde on `X` and the left action tilde on `Xᵛ` at the probe. -/
theorem rolesPass_pinch_of_tildes (hS : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀))
    (hL : LeftActTildePinchPasses P Lf hdiag frt (r₀ := r₀)) :
    RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) E₀ :=
  rolesPass_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀ hS hL
    (projPasses_swap_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (projPasses_exch_pinch P Lf hdiag scale frt hr₀ hrh₀ hW₀)

end SymPlGH.Evaluation.Ordinary.TypedRecord
