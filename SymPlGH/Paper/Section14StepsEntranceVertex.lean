module

public import SymPlGH.Paper.Section14StepsEntranceRealisable
public import SymPlGH.Problem.Marked.MarkedInputCopy
public import SymPlGH.Paper.Section14StepsSquareRangeWire
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vertex of a colour with charged legs (Section 14.4, Lemma 14.19)

A realisable map whose inputs are legs of one side, with currents of zero sum, is closed at one inner
vertex of that colour: the inputs are identified and their common colour is summed
(`currentCodeMapBank_copyInputs`). Applied to juxtaposed maps of single legs this is the vertex with
those legs.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsEntranceBoxes

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

theorem openingWord' {n : ℕ} {V : Type} (w : Fin n → V) :
    w ∘ Fin.cast (Nat.zero_add n) = operatorContour Fin.elim0 w := by
  funext i
  refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
  rw [operatorContour, Fin.append_right]
  exact congrArg w (Fin.ext (Nat.zero_add _))

/-- **Closing the inputs at one vertex**: a realisable map whose inputs are legs of one side with currents
of zero sum gives the realisable vector `M w`, `w(z) = ∑_x conj A(x, …, x; z)`, from the empty string. -/
theorem currentCodeMapBank_copyInputs {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin (b + 1) → Bool}
    {v : Fin a → Bool} {p : Fin (b + 1) → R.PortCurrent} {q : Fin a → R.PortCurrent}
    {A : Matrix (Fin (b + 1) → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin a → Fin l ⊕ Fin r) J ℂ} {M : Matrix J I ℂ}
    (side : Bool) (oneShore : ∀ i, u i = side) (neutral : R.CurrentNeutral side (∑ i, p i))
    (h : M ∈ R.currentCodeMapBank u v p q A B) :
    (M * Matrix.of fun z (_ : Unit) => ∑ x : Fin l ⊕ Fin r, star (A (fun _ => x) z)) ∈
      R.currentCodeMapBank Fin.elim0 v Fin.elim0 q emptyPacketChart B := by
  obtain ⟨G, s, hs, tab⟩ := h
  let H := G.copyInputs side oneShore neutral
  let G' : MarkedRectangularOperator R Fin.elim0 v Fin.elim0 q :=
    { gadget := openingWord' v ▸ H.castMarkedBoundary (Nat.zero_add a)
      entry := fun i => i.elim0
      exit := fun i => by
        rw [ResidueBoundaryGadget.castMarkedWord_current, ResidueBoundaryGadget.castMarkedBoundary_current,
          G.copyInputs_current]
        have e : Fin.cast (Nat.zero_add a) (Fin.natAdd 0 i) = i := Fin.ext (Nat.zero_add _)
        rw [e]
        exact G.exit i }
  refine ⟨G', s, hs, ?_⟩
  ext y o
  have t1 : G'.table y o = H.tensor y := by
    change (openingWord' v ▸ H.castMarkedBoundary (Nat.zero_add a) :
      ResidueBoundaryGadget R (operatorContour Fin.elim0 v)).tensor (operatorContour o y) = _
    rw [ResidueBoundaryGadget.castMarkedWord_tensor, ResidueBoundaryGadget.castMarkedBoundary_tensor,
      show o = Fin.elim0 from Subsingleton.elim _ _, ← openingWord' y]
    apply congrArg H.tensor
    funext i
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [Matrix.map_apply, t1, G.copyInputs_tensor, map_sum]
  have t2 : ∀ x : Fin l ⊕ Fin r, P.field.complexEmbedding (G.table y (fun _ => x)) =
      (P.field.complexEmbedding s • (B * M * Aᴴ)) y (fun _ => x) := fun x => by
    rw [← tab]; rfl
  simp only [t2, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  simp only [Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, emptyPacketChart, star_one, mul_one,
    Fintype.sum_unique, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

section Legs

open SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange SymPlGH.CopyPartition
  SymPlGH.TwoSorted.FieldReaderCycle

set_option quotPrecheck false

variable {q : ℕ} {Pq : Presentation q q} {Rq : ResiduePalette Pq} (D : FramedProductData Pq Rq)
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] (positive : 0 < q)
  (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
    D.presentation.field.complexEmbedding)
  (Q : SquareClasses (blockMatrix D) Cl)

local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Cur" => D.residuePalette.PortCurrent

/-- `e_y ↦ (e^{(-1)}_J)^*(e_y)`: the compression to `𝕎` of a right colour leg at the current `-2`. -/
theorem bank_toSquare :
    Q.eWᴴ ∈ D.residuePalette.currentCodeMapBank site[true] (squareWire D positive lc Q).word
      (fun _ => -(2 : Cur)) (squareWire D positive lc Q).cur Hr (squareWire D positive lc Q).chart := by
  show Q.eWᴴ ∈ D.residuePalette.currentCodeMapBank site[true] site[true] (fun _ => -(2 : Cur))
    (fun _ => -(2 : Cur)) Hr (Hr * Q.eW)
  obtain ⟨G, s, hs, tab⟩ := projW_bank D positive lc Q
  refine ⟨G, s, hs, ?_⟩
  rw [tab]
  simp only [Matrix.mul_assoc]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `e_x ↦ (e^{(-1)})^*(C^{∘2})^* e_x`: a left colour leg at the current `2` mapped into `𝕎`. -/
theorem bank_leftToSquare :
    Q.eWᴴ * (SymPlGH.Paper.StepsRuns.pw (blockMatrix D) 2)ᴴ ∈ D.residuePalette.currentCodeMapBank site[false]
      (squareWire D positive lc Q).word (fun _ => (2 : Cur)) (squareWire D positive lc Q).cur
      (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)))
      (squareWire D positive lc Q).chart := by
  have adj := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible (sq_bank D)
  exact D.residuePalette.currentCodeMapBank_series (by convert physicalPinChart_isometry _) adj
    (bank_toSquare D positive lc Q)

end Legs

section Generic

open SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsFiveWire

variable {D : FramedProductData P R} {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- The leg of a class wire: a map `M` of a leg into `𝕎` juxtaposed with a realisable vector `c β` of `𝕹`. -/
theorem bank_classLeg {sd : Bool} {c₀ : D.residuePalette.PortCurrent} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
    (FW : ChargedWire D Y) (FN : ChargedWire D X) {M : Matrix Y I ℂ}
    (hM : M ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) FW.word (fun _ => c₀) FW.cur H FW.chart)
    {β : X → ℂ} {c : ℂ}
    (hβ : (Matrix.of fun μ (_ : Unit) => c * β μ) ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      FN.word Fin.elim0 FN.cur emptyPacketChart FN.chart) :
    (Matrix.of fun (p : Y × X) (y : I) => M p.1 y * (c * β p.2)) ∈
      D.residuePalette.currentCodeMapBank (fun _ => sd) (prodC FW FN).word (fun _ => c₀) (prodC FW FN).cur H
        (prodC FW FN).chart := by
  have h := D.residuePalette.currentCodeMapBank_parallel hM hβ
  have h2 := D.residuePalette.currentCodeMapBank_recastCuts h rfl rfl
    (u' := fun _ => sd) (v' := (prodC FW FN).word) (p' := fun _ => c₀) (q' := (prodC FW FN).cur)
    (funext fun i => by fin_cases i; rfl) rfl (funext fun i => by fin_cases i; rfl) rfl
    (Equiv.prodPUnit I).symm (Equiv.refl _) (A' := H) (B' := (prodC FW FN).chart)
    (by
      ext pins y
      have e : pins ∘ Fin.cast (show 1 = 1 + 0 from rfl).symm = Fin.append pins Fin.elim0 := by
        funext i; fin_cases i; rfl
      simp only [Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply]
      rw [e, oPC_entry]
      simp [emptyPacketChart])
    (by ext; rfl)
  convert h2 using 1
  ext p y
  simp [kroneckerMap_apply]

/-- A wire maps to its double dual. -/
theorem realisableC_toDualDual (F : ChargedWire D X) : RealisableC F F.dual.dual 1 := by
  have h := D.residuePalette.currentCodeMapBank_recastCuts F.unit rfl rfl (u' := F.word)
    (v' := F.dual.dual.word) (p' := F.cur) (q' := F.dual.dual.cur) rfl (by rw [dualDual_word]; rfl)
    rfl (by rw [dualDual_cur]; rfl) (Equiv.refl X) (Equiv.refl X) (A' := F.chart) (B' := F.dual.dual.chart)
    (by ext; rfl) (by
      change F.chart.submatrix _ _ = reverseDualProbeChart (reverseDualProbeChart F.chart)
      rw [reverseDualProbeChart_reverseDualProbeChart]
      rfl)
  show (1 : Matrix X X ℂ) ∈ _
  convert h using 1
  ext a b
  simp [Matrix.one_apply]

/-- **The dual leg**: a map of a real one-leg chart into a wire gives its conjugate into the dual wire, at the
opposite current. -/
theorem bank_dualLeg {side : Bool} {colour : Fin r ↪ Fin l ⊕ Fin r}
    (lc : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    {sd : Bool} {c₀ : D.residuePalette.PortCurrent} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
    (real : ∀ p i, star (H p i) = H p i) (G : ChargedWire D Y) {B : Matrix Y I ℂ}
    (hB : B ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) G.word (fun _ => c₀) G.cur H G.chart) :
    B.map star ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) G.dual.word (fun _ => -c₀) G.dual.cur H
      G.dual.chart := by
  have h1 := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible (ResiduePalette.currentCodeMapBank_dualTranspose D.residuePalette hB)
  have h2 := D.residuePalette.currentCodeMapBank_recastCuts h1 rfl rfl (u' := fun _ => sd) (v' := G.dual.word)
    (p' := fun _ => -c₀) (q' := G.dual.cur) rfl rfl rfl rfl (Equiv.refl I) (Equiv.refl Y) (A' := H)
    (B' := G.dual.chart) (by rw [reverseDualProbeChart_oneSite H real]; rfl) (by ext; rfl)
  convert h2 using 1
  ext a b
  simp [conjTranspose_apply]

/-- A map into a wire is a map into its double dual. -/
theorem bank_toDualDual {sd : Bool} {c₀ : D.residuePalette.PortCurrent} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
    (G : ChargedWire D Y) {B : Matrix Y I ℂ}
    (hB : B ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) G.word (fun _ => c₀) G.cur H G.chart) :
    B ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) G.dual.dual.word (fun _ => c₀) G.dual.dual.cur H
      G.dual.dual.chart := by
  have h := D.residuePalette.currentCodeMapBank_series (by convert G.iso) hB (realisableC_toDualDual G)
  rw [Matrix.one_mul] at h
  exact h

/-- The currents of a fan with legs `2`, `-2` and `m + 1` legs `-2` vanish in the shore of the legs when its
order divides `2 (m + 1)`. -/
theorem neutral_fan (sd : Bool) (m : ℕ)
    (hdiv : (if sd then D.residuePalette.rightOrder else D.residuePalette.leftOrder) ∣ 2 * (m + 1)) :
    D.residuePalette.CurrentNeutral sd (2 + -2 + (m + 1) • -(2 : D.residuePalette.PortCurrent)) := by
  have e : (2 : D.residuePalette.PortCurrent) + -2 + (m + 1) • -(2 : D.residuePalette.PortCurrent) =
      -(((2 * (m + 1) : ℕ)) : D.residuePalette.PortCurrent) := by
    push_cast
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  cases sd
  · simp only [Bool.false_eq_true, ite_false] at hdiv
    simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ite_false, Prod.fst_neg, Prod.fst_natCast,
      neg_eq_zero, ZMod.natCast_eq_zero_iff]
    exact hdiv
  · simp only [ite_true] at hdiv
    simp only [ResiduePalette.CurrentNeutral, ite_true, Prod.snd_neg, Prod.snd_natCast, neg_eq_zero,
      ZMod.natCast_eq_zero_iff]
    exact hdiv

theorem neutral_fan' (sd : Bool) (m : ℕ)
    (hdiv : (if sd then D.residuePalette.rightOrder else D.residuePalette.leftOrder) ∣ 2 * (m + 1)) :
    D.residuePalette.CurrentNeutral sd (-(-2) + -2 + (m + 1) • -(2 : D.residuePalette.PortCurrent)) := by
  rw [neg_neg]
  exact neutral_fan sd m hdiv

/-- The currents of `m + 1` legs at `-x` and `m + 1` legs at `x` vanish. -/
theorem neutral_balanced (sd : Bool) (m : ℕ) (x : D.residuePalette.PortCurrent) :
    D.residuePalette.CurrentNeutral sd ((m + 1) • (-x) + (m + 1) • x) := by
  rw [← smul_add, neg_add_cancel, smul_zero]
  cases sd <;> simp [ResiduePalette.CurrentNeutral]

theorem neutral_balanced' (sd : Bool) (m : ℕ) (x : D.residuePalette.PortCurrent) :
    D.residuePalette.CurrentNeutral sd ((m + 1) • x + (m + 1) • (-x)) := by
  rw [add_comm]
  exact neutral_balanced sd m x

end Generic

section Pointwise

open SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSquareRange.SquareClasses SymPlGH.Paper.StepsRuns

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl) {N : SymPlGH.Paper.StepsWireSystem.WireType ι}

theorem eW_adj_apply (J : Cl) (y : ι) : Q.eWᴴ J y = if Q.clR y = J then Q.st⁻¹ * Q.β y else 0 := by
  simp only [conjTranspose_apply, SquareClasses.eW, Matrix.of_apply]
  split_ifs <;> simp [Q.star_st]

/-- The right leg: `(e^{(-1)})^*(e_y) ⊗ c β_L = c t^{-1/2} β_y (e^{(-1)}_{ȷy} ⊗ β_L)`. -/
theorem legR_b (βL : N.X → ℂ) (c : ℂ) (μ : Cl × N.X) (y : ι) :
    Q.eWᴴ μ.1 y * (c * βL μ.2) = (c * Q.st⁻¹) * Q.β y * frameR Q βL (Q.clR y) μ := by
  rw [eW_adj_apply]
  change _ = _ * ((Pi.single (Q.clR y) 1 : Cl → ℂ) μ.1 * βL μ.2)
  by_cases h : Q.clR y = μ.1
  · rw [if_pos h, h, Pi.single_eq_same]; ring
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]; ring

theorem legR_a (βL : N.X → ℂ) (c : ℂ) (ξ : Cl × N.X) (y : ι) :
    star (Q.eWᴴ ξ.1 y * (c * βL ξ.2)) = (star c * Q.st⁻¹) * star (Q.β y) * coframeR Q βL (Q.clR y) ξ := by
  rw [legR_b]
  change _ = _ * star (frameR Q βL (Q.clR y) ξ)
  simp only [star_mul', star_inv₀, Q.star_st]

theorem eW_pw_apply [Nonempty ι] (J : Cl) (x : ι) :
    (Q.eWᴴ * (pw C 2)ᴴ) J x = sn (ι := ι) * Q.pv x J := by
  have hS : Q.Sᴴ = (sn (ι := ι) * Q.st)⁻¹ • (pw C 2)ᴴ := by
    rw [SquareClasses.S, conjTranspose_smul, star_inv₀, star_mul', star_sn, Q.star_st]
  have hn := sn_ne_zero' (ι := ι)
  have ht := Q.st_ne_zero
  simp only [SquareClasses.pv, hS, Matrix.mul_smul, Pi.smul_apply, smul_eq_mul, mulVec_single_one,
    col_apply, Matrix.smul_apply]
  field_simp

/-- The left leg: `(e^{(-1)})^*(C^{∘2})^* e_x ⊗ c β_R = √n c conj α_x (p_{ιx} ⊗ β_R)`. -/
theorem legL_a [Nonempty ι] (βR : N.X → ℂ) (c : ℂ) (ξ : Cl × N.X) (x : ι) :
    (Q.eWᴴ * (pw C 2)ᴴ) ξ.1 x * (c * βR ξ.2) = (sn (ι := ι) * c) * star (Q.α x) * frameL Q βR (Q.clL x) ξ := by
  rw [eW_pw_apply, Q.pframe_eq x]
  change _ = _ * (Q.pI (Q.clL x) ξ.1 * βR ξ.2)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem legL_b [Nonempty ι] (βR : N.X → ℂ) (c : ℂ) (μ : Cl × N.X) (x : ι) :
    star ((Q.eWᴴ * (pw C 2)ᴴ) μ.1 x * (c * βR μ.2)) =
      (sn (ι := ι) * star c) * Q.α x * coframeL Q βR (Q.clL x) μ := by
  rw [legL_a]
  change _ = _ * star (frameL Q βR (Q.clL x) μ)
  simp only [star_mul', star_sn, star_star]

/-- The leg into `𝕎^∨` of the string of a right weight: `conj (e^{(-1)}_J)^*(e_y) = t^{-1/2} conj β_y [ȷy = J]`. -/
theorem chainLegR (J : Cl) (y : ι) :
    star (Q.eWᴴ J y) = Q.st⁻¹ * star (Q.β y) * (Pi.single (Q.clR y) 1 : Cl → ℂ) J := by
  rw [eW_adj_apply]
  by_cases h : Q.clR y = J
  · rw [if_pos h, h, Pi.single_eq_same]; simp [Q.star_st]
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]; simp

/-- The leg into `𝕎` of the string of a left weight: `(e^{(-1)}_J)^*(C^{∘2})^* e_x = √n conj α_x p_{ιx}(J)`. -/
theorem chainLegL [Nonempty ι] (J : Cl) (x : ι) :
    (Q.eWᴴ * (pw C 2)ᴴ) J x = sn (ι := ι) * star (Q.α x) * Q.pI (Q.clL x) J := by
  rw [eW_pw_apply, Q.pframe_eq x, Pi.smul_apply, smul_eq_mul]
  ring

end Pointwise

end SymPlGH.Paper.StepsEntranceBoxes
