module

public import SymPlGH.Paper.Section14StepsSquareClassLeft
public import SymPlGH.Paper.Section14StepsChargedFramed
public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Paper.Section14StepsSquareClassRightMatrices
public import SymPlGH.Paper.Section15StepsListBanksRange
public import SymPlGH.Core.FinAppendZero

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the right colour through the wire of the square classes (Lemma 14.25(iii))

* `bank_merge`: two realisable maps of a colour leg at the currents `c` and `c'`, joined at their outputs, give the
  realisable map with the entries `A(y, y₁) B(y, y₂)`, at the current `c + c'` (the vertex with three legs).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareClassWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "Cur" => D.residuePalette.PortCurrent

theorem pin_mul {X : Type} [DecidableEq X] (f : X ↪ Fin q ⊕ Fin q) (y : Fin 1 → Fin q ⊕ Fin q) (w w' : X) :
    physicalPinChart (singleHostNumbering f) y w * physicalPinChart (singleHostNumbering f) y w' =
      if w = w' then physicalPinChart (singleHostNumbering f) y w else 0 := by
  simp only [physicalPinChart, Matrix.of_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2 <;> try simp
    exact h ((singleHostNumbering f).injective (h1.symm.trans h2))

/-- **Two realisable maps of a colour leg joined at their outputs** (the vertex with three legs): the entries
`A(y, y₁) B(y, y₂)`, at the sum of the currents. -/
theorem bank_merge {side : Bool} {X : Type} [Fintype X] [DecidableEq X] (f : X ↪ Fin q ⊕ Fin q)
    {cL cR : Cur} {A B : Matrix X X ℂ}
    (hA : A ∈ D.residuePalette.currentCodeMapBank site[side] site[side] (fun _ => cL) (fun _ => cL)
      (physicalPinChart (singleHostNumbering f)) (physicalPinChart (singleHostNumbering f)))
    (hB : B ∈ D.residuePalette.currentCodeMapBank site[side] site[side] (fun _ => cR) (fun _ => cR)
      (physicalPinChart (singleHostNumbering f)) (physicalPinChart (singleHostNumbering f))) :
    (Matrix.of fun (y : X) (p : X × X) => A y p.1 * B y p.2) ∈ D.residuePalette.currentCodeMapBank
      (Fin.append site[side] site[side]) site[side] (Fin.append (fun _ => cL) (fun _ => cR)) (fun _ => cL + cR)
      (orderedProductChart (physicalPinChart (singleHostNumbering f)) (physicalPinChart (singleHostNumbering f)))
      (physicalPinChart (singleHostNumbering f)) := by
  obtain ⟨G, s, hs, tA⟩ := hA
  obtain ⟨H, t, ht, tB⟩ := hB
  refine ⟨G.mergeMarkedOutputs H, s * t, mul_ne_zero hs ht, ?_⟩
  ext y p
  have hp : p = Fin.append (fun i => p (Fin.castAdd 1 i)) (fun i => p (Fin.natAdd 1 i)) :=
    (Fin.append_castAdd_natAdd (f := p)).symm
  rw [hp, Matrix.map_apply, table_mergeMarkedOutputs, map_mul]
  have eA := congrFun (congrFun tA y) (fun i => p (Fin.castAdd 1 i))
  have eB := congrFun (congrFun tB y) (fun i => p (Fin.natAdd 1 i))
  simp only [Matrix.map_apply] at eA eB
  rw [eA, eB]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, oPC_entry,
    Fintype.sum_prod_type, star_mul', map_mul]
  by_cases hy : ∃ w0, y = singleHostNumbering f w0
  · obtain ⟨w0, rfl⟩ := hy
    have e : ∀ w, physicalPinChart (singleHostNumbering f) (singleHostNumbering f w0) w = if w = w0 then 1 else 0 :=
      fun w => by
        simp only [physicalPinChart, Matrix.of_apply]
        by_cases h : w = w0
        · subst h; simp
        · rw [if_neg h, if_neg]; exact fun h' => h ((singleHostNumbering f).injective h'.symm)
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => by ring
  · push_neg at hy
    have e : ∀ w, physicalPinChart (singleHostNumbering f) y w = 0 := fun w => by
      simp only [physicalPinChart, Matrix.of_apply]; rw [if_neg (hy w)]
    simp [e]

/-- **Recharting a realisable map at currents** through isometries of the charts. -/
theorem cbank_rechart {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Cur} {p' : Fin b → Cur} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {T : Matrix J I ℂ}
    (h : T ∈ D.residuePalette.currentCodeMapBank u v p p' A B)
    (E : Matrix I I' ℂ) (F : Matrix J J' ℂ) {M : Matrix J' I' ℂ} (eq : F * M * Eᴴ = T) :
    M ∈ D.residuePalette.currentCodeMapBank u v p p' (A * E) (B * F) := by
  obtain ⟨G, s, hs, tab⟩ := h
  refine ⟨G, s, hs, ?_⟩
  rw [tab, ← eq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem Hr_real (p : Fin 1 → Fin q ⊕ Fin q) (i : Fin q) : star (Hr p i) = Hr p i := by
  simp only [physicalPinChart, Matrix.of_apply]; split_ifs <;> simp

theorem rdpc_Hr : reverseDualProbeChart Hr = Hr := reverseDualProbeChart_oneSite _ (Hr_real)

theorem rdpc_Hr_mul {X : Type} [Fintype X] (E : Matrix (Fin q) X ℂ) :
    reverseDualProbeChart (Hr * E) = Hr * E.map star := by
  ext p i
  change star ((Hr * E) (p ∘ Fin.rev) i) = _
  have same : p ∘ Fin.rev = p := by funext k; fin_cases k; rfl
  rw [same]
  simp only [Matrix.mul_apply, star_sum, star_mul', Hr_real, Matrix.map_apply]

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- `t^{-1/2} θ^*`: the vertex with three legs compressed to `𝔻`, `𝕎` and `𝕎^∨` (`θ`, `e_J ↦ θ_J`, is the copying
matrix). -/
def Mtheta (Q : SquareClasses (blockMatrix D) Cl) : Matrix Cl (Cl × Cl) ℂ :=
  Matrix.of fun J p => if p.1 = J ∧ p.2 = J then Q.st⁻¹ else 0

theorem sum_ite_mul' (c : Cl) (f : ℂ) (g : Cl → ℂ) : ∑ x, (if c = x then f else 0) * g x = f * g c := by
  simp [ite_mul, Finset.sum_ite_eq]

/-- The physical entries of the vertex with three legs: `P(y, y₁) P(y₂, y)`, `P` the projection onto `𝕎`. -/
theorem theta_chart (Q : SquareClasses (blockMatrix D) Cl) :
    Q.eD * Mtheta D Q * (Q.eW ⊗ₖ Q.eW.map star)ᴴ =
      Matrix.of fun (y : Fin q) (p : Fin q × Fin q) => (Q.eW * Q.eWᴴ) y p.1 * (Q.eW * Q.eWᴴ)ᵀ y p.2 := by
  ext y ⟨y1, y2⟩
  have st_real : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]
  simp only [Matrix.mul_apply, Mtheta, conjTranspose_apply, Matrix.kronecker_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type, SquareClasses.eW, SquareClasses.eD]
  simp only [sum_ite_mul', ite_and, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have b1 := Q.β_unit y
  have stne := Q.st_ne_zero
  by_cases h1 : Q.clR y1 = Q.clR y <;> by_cases h2 : Q.clR y2 = Q.clR y <;>
    simp only [eq_comm (a := Q.clR y), h1, h2, if_true, if_false, star_zero, mul_zero, zero_mul, star_mul', star_star,
      star_inv₀, st_real] <;> first | done | (field_simp; linear_combination (-(Q.β y1 * star (Q.β y2))) * b1)

/-- **`t^{-1/2} θ^*` is realisable**: the vertex with three legs, `P(y, y₁) P(y₂, y)` (`bank_merge` of the projection
onto `𝕎` at the current `-2` and its transpose at the current `2`), read in the charts of `𝕎 ⊗ 𝕎^∨` and `𝔻`. -/
theorem Mtheta_bank (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (Q : SquareClasses (blockMatrix D) Cl) :
    Mtheta D Q ∈ D.residuePalette.currentCodeMapBank (Fin.append site[true] site[true]) site[true]
      (Fin.append (fun _ => -(2 : Cur)) (fun _ => (2 : Cur))) (fun _ => -(2 : Cur) + 2)
      (orderedProductChart (Hr * Q.eW) (Hr * Q.eW.map star)) (Hr * Q.eD) := by
  have hA := projW_bank D positive lc Q
  have hB := ResiduePalette.currentCodeMapBank_dualTranspose D.residuePalette hA
  rw [rdpc_Hr] at hB
  simp only [neg_neg] at hB
  have hB' : (Q.eW * Q.eWᴴ)ᵀ ∈ D.residuePalette.currentCodeMapBank site[true] site[true] (fun _ => (2 : Cur))
      (fun _ => (2 : Cur)) Hr Hr := hB
  have merged := bank_merge D (rightCarryColour q q) hA hB'
  have r := cbank_rechart D merged (Q.eW ⊗ₖ Q.eW.map star) Q.eD (M := Mtheta D Q) (theta_chart D Q)
  rw [orderedProductChart_mul_kronecker] at r
  exact r

variable {period : ℕ} (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

/-- The wire of the square classes as a charged wire (currents `0`). -/
abbrev classWireC : ChargedWire D Cl := (classWire D wide leftDivides rightDivides positive torsion had Q).toCharged

/-- **`t^{-1/2} θ^*` is a realisable map from the matrices of `𝕎` to the wire of the square classes.** -/
theorem Mtheta_realisable
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    RealisableC (squareWire D positive lctrl Q).matrices (classWireC D wide leftDivides rightDivides positive torsion had Q)
      (Mtheta D Q) := by
  have h := Mtheta_bank D positive lctrl Q
  simp only [neg_add_cancel] at h
  show Mtheta D Q ∈ D.residuePalette.currentCodeMapBank (Fin.append site[true] (site[true] ∘ Fin.rev)) site[true]
    (Fin.append (fun _ => -(2 : Cur)) (fun i : Fin 1 => -(fun _ : Fin 1 => -(2 : Cur)) i.rev)) 0
    (orderedProductChart (Hr * Q.eW) (reverseDualProbeChart (Hr * Q.eW))) (Hr * Q.eD)
  rw [rdpc_Hr_mul]
  convert h using 2 <;> (funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp)

/-- **The passage `R^𝔻 = θ^* R̂ θ`** of the right colour through the wire of the square classes, as a matrix from
`ℂ^{right} ⊗ 𝔻` to `𝔻 ⊗ ℂ^{right}`: `t (t^{-1/2} θ^* ⊗ 1) R̂ (1 ⊗ t^{-1/2} θ)`. -/
def RDmat (Q : SquareClasses (blockMatrix D) Cl) : Matrix (Cl × Fin q) (Fin q × Cl) ℂ :=
  (Q.t : ℂ) • ((Mtheta D Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * inducedPass (Q.Rsq 1) *
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Mtheta D Q)ᴴ))

theorem RDmat_block (Q : SquareClasses (blockMatrix D) Cl) (yh y : Fin q) :
    passageBlock (RDmat D Q) yh y = SymPlGH.Paper.StepsSquareClassRight.RD (Q.Rsq 1) yh y := by
  ext J' J
  have st_real : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]
  have st2 : (Q.t : ℂ) * (Q.st⁻¹ * Q.st⁻¹) = 1 := by
    rw [← mul_inv, ← pow_two, Q.st_sq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Q.t_pos.ne')]
  simp [passageBlock, RDmat, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Mtheta,
    Fintype.sum_prod_type, inducedPass, SymPlGH.Paper.StepsSquareClassRight.RD,
    SymPlGH.Evaluation.Frames.copyMatrix, apply_ite star, st_real, ite_and]
  linear_combination (induced (Q.Rsq 1) yh y (J', J') (J, J)) * st2

include wide leftDivides rightDivides in
/-- **`R^𝔻` is a realisable passage** of the right colour wire through the wire of the square classes. -/
theorem RDmat_realisable
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb) :
    RealisablePassageC (controlCWire D rctrl) (classWireC D wide leftDivides rightDivides positive torsion had Q)
      (RDmat D Q) := by
  have periodPositive : 0 < period := by omega
  have : CharZero D.presentation.field.K := charZeroK D
  obtain ⟨sw, sc, sh⟩ := controlCWire_self D rctrl
  have hR := passR_realisable D positive periodPositive leftDivides rightDivides torsion had lctrl rctrl Q 1
  have eR : passageBlock (passR D periodPositive Q 1) = Q.Rsq 1 :=
    funext fun yh => funext fun y => passR_block D positive periodPositive torsion Q 1 yh y
  have hRh := realisablePassageC_induced sw sc sh hR
  rw [eR] at hRh
  have hM := Mtheta_realisable D wide leftDivides rightDivides positive torsion had Q lctrl
  have hMa := D.residuePalette.currentCodeMapBank_adjoint lctrl.mirror lctrl.edge lctrl.left lctrl.right
    lctrl.conjugate lctrl.compatible hM
  have pIn := D.residuePalette.currentCodeMapBank_parallel (controlCWire D rctrl).unit hMa
  have pOut := D.residuePalette.currentCodeMapBank_parallel hM (controlCWire D rctrl).unit
  have s1 := D.residuePalette.currentCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (controlCWire D rctrl).iso (squareWire D positive lctrl Q).matrices.iso) _)
    pIn hRh
  have s2 := D.residuePalette.currentCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (squareWire D positive lctrl Q).matrices.iso (controlCWire D rctrl).iso) _)
    s1 pOut
  have tne : (Q.t : D.presentation.field.K) ≠ 0 := Nat.cast_ne_zero.mpr Q.t_pos.ne'
  have s3 := ResiduePalette.currentCodeMapBank_fieldSmul (R := D.residuePalette) s2 tne
  rw [map_natCast] at s3
  unfold RealisablePassageC
  rw [RDmat, Matrix.mul_assoc]
  convert s3 using 2

theorem Mtheta_eq (Q : SquareClasses (blockMatrix D) Cl) :
    (Mtheta D Q)ᴴ * Mtheta D Q = ((Q.t : ℂ)⁻¹) • SymPlGH.Paper.StepsSquareClassRight.Ptheta (Cl := Cl) := by
  have st_real : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]
  have st2 : Q.st⁻¹ * Q.st⁻¹ = (Q.t : ℂ)⁻¹ := by rw [← mul_inv, ← pow_two, Q.st_sq]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Mtheta, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    SymPlGH.Paper.StepsSquareClassRight.Ptheta, SymPlGH.Evaluation.Frames.copyMatrix, apply_ite star, star_zero,
    star_inv₀, st_real, star_one]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> by_cases h3 : a = c <;> simp_all [ite_and, ← st2]

include wide leftDivides rightDivides torsion had in
/-- **The finite-type input of Lemma 13.3** for `R̂` and `θ θ^*`: at finite type at the boundary of the
matrices of `𝕎`, in and out, the powers of the transported projection lie on finitely many lines. -/
theorem transported_finite
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (squareWire D positive lctrl Q).matrices.word (squareWire D positive lctrl Q).matrices.word)).Finite) :
    SymPlGH.Evaluation.Frames.FinitePowerRays (SymPlGH.Evaluation.Frames.transportedProjection (inducedPass (Q.Rsq 1))
      (SymPlGH.Paper.StepsSquareClassRight.Ptheta (Cl := Cl))) := by
  have periodPositive : 0 < period := by omega
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : CharZero D.presentation.field.K := charZeroK D
  obtain ⟨sw, sc, sh⟩ := controlCWire_self D rctrl
  have hR := passR_realisable D positive periodPositive leftDivides rightDivides torsion had lctrl rctrl Q 1
  have eR : passageBlock (passR D periodPositive Q 1) = Q.Rsq 1 :=
    funext fun yh => funext fun y => passR_block D positive periodPositive torsion Q 1 yh y
  have hRh := realisablePassageC_induced sw sc sh hR
  rw [eR] at hRh
  have hM := Mtheta_realisable D wide leftDivides rightDivides positive torsion had Q lctrl
  have hMa := D.residuePalette.currentCodeMapBank_adjoint lctrl.mirror lctrl.edge lctrl.left lctrl.right
    lctrl.conjugate lctrl.compatible hM
  have s1 := D.residuePalette.currentCodeMapBank_series
    (cIso (classWireC D wide leftDivides rightDivides positive torsion had Q).iso _) hM hMa
  rw [Mtheta_eq] at s1
  have tne : (Q.t : D.presentation.field.K) ≠ 0 := Nat.cast_ne_zero.mpr Q.t_pos.ne'
  have s2 := ResiduePalette.currentCodeMapBank_fieldSmul (R := D.residuePalette) s1 tne
  rw [map_natCast, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Q.t_pos.ne'), one_smul] at s2
  let Mi : BankAdjointData D.residuePalette := ⟨lctrl.mirror, lctrl.edge, lctrl.left, lctrl.right, lctrl.conjugate,
    lctrl.compatible⟩
  exact SymPlGH.Paper.Section15Steps.finitePowerRays_transportedProjection_of_passage Mi
    (controlCWire D rctrl).iso (squareWire D positive lctrl Q).matrices.iso (squareWire D positive lctrl Q).matrices.iso
    finite hRh (controlCWire D rctrl).unit s2

theorem mulVec_single_apply' {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (i j : X) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem idem_of_prod {ι : Type} [Fintype ι] {L : ι → ι → Matrix Cl Cl ℂ}
    (hprod : ∀ yh y (ψ χ : Cl → ℂ), L yh y *ᵥ (ψ * χ) = ∑ y', (L y' y *ᵥ ψ) * (L yh y' *ᵥ χ))
    (y yh : ι) (J J' : Cl) : ∑ w, L w y J J' * L yh w J J' = L yh y J J' := by
  have := congrFun (hprod yh y (Pi.single J' 1) (Pi.single J' 1)) J
  have sq : (Pi.single J' (1 : ℂ) * Pi.single J' 1 : Cl → ℂ) = Pi.single J' 1 := by
    funext a; by_cases h : a = J' <;> simp [h]
  rw [sq, mulVec_single_apply', Finset.sum_apply] at this
  simp only [Pi.mul_apply, mulVec_single_apply'] at this
  exact this.symm

section Inverse

open SymPlGH.Paper.StepsSquareClassRight

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Matrix (Cl × ι) (ι × Cl) ℂ} {L : ι → ι → Matrix Cl Cl ℂ}
  (hf : ∀ yh y, passageBlock f yh y = L yh y) (hL : PassageArray L)

include hf hL in
theorem inv_apply (y yh : ι) (J J' : Cl) : fᴴ (y, J) (J', yh) = L yh y J J' := by
  have e : ∀ a b, f (a, yh) (y, b) = L yh y a b := fun a b => by rw [← hf]; rfl
  rw [conjTranspose_apply, e]
  have := congrFun (congrFun (hL.herm yh y) J) J'
  rw [conjTranspose_apply] at this
  exact this

include hf hL in
theorem inv_unitary : fᴴ * fᴴᴴ = 1 ∧ fᴴᴴ * fᴴ = 1 := by
  obtain ⟨h1, h2⟩ := blocks_unitary (blocksOfArray hf hL)
  rw [conjTranspose_conjTranspose]
  exact ⟨h2, h1⟩

include hf hL in
theorem inv_colourBlocks : CheckerboardBlockProjections (secondProbeExchange fᴴ) :=
  blocksOfArray (L := fun y yh => L yh y) (fun y yh => by
    ext J J'
    simp only [passageBlock, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact inv_apply hf hL y yh J J') hL.swap

include hf hL in
theorem inv_labelBlocks (herm : ∀ y yh J J', star (L y yh J J') = L yh y J J')
    (idem : ∀ y yh J J', ∑ w, L w y J J' * L yh w J J' = L yh y J J') :
    CheckerboardBlockProjections fᴴ := by
  obtain ⟨co, iso⟩ := inv_unitary hf hL
  have lb : ∀ J J', passageBlock fᴴ J J' = Matrix.of fun y yh => L yh y J J' := fun J J' => by
    ext y yh; exact inv_apply hf hL y yh J J'
  refine checkerboardBlockProjections_of_unitary_blocks _ iso co (fun J J' => ?_) (fun J J' => ?_)
  · rw [lb]; ext y yh; simp only [conjTranspose_apply, Matrix.of_apply]; exact herm y yh J J'
  · rw [lb, IsIdempotentElem]; ext y yh; simp only [Matrix.mul_apply, Matrix.of_apply]; exact idem y yh J J'

include hf hL in
theorem inv_unitLabels (ones : ∀ yh y, L yh y *ᵥ (fun _ => (1 : ℂ)) = if yh = y then (fun _ : Cl => (1 : ℂ)) else fun _ => 0)
    (x : ι) : fᴴ *ᵥ (fun p : Cl × ι => if p.2 = x then (1 : ℂ) else 0) = fun p : ι × Cl => if p.1 = x then 1 else 0 := by
  funext ⟨y, J⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, inv_apply hf hL, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have := congrFun (ones x y) J
  simp only [mulVec, dotProduct, mul_one] at this
  rw [this]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

include hf hL in
theorem inv_unitColours (J0 : Cl) :
    fᴴ *ᵥ (fun p : Cl × ι => if p.1 = J0 then (1 : ℂ) else 0) = fun p : ι × Cl => if p.2 = J0 then 1 else 0 := by
  funext ⟨y, J⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, inv_apply hf hL, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have := congrFun (congrFun (hL.colSum y) J) J0
  simp only [Matrix.sum_apply, Matrix.one_apply] at this
  simpa [eq_comm] using this

end Inverse

open SymPlGH.Paper.StepsSquareClassRight in
include wide leftDivides rightDivides torsion had in
/-- **Lemma 14.25(iii).** Let `R = R^{(1)}` be the passage of the right colour through `𝕎`, `θ : e_J ↦ θ_J` and
`R^𝔻_{ŷy} = θ^* R̂_{ŷy} θ` (`RD`). At finite type at the boundary of the matrices of `𝕎`, in and out, the `R^𝔻_{ŷy}`
are the blocks of a realisable passage `R^𝔻` (`RDmat`) of the right colour through `𝔻`; they are an array of orthogonal
projections of `𝔻` with sum `1` in every row and column, with `R^𝔻_{ŷy} e_{j(y)} = [ŷ = y] e_{j(y)}` (14.gmatched)
and `R^𝔻_{ŷy} ∑_J e_J = [ŷ = y] ∑_J e_J`, and they respect the entrywise product (14.gprod); the inverse `c'` of `R^𝔻`
is a passage of `𝔻` through the right colour wire between label wires (`IsClassPassage`). -/
theorem labelWire_right
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (chordC : ChordCols (blockMatrix D) Q.clL)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (squareWire D positive lctrl Q).matrices.word (squareWire D positive lctrl Q).matrices.word)).Finite) :
    (∀ yh y, passageBlock (RDmat D Q) yh y = RD (Q.Rsq 1) yh y) ∧
    RealisablePassageC (controlCWire D rctrl) (classWireC D wide leftDivides rightDivides positive torsion had Q)
      (RDmat D Q) ∧
    PassageArray (RD (Q.Rsq 1)) ∧
    (∀ yh y, RD (Q.Rsq 1) yh y *ᵥ Pi.single (Q.clR y) 1 = if yh = y then Pi.single (Q.clR y) 1 else 0) ∧
    (∀ yh y, RD (Q.Rsq 1) yh y *ᵥ (fun _ => (1 : ℂ)) = if yh = y then (fun _ : Cl => (1 : ℂ)) else fun _ => 0) ∧
    (∀ yh y (ψ χ : Cl → ℂ), RD (Q.Rsq 1) yh y *ᵥ (ψ * χ) =
      ∑ y', (RD (Q.Rsq 1) y' y *ᵥ ψ) * (RD (Q.Rsq 1) yh y' *ᵥ χ)) ∧
    IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D rctrl)
      (RDmat D Q)ᴴ := by
  have periodPositive : 0 < period := by omega
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have h1 := pw_isHadamard had periodPositive roots 1 (by simp)
  have h2 := pw_isHadamard had periodPositive roots (1 - 2) (by norm_num)
  have hR := Q.Rsq_passageArray had periodPositive roots chordC 1 h1 h2 (by simp)
  have matched : ∀ y' y, Q.Rsq 1 y' y *ᵥ Pi.single (Q.clR y) 1 =
      if y' = y then Pi.single (Q.clR y) 1 else 0 := by
    intro y' y
    have m := Q.matched_R had 1 h1 h2 y y'
    rw [Q.qv_eq, mulVec_smul] at m
    have b0 : Q.β y ≠ 0 := by
      intro h0; have := Q.β_unit y; rw [h0, mul_zero] at this; exact zero_ne_one this
    split_ifs at m ⊢ with h
    · exact smul_right_injective _ b0 m
    · exact smul_right_injective _ b0 (show Q.β y • _ = Q.β y • 0 by rw [m, smul_zero])
  have surj : ∀ J, ∃ y, Q.clR y = J := fun J => ⟨Q.repR J, Q.repR_spec J⟩
  have fin := transported_finite D wide leftDivides rightDivides positive torsion had Q lctrl rctrl finite
  have comm := induced_comm_theta hR Q.clR matched surj fin
  have hRD := RD_passageArray hR comm
  have hblock := RDmat_block D Q
  have hreal := RDmat_realisable D wide leftDivides rightDivides positive torsion had Q lctrl rctrl
  have hprod := RD_prod hR comm
  refine ⟨hblock, hreal, hRD, RD_matched hR Q.clR matched, RD_ones hR, hprod, ?_⟩
  have u1 := inv_unitary hblock hRD
  have u2 := inv_colourBlocks hblock hRD
  have u3 := inv_unitLabels hblock hRD (RD_ones hR)
  have u4 := inv_unitColours hblock hRD
  have idem := idem_of_prod hprod
  have u5 := inv_labelBlocks hblock hRD (fun y yh J J' => RD_swap hR yh y J J') idem
  refine ⟨?_, u1, u5, u2, u3, u4⟩
  have h := hreal
  unfold RealisablePassageC at h
  rw [show Fin.append (controlCWire D rctrl).cur
      (classWireC D wide leftDivides rightDivides positive torsion had Q).cur = 0 from
      SymPlGH.finAppend_zero_zero 1 1,
    show Fin.append (classWireC D wide leftDivides rightDivides positive torsion had Q).cur
      (controlCWire D rctrl).cur = 0 from SymPlGH.finAppend_zero_zero 1 1] at h
  exact D.neutralCodeMapBank_adjoint rctrl.mirror rctrl.edge rctrl.left rctrl.right (neutralBank_of_currentBank h)

end SymPlGH.Paper.StepsSquareClassWire
