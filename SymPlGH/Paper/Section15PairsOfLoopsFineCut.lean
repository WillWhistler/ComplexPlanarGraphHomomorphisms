module

public import SymPlGH.Paper.Section15PairsOfLoopsProduct
public import SymPlGH.Paper.Section15LoopsEqualizer
public import SymPlGH.Paper.Section15CentreHostSelf
public import SymPlGH.Paper.Section15CentreHostEmbedding
public import SymPlGH.Paper.Section15StepsSymmetryCInstanceCross
public import SymPlGH.Paper.Section15StepsSymmetryCInstancePassages
public import SymPlGH.Evaluation.Odd.Record.FineCutLetterBend
public import SymPlGH.Evaluation.Odd.Record.FineCutScales
public import SymPlGH.Evaluation.Odd.Record.FineCutDiagComm
public import SymPlGH.Evaluation.Odd.Record.FineCutRange

@[expose] public section

/-!
# Lemma 15.66: the doubled wire, its product, passages and loops on the carriers of a fine cut

At a fine cut `c` of the fine datum `d` the carriers of the fine strands are the fine wires themselves: the host
carrier `c.cHost` has the coordinates `F_R × F_L` of the string `𝖢 = F_R F_L`, the exchanges of the strands are the
passages of Step 1, and the products are the copying products. So the product of the host on the carriers is the
product `m` of the doubled wire, the passage of a fine class through the host carrier is its passage through the
string `𝖢`, and the cable of the host through itself is the passage `c` of `𝖢` through `𝖢`.

* `hostEquiv`: the coordinates of `𝖢` as those of the host carrier;
* `loopMul_eq_cHostMul`: **the product of the doubled wire is the host product on the carriers**;
* `stringPassA_eq_cPass`: **the passage of a fine class through `𝖢` is the passage of the strand through the host
  carrier**;
* `loopCross_eq_cHostCable`: **the passage of `𝖢` through itself is the host cable on the carriers**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

variable (d) in
/-- **The coordinates of the doubled wire `𝖢 = F_R F_L` as those of the host carrier.** -/
def hostEquiv : stringWire d (loopWord true) ≃ FineCodeData.HostLabel S T := loopPair d true

theorem hostEquiv_apply (z : stringWire d (loopWord true)) : hostEquiv d z = (z.1, z.2.1) := rfl

/-- **The product of the doubled wire is the host product on the carriers.** -/
theorem loopMul_eq_cHostMul :
    loopMul d true = (PassedCarrier.mat c.cHostMul).submatrix (hostEquiv d)
      (Prod.map (hostEquiv d) (hostEquiv d)) := by
  ext z ⟨p₁, p₂⟩
  show loopMul d true z (p₁, p₂) = PassedCarrier.mat c.cHostMul (hostEquiv d z) (hostEquiv d p₁, hostEquiv d p₂)
  rw [SymPlGH.Paper.Section15.FineCut.mat_cHostMul c]
  refine Eq.trans ?_ (FineCodeData.hostProductMat_apply d z.1 p₁.1 p₂.1 z.2.1 p₁.2.1 p₂.2.1).symm
  rw [loopMul_apply]
  rfl

/-- The matrix of the passage of a fine strand through the host carrier: the strand passes `F_R`, then `F_L`. -/
theorem mat_cPass_eq (p : Bool) :
    PassedCarrier.mat (c.cPass p FineCut.hw) = successiveCarrierPassage (d.exch p true) (d.exch p false) := by
  have h := SymPlGH.Paper.Section15.coord_cablePassMat (Z := (⟨FineProbeLabel S T p⟩ : Coord)) (U := (⟨FineProbeLabel S T true⟩ : Coord))
    (W := (⟨FineProbeLabel S T false⟩ : Coord)) (Coord.ofMat (d.exch p true)) (Coord.ofMat (d.exch p false))
  exact h

/-- The passage of a strand through a string of two letters, entrywise. -/
theorem carrierString_two {D : Type} [Fintype D] [DecidableEq D]
    (f : ∀ j : Bool, Matrix (fineWire d j × D) (D × fineWire d j) ℂ) (l₁ l₂ : FineLetter)
    (x : fineWire d l₁.1) (y : fineWire d l₂.1) (e : stringWire d []) (u u' : D) (x' : fineWire d l₁.1)
    (y' : fineWire d l₂.1) (e' : stringWire d []) :
    carrierString d f [l₁, l₂] ((x, (y, e)), u) (u', (x', (y', e'))) =
      ∑ w, f l₁.1 (x, w) (u', x') * f l₂.1 (y, u) (w, y') := by
  show successiveCarrierPassage (f l₁.1) (successiveCarrierPassage (f l₂.1) (emptyStrandPass D))
    ((x, (y, e)), u) (u', (x', (y', e'))) = _
  refine (successiveCarrierPassage_entry _ _ x (y, e) u u' x' (y', e')).trans ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine (successiveCarrierPassage_entry _ _ y e u w y' e').trans ?_
  show ∑ v, f l₂.1 (y, v) (w, y') * (if u = v then (1 : ℂ) else 0) = f l₂.1 (y, u) (w, y')
  simp

/-- The passage of a string of two letters through a wire, entrywise. -/
theorem stringPass_two {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (p : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (l₁ l₂ : FineLetter) (hl₁ : l₁.2 = false)
    (hl₂ : l₂.2 = false) (t' : Tw) (a : fineWire d l₁.1) (b : fineWire d l₂.1) (e : stringWire d [])
    (a' : fineWire d l₁.1) (b' : fineWire d l₂.1) (e' : stringWire d []) (t : Tw) :
    stringPass d p [l₁, l₂] (t', (a, (b, e))) ((a', (b', e')), t) =
      ∑ w, p l₁.1 (t', a) (a', w) * p l₂.1 (w, b) (b', t) := by
  have e₁ : letterPass d p l₁ = p l₁.1 := by unfold letterPass; rw [hl₁]; rfl
  have e₂ : letterPass d p l₂ = p l₂.1 := by unfold letterPass; rw [hl₂]; rfl
  show successiveCablePassage (letterPass d p l₁) (successiveCablePassage (letterPass d p l₂) (stringPass d p []))
    (t', (a, (b, e))) ((a', (b', e')), t) = _
  rw [successiveCablePassage_apply, e₁, e₂]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine (successiveCablePassage_apply _ _ w b e b' e' t).trans ?_
  show ∑ v, p l₂.1 (w, b) (b', v) * (if v = t then (1 : ℂ) else 0) = p l₂.1 (w, b) (b', t)
  simp

/-- **The passage of `𝖢` through itself is the host cable on the carriers.** -/
theorem loopCross_eq_cHostCable :
    loopCross d true = (PassedCarrier.mat c.cHostCable).submatrix (Prod.map (hostEquiv d) (hostEquiv d))
      (Prod.map (hostEquiv d) (hostEquiv d)) := by
  ext ⟨t', ⟨a, b, e⟩⟩ ⟨⟨a', b', e'⟩, t⟩
  show stringPass d (stringWireA d (loopWord true)).pass (loopWord true) (t', (a, (b, e))) ((a', (b', e')), t) =
    PassedCarrier.mat c.cHostCable (hostEquiv d t', (a, b)) ((a', b'), hostEquiv d t)
  refine (stringPass_two _ (true, false) (false, false) rfl rfl t' a b e a' b' e' t).trans ?_
  rw [SymPlGH.Paper.Section15.FineCut.mat_cHostCable c, mat_cPass_eq, mat_cPass_eq]
  refine Eq.trans ?_ (successiveCablePassage_apply _ _ (hostEquiv d t') a b a' b' (hostEquiv d t)).symm
  obtain ⟨x', y', f'⟩ := t'
  obtain ⟨x, y, f⟩ := t
  refine (Fintype.sum_equiv (hostEquiv d) _ _ fun w => ?_)
  obtain ⟨w₁, w₂, g⟩ := w
  show (stringWireA d (loopWord true)).pass true ((x', (y', f')), a) (a', (w₁, (w₂, g))) *
      (stringWireA d (loopWord true)).pass false ((w₁, (w₂, g)), b) (b', (x, (y, f))) =
    successiveCarrierPassage (d.exch true true) (d.exch true false) ((x', y'), a) (a', (w₁, w₂)) *
      successiveCarrierPassage (d.exch false true) (d.exch false false) ((w₁, w₂), b) (b', (x, y))
  rw [stringWireA_pass, stringWireA_pass]
  refine (congrArg₂ (· * ·) (carrierString_two _ (true, false) (false, false) x' y' f' a a' w₁ w₂ g)
    (carrierString_two _ (true, false) (false, false) w₁ w₂ g b b' x y f)).trans ?_
  rw [successiveCarrierPassage_entry, successiveCarrierPassage_entry]
  rfl

/-! ### The loop projection on the carriers -/

/-- The host product on the carriers, as a matrix. -/
abbrev hMul : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ :=
  PassedCarrier.mat c.cHostMul

/-- The host cable on the carriers, as a matrix. -/
abbrev hCab : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ :=
  PassedCarrier.mat c.cHostCable

/-- The vacuum projection of the host on the carriers, as a matrix. -/
abbrev hVac : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ := PassedCarrier.mat c.cVacE

/-- The host unit on the carriers, as a column. -/
abbrev hUnit : Matrix (FineCodeData.HostLabel S T) Unit ℂ := PassedCarrier.mat c.cHostUnit

theorem mat_cLoop0_eq : PassedCarrier.mat c.cLoop0 =
    (hMul c * (hVac c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ))) *
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
        (hMul c * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hVac c) *
          (hCab c * (hVac c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ))))) *
      Coord.permMatrix (Equiv.prodAssoc (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T)
        (FineCodeData.HostLabel S T)) *
      (((hVac c * hMul c * (hVac c ⊗ₖ hVac c))ᴴ * hUnit c) ⊗ₖ
        (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
      Coord.permMatrix (Equiv.punitProd (FineCodeData.HostLabel S T)).symm := by
  rfl

/-- The shape of the matrix of a loop map `x ↦ A (w₁ ⊗ N (w₂ ⊗ x))`, entrywise. -/
theorem loopShape_apply {H : Type} [Fintype H] [DecidableEq H] (A N : Matrix H (H × H) ℂ) (W : Matrix (H × H) Unit ℂ)
    (z x : H) :
    (A * ((1 : Matrix H H ℂ) ⊗ₖ N) * Coord.permMatrix (Equiv.prodAssoc H H H) * (W ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.punitProd H).symm) z x =
      ∑ k₁, ∑ k₂, ∑ y, A z (k₁, k₂) * W (k₁, y) () * N k₂ (y, x) := by
  simp only [Coord.mul_permMatrix, Matrix.submatrix_apply, id, Matrix.mul_assoc]
  simp only [Coord.permMatrix_mul, Matrix.mul_apply, Matrix.submatrix_apply, id, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply,
    Fintype.sum_unique]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [Equiv.prodAssoc_apply]
  rw [Finset.sum_eq_single k₁ (fun y _ hy => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hy)) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [if_pos rfl]
  ring

/-- The sum `Σ A(z; k₁, k₂) W(k₁, y) N(k₂; y, x)` of a loop map `x ↦ A (w₁ ⊗ N (w₂ ⊗ x))`. -/
def loopSum {H : Type} [Fintype H] (A N : Matrix H (H × H) ℂ) (W : Matrix (H × H) Unit ℂ) (z x : H) : ℂ :=
  ∑ k₂, ∑ y, (∑ k₁, A z (k₁, k₂) * W (k₁, y) ()) * N k₂ (y, x)

theorem loopShape_eq_loopSum {H : Type} [Fintype H] [DecidableEq H] (A N : Matrix H (H × H) ℂ)
    (W : Matrix (H × H) Unit ℂ) (z x : H) :
    (A * ((1 : Matrix H H ℂ) ⊗ₖ N) * Coord.permMatrix (Equiv.prodAssoc H H H) * (W ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.punitProd H).symm) z x = loopSum A N W z x := by
  rw [loopShape_apply, loopSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]

/-- **The cuts on the two legs of a cup that they fix can be removed from a loop map.** -/
theorem loopSum_cut {H : Type} [Fintype H] [DecidableEq H] (A N : Matrix H (H × H) ℂ) (E : Matrix H H ℂ)
    (W : Matrix (H × H) Unit ℂ) (h₁ : (E ⊗ₖ (1 : Matrix H H ℂ)) * W = W)
    (h₂ : ((1 : Matrix H H ℂ) ⊗ₖ E) * W = W) (z x : H) :
    loopSum (A * (E ⊗ₖ (1 : Matrix H H ℂ))) (N * (E ⊗ₖ (1 : Matrix H H ℂ))) W z x = loopSum A N W z x := by
  have e₁ : ∀ a y, ∑ k, E a k * W (k, y) () = W (a, y) () := by
    intro a y
    have h := congrFun (congrFun h₁ (a, y)) ()
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  have e₂ : ∀ k y', ∑ y, E y' y * W (k, y) () = W (k, y') () := by
    intro k y'
    have h := congrFun (congrFun h₂ (k, y')) ()
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [← h, Finset.sum_eq_single k (fun w _ hw => Finset.sum_eq_zero fun v _ => by simp [Ne.symm hw]) (by simp)]
    simp
  have hA : ∀ k₁ k₂, (A * (E ⊗ₖ (1 : Matrix H H ℂ))) z (k₁, k₂) = ∑ a, A z (a, k₂) * E a k₁ := by
    intro k₁ k₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single k₂ (fun w _ hw => by simp [hw]) (by simp)]
    simp
  have hN : ∀ k₂ y, (N * (E ⊗ₖ (1 : Matrix H H ℂ))) k₂ (y, x) = ∑ y', N k₂ (y', x) * E y' y := by
    intro k₂ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single x (fun w _ hw => by simp [hw]) (by simp)]
    simp
  have hV : ∀ k₂ y, ∑ k₁, (A * (E ⊗ₖ (1 : Matrix H H ℂ))) z (k₁, k₂) * W (k₁, y) () =
      ∑ k₁, A z (k₁, k₂) * W (k₁, y) () := by
    intro k₂ y
    simp only [hA, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e₁ a y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  unfold loopSum
  simp only [hV, hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have e₃ : ∑ k₁, A z (k₁, k₂) * W (k₁, y') () = ∑ y, E y' y * ∑ k₁, A z (k₁, k₂) * W (k₁, y) () := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← e₂ k₁ y', Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [e₃, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **The part of grade zero of the doubled wire is the vacuum projection of the host on the carriers.** -/
theorem gradeZeroProj_eq_cVacE :
    gradeZeroProj d (loopWord true) = (hVac c).submatrix (hostEquiv d) (hostEquiv d) := by
  ext z z'
  rw [gradeZeroProj_loopWord]
  rfl

/-- **The vector `𝟙` of the doubled wire is the host unit on the carriers.** -/
theorem loopOnes_eq_cHostUnit : loopOnes d true = (hUnit c).submatrix (hostEquiv d) id := by
  ext z ⟨⟩
  show (1 : ℂ) = ((onesCol (FineProbeLabel S T true) ⊗ₖ onesCol (FineProbeLabel S T false)) *
    Coord.permMatrix (Equiv.punitProd Unit).symm) (hostEquiv d z) ()
  simp [Coord.mul_permMatrix, onesCol, Matrix.kroneckerMap_apply]

theorem hVac_idem : hVac c * hVac c = hVac c := by
  have h := (gradeZeroProj_isOrth' d (loopWord true)).1
  rw [gradeZeroProj_eq_cVacE c, Matrix.submatrix_mul_equiv] at h
  have h' := congrArg (fun M => M.submatrix (hostEquiv d).symm (hostEquiv d).symm) h
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'

theorem hVac_herm : (hVac c)ᴴ = hVac c := by
  have h := (gradeZeroProj_isOrth' d (loopWord true)).2
  rw [gradeZeroProj_eq_cVacE c, Matrix.conjTranspose_submatrix] at h
  have h' := congrArg (fun M => M.submatrix (hostEquiv d).symm (hostEquiv d).symm) h
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'

theorem hVac_unit : hVac c * hUnit c = hUnit c := congrArg PassedCarrier.mat c.cHostUnit_vac

/-- The cup of the vacuum of the host on the carriers. -/
abbrev hCup : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) Unit ℂ :=
  (hVac c * hMul c * (hVac c ⊗ₖ hVac c))ᴴ * hUnit c

theorem hCup_eq : hCup c = (hVac c ⊗ₖ hVac c) * (hMul c)ᴴ * hUnit c := by
  rw [hCup, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hVac_herm,
    Matrix.mul_assoc, Matrix.mul_assoc, hVac_unit, ← Matrix.mul_assoc]

/-- **The matrix of the unscaled loop projection on the carriers** as a loop map. -/
theorem mat_cLoop0_loopSum (z x : FineCodeData.HostLabel S T) :
    PassedCarrier.mat c.cLoop0 z x = loopSum (hMul c) (hMul c * hCab c) (hCup c) z x := by
  have hE := hVac_idem c
  have hC : hCab c * (hVac c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) = ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hVac c) * hCab c :=
    SymPlGH.Paper.Section15.FineCut.cable_natE c
  have hN : hMul c * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hVac c) * (hCab c * (hVac c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ))) =
      hMul c * hCab c * (hVac c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
    rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hVac c), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hE, ← hC, Matrix.mul_assoc]
  have h₁ : (hVac c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) * hCup c = hCup c := by
    rw [hCup_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul]
  have h₂ : ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hVac c) * hCup c = hCup c := by
    rw [hCup_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul]
  have e0 := congrFun (congrFun (mat_cLoop0_eq c) z) x
  refine e0.trans ?_
  refine (loopShape_eq_loopSum _ _ _ z x).trans ?_
  rw [hN]
  exact loopSum_cut _ _ _ _ h₁ h₂ z x


theorem loopMul_loopRight_apply (b : Bool) (z x : stringWire d (loopWord b)) :
    (loopMul d b * loopRight d b) z x =
      loopSum (loopMul d b) (loopRightMul d b) (Matrix.of fun k (_ : Unit) => loopCup d b k) z x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, loopSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [loopRight, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k₁ _ => by ring

/-- **The printed loop map of the doubled wire is the unscaled loop projection on the carriers.** -/
theorem loopMul_loopRight_eq :
    loopMul d true * loopRight d true = (PassedCarrier.mat c.cLoop0).submatrix (hostEquiv d) (hostEquiv d) := by
  set e := hostEquiv d
  have hm := loopMul_eq_cHostMul c
  have hc := loopCross_eq_cHostCable c
  have hmc : loopRightMul d true = (hMul c * hCab c).submatrix e (Prod.map e e) := by
    rw [loopRightMul, hm, hc, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr e e)]
    rfl
  have hQQ : gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true) =
      (hVac c ⊗ₖ hVac c).submatrix (Prod.map e e) (Prod.map e e) := by
    rw [gradeZeroProj_eq_cVacE c]
    ext ⟨a, b⟩ ⟨a', b'⟩
    rfl
  have hcup : ∀ k y, loopCup d true (k, y) = hCup c (e k, e y) () := by
    intro k y
    rw [loopCup_eq, hCup_eq]
    simp only [Matrix.mul_apply]
    refine Fintype.sum_equiv e _ _ fun w => ?_
    congr 1
    · refine Fintype.sum_equiv (Equiv.prodCongr e e) _ _ fun r => ?_
      congr 1
      · rw [hQQ]
        rfl
      · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hm]
        rfl
    · rw [loopOnes_eq_cHostUnit c]
      rfl
  ext z x
  rw [loopMul_loopRight_apply]
  show _ = PassedCarrier.mat c.cLoop0 (e z) (e x)
  rw [mat_cLoop0_loopSum]
  unfold loopSum
  refine Fintype.sum_equiv e _ _ fun k₂ => ?_
  refine Fintype.sum_equiv e _ _ fun y => ?_
  congr 1
  · refine Fintype.sum_equiv e _ _ fun k₁ => ?_
    rw [Matrix.of_apply, hcup, hm]
    rfl
  · rw [hmc]
    rfl

/-- Two nonzero multiples of one nonzero matrix that are both idempotent are equal. -/
theorem smul_eq_of_idem {H : Type} [Fintype H] [DecidableEq H] {Y : Matrix H H ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hY : Y ≠ 0) (h₁ : (a • Y) * (a • Y) = a • Y) (h₂ : (b • Y) * (b • Y) = b • Y) : a = b := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h₁ h₂
  have e₁ : Y * Y = a⁻¹ • Y := by
    have k := congrArg (fun M => (a * a)⁻¹ • M) h₁
    simp only [smul_smul] at k
    rw [inv_mul_cancel₀ (mul_ne_zero ha ha), one_smul] at k
    rw [k]
    congr 1
    field_simp
  have e₂ : Y * Y = b⁻¹ • Y := by
    have k := congrArg (fun M => (b * b)⁻¹ • M) h₂
    simp only [smul_smul] at k
    rw [inv_mul_cancel₀ (mul_ne_zero hb hb), one_smul] at k
    rw [k]
    congr 1
    field_simp
  have e₃ : (a⁻¹ - b⁻¹) • Y = 0 := by rw [sub_smul, ← e₁, ← e₂, sub_self]
  rcases smul_eq_zero.mp e₃ with h | h
  · exact inv_injective (sub_eq_zero.mp h)
  · exact absurd h hY

/-- The loop projection of the host on the carriers, as a matrix. -/
abbrev hLoop : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ := PassedCarrier.mat c.cLoop

theorem hLoop_eq : hLoop c = ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) • PassedCarrier.mat c.cLoop0 :=
  congrArg PassedCarrier.mat c.cLoop_eq

theorem hLoop_idem : hLoop c * hLoop c = hLoop c := congrArg PassedCarrier.mat c.cLoop_idem

/-- **The projection `Λ` of the loops of the doubled wire is the loop projection of the host on the carriers.** -/
theorem loopProj_eq_cLoop : loopProj d true = (hLoop c).submatrix (hostEquiv d) (hostEquiv d) := by
  set e := hostEquiv d
  have hcl : (hLoop c).submatrix e e =
      (((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ))) • (loopMul d true * loopRight d true) := by
    ext z x
    have h0 := congrFun (congrFun (loopMul_loopRight_eq c) z) x
    show hLoop c (e z) (e x) = ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) * (loopMul d true * loopRight d true) z x
    rw [hLoop_eq, h0]
    rfl
  have hlp := loopProj_printed d true
  have hspec := loopProj_spec d true
  have hY : loopMul d true * loopRight d true ≠ 0 := by
    intro h0
    have h1 := hspec.2.2.2.2.1
    rw [hlp, h0, smul_zero, Matrix.zero_mulVec] at h1
    exact stringOnes_ne' d (loopWord true) h1.symm
  have hidc : ((hLoop c).submatrix e e) * ((hLoop c).submatrix e e) = (hLoop c).submatrix e e := by
    rw [Matrix.submatrix_mul_equiv, hLoop_idem]
  have hidl : loopProj d true * loopProj d true = loopProj d true := hspec.2.2.2.1.idempotent
  have hs : ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr c.strands.KR.s_pos.ne') (Nat.cast_ne_zero.mpr c.strands.KL.s_pos.ne')
  have hg : ((gradingOrder d true : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (gradingOrder_pos d true).ne'
  rw [hcl] at hidc ⊢
  rw [hlp] at hidl ⊢
  rw [smul_eq_of_idem hg hs hY hidl hidc]

/-! ### The product of pairs on the carriers -/

/-- **The passage of `𝖢 𝖢` through `𝖢`**: the second letter of the pair passes first, then the first. -/
theorem stringCross_pairWord_apply (b : Bool) (x : stringWire d (loopWord b)) (r p : stringWire d (pairWord b))
    (w : stringWire d (loopWord b)) :
    stringCross d (pairWord b) (loopWord b) (x, r) (p, w) =
      ∑ t, loopCross d b (x, (pairSplit d b r).1) ((pairSplit d b p).1, t) *
        loopCross d b (t, (pairSplit d b r).2) ((pairSplit d b p).2, w) := by
  have h := stringPass_append_blocks (stringWireA d (loopWord b)).pass (loopWord b) (loopWord b) r p
  have e := congrFun (congrFun h x) w
  simp only [passageBlock, Matrix.mul_apply, appendSplit_eq] at e
  exact e

/-- The host cable of a host through two host letters, as a matrix. -/
abbrev hCab3 : Matrix (FineCodeData.HostLabel S T × (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T))
    ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) × FineCodeData.HostLabel S T) ℂ :=
  PassedCarrier.mat c.cHostCable3

theorem hCab3_eq : hCab3 c = Coord.permMatrix (Equiv.prodAssoc _ _ _) *
    (hCab c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
    Coord.permMatrix (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hCab c) *
    Coord.permMatrix (Equiv.prodAssoc _ _ _) := rfl

/-- The shape of the cable of a wire through two copies of it, entrywise. -/
theorem cable3Shape_apply {H : Type} [Fintype H] [DecidableEq H] (C : Matrix (H × H) (H × H) ℂ)
    (a b₁ b₂ p₁ p₂ w : H) :
    (Coord.permMatrix (Equiv.prodAssoc H H H) * (C ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc H H H).symm * ((1 : Matrix H H ℂ) ⊗ₖ C) *
        Coord.permMatrix (Equiv.prodAssoc H H H)) (a, (b₁, b₂)) ((p₁, p₂), w) =
      ∑ t, C (a, b₁) (p₁, t) * C (t, b₂) (p₂, w) := by
  simp only [Matrix.mul_assoc, Coord.permMatrix_mul, Coord.mul_permMatrix, Equiv.symm_symm]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem hCab3_apply (a b₁ b₂ p₁ p₂ w : FineCodeData.HostLabel S T) :
    hCab3 c (a, (b₁, b₂)) ((p₁, p₂), w) = ∑ t, hCab c (a, b₁) (p₁, t) * hCab c (t, b₂) (p₂, w) := by
  rw [hCab3_eq]
  exact cable3Shape_apply _ a b₁ b₂ p₁ p₂ w

/-- The shape of the raw product of pairs on the carriers, entrywise. -/
theorem pairMulShape_apply {H : Type} [Fintype H] [DecidableEq H] (M : Matrix H (H × H) ℂ)
    (K : Matrix (H × (H × H)) ((H × H) × H) ℂ) (z₁ z₂ h₁ h₂ h₃ h₄ : H) :
    ((M ⊗ₖ M) * Coord.permMatrix (Equiv.prodAssoc H H (H × H)).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ Coord.permMatrix (Equiv.prodAssoc H H H)) *
        Coord.permMatrix (Equiv.prodAssoc H (H × H) H) * (K ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc (H × H) H H).symm) (z₁, z₂) ((h₁, h₂), (h₃, h₄)) =
      ∑ a, ∑ b₁, ∑ b₂, K (a, (b₁, b₂)) ((h₁, h₂), h₃) * M z₁ (a, b₁) * M z₂ (b₂, h₄) := by
  simp only [Matrix.mul_assoc, Coord.permMatrix_mul, Coord.mul_permMatrix, Equiv.symm_symm]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Coord.permMatrix]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  ring

variable (d) in
/-- The coordinates of `𝖢 𝖢` as pairs of host labels. -/
abbrev pairCoords : stringWire d (pairWord true) ≃ FineCodeData.HostLabel S T × FineCodeData.HostLabel S T :=
  (pairSplit d true).trans ((hostEquiv d).prodCongr (hostEquiv d))

/-- The raw product of pairs on the carriers, as a matrix. -/
abbrev hPairMul : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)) ℂ :=
  PassedCarrier.mat c.cPairMulRaw

theorem hPairMul_eq : hPairMul c = (hMul c ⊗ₖ hMul c) * Coord.permMatrix (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
      Coord.permMatrix (Equiv.prodAssoc _ _ _)) * Coord.permMatrix (Equiv.prodAssoc _ _ _) *
    (hCab3 c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
    Coord.permMatrix (Equiv.prodAssoc _ _ _).symm := rfl

/-- **The product of pairs is the raw product of the comparison code on the carriers.** -/
theorem pairsMul_eq_cPairMulRaw :
    pairsMul d true = (hPairMul c).submatrix (pairCoords d) (Prod.map (pairCoords d) (pairCoords d)) := by
  set e := hostEquiv d
  set P := pairSplit d true
  have hm := loopMul_eq_cHostMul c
  have hc := loopCross_eq_cHostCable c
  ext z ⟨p, p'⟩
  show pairsMul d true z (p, p') = hPairMul c (pairCoords d z) (pairCoords d p, pairCoords d p')
  rw [hPairMul_eq]
  refine Eq.trans ?_ (pairMulShape_apply _ _ (e (P z).1) (e (P z).2) (e (P p).1) (e (P p).2) (e (P p').1)
    (e (P p').2)).symm
  rw [pairsMul_apply]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [pairWord_sum]
  refine Fintype.sum_equiv e _ _ fun u => ?_
  refine Fintype.sum_equiv e _ _ fun w => ?_
  simp only [Equiv.apply_symm_apply]
  rw [stringCross_pairWord_apply, hCab3_apply, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rw [hc, hm]
  simp only [Equiv.apply_symm_apply, Matrix.submatrix_apply, Prod.map]
  rfl

/-! ### The passage of a pair through a pair on the carriers -/

/-- The passage of `𝖢 𝖢` through `𝖢` is the cable of a host through two host letters on the carriers. -/
theorem stringCross_pairWord_eq_cab3 (x : stringWire d (loopWord true)) (r p : stringWire d (pairWord true))
    (w : stringWire d (loopWord true)) :
    stringCross d (pairWord true) (loopWord true) (x, r) (p, w) =
      hCab3 c (hostEquiv d x, pairCoords d r) (pairCoords d p, hostEquiv d w) := by
  rw [stringCross_pairWord_apply]
  show _ = hCab3 c (hostEquiv d x, (hostEquiv d (pairSplit d true r).1, hostEquiv d (pairSplit d true r).2))
    ((hostEquiv d (pairSplit d true p).1, hostEquiv d (pairSplit d true p).2), hostEquiv d w)
  rw [hCab3_apply]
  refine Fintype.sum_equiv (hostEquiv d) _ _ fun t => ?_
  rw [loopCross_eq_cHostCable c]
  rfl

/-- The passage of a pair of host letters through a pair, as a matrix. -/
abbrev hPairCross : Matrix ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T))
    ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)) ℂ :=
  PassedCarrier.mat c.cPairCross

theorem hPairCross_eq : hPairCross c = Coord.permMatrix (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ hCab3 c) *
    Coord.permMatrix (Equiv.prodAssoc _ _ _) *
    (hCab3 c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
    Coord.permMatrix (Equiv.prodAssoc _ _ _).symm := rfl

/-- The shape of the passage of a pair through a pair, entrywise. -/
theorem pairCrossShape_apply {H : Type} [Fintype H] [DecidableEq H] (K : Matrix (H × (H × H)) ((H × H) × H) ℂ)
    (a₁ a₂ : H) (b p : H × H) (w₁ w₂ : H) :
    (Coord.permMatrix (Equiv.prodAssoc H H (H × H)).symm * ((1 : Matrix H H ℂ) ⊗ₖ K) *
        Coord.permMatrix (Equiv.prodAssoc H (H × H) H) * (K ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc (H × H) H H).symm) ((a₁, a₂), b) (p, (w₁, w₂)) =
      ∑ m : H × H, K (a₁, m) (p, w₁) * K (a₂, b) (m, w₂) := by
  simp only [Matrix.mul_assoc, Coord.permMatrix_mul, Coord.mul_permMatrix, Equiv.symm_symm]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The passage of `𝖢 𝖢` through itself is the passage of a pair through a pair on the carriers.** -/
theorem stringCross_pairWord_eq_cPairCross :
    stringCross d (pairWord true) (pairWord true) =
      (hPairCross c).submatrix (Prod.map (pairCoords d) (pairCoords d)) (Prod.map (pairCoords d) (pairCoords d)) := by
  ext ⟨y', y⟩ ⟨x, x'⟩
  show stringCross d (pairWord true) (pairWord true) (y', y) (x, x') =
    hPairCross c (pairCoords d y', pairCoords d y) (pairCoords d x, pairCoords d x')
  rw [stringCross_append_right, hPairCross_eq]
  refine Eq.trans ?_ (pairCrossShape_apply _ (hostEquiv d (pairSplit d true y').1)
    (hostEquiv d (pairSplit d true y').2) (pairCoords d y) (pairCoords d x) (hostEquiv d (pairSplit d true x').1)
    (hostEquiv d (pairSplit d true x').2)).symm
  refine Fintype.sum_equiv (pairCoords d) _ _ fun z => ?_
  rw [stringCross_pairWord_eq_cab3 c, stringCross_pairWord_eq_cab3 c]
  rfl

end SymPlGH.Paper.Section15Steps
