module

public import SymPlGH.Even.Record.ActionReaderPoint

/-!
# The code line as a carrier, and the slot images passing the reference through it

Section 13 (the regular product is braided
commutative, and each coordinate embedding `γ_i : D_s → K` intertwines the
passages).

* `CodeFamily.lineCarrier s`: the code `s` as a carrier of the family, passed by the code `t`
  through `cross t s`.
* `fusedPass_lineCarrier`: the fused passage through the line of `s` is the fused crossing with its
  carrier restricted to the points of `s`.
* `fusedRegular_absorbs_exchange`: the fused regular product absorbs the block exchange.
* `fusedSlotImages_pass`: the slot images of the points of `s` move from the left of a regular
  element to its right by the passage of the regular element through the line of `s`:
  `m (U ⊗ 1) = m (1 ⊗ U) c_Lᴴ`, with `c_L` the fused cable through the line.
* `compSlotImages_pass`: the same on a slot resolution, `m (γ_i ⊗ 1) = m (1 ⊗ γ_i) c_Dᴴ` with
  `c_D` the compressed passage of the frame through the line of `s`; entrywise,
  `L(h_(i,x)) = ∑ R(h_(i,x')) c_Dᴴ(·, x'; x, ·)` (`compSlotImage_leftMul_pass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The code `s` as a carrier of the family**: the code `t` passes the line of `s` by its
crossing `cross t s`. -/
def lineCarrier (s : σ) : F.Carrier (F.X s) where
  pass t := F.cross t s
  unitary t := F.unitary t s
  magic t := F.magic t s
  braid t u := F.braid t u s

/-- The pass of the line carrier is the crossing. -/
theorem lineCarrier_pass (s t : σ) : (F.lineCarrier s).pass t = F.cross t s := rfl

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The fused passage through the line of `s` is the restricted fused crossing.** -/
theorem fusedPass_lineCarrier (s : σ) :
    F.fusedPass (F.lineCarrier s) * ((1 : Matrix F.Pt F.Pt ℂ) ⊗ₖ (pointIncl F s)ᴴ) =
      ((pointIncl F s)ᴴ ⊗ₖ (1 : Matrix F.Pt F.Pt ℂ)) * F.fusedCross := by
  rw [matrixCarrierNaturality_iff_block]
  rintro ⟨t, a⟩ ⟨t', b⟩
  ext y ⟨u, z⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pointIncl, apply_ite star, star_one,
    star_zero]
  rw [CodeFamily.passageBlock_fusedPass, CodeFamily.passageBlock_fusedCross]
  by_cases hu : u = s
  · subst hu
    rw [Finset.sum_eq_single z (fun y' _ hy => by
        have : (⟨u, z⟩ : F.Pt) ≠ ⟨u, y'⟩ := fun e => hy (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
        simp [this]) (by simp),
      Finset.sum_eq_single (⟨u, y⟩ : F.Pt) (fun c _ hc => by simp [hc]) (by simp)]
    simp only [ite_true, mul_one, one_mul]
    by_cases ht : t' = t
    · subst ht
      rw [CodeFamily.carrierBlock_mk, CodeFamily.fusedBlock_mk, blockDiagonal'_apply_eq]
      rfl
    · rw [F.carrierBlock_ne _ ht, F.fusedBlock_ne ht]
      rfl
  · have h1 : ∀ y' : F.X s, ¬ ((⟨u, z⟩ : F.Pt) = ⟨s, y'⟩) := fun y' e => hu (congrArg Sigma.fst e)
    simp only [h1, ite_false, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (⟨s, y⟩ : F.Pt) (fun c _ hc => by simp [hc]) (by simp)]
    simp only [ite_true, one_mul]
    by_cases ht : t' = t
    · subst ht
      rw [CodeFamily.fusedBlock_mk]
      exact (blockDiagonal'_apply_ne _ y z (Ne.symm hu)).symm
    · rw [F.fusedBlock_ne ht]
      rfl

variable {n : ℕ}

local notation "Mr" => physicalRegularProduct (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural
local notation "T" => physicalCableBlockExchange (n := n) F.fR F.fR_square F.fR_braid

/-- **The fused regular product absorbs the block exchange** (Section 13, braided commutativity). -/
theorem fusedRegular_absorbs_exchange : Mr * T = Mr := by
  have fixCopy := physicalCableBlockExchange_copy (n := n) F.fR F.fR_square F.fR_braid F.fR_fix
  have fixProduct : (physicalCableCopy (n := n) F.fR F.fR_square F.fR_braid)ᴴ * T =
      (physicalCableCopy (n := n) F.fR F.fR_square F.fR_braid)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,
      physicalCableBlockExchange_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint]
      using congrArg Matrix.conjTranspose fixCopy
  change (Subtype.val (physicalDistinctTupleProjection (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint
      F.fR_fix F.fR_natural) * (physicalCableCopy (n := n) F.fR F.fR_square F.fR_braid)ᴴ) * T = _
  rw [Matrix.mul_assoc, fixProduct]
  rfl

/-- The fused slot points at a slot, as the columns of a matrix indexed by the points. -/
def fusedSlotCols (j : Fin (n + 2)) : Matrix (Fin (n + 2) → F.Pt) F.Pt ℂ :=
  Matrix.of fun v c => F.fusedSlotPoint c j v ()

/-- The one-wire basis points, as the columns of a matrix indexed by the points. -/
def oneWireCols : Matrix (Fin 1 → F.Pt) F.Pt ℂ :=
  Matrix.of fun w c => oneWireBasisPoint (fun _ : Fin 1 => c) w ()

/-- The fused slot columns, in closed form. -/
theorem fusedSlotCols_eq (j : Fin (n + 2)) :
    fusedSlotCols F j = physicalRegularSlotMap (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint
      F.fR_fix F.fR_natural j * oneWireCols F := by
  ext v c
  rfl

/-- The one-wire columns pass through the ordered cable passage. -/
theorem oneWireCols_pass {H : Type} [Fintype H] [DecidableEq H] (p : Matrix (H × F.Pt) (F.Pt × H) ℂ) :
    orderedCablePassage p 1 * (oneWireCols F ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ oneWireCols F) * p := by
  rw [orderedCablePassage_one]
  ext ⟨v, w⟩ ⟨c, v'⟩
  have hw : w = fun _ => w 0 := funext fun i => by rw [Subsingleton.elim i 0]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, oneWireCols, oneWireBasisPoint,
    reindexMatrixPassage]
  rw [Finset.sum_eq_single v (fun b _ hb => Finset.sum_eq_zero fun x _ => by simp [Ne.symm hb])
    (by simp)]
  rw [Finset.sum_eq_single (w 0) (fun b _ hb => by
    have : ¬ (w = fun _ => b) := fun e => hb (by rw [e])
    simp [this]) (by simp)]
  rw [← hw]
  simp only [↓reduceIte]
  rfl

/-- The passage of one wire of the fused code through the frame on `n + 2` slots. -/
abbrev fusedFramePass (n : ℕ) : Matrix ((Fin (n + 2) → F.Pt) × F.Pt) (F.Pt × (Fin (n + 2) → F.Pt)) ℂ :=
  (orderedCablePassage F.fusedCross (n + 2))ᴴ

/-- **The fused slot images pass the regular product** (Lemma 13.19): moving the slot image of a
point from the left of a regular element to its right is the passage of the element through the
point's wire. -/
theorem fusedSlotCols_pass (j : Fin (n + 2)) :
    Mr * (fusedSlotCols F j ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      Mr * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ fusedSlotCols F j) *
        fusedFramePass F n := by
  have slot := (F.fused.single ()).slotMap_passNatural () (F.fused.frameCarrier () n) n j
  have hT : T = orderedCablePassage (fusedFramePass F n) (n + 2) :=
    F.fused.physicalCableBlockExchange_eq_frame () n
  have slot' : orderedCablePassage (fusedFramePass F n) (n + 2) *
      (physicalRegularSlotMap (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
        F.fR_natural j ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ
        physicalRegularSlotMap (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
          F.fR_natural j) * orderedCablePassage (fusedFramePass F n) 1 := slot
  have one := oneWireCols_pass F (fusedFramePass F n)
  have absorb := fusedRegular_absorbs_exchange (n := n) F
  rw [hT] at absorb
  rw [fusedSlotCols_eq, ← kron_one_mul_kron_one, ← one_kron_mul_one_kron]
  conv_lhs => rw [← absorb]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (orderedCablePassage (fusedFramePass F n) (n + 2)), slot',
    Matrix.mul_assoc, one]
  simp only [Matrix.mul_assoc]

/-- **Restriction of the frame passage to the points of one code**: the passage of a wire of the
fused code through the frame, restricted to the points of `s`, is the inverse of the fused cable
through the line of `s`. -/
theorem framePass_pointIncl (s : σ) :
    fusedFramePass F n * (pointIncl F s ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ pointIncl F s) *
        (F.fusedCable (F.lineCarrier s) n)ᴴ := by
  have h := orderedCablePassage_carrierNaturality F.fusedCross (F.fusedPass (F.lineCarrier s))
    (pointIncl F s)ᴴ (fusedPass_lineCarrier F s) (n + 2)
  simp only at h
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h'
  exact h'.symm

/-- **The fused slot images of the points of `s` pass the regular product through the line of
`s`**: `m (U ⊗ 1) = m (1 ⊗ U) c_Lᴴ`. -/
theorem fusedSlotImages_pass (s : σ) (j : Fin (n + 2)) :
    Mr * ((fusedSlotCols F j * pointIncl F s) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      Mr * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ (fusedSlotCols F j * pointIncl F s)) *
        (F.fusedCable (F.lineCarrier s) n)ᴴ := by
  rw [← kron_one_mul_kron_one, ← Matrix.mul_assoc, fusedSlotCols_pass, Matrix.mul_assoc _ _
    (pointIncl F s ⊗ₖ 1), framePass_pointIncl, ← one_kron_mul_one_kron]
  simp only [Matrix.mul_assoc]

/-- The fused slot columns are supported on the code projection. -/
theorem fusedSlotCols_supported (j : Fin (n + 2)) :
    F.fQ n * fusedSlotCols F j = fusedSlotCols F j := by
  ext v c
  have h := congrFun (congrFun (F.fusedSlotPoint_supported c j) v) ()
  simpa [Matrix.mul_apply, fusedSlotCols] using h

variable {F} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- The compressed images of the points of `s` at the slot `j`, as the columns of a matrix. -/
def compSlotCols (s : σ) (j : Fin (n + 2)) : Matrix (Fin k) (F.X s) ℂ :=
  R.ιᴴ * ((F.sectorMat sort)ᴴ * (fusedSlotCols F j * pointIncl F s))

/-- The entries of the composed slot columns are the composed slot images. -/
theorem compSlotCols_apply (s : σ) (j : Fin (n + 2)) (t : Fin k) (x : F.X s) :
    compSlotCols R s j t x = F.compSlotImage sort R ⟨s, x⟩ j t () := by
  have e : fusedSlotCols F j * pointIncl F s = Matrix.of fun v (x : F.X s) => F.fusedSlotPoint ⟨s, x⟩ j v () := by
    ext v x
    simp [Matrix.mul_apply, fusedSlotCols, pointIncl]
  rw [compSlotCols, e]
  simp only [CodeFamily.compSlotImage, Matrix.mul_apply, Matrix.of_apply]

/-- The compressed frame product through the fused regular product. -/
theorem compMulOf_eq_regular :
    F.compMulOf sort R.ι = R.ιᴴ * (F.sectorMat sort)ᴴ * Mr *
      ((F.sectorMat sort * R.ι) ⊗ₖ (F.sectorMat sort * R.ι)) := by
  rw [R.compMulOf_eq, F.frameMul_eq_sectorMat sort, CodeFamily.regularMul_eq (F := F) (n := n),
    Matrix.mul_kronecker_mul, ← Matrix.mul_assoc (R.ιᴴ * (F.sectorMat sort)ᴴ) (F.fQ n),
    R.adj_sectorAdj_regular]
  simp only [Matrix.mul_assoc]

/-- The regular map commutes with the sort projection. -/
theorem regular_sort_kron :
    Mr * (F.sortProjection sort ⊗ₖ F.sortProjection sort) = F.sortProjection sort * Mr := by
  rw [CodeFamily.regularMul_eq (F := F) (n := n), Matrix.mul_assoc, F.fusedMul_kronecker_sector sort,
    ← Matrix.mul_assoc, F.fusedRegular_sortProjection n sort, Matrix.mul_assoc]


section Compress

variable {Hf Tf Kf Xf : Type} [Fintype Hf] [DecidableEq Hf] [Fintype Tf] [DecidableEq Tf]
  [Fintype Kf] [DecidableEq Kf] [Fintype Xf] [DecidableEq Xf]

omit [Fintype Hf] [DecidableEq Hf] [Fintype Tf] [DecidableEq Tf] [Fintype Kf] [DecidableEq Kf]
  [Fintype Xf] [DecidableEq Xf] in
/-- The Kronecker product `(P * Y) ⊗ V` is `(P ⊗ V) * (Y ⊗ 1)`. -/
theorem kron_mul_left_split {A B C D E : Type} [Fintype B] [Fintype D] [DecidableEq D]
    (P : Matrix A B ℂ) (Y : Matrix B C ℂ) (V : Matrix E D ℂ) :
    (P * Y) ⊗ₖ V = (P ⊗ₖ V) * (Y ⊗ₖ (1 : Matrix D D ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Compression of the passage of the fused slot images** (the matrix algebra of
`compSlotCols_pass`): from the fused identity `m (U ⊗ 1) = m (1 ⊗ U) c_Lᴴ`, the sector `J`, the
coordinates `ι` of the regular range and the commutations of the cables with the sort and range
projections. -/
theorem compressed_pass_of_fused (M : Matrix Hf (Hf × Hf) ℂ) (J : Matrix Hf Tf ℂ) (ι : Matrix Tf Kf ℂ)
    (Λ Q : Matrix Hf Hf ℂ) (U : Matrix Hf Xf ℂ) (fC : Matrix (Xf × Hf) (Hf × Xf) ℂ)
    (Fr : Matrix (Xf × Tf) (Tf × Xf) ℂ)
    (hJJ : J * Jᴴ = Λ) (hJs : Λ * J = J) (hJΛ : Jᴴ * Λ = Jᴴ) (hrs : ι * ιᴴ * Jᴴ = Jᴴ * Q)
    (hiso : ιᴴ * ι = 1) (hQU : Q * U = U) (hMΛ : M * (Λ ⊗ₖ Λ) = Λ * M)
    (hsec : (Λ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * fCᴴ = fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ Λ))
    (hcomm : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Xf Xf ℂ)) * Frᴴ = Frᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (ι * ιᴴ)))
    (hFr : Frᴴ = (Jᴴ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ J))
    (fused : M * (U ⊗ₖ (1 : Matrix Hf Hf ℂ)) = M * ((1 : Matrix Hf Hf ℂ) ⊗ₖ U) * fCᴴ) :
    (ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι))) * ((ιᴴ * (Jᴴ * U)) ⊗ₖ (1 : Matrix Kf Kf ℂ)) =
      (ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι))) * ((1 : Matrix Kf Kf ℂ) ⊗ₖ (ιᴴ * (Jᴴ * U))) *
        ((ιᴴ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * Frᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι)) := by
  have hAγ : J * ι * (ιᴴ * (Jᴴ * U)) = Λ * U := by
    calc J * ι * (ιᴴ * (Jᴴ * U)) = J * ((ι * ιᴴ * Jᴴ) * U) := by simp only [Matrix.mul_assoc]
      _ = J * (Jᴴ * (Q * U)) := by rw [hrs, Matrix.mul_assoc]
      _ = Λ * U := by rw [hQU, ← Matrix.mul_assoc, hJJ]
  have hΛA : Λ * (J * ι) = J * ι := by rw [← Matrix.mul_assoc, hJs]
  have hfused : ∀ Z : Matrix (Xf × Hf) (Xf × Kf) ℂ,
      M * ((U ⊗ₖ (1 : Matrix Hf Hf ℂ)) * Z) =
        M * (((1 : Matrix Hf Hf ℂ) ⊗ₖ U) * (fCᴴ * Z)) := by
    intro Z
    rw [← Matrix.mul_assoc, fused]
    simp only [Matrix.mul_assoc]
  have lhs : (ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι))) * ((ιᴴ * (Jᴴ * U)) ⊗ₖ (1 : Matrix Kf Kf ℂ)) =
      ιᴴ * (Jᴴ * (M * (((1 : Matrix Hf Hf ℂ) ⊗ₖ U) *
        (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι)))))) := by
    calc (ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι))) * ((ιᴴ * (Jᴴ * U)) ⊗ₖ (1 : Matrix Kf Kf ℂ))
        = ιᴴ * (Jᴴ * (M * ((J * ι * (ιᴴ * (Jᴴ * U))) ⊗ₖ (J * ι * (1 : Matrix Kf Kf ℂ))))) := by
          rw [Matrix.mul_assoc _ ((J * ι) ⊗ₖ (J * ι)), ← Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc]
      _ = ιᴴ * (Jᴴ * (M * ((Λ ⊗ₖ Λ) * (U ⊗ₖ (J * ι))))) := by
          rw [hAγ, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hΛA]
      _ = ιᴴ * (Jᴴ * (M * ((U ⊗ₖ (1 : Matrix Hf Hf ℂ)) * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι))))) := by
          rw [← Matrix.mul_assoc M, hMΛ, Matrix.mul_assoc Λ, ← Matrix.mul_assoc Jᴴ, hJΛ,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [hfused]
  have e1 : ∀ Z : Matrix (Tf × Xf) (Xf × Kf) ℂ,
      ((J * ι) ⊗ₖ (J * ι)) * (((1 : Matrix Kf Kf ℂ) ⊗ₖ (ιᴴ * (Jᴴ * U))) *
        ((ιᴴ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * Z)) = ((J * (ι * ιᴴ)) ⊗ₖ (Λ * U)) * Z := by
    intro Z
    rw [← Matrix.mul_assoc ((1 : Matrix Kf Kf ℂ) ⊗ₖ (ιᴴ * (Jᴴ * U))), ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hAγ,
      Matrix.mul_assoc J]
  have e2 : ((J * (ι * ιᴴ)) ⊗ₖ (Λ * U)) * (Frᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι)) =
      (J ⊗ₖ (Λ * U)) * (Frᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι)) := by
    rw [kron_mul_left_split, Matrix.mul_assoc, ← Matrix.mul_assoc ((ι * ιᴴ) ⊗ₖ (1 : Matrix Xf Xf ℂ)),
      hcomm, Matrix.mul_assoc Frᴴ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc ι,
      hiso, Matrix.mul_one]
  have e3 : (J ⊗ₖ (Λ * U)) * (Frᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι)) =
      ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)) * (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι))) := by
    rw [hFr]
    calc (J ⊗ₖ (Λ * U)) * ((Jᴴ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ J) *
          ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι))
        = ((J * Jᴴ) ⊗ₖ (Λ * U * (1 : Matrix Xf Xf ℂ))) * (fCᴴ * (((1 : Matrix Xf Xf ℂ) ⊗ₖ J) *
            ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι))) := by
          rw [Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)) * ((Λ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * fCᴴ *
            (((1 : Matrix Xf Xf ℂ) ⊗ₖ J) * ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι))) := by
          rw [hJJ, Matrix.mul_one, Matrix.mul_assoc (Λ ⊗ₖ (1 : Matrix Xf Xf ℂ)),
            ← Matrix.mul_assoc ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)), ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul]
          simp only [Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
          rw [hsec, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.one_mul, hΛA]
  have e4 : ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)) * (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι))) =
      (Λ ⊗ₖ Λ) * (((1 : Matrix Hf Hf ℂ) ⊗ₖ U) * (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι)))) := by
    calc ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)) * (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι)))
        = ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)) * (fCᴴ * (((1 : Matrix Xf Xf ℂ) ⊗ₖ Λ) *
            ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι)))) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hΛA]
      _ = ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)) * ((Λ ⊗ₖ (1 : Matrix Xf Xf ℂ)) *
            (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι)))) := by
          rw [← Matrix.mul_assoc fCᴴ, ← hsec, Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_assoc ((1 : Matrix Hf Hf ℂ) ⊗ₖ (Λ * U)), ← Matrix.mul_assoc (Λ ⊗ₖ Λ),
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_one]
  have rhs : (ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι))) * ((1 : Matrix Kf Kf ℂ) ⊗ₖ (ιᴴ * (Jᴴ * U))) *
        ((ιᴴ ⊗ₖ (1 : Matrix Xf Xf ℂ)) * Frᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ ι)) =
      ιᴴ * (Jᴴ * (M * (((1 : Matrix Hf Hf ℂ) ⊗ₖ U) *
        (fCᴴ * ((1 : Matrix Xf Xf ℂ) ⊗ₖ (J * ι)))))) := by
    simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, e4, ← Matrix.mul_assoc M, hMΛ, Matrix.mul_assoc Λ, ← Matrix.mul_assoc Jᴴ, hJΛ]
  rw [lhs, rhs]

end Compress

/-- **The compressed slot images pass the reference through the line of `s`**
(Lemmas 13.19 and 13.23): `m (γ_j ⊗ 1) = m (1 ⊗ γ_j) c_Dᴴ`, with `c_D` the compressed passage of the frame
through the line of `s`. -/
theorem compSlotCols_pass (s : σ) (j : Fin (n + 2)) :
    F.compMulOf sort R.ι * (compSlotCols R s j ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ compSlotCols R s j) *
        (F.compPass (F.lineCarrier s) sort R.ι)ᴴ := by
  have hsec := congrArg Matrix.conjTranspose (F.fusedCable_sector (F.lineCarrier s) sort)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    CodeFamily.sortProjection_adjoint] at hsec
  have hcomm := congrArg Matrix.conjTranspose (R.comm (F.lineCarrier s))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at hcomm
  have hFr : (F.framePassage (F.lineCarrier s) sort)ᴴ =
      ((F.sectorMat sort)ᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * (F.fusedCable (F.lineCarrier s) n)ᴴ *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ F.sectorMat sort) := by
    rw [F.framePassage_eq_fused (F.lineCarrier s) sort]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hcD : (F.compPass (F.lineCarrier s) sort R.ι)ᴴ =
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * (F.framePassage (F.lineCarrier s) sort)ᴴ *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ι) := by
    simp only [CodeFamily.compPass, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hQU : F.fQ n * (fusedSlotCols F j * pointIncl F s) = fusedSlotCols F j * pointIncl F s := by
    rw [← Matrix.mul_assoc, fusedSlotCols_supported]
  rw [compMulOf_eq_regular, hcD]
  exact compressed_pass_of_fused _ (F.sectorMat sort) R.ι (F.sortProjection sort) (F.fQ n) _
    (F.fusedCable (F.lineCarrier s) n) (F.framePassage (F.lineCarrier s) sort)
    (F.sectorMat_range sort) (CodeFamily.sort_sectorMat F sort) (CodeFamily.sectorMat_adj_sort F sort)
    R.range_sectorAdj R.iso hQU regular_sort_kron hsec hcomm hFr (fusedSlotImages_pass F s j)

end SymPlGH.Even.Record
