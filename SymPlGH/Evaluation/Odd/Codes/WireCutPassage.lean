module

public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Evaluation.Odd.Codes.PointOpening
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.RestrictedProbePassageUnitary

/-!
# The passage of the matching cut as the cable of the passages of the cut wire and its dual (Lemma 15.17)

See Lemma 15.17.

A unitary passage `σ` of the cut wire `S` (coordinates `ι`) through `W`, whose dual passage (`dualPass σ`, the
blocks the adjoints of those of `σ`) is unitary, gives the passage of `C = S S^v = Matrix ι ι` through `W` as the
cable of the two (`WirePassage.cable`; blocks `σ_(i,a) σ_(j,b)ᴴ`). It is natural for the product of `C` by the
column orthonormality of the blocks of `σ` (the evaluation `S^v S → 1` passes), and for the unit by their row
orthonormality (the coevaluation passes). Naturality for the grade projections is the condition that the cable keeps
the grades (`WirePassage.KeepsGrades`). Naturality for the super flip follows when `σ` keeps the parity of the
coordinates (`WirePassage.KeepsParity`) and its blocks commute with each other and with their adjoints
(`WirePassage.BlocksCommute`): the blocks of the cable then commute and vanish between coordinates of different
parity. `WirePassage.toCutPassage` is the resulting passage of `C`.

A wire passage whose blocks commute with the range `J Jᴴ` of an isometry `J : W' → W` restricts to the range
(`WirePassage.restrict`), with all three conditions (`keepsGrades_restrict`, `keepsParity_restrict`,
`blocksCommute_restrict`), and its cable restricts to the cable of the restriction (`cable_block_restrict`). At a
letter opened over a reference of points by a magic array `c` (`pointOpening c hc`), a wire passage through the
letter commuting with the passage blocks of `c` (the wire passes the reference) gives the passage of `C` through
every block `(a, b)` of the opened letter (`WirePassage.pointCutPassage`), its restriction to the block by the source
identification `openingJ` (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Algebra.Super SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

section Dual

variable {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

/-- **The passage of the dual wire**: its blocks are the adjoints of the blocks of `σ`. -/
def dualPass (σ : Matrix (W × U) (U × W) ℂ) : Matrix (W × U) (U × W) ℂ :=
  Matrix.of fun p q => star (σ (q.2, p.2) (q.1, p.1))

theorem passageBlock_dualPass (σ : Matrix (W × U) (U × W) ℂ) (j b : U) :
    passageBlock (dualPass σ) j b = (passageBlock σ j b)ᴴ := by
  ext w z
  simp [passageBlock, dualPass, conjTranspose_apply]

/-- The blocks of an isometric passage are orthonormal along the columns. -/
theorem passageBlock_col (σ : Matrix (W × U) (U × W) ℂ) (h : σᴴ * σ = 1) (b t : U) :
    ∑ j, (passageBlock σ j b)ᴴ * passageBlock σ j t = if b = t then 1 else 0 := by
  ext z z'
  have e := congrFun (congrFun h (b, z)) (t, z')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  simp only [conjTranspose_apply] at e
  rw [Finset.sum_comm, e]
  by_cases hb : b = t
  · subst hb; simp [Matrix.one_apply]
  · simp [hb]

/-- The blocks of a coisometric passage are orthonormal along the rows. -/
theorem passageBlock_row (σ : Matrix (W × U) (U × W) ℂ) (h : σ * σᴴ = 1) (i j : U) :
    ∑ a, passageBlock σ i a * (passageBlock σ j a)ᴴ = if i = j then 1 else 0 := by
  ext z z'
  have e := congrFun (congrFun h (z, i)) (z', j)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  simp only [conjTranspose_apply] at e
  rw [e]
  by_cases hi : i = j
  · subst hi; simp [Matrix.one_apply]
  · simp [hi]

end Dual

variable (A : SuperCutAlgebra) (W : Type) [Fintype W] [DecidableEq W]

/-- **A passage of the cut wire through `W`**: unitary, with a unitary dual passage. -/
structure WirePassage where
  σ : Matrix (W × A.ι) (A.ι × W) ℂ
  iso : σᴴ * σ = 1
  coiso : σ * σᴴ = 1
  dual_iso : (dualPass σ)ᴴ * dualPass σ = 1
  dual_coiso : dualPass σ * (dualPass σ)ᴴ = 1

namespace WirePassage

variable {A W} (X : WirePassage A W)

/-- **The passage of `C = S S^v`**: the cable of the passages of the wire and of its dual. -/
def cable : Matrix (W × (A.ι × A.ι)) ((A.ι × A.ι) × W) ℂ := successiveCablePassage X.σ (dualPass X.σ)

theorem cable_block (v u : A.ι × A.ι) :
    passageBlock X.cable v u = passageBlock X.σ v.1 u.1 * (passageBlock X.σ v.2 u.2)ᴴ := by
  rw [cable, passageBlock_successiveCablePassage, passageBlock_dualPass]

theorem cable_unitary : X.cableᴴ * X.cable = 1 ∧ X.cable * X.cableᴴ = 1 :=
  successiveCablePassage_unitary X.σ (dualPass X.σ) X.iso X.coiso X.dual_iso X.dual_coiso

/-- The cable keeps the grades of `C`. -/
def KeepsGrades : Prop := ∀ g, MatrixPassNatural X.cable X.cable (flatMat A (A.gradeProj g))

/-- The wire passage keeps the parity of the coordinates. -/
def KeepsParity : Prop := ∀ a b, A.par a ≠ A.par b → passageBlock X.σ a b = 0

/-- The blocks of the wire passage commute with each other and with their adjoints. -/
def BlocksCommute : Prop :=
  ∀ a b c d, Commute (passageBlock X.σ a b) (passageBlock X.σ c d) ∧
    Commute (passageBlock X.σ a b) (passageBlock X.σ c d)ᴴ

theorem cable_mul : MatrixPassNatural (successiveCablePassage X.cable X.cable) X.cable (mulC A) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨i, k⟩ ⟨s, t⟩
  have lhs : ∑ w, mulC A w (s, t) • passageBlock X.cable (i, k) w =
      if s.2 = t.1 then passageBlock X.cable (i, k) (s.1, t.2) else 0 := by
    rw [Finset.sum_eq_single (s.1, t.2)]
    · by_cases hst : s.2 = t.1
      · simp [mulC, hst]
      · simp [mulC, hst]
    · intro w _ hw
      have : ¬ (w.1 = s.1 ∧ s.2 = t.1 ∧ t.2 = w.2) := fun hc => hw (Prod.ext hc.1 hc.2.2.symm)
      simp [mulC, this]
    · simp
  have rhs : ∑ w, mulC A (i, k) w • passageBlock (successiveCablePassage X.cable X.cable) w (s, t) =
      ∑ j, passageBlock X.cable (i, j) s * passageBlock X.cable (j, k) t := by
    simp only [Fintype.sum_prod_type, mulC, Matrix.of_apply, passageBlock_successiveCablePassage, ite_smul,
      one_smul, zero_smul, ite_and]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [lhs, rhs]
  simp only [cable_block]
  have e : ∑ j, passageBlock X.σ i s.1 * (passageBlock X.σ j s.2)ᴴ * (passageBlock X.σ j t.1 *
      (passageBlock X.σ k t.2)ᴴ) = passageBlock X.σ i s.1 * (∑ j, (passageBlock X.σ j s.2)ᴴ *
        passageBlock X.σ j t.1) * (passageBlock X.σ k t.2)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.mul_assoc]
  rw [e, passageBlock_col X.σ X.iso]
  by_cases hst : s.2 = t.1
  · simp [hst]
  · simp [hst]

theorem cable_unit : MatrixPassNatural (unitSwap W) X.cable (unitC A) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨i, j⟩ ⟨⟩
  have hu : passageBlock (unitSwap W) () () = 1 := by
    ext y z
    rfl
  rw [show (∑ w : Unit, unitC A (i, j) w • passageBlock (unitSwap W) w ()) =
      unitC A (i, j) () • passageBlock (unitSwap W) () () from Fintype.sum_unique _, hu]
  have lhs : ∑ w, unitC A w () • passageBlock X.cable (i, j) w = ∑ a, passageBlock X.cable (i, j) (a, a) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [unitC]
    · intro b _ hb
      simp [unitC, Ne.symm hb]
    · simp
  rw [lhs]
  simp only [cable_block]
  rw [passageBlock_row X.σ X.coiso]
  by_cases hij : i = j
  · simp [unitC, hij]
  · simp [unitC, hij]

theorem cable_block_zero (hp : X.KeepsParity) {v u : A.ι × A.ι} (h : parC A v ≠ parC A u) :
    passageBlock X.cable v u = 0 := by
  rw [cable_block]
  by_cases h1 : A.par v.1 = A.par u.1
  · have h2 : A.par v.2 ≠ A.par u.2 := fun h2 => h (by simp only [parC, h1, h2])
    rw [hp _ _ h2, Matrix.conjTranspose_zero, Matrix.mul_zero]
  · rw [hp _ _ h1, Matrix.zero_mul]

theorem cable_block_comm (hc : X.BlocksCommute) (v u v' u' : A.ι × A.ι) :
    Commute (passageBlock X.cable v u) (passageBlock X.cable v' u') := by
  rw [cable_block, cable_block]
  have hss : ∀ a b c d, Commute (passageBlock X.σ a b)ᴴ (passageBlock X.σ c d)ᴴ := fun a b c d => by
    have := ((hc a b c d).1).star_star
    simpa only [Matrix.star_eq_conjTranspose] using this
  refine Commute.mul_left ?_ ?_
  · exact Commute.mul_right (hc _ _ _ _).1 (hc _ _ _ _).2
  · exact Commute.mul_right (hc _ _ _ _).2.symm (hss _ _ _ _)

theorem cable_symm (hp : X.KeepsParity) (hc : X.BlocksCommute) :
    MatrixPassNatural (successiveCablePassage X.cable X.cable) (successiveCablePassage X.cable X.cable)
      (flipC A) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨v₁, v₂⟩ ⟨u₁, u₂⟩
  rw [Finset.sum_eq_single (u₂, u₁), Finset.sum_eq_single (v₂, v₁)]
  · simp only [flipC, Matrix.of_apply, and_self, ite_true, passageBlock_successiveCablePassage]
    rw [(X.cable_block_comm hc v₁ u₂ v₂ u₁).eq]
    by_cases h1 : parC A v₁ = parC A u₂
    · by_cases h2 : parC A v₂ = parC A u₁
      · rw [h1, h2, mul_comm (parC A u₁)]
      · rw [X.cable_block_zero hp h2, Matrix.zero_mul, smul_zero, smul_zero]
    · rw [X.cable_block_zero hp h1, Matrix.mul_zero, smul_zero, smul_zero]
  · intro w _ hw
    have : ¬ (v₁ = w.2 ∧ v₂ = w.1) := fun h => hw (Prod.ext h.2.symm h.1.symm)
    simp [flipC, this]
  · simp
  · intro w _ hw
    have : ¬ (w.1 = u₂ ∧ w.2 = u₁) := fun h => hw (Prod.ext h.1 h.2)
    simp [flipC, this]
  · simp

/-- **The passage of the matching cut from a passage of its wire** (Lemma 15.17). -/
def toCutPassage (hg : X.KeepsGrades) (hp : X.KeepsParity) (hc : X.BlocksCommute) : CutPassage A W where
  ρ := X.cable
  iso := X.cable_unitary.1
  coiso := X.cable_unitary.2
  mul := X.cable_mul
  unit := X.cable_unit
  grade := hg
  symm := X.cable_symm hp hc

theorem toCutPassage_ρ (hg : X.KeepsGrades) (hp : X.KeepsParity) (hc : X.BlocksCommute) :
    (X.toCutPassage hg hp hc).ρ = X.cable := rfl

/-! ### Restriction to the range of an isometry, and the blocks of an opened letter -/

section Restrict

variable {W' : Type} [Fintype W'] [DecidableEq W'] (J : Matrix W W' ℂ) (hJ : Jᴴ * J = 1)
  (hkeep : ∀ k l, Commute (passageBlock X.σ k l) (J * Jᴴ))

include hkeep in
theorem keep_adj (k l : A.ι) : Commute (passageBlock X.σ k l)ᴴ (J * Jᴴ) := by
  have h := (hkeep k l).star_star
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  exact h

include hJ in
/-- Restricted blocks multiply as the restriction of the product, when the first commutes with the range. -/
theorem restrict_mul {P Q : Matrix W W ℂ} (hP : Commute P (J * Jᴴ)) :
    (Jᴴ * P * J) * (Jᴴ * Q * J) = Jᴴ * (P * Q) * J := by
  calc (Jᴴ * P * J) * (Jᴴ * Q * J) = Jᴴ * (P * (J * Jᴴ)) * Q * J := by simp only [Matrix.mul_assoc]
    _ = Jᴴ * ((J * Jᴴ) * P) * Q * J := by rw [hP.eq]
    _ = (Jᴴ * J) * Jᴴ * P * Q * J := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.one_mul]; simp only [Matrix.mul_assoc]

theorem dualPass_restrict :
    dualPass (restrictProbePassage J X.σ) = restrictProbePassage J (dualPass X.σ) := by
  ext ⟨w, j⟩ ⟨b, z⟩
  have h := congrFun (congrFun (passageBlock_dualPass (restrictProbePassage J X.σ) j b) w) z
  have h' := congrFun (congrFun (restrictProbePassage_block J (dualPass X.σ) j b) w) z
  simp only [passageBlock] at h h'
  rw [h, h', restrictProbePassage_block, passageBlock_dualPass]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

include hJ in
theorem keeps_of_commute {P : Matrix W W ℂ} (hP : Commute P (J * Jᴴ)) (v : W' → ℂ) :
    ∃ w : W' → ℂ, P *ᵥ (J *ᵥ v) = J *ᵥ w := by
  refine ⟨(Jᴴ * P * J) *ᵥ v, ?_⟩
  have e : J = J * Jᴴ * J := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  calc P *ᵥ (J *ᵥ v) = (P * (J * Jᴴ) * J) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc P, ← e]
    _ = J *ᵥ ((Jᴴ * P * J) *ᵥ v) := by
        rw [hP.eq, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]

include hJ hkeep in
/-- **The restriction of a wire passage to the range of an isometry** commuting with its blocks. -/
def restrict : WirePassage A W' where
  σ := restrictProbePassage J X.σ
  iso := (restrictProbePassage_unitary J hJ X.σ X.iso fun k l v => keeps_of_commute J hJ (hkeep k l) v).1
  coiso := (restrictProbePassage_unitary J hJ X.σ X.iso fun k l v => keeps_of_commute J hJ (hkeep k l) v).2
  dual_iso := by
    rw [dualPass_restrict]
    refine (restrictProbePassage_unitary J hJ (dualPass X.σ) X.dual_iso fun k l v => ?_).1
    rw [passageBlock_dualPass]
    exact keeps_of_commute J hJ (X.keep_adj J hkeep k l) v
  dual_coiso := by
    rw [dualPass_restrict]
    refine (restrictProbePassage_unitary J hJ (dualPass X.σ) X.dual_iso fun k l v => ?_).2
    rw [passageBlock_dualPass]
    exact keeps_of_commute J hJ (X.keep_adj J hkeep k l) v

theorem restrict_block (k l : A.ι) :
    passageBlock (X.restrict J hJ hkeep).σ k l = Jᴴ * passageBlock X.σ k l * J :=
  restrictProbePassage_block J X.σ k l

/-- The cable of the restriction is the restriction of the cable. -/
theorem cable_block_restrict (v u : A.ι × A.ι) :
    passageBlock (X.restrict J hJ hkeep).cable v u = Jᴴ * passageBlock X.cable v u * J := by
  rw [cable_block, cable_block, restrict_block, restrict_block]
  have e : (Jᴴ * passageBlock X.σ v.2 u.2 * J)ᴴ = Jᴴ * (passageBlock X.σ v.2 u.2)ᴴ * J := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, restrict_mul J hJ (hkeep _ _)]

theorem keepsGrades_restrict (hg : X.KeepsGrades) : (X.restrict J hJ hkeep).KeepsGrades := fun g => by
  have h := (matrixPassNatural_iff_block _ _ _).mp (hg g)
  rw [matrixPassNatural_iff_block]
  intro v u
  simp only [cable_block_restrict]
  have e : ∀ (F : A.ι × A.ι → Matrix W W ℂ) (c : A.ι × A.ι → ℂ),
      ∑ w, c w • (Jᴴ * F w * J) = Jᴴ * (∑ w, c w • F w) * J := fun F c => by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e (passageBlock X.cable v) (fun w => flatMat A (A.gradeProj g) w u),
    e (fun w => passageBlock X.cable w u) (fun w => flatMat A (A.gradeProj g) v w), h v u]

theorem keepsParity_restrict (hp : X.KeepsParity) : (X.restrict J hJ hkeep).KeepsParity := fun a b h => by
  rw [restrict_block, hp a b h, Matrix.mul_zero, Matrix.zero_mul]

theorem blocksCommute_restrict (hc : X.BlocksCommute) : (X.restrict J hJ hkeep).BlocksCommute := fun a b c d => by
  simp only [restrict_block]
  have e : (Jᴴ * passageBlock X.σ c d * J)ᴴ = Jᴴ * (passageBlock X.σ c d)ᴴ * J := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  constructor
  · change _ * _ = _ * _
    rw [restrict_mul J hJ (hkeep _ _), restrict_mul J hJ (hkeep _ _), (hc a b c d).1.eq]
  · change _ * _ = _ * _
    rw [restrict_mul J hJ (hkeep _ _), restrict_mul J hJ (X.keep_adj J hkeep _ _), (hc a b c d).2.eq]

end Restrict

section Opening

variable {r : ℕ} (c : Matrix (W × Fin r) (Fin r × W) ℂ) (hc : CheckerboardBlockProjections c)
  (hcomm : ∀ k l a b, Commute (passageBlock X.σ k l) (passageBlock c b a))

include hcomm in
theorem keep_openingJ (a b : Fin r) (k l : A.ι) :
    Commute (passageBlock X.σ k l) (openingJ c hc a b * (openingJ c hc a b)ᴴ) := by
  rw [openingJ_range]
  exact hcomm k l a b

/-- **The passage of the wire through the block `(a, b)` of a letter opened over a reference of points**: the
restriction of the wire passage to the block, by the source identification `openingJ` (Lemma 15.17). -/
abbrev pointWire (a b : Fin r) :
    WirePassage A ((pointOpeningBim c hc).blockIdx (refPointChart r) a b) :=
  X.restrict (openingJ c hc a b) (openingJ_iso c hc a b) (X.keep_openingJ c hc hcomm a b)

/-- **The passage of the matching cut through the blocks of an opened letter** (Lemma 15.17): at every
block `(a, b)` the cable of the wire passage restricted to the block. -/
def pointCutPassage (hg : X.KeepsGrades) (hp : X.KeepsParity) (hcm : X.BlocksCommute) (a b : Fin r) :
    CutPassage A ((pointOpeningBim c hc).blockIdx (refPointChart r) a b) :=
  (X.pointWire c hc hcomm a b).toCutPassage
    (X.keepsGrades_restrict _ _ _ hg) (X.keepsParity_restrict _ _ _ hp) (X.blocksCommute_restrict _ _ _ hcm)

/-- The blocks of the passage of `C` through a block of the opened letter are the restrictions of the blocks of
the cable of the wire. -/
theorem pointCutPassage_block (hg : X.KeepsGrades) (hp : X.KeepsParity) (hcm : X.BlocksCommute) (a b : Fin r)
    (v u : A.ι × A.ι) :
    passageBlock (X.pointCutPassage c hc hcomm hg hp hcm a b).ρ v u =
      (openingJ c hc a b)ᴴ * passageBlock X.cable v u * openingJ c hc a b :=
  X.cable_block_restrict _ _ _ v u

end Opening

end WirePassage

end SymPlGH.Evaluation.Odd.Codes
