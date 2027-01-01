module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFamily

/-!
# The cross laws of a family of sub-codes (Section 15)

See Section 15.

A passage `R` of a code through a word compressed along an isometry `u` of the code is `cabCompress u R`; its blocks
are combinations of the blocks of `R` (`passageBlock_cabCompress`), and the restriction of a compressed passage to a
compressed range is the compression of the restriction (`restrictProbePassage_cabCompress`). A restriction of a
passage that keeps the range `u uᴴ` and whose blocks commute with `E (w wᴴ) Eᴴ` commutes with the two ranges
(`restrictProbePassage_comm_ranges`).

`CrossLaws.ofSub`: a family of codes whose codes are compressions of the codes of a family along isometries, with the
passages compressed, has the cross laws when the passages of the first family keep the compressed ranges and the
laws of the first family hold at the words and the ranges of the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Compress

variable {X H H' : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']

/-- **A passage compressed on both sides**: `(w ⊗ u)ᴴ N (u ⊗ w)`. -/
def cabCompress₂ {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (w : Matrix Y Y' ℂ)
    (u : Matrix H H' ℂ) (N : Matrix (Y × H) (H × Y) ℂ) : Matrix (Y' × H') (H' × Y') ℂ :=
  (w ⊗ₖ u)ᴴ * N * (u ⊗ₖ w)

/-- The blocks of a passage compressed on both sides. -/
theorem passageBlock_cabCompress₂ {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (w : Matrix Y Y' ℂ) (u : Matrix H H' ℂ) (N : Matrix (Y × H) (H × Y) ℂ) (b b' : H') :
    passageBlock (cabCompress₂ w u N) b b' =
      ∑ c, ∑ c', (star (u c b) * u c' b') • (wᴴ * passageBlock N c c' * w) := by
  ext y z
  simp only [passageBlock, cabCompress₂, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs => enter [2, c', 2, y₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, c']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun y₁ _ =>
    Finset.sum_congr rfl fun x₁ _ => ?_
  ring

/-- **A passage compressed along an isometry of the code**: `(1 ⊗ u)ᴴ R (u ⊗ 1)`. -/
abbrev cabCompress (u : Matrix H H' ℂ) (R : Matrix (X × H) (H × X) ℂ) : Matrix (X × H') (H' × X) ℂ :=
  cabCompress₂ (1 : Matrix X X ℂ) u R

/-- The blocks of a compressed passage are combinations of the blocks of the passage. -/
theorem passageBlock_cabCompress (u : Matrix H H' ℂ) (R : Matrix (X × H) (H × X) ℂ) (b b' : H') :
    passageBlock (cabCompress u R) b b' = ∑ c, ∑ c', (star (u c b) * u c' b') • passageBlock R c c' := by
  rw [passageBlock_cabCompress₂]
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Two passages with blocks intertwined by a matrix stay intertwined after compression by one isometry. -/
theorem passageBlock_cabCompress_inter {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (u : Matrix H H' ℂ) (R : Matrix (Y × H) (H × Y) ℂ) (R' : Matrix (Y' × H) (H × Y') ℂ) (A : Matrix Y Y' ℂ)
    (h : ∀ c c', passageBlock R c c' * A = A * passageBlock R' c c') (b b' : H') :
    passageBlock (cabCompress u R) b b' * A = A * passageBlock (cabCompress u R') b b' := by
  rw [passageBlock_cabCompress, passageBlock_cabCompress]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, h]

/-- A passage is determined by its blocks. -/
theorem ext_passageBlock {Y : Type} {M M' : Matrix (Y × H) (H × Y) ℂ}
    (h : ∀ a b, passageBlock M a b = passageBlock M' a b) : M = M' := by
  ext ⟨y, a⟩ ⟨b, z⟩
  exact congrFun (congrFun (h a b) y) z

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The restriction of a compressed passage to a compressed range is the compression of the restriction.** -/
theorem restrictProbePassage_cabCompress (E : Matrix X Y ℂ) (w : Matrix Y Y' ℂ) (u : Matrix H H' ℂ)
    (R : Matrix (X × H) (H × X) ℂ) :
    restrictProbePassage (E * w) (cabCompress u R) = cabCompress₂ w u (restrictProbePassage E R) := by
  refine ext_passageBlock fun b b' => ?_
  rw [restrictProbePassage_block, passageBlock_cabCompress, passageBlock_cabCompress₂]
  simp only [restrictProbePassage_block, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_mul, Matrix.mul_assoc]

/-- Right multiplication by `1 ⊗ A` multiplies every block on the right. -/
theorem passageBlock_mul_one_kronecker (M : Matrix (Y × H) (H × Y) ℂ) (A : Matrix Y Y ℂ) (a b : H) :
    passageBlock (M * ((1 : Matrix H H ℂ) ⊗ₖ A)) a b = passageBlock M a b * A := by
  ext y z
  simp [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- Left multiplication by `A ⊗ 1` multiplies every block on the left. -/
theorem passageBlock_kronecker_one_mul (M : Matrix (Y × H) (H × Y) ℂ) (A : Matrix Y Y ℂ) (a b : H) :
    passageBlock ((A ⊗ₖ (1 : Matrix H H ℂ)) * M) a b = A * passageBlock M a b := by
  ext y z
  simp [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- **A restricted passage keeping the range of the code and with blocks commuting with the range `E (w wᴴ) Eᴴ`
commutes with the two ranges.** -/
theorem restrictProbePassage_comm_ranges (E : Matrix X Y ℂ) (hE : Eᴴ * E = 1) (w : Matrix Y Y' ℂ)
    (u : Matrix H H' ℂ) (R : Matrix (X × H) (H × X) ℂ)
    (hR : ∀ c c', passageBlock R c c' * (E * (w * wᴴ) * Eᴴ) = (E * (w * wᴴ) * Eᴴ) * passageBlock R c c')
    (hkeep : MatrixPassNatural R R (u * uᴴ)) :
    restrictProbePassage E R * ((u * uᴴ) ⊗ₖ (w * wᴴ)) = ((w * wᴴ) ⊗ₖ (u * uᴴ)) * restrictProbePassage E R := by
  have hs : MatrixPassNatural (restrictProbePassage E R) (restrictProbePassage E R) (u * uᴴ) :=
    MatrixPassNatural.restrictProbe hkeep E
  have ht : restrictProbePassage E R * ((1 : Matrix H H ℂ) ⊗ₖ (w * wᴴ)) =
      ((w * wᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * restrictProbePassage E R := by
    refine ext_passageBlock fun c c' => ?_
    rw [passageBlock_mul_one_kronecker, passageBlock_kronecker_one_mul, restrictProbePassage_block]
    have e1 : Eᴴ * passageBlock R c c' * E * (w * wᴴ) =
        Eᴴ * (passageBlock R c c' * (E * (w * wᴴ) * Eᴴ)) * E := by
      simp only [Matrix.mul_assoc, hE, Matrix.mul_one]
    have e2 : (w * wᴴ) * (Eᴴ * passageBlock R c c' * E) =
        Eᴴ * ((E * (w * wᴴ) * Eᴴ) * passageBlock R c c') * E := by
      simp only [← Matrix.mul_assoc, hE, Matrix.one_mul]
    rw [e1, e2, hR]
  have split : (u * uᴴ) ⊗ₖ (w * wᴴ) = ((u * uᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ (w * wᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have split' : (w * wᴴ) ⊗ₖ (u * uᴴ) = ((w * wᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ (u * uᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unfold MatrixPassNatural at hs
  rw [split, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, split']
  refine congrArg (fun t => t * _) ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

end Compress

section Laws

variable {Hs Ht Hs' Ht' : Type} [Fintype Hs] [DecidableEq Hs] [Fintype Ht] [DecidableEq Ht] [Fintype Hs']
  [DecidableEq Hs'] [Fintype Ht'] [DecidableEq Ht']

/-- An isometry absorbs the range on the left of its adjoint, in tensor products. -/
theorem kronecker_adj_absorb (a : Matrix Hs Hs' ℂ) (b : Matrix Ht Ht' ℂ) (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) :
    (a ⊗ₖ b)ᴴ * ((a * aᴴ) ⊗ₖ (b * bᴴ)) = (a ⊗ₖ b)ᴴ := by
  rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, hb,
    Matrix.one_mul, Matrix.one_mul]

/-- `(a ⊗ b)(a ⊗ b)ᴴ = (a aᴴ) ⊗ (b bᴴ)`. -/
theorem kronecker_mul_adj (a : Matrix Hs Hs' ℂ) (b : Matrix Ht Ht' ℂ) :
    (a ⊗ₖ b) * (a ⊗ₖ b)ᴴ = (a * aᴴ) ⊗ₖ (b * bᴴ) := by
  rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- **The symmetry of compressed crossings** from the symmetry of the crossings when the crossings commute with the
ranges of the isometries. -/
theorem symm_cabCompress (vs : Matrix Hs Hs' ℂ) (vt : Matrix Ht Ht' ℂ) (hvs : vsᴴ * vs = 1) (hvt : vtᴴ * vt = 1)
    (Nts : Matrix (Hs × Ht) (Ht × Hs) ℂ) (Nst : Matrix (Ht × Hs) (Hs × Ht) ℂ) (Pt : Matrix Ht Ht ℂ)
    (Ps : Matrix Hs Hs ℂ)
    (cts : Nts * ((vt * vtᴴ) ⊗ₖ (vs * vsᴴ)) = ((vs * vsᴴ) ⊗ₖ (vt * vtᴴ)) * Nts)
    (cst : Nst * ((vs * vsᴴ) ⊗ₖ (vt * vtᴴ)) = ((vt * vtᴴ) ⊗ₖ (vs * vsᴴ)) * Nst)
    (h : Nts * (Pt ⊗ₖ Ps) = Nstᴴ * (Pt ⊗ₖ Ps)) :
    cabCompress₂ vs vt Nts * ((vtᴴ * Pt * vt) ⊗ₖ (vsᴴ * Ps * vs)) =
      (cabCompress₂ vt vs Nst)ᴴ * ((vtᴴ * Pt * vt) ⊗ₖ (vsᴴ * Ps * vs)) := by
  have hK : (vtᴴ * Pt * vt) ⊗ₖ (vsᴴ * Ps * vs) = (vt ⊗ₖ vs)ᴴ * (Pt ⊗ₖ Ps) * (vt ⊗ₖ vs) := by
    rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have cst' : ((vs * vsᴴ) ⊗ₖ (vt * vtᴴ)) * Nstᴴ = Nstᴴ * ((vt * vtᴴ) ⊗ₖ (vs * vsᴴ)) := by
    have e := congrArg conjTranspose cst
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose] using e
  unfold cabCompress₂
  rw [hK]
  calc (vs ⊗ₖ vt)ᴴ * Nts * (vt ⊗ₖ vs) * ((vt ⊗ₖ vs)ᴴ * (Pt ⊗ₖ Ps) * (vt ⊗ₖ vs))
      = (vs ⊗ₖ vt)ᴴ * (Nts * ((vt ⊗ₖ vs) * (vt ⊗ₖ vs)ᴴ)) * (Pt ⊗ₖ Ps) * (vt ⊗ₖ vs) := by
        simp only [Matrix.mul_assoc]
    _ = (vs ⊗ₖ vt)ᴴ * ((vs * vsᴴ) ⊗ₖ (vt * vtᴴ)) * (Nts * (Pt ⊗ₖ Ps)) * (vt ⊗ₖ vs) := by
        rw [kronecker_mul_adj, cts]; simp only [Matrix.mul_assoc]
    _ = (vs ⊗ₖ vt)ᴴ * (Nstᴴ * ((vt ⊗ₖ vs) * (vt ⊗ₖ vs)ᴴ)) * (Pt ⊗ₖ Ps) * (vt ⊗ₖ vs) := by
        rw [kronecker_adj_absorb vs vt hvs hvt, h, kronecker_mul_adj, ← cst']
        simp only [← Matrix.mul_assoc]
        rw [kronecker_adj_absorb vs vt hvs hvt]
    _ = ((vt ⊗ₖ vs)ᴴ * Nst * (vs ⊗ₖ vt))ᴴ * ((vt ⊗ₖ vs)ᴴ * (Pt ⊗ₖ Ps) * (vt ⊗ₖ vs)) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The self-crossing of a compressed code fixes its coproduct** when the self-crossing commutes with the range of
the isometry and fixes the coproduct of the code. -/
theorem comm_cabCompress (v : Matrix Hs Hs' ℂ) (hv : vᴴ * v = 1) (N : Matrix (Hs × Hs) (Hs × Hs) ℂ)
    (m : Matrix Hs (Hs × Hs) ℂ) (κ : ℂ)
    (c : N * ((v * vᴴ) ⊗ₖ (v * vᴴ)) = ((v * vᴴ) ⊗ₖ (v * vᴴ)) * N) (h : N * mᴴ = mᴴ) :
    cabCompress₂ v v N * (κ • (vᴴ * m * (v ⊗ₖ v)))ᴴ = (κ • (vᴴ * m * (v ⊗ₖ v)))ᴴ := by
  unfold cabCompress₂
  rw [conjTranspose_smul, Matrix.mul_smul]
  congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  have e : (v ⊗ₖ v) * ((v ⊗ₖ v)ᴴ * (mᴴ * v)) = ((v * vᴴ) ⊗ₖ (v * vᴴ)) * (mᴴ * v) := by
    rw [← Matrix.mul_assoc, kronecker_mul_adj]
  simp only [Matrix.mul_assoc]
  rw [e, ← Matrix.mul_assoc N, c, Matrix.mul_assoc ((v * vᴴ) ⊗ₖ (v * vᴴ)) N, ← Matrix.mul_assoc N mᴴ v, h,
    ← Matrix.mul_assoc ((v ⊗ₖ v)ᴴ), kronecker_adj_absorb v v hv hv]

end Laws

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The cross laws of a family of sub-codes** (Section 15): let the codes of `Dt'` be the codes
of `Dt` compressed along isometries `v t` (the products rescaled by `κ t`), on the same words with embeddings
`E t * v t`, with the passages through every word and the successive passages through a letter and a word compressed
along `v`. If the passages of `Dt` keep the ranges `v vᴴ`, the blocks of the passages of `Dt` through the words of
`Dt'` commute with the compressed ranges and projections (`natQ`, `natQP`) and are natural for the half-passages of
`Dt'` (`natQPass`), and the crossings of `Dt` restricted along `E` are symmetric and fix the coproducts, then `Dt'`
has the cross laws. -/
theorem CrossLaws.ofSub {τ : Type} (Dt Dt' : τ → OpenedCode S) (v : ∀ t, Matrix (Dt t).code.H (Dt' t).code.H ℂ)
    (hv : ∀ t, (v t)ᴴ * v t = 1) (E : ∀ t, Matrix (openedIdx S (Dt' t).word) (Dt t).code.H ℂ)
    (hE : ∀ t, (E t)ᴴ * E t = 1) (hemb : ∀ t, (Dt' t).emb = E t * v t)
    (hP : ∀ t, (Dt' t).code.P = (v t)ᴴ * (Dt t).code.P * v t) (κ : τ → ℂ)
    (hm : ∀ t, (Dt' t).code.m = κ t • ((v t)ᴴ * (Dt t).code.m * (v t ⊗ₖ v t)))
    (hcab : ∀ s w, (Dt' s).cable w = cabCompress (v s) ((Dt s).cable w))
    (hsuccL : ∀ s a w, successiveCarrierPassage ((Dt' s).letterPass a) ((Dt' s).cable w) =
      cabCompress (v s) (successiveCarrierPassage ((Dt s).letterPass a) ((Dt s).cable w)))
    (hsuccR : ∀ s a w, successiveCarrierPassage ((Dt' s).cable w) ((Dt' s).letterPass a) =
      cabCompress (v s) (successiveCarrierPassage ((Dt s).cable w) ((Dt s).letterPass a)))
    (hkeep : ∀ s w, MatrixPassNatural ((Dt s).cable w) ((Dt s).cable w) (v s * (v s)ᴴ))
    (natQ : ∀ s t (b b' : (Dt s).code.H),
      passageBlock ((Dt s).cable (Dt' t).word) b b' * (E t * (v t * (v t)ᴴ) * (E t)ᴴ) =
        (E t * (v t * (v t)ᴴ) * (E t)ᴴ) * passageBlock ((Dt s).cable (Dt' t).word) b b')
    (natQP : ∀ s t (b b' : (Dt s).code.H),
      passageBlock ((Dt s).cable (Dt' t).word) b b' *
          (E t * (v t * (v t)ᴴ * (Dt t).code.P * (v t * (v t)ᴴ)) * (E t)ᴴ) =
        (E t * (v t * (v t)ᴴ * (Dt t).code.P * (v t * (v t)ᴴ)) * (E t)ᴴ) *
          passageBlock ((Dt s).cable (Dt' t).word) b b')
    (natQPass : ∀ s t a (ha : Charged.IsKeptD period a) (b b' : (Dt s).code.H),
      passageBlock (successiveCarrierPassage ((Dt s).letterPass a) ((Dt s).cable (Dt' t).word)) b b' *
          (Dt' t).passA a ha =
        (Dt' t).passA a ha *
          passageBlock (successiveCarrierPassage ((Dt s).cable (Dt' t).word) ((Dt s).letterPass a)) b b')
    (symmM : ∀ s t, restrictProbePassage (E s) ((Dt t).cable (Dt' s).word) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
      (restrictProbePassage (E t) ((Dt s).cable (Dt' t).word))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P))
    (commM : ∀ s, restrictProbePassage (E s) ((Dt s).cable (Dt' s).word) * ((Dt s).code.m)ᴴ = ((Dt s).code.m)ᴴ) :
    CrossLaws Dt' := by
  have hNc : ∀ s t, restrictProbePassage (E t) ((Dt s).cable (Dt' t).word) * ((v s * (v s)ᴴ) ⊗ₖ (v t * (v t)ᴴ)) =
      ((v t * (v t)ᴴ) ⊗ₖ (v s * (v s)ᴴ)) * restrictProbePassage (E t) ((Dt s).cable (Dt' t).word) :=
    fun s t => restrictProbePassage_comm_ranges (E t) (hE t) (v t) (v s) _ (natQ s t) (hkeep s _)
  have hcross : ∀ s t, newCross (Dt' s) (Dt' t) =
      cabCompress₂ (v t) (v s) (restrictProbePassage (E t) ((Dt s).cable (Dt' t).word)) := by
    intro s t
    rw [newCross, hemb t, hcab s, restrictProbePassage_cabCompress]
  have hembE : ∀ t, (Dt' t).emb * (Dt' t).embᴴ = E t * (v t * (v t)ᴴ) * (E t)ᴴ := by
    intro t
    rw [hemb t, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hembP : ∀ t, (Dt' t).emb * (Dt' t).code.P * (Dt' t).embᴴ =
      E t * (v t * (v t)ᴴ * (Dt t).code.P * (v t * (v t)ᴴ)) * (E t)ᴴ := by
    intro t
    rw [hemb t, hP t, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t b b'
    rw [hembE t, hcab s]
    exact passageBlock_cabCompress_inter (v s) _ _ _ (natQ s t) b b'
  · intro s t b b'
    rw [hembP t, hcab s]
    exact passageBlock_cabCompress_inter (v s) _ _ _ (natQP s t) b b'
  · intro s t a ha b b'
    rw [hsuccL s a, hsuccR s a]
    exact passageBlock_cabCompress_inter (v s) _ _ _ (natQPass s t a ha) b b'
  · intro s t
    rw [hcross t s, hcross s t, hP t, hP s]
    exact symm_cabCompress (v s) (v t) (hv s) (hv t) _ _ _ _ (hNc t s) (hNc s t) (symmM s t)
  · intro s
    rw [hcross s s, hm s]
    exact comm_cabCompress (v s) (hv s) _ _ (κ s) (hNc s s) (commM s)

end Family

end SymPlGH.Evaluation.Odd.Record
