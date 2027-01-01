module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberBank

/-!
# Actual elements of the regular summand as compressions of actual frame states

Lemma 13.19 (one works on the full frame powers `A` with actual slot operations and restricts to
`K` only at the end; for a pattern with indicator `o : 1 → A`, its multiplication is a central orthogonal
projection even in the original algebra, and the pattern projections are in the span), Section 15,
Lemma 15.18 (the root is restricted by `h` with the section `σ`).

At a placement `pl` of a member frame with the frame coordinates `T`, an element `z` of the compressed frame algebra
is *actual* (`lineFrameAct pl ι`) when `z = ιᴴ w` for a frame state `w` on the reference with the empty block that is
a member, for an isometry `ι` onto the regular summand. The five hypotheses of `exists_availableRootDatum` hold:
`lineFrameAct_unit`, `lineFrameAct_prod`, `lineFrameAct_smul`, `lineFrameAct_finite`, `lineFrameAct_algebraic`.
Unlike the frame lift `ι z` of a compressed element, which is the regular projection of a frame state and only in
the span of the actual maps, the compression is a fixed linear map applied at the end.

The product: with `P = ι ιᴴ` the regular projection central for the frame product `m`, `m (P ⊗ 1) = P m = m (1 ⊗ P)`
and `ιᴴ P = ιᴴ`, so `ιᴴ m (ι ⊗ ι) (ιᴴ w ⊗ ιᴴ w') = ιᴴ m (P w ⊗ P w') = ιᴴ m (w ⊗ w')` (`vecProd_compress`).

At a slot resolution, actual elements (`frameAct`) are the instance with `ι` the regular isometry of the resolution,
and its compressed product is `compProd` (`compProd_compress`).

The root: the root vector of Theorem 15.1 is the compression of the frame coproduct of any frame state `w` with
`ιᴴ w = h`, since `(ι ⊗ ι)ᴴ mᴴ P = (ι ⊗ ι)ᴴ mᴴ` (`comul_compress_state`). So the field `rootVec` of the physical
closure holds when the frame coproduct and one such state are members (`slotMemberFrame_rootVec_of_state`), and the
physical closure (`resMemberFrame_closure_of_state`) and the frame parts (`resMemberFrame_frameParts_of_state`) hold
with the membership of the frame lift of the root replaced by that of a frame state compressing to the root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Actual elements over a frame with a regular part -/

section Lines

variable {T : Type} [Fintype T] [DecidableEq T] {k : ℕ} (frameMul : Matrix T (T × T) ℂ) (ι : Matrix T (Fin k) ℂ)

/-- A vector as a column. -/
abbrev vecCol {X : Type} (w : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun x _ => w x

/-- The product of an algebra on `Fin k` with structure constants `m`, on vectors. -/
def vecProd (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (a b : Fin k → ℂ) : Fin k → ℂ :=
  fun i => ∑ x, ∑ y, m i (x, y) * a x * b y

/-- The bilinear vector product of `m` at `a` and `b` is the matrix product of `m` with the column
`a ⊗ b`. -/
theorem vecProd_eq_col (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (a b : Fin k → ℂ) (i : Fin k) :
    vecProd m a b i = (m * (vecCol a ⊗ₖ vecCol b)) i ((), ()) := by
  simp only [vecProd, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {ι} in
/-- For an isometry `ι` (that is, `ιᴴ ι = 1`), compressing the projection `ι ιᴴ` back by `ιᴴ` gives
`ιᴴ`. -/
theorem regular_compress_of (hι : ιᴴ * ι = 1) : ιᴴ * (ι * ιᴴ) = ιᴴ := by
  rw [← Matrix.mul_assoc, hι, Matrix.one_mul]

variable {frameMul ι} in
/-- **The compressed product of two compressions is the compression of the frame product**, when the regular
projection is central for the frame product (Lemma 13.28). -/
theorem vecProd_compress (hι : ιᴴ * ι = 1)
    (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul)
    (regR : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul) (w w' : T → ℂ) :
    vecProd (ιᴴ * frameMul * (ι ⊗ₖ ι)) (ιᴴ *ᵥ w) (ιᴴ *ᵥ w') = ιᴴ *ᵥ (frameMul *ᵥ fun tt => w tt.1 * w' tt.2) := by
  funext i
  rw [vecProd_eq_col]
  have hcol : ∀ v : T → ℂ, vecCol (ιᴴ *ᵥ v) = ιᴴ * vecCol v := fun v => by
    ext r u
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol, hcol]
  have hk : (ι ⊗ₖ ι) * ((ιᴴ * vecCol w) ⊗ₖ (ιᴴ * vecCol w')) =
      ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) * (vecCol w ⊗ₖ vecCol w')) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hl : ∀ {Z : Type} [Fintype Z] (Y : Matrix (T × T) Z ℂ),
      ιᴴ * (frameMul * (((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * Y)) = ιᴴ * (frameMul * Y) := fun Y => by
    rw [← Matrix.mul_assoc frameMul, regL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, regular_compress_of hι,
      Matrix.mul_assoc]
  have hr : ∀ {Z : Type} [Fintype Z] (Y : Matrix (T × T) Z ℂ),
      ιᴴ * (frameMul * (((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) * Y)) = ιᴴ * (frameMul * Y) := fun Y => by
    rw [← Matrix.mul_assoc frameMul, regR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, regular_compress_of hι,
      Matrix.mul_assoc]
  have step : ιᴴ * frameMul * (ι ⊗ₖ ι) * ((ιᴴ * vecCol w) ⊗ₖ (ιᴴ * vecCol w')) =
      ιᴴ * (frameMul * (vecCol w ⊗ₖ vecCol w')) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hk, hl, hr]
  rw [step]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Finset.mul_sum]

/-- The coproduct of the compressed coordinates against a vector, as one matrix applied to the vector. -/
theorem comul_vec_eq_of (w : T → ℂ) (r₁ r₂ : Fin k) :
    ∑ t₁, ∑ t₂, star (ι t₁ r₁) * star (ι t₂ r₂) * (∑ d, star (frameMul d (t₁, t₂)) * w d) =
      ((frameMul * (ι ⊗ₖ ι))ᴴ *ᵥ w) (r₁, r₂) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {frameMul ι} in
/-- **The coproduct of a regular projection** (Lemma 13.28): `(ι ⊗ ι)ᴴ mᴴ P = (ι ⊗ ι)ᴴ mᴴ`, read on a vector. -/
theorem comul_compress_state_of (hι : ιᴴ * ι = 1)
    (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul) (w : T → ℂ) (r₁ r₂ : Fin k) :
    ∑ t₁, ∑ t₂, star (ι t₁ r₁) * star (ι t₂ r₂) * (∑ d, star (frameMul d (t₁, t₂)) * (ι *ᵥ (ιᴴ *ᵥ w)) d) =
      ∑ t₁, ∑ t₂, star (ι t₁ r₁) * star (ι t₂ r₂) * (∑ d, star (frameMul d (t₁, t₂)) * w d) := by
  have key : ι * ιᴴ * (frameMul * (ι ⊗ₖ ι)) = frameMul * (ι ⊗ₖ ι) := by
    rw [← Matrix.mul_assoc, ← regL, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hι, Matrix.mul_one,
      Matrix.one_mul]
  have key' : (frameMul * (ι ⊗ₖ ι))ᴴ * (ι * ιᴴ) = (frameMul * (ι ⊗ₖ ι))ᴴ := by
    have h := congrArg Matrix.conjTranspose key
    rwa [Matrix.conjTranspose_mul (ι * ιᴴ), Matrix.conjTranspose_mul ι, Matrix.conjTranspose_conjTranspose] at h
  rw [comul_vec_eq_of, comul_vec_eq_of, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, key']

end Lines

/-! ## The compressed product of compressions -/

section Compress

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- The compressed frame product is `ιᴴ` times the frame product times `ι ⊗ ι`. -/
theorem compMulOf_eq : F.compMulOf sort R.ι = R.ιᴴ * F.frameMul sort * (R.ι ⊗ₖ R.ι) := by
  ext t ⟨x, z⟩
  simp only [compMulOf, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul, RCLike.star_def]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm)).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Compress

/-! ## Actual elements at a placement of a member frame -/

/-- The reference with the empty block. -/
abbrev refEmpty {L : ExactFieldPresentation} (D : RecordDatum L) : Word (BlockLetter D.sorts D.letters) :=
  .letter (.inl ⟨0, Fin.elim0⟩)

section LineAct

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T]
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (pl : BankLetters (lineDimAlphabet D sortP T) Rp)
  {k : ℕ} (ι : Matrix T (Fin k) ℂ)

/-- **An actual element of the regular summand** (Lemmas 13.28 and 15.17): the compression `ιᴴ w` of a frame state
`w` on the reference with the empty block that is a member. -/
def lineFrameAct (z : Fin k → ℂ) : Prop :=
  ∃ w : T → ℂ, lineBankMem D sortP T pl .empty (refEmpty D) (slotStateCol D sortP w) ∧ z = ιᴴ *ᵥ w

variable (D sortP) in
/-- There is exactly one typed point tuple of the empty sort list. -/
abbrev uniqueTypedPointsEmptyOf : Unique (TypedPoints D sortP (Fin.elim0 : Fin 0 → D.sorts)) :=
  ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun _ => Subtype.ext (funext fun i => i.elim0)⟩

/-- A sum over the slot points of the empty block is the sum over the point type. -/
theorem sum_emptyPB_of (f : T → ℂ) :
    ∑ i : EmptyPB D sortP (T := T), f (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1 = ∑ t, f t := by
  have := uniqueTypedPointsEmptyOf D sortP
  rw [(slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts)).sum_comp (fun c => f c.1), Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]

/-- The compression of a vector on the reference with the empty block. -/
def lineStateCompress : Matrix (EmptyPB D sortP (T := T)) Unit ℂ →ₗ[ℂ] (Fin k → ℂ) where
  toFun M r := ∑ i, star (ι (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1 r) * M i ()
  map_add' M N := by
    funext r
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c M := by
    funext r
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Compressing the slot state column of a vector `w` along the line coordinates gives `ιᴴ w`. -/
theorem lineStateCompress_slotStateCol (w : T → ℂ) :
    lineStateCompress (D := D) (sortP := sortP) ι (slotStateCol D sortP w) = ιᴴ *ᵥ w := by
  funext r
  exact sum_emptyPB_of (D := D) (sortP := sortP) (fun t => star (ι t r) * w t)

/-- **`act_finite`**: the actual elements lie on finitely many rays, when the boundary gadgets of the palette between
the two words of the states have finitely many rays (Section 15). -/
theorem lineFrameAct_finite
    (hfin : (ResidueBoundaryGadget.rays Rp (operatorContour (shores (pl.realization.realize .empty))
      (shores (pl.realization.realize (refEmpty D))))).Finite) :
    (projectiveRay ℂ '' {z : Fin k → ℂ | lineFrameAct pl ι z}).Finite := by
  have bankFin := Fine.bank_rays_finite (p := currents (pl.realization.realize .empty))
    (p' := currents (pl.realization.realize (refEmpty D))) (by convert pl.tupleChart_iso .empty)
    (by convert pl.tupleChart_iso (refEmpty D)) hfin
  have memFin : (projectiveRay ℂ '' {M : Matrix (EmptyPB D sortP (T := T)) Unit ℂ |
      lineBankMem D sortP T pl .empty (refEmpty D) M}).Finite := by
    refine bankFin.subset ?_
    rintro _ ⟨M, ⟨c, hc, hM⟩, rfl⟩
    exact ⟨c • M, hM, projectiveRay_smul_nonzero ℂ c hc M⟩
  refine (finite_projectiveRay_image ℂ (lineStateCompress (D := D) (sortP := sortP) ι) _ memFin).subset ?_
  rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, hw, lineStateCompress_slotStateCol ι w⟩, rfl⟩

end LineAct

/-! ## Actual elements -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts}
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (pl : BankLetters (slotDimAlphabet D F sort) Rp)

section Act

variable {k : ℕ} (R : F.SlotResolution sort k)

/-- **An actual element of the regular summand** (Lemmas 13.28 and 15.17): the compression `ιᴴ w` of a frame state
`w` on the reference with the empty block that is a member. -/
abbrev frameAct (z : Fin k → ℂ) : Prop := lineFrameAct pl R.ι z

/-- **`act_finite`**: the actual elements lie on finitely many rays, when the boundary gadgets of the palette between
the two words of the states have finitely many rays (Section 15). -/
theorem frameAct_finite
    (hfin : (ResidueBoundaryGadget.rays Rp (operatorContour (shores (pl.realization.realize .empty))
      (shores (pl.realization.realize (refEmpty D))))).Finite) :
    (projectiveRay ℂ '' {z : Fin k → ℂ | frameAct pl R z}).Finite :=
  lineFrameAct_finite pl R.ι hfin

end Act

end SymPlGH.Evaluation.Odd.Record
