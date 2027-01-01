module

public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndAction
public import SymPlGH.Core.FiveRailExchangeLaws
public import SymPlGH.Core.GradedRightCarryBalance
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# The coarse diagonal of the reverse endomorphism cable

On its invariant diagonal, the reverse cable has the two
coordinate COPY laws. Right evaluation keeps the exact coarse
coordinate, and the resulting exchange carries the coarse
neutral cup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Classical ComplexOrder

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

local notation "Δ" => coordinateCopy (C := C)
local notation "δ" => carryCoarseDelta

omit [Fintype I] [DecidableEq I] in
/-- The coordinate copy map is an isometry. -/
theorem coordinateCopy_isometry : (Δ)ᴴ * Δ = (1 : Matrix C C ℂ) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (x,x)]
  · simp [coordinateCopy, Matrix.one_apply]
  · intro p _ off
    simp [coordinateCopy, off]
  · simp

omit [Fintype I] [DecidableEq I] in
/-- The coordinate copy applied to a vector is the entries of the diagonal matrix. -/
theorem coordinateCopy_mulVec_diagonal (v : C → ℂ) :
    Δ *ᵥ v = entries (diagonal v)ᵀ := by
  funext ⟨x,y⟩
  rw [Matrix.mulVec, dotProduct]
  by_cases same : x = y
  · subst y
    simp [coordinateCopy, entries]
  · have different (z : C) : (x,y) ≠ (z,z) := fun h =>
      same ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    simp [coordinateCopy, entries, different, Ne.symm same]

omit [DecidableEq I] in
/-- The coarse diagonal of the reverse endomorphism passage. -/
def reverseEndCoarsePassage (L : Matrix (C × I) (I × C) ℂ) :
    Matrix (C × I) (I × C) ℂ :=
  restrictProbePassage Δ (reverseEndPassage L)

omit [DecidableEq I] in
/-- Invariance of the actual diagonal identifies the transported
matrix with the diagonal read, in the original order of labels. -/
theorem reverseEndAction_diagonal
    (L : Matrix (C × I) (I × C) ℂ)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ w)
    (z y : I) (v : C → ℂ) :
    reverseEndAction L z y (diagonal v) =
      diagonal (passageBlock (reverseEndCoarsePassage L) z y *ᵥ v) := by
  have slide := restrictProbePassage_block_slide Δ coordinateCopy_isometry
    (reverseEndPassage L) keeps z y
  have read := congrArg (fun M : Matrix (C × C) C ℂ => M *ᵥ v) slide
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, coordinateCopy_mulVec_diagonal,
    reverseEndPassage_block_mulVec, coordinateCopy_mulVec_diagonal] at read
  ext a b
  exact congrFun read (b,a)

/-- The reverse cable preserves right evaluation on the coarse
coordinate action, with no change of its phase basis. -/
theorem reverseEndCoarsePassage_rightAction
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ w)
    (z y : I) (co ci h : C) :
    passageBlock L z y co ci * δ ci h =
      ∑ k, passageBlock L k y co ci * passageBlock (reverseEndCoarsePassage L) z k co h := by
  have action := reverseEndAction_rightEvaluation laws z y (diagonal (Pi.single h 1))
  simp_rw [reverseEndAction_diagonal L keeps] at action
  have point := congrArg (fun M : Matrix C C ℂ => M co ci) action
  simpa only [Matrix.sum_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, mul_comm] using point.symm

/-- Multiplication of diagonals is coordinate COPY on the second
probe. Its naturality is inherited from multiplication in End. -/
theorem reverseEndCoarsePassage_copyRight
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ w) :
    let G := secondProbeExchange (reverseEndCoarsePassage L)
    MatrixPassNatural (successiveCablePassage G G) G (coordinateCopy (C := C))ᴴ := by
  intro G
  apply (matrixPassNatural_copyProduct_iff G).mpr
  intro co b c
  ext z y
  have action := reverseEndAction_mul laws z y (diagonal (Pi.single b 1)) (diagonal (Pi.single c 1))
  have input :
      (diagonal (Pi.single b 1 : C → ℂ)) * diagonal (Pi.single c 1) =
        if b = c then diagonal (Pi.single b 1) else 0 := by
    rw [Matrix.diagonal_mul_diagonal]
    by_cases same : b = c
    · subst c
      rw [ite_eq_left rfl]
      congr 1
      funext j
      by_cases equal : j = b <;> simp [equal]
    · rw [ite_eq_right same]
      rw [← Matrix.diagonal_zero]
      congr 1
      funext j
      by_cases equal : j = b
      · subst j
        simp [same]
      · simp [equal]
  rw [input] at action
  have left (k : I) := reverseEndAction_diagonal L keeps z k (Pi.single b 1)
  have right (k : I) := reverseEndAction_diagonal L keeps k y (Pi.single c 1)
  simp_rw [left, right, Matrix.diagonal_mul_diagonal] at action
  have point := congrArg (fun M : Matrix C C ℂ => M co co) action
  have slide (v : C → ℂ) (z y : I) := reverseEndAction_diagonal L keeps z y v
  have zero : reverseEndAction L z y 0 = 0 := by simp [reverseEndAction]
  simp only [Matrix.mul_apply, Matrix.ite_apply]
  change (∑ k, passageBlock (reverseEndCoarsePassage L) z k co b *
      passageBlock (reverseEndCoarsePassage L) k y co c) =
    (if b = c then passageBlock (reverseEndCoarsePassage L) z y co b else 0)
  by_cases same : b = c
  · subst c
    simpa only [Matrix.sum_apply, Matrix.diagonal_apply_eq, ite_true, slide,
      Matrix.mulVec_single_one, Matrix.col_apply] using point
  · simpa only [Matrix.sum_apply, Matrix.diagonal_apply_eq, same, ite_false, zero,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.zero_apply, Matrix.ite_apply] using point

/-- Under the checkerboard block projection laws, the block `(z, y)` of the reverse endomorphism
    passage sends the copied all-ones vector to itself when `z = y` and to zero otherwise. -/
theorem reverseEndPassage_identity_flip (L : Matrix (C × I) (I × C) ℂ)
    (laws : CheckerboardBlockProjections L) (z y : I) :
    passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ (fun _ : C => 1)) =
      if z = y then Δ *ᵥ (fun _ : C => 1) else 0 := by
  rw [coordinateCopy_mulVec_diagonal, Matrix.diagonal_one, reverseEndPassage_block_mulVec,
    reverseEndAction_one laws]
  by_cases same : z = y
  · simp [same]
  · simp [same]; rfl

/-- The restricted reverse cable has both unit flips on the actual
base and coarse coordinates. -/
theorem reverseEndCoarsePassage_units
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ w) :
    ProbeExchangeUnits (reverseEndCoarsePassage L) := by
  let G := reverseEndCoarsePassage L
  have blocks := (reverseEndPassage_blocks laws).restrictProbe Δ coordinateCopy_isometry keeps
  constructor
  · intro co z ci
    have row := congrArg (fun A : Matrix C C ℂ => A co ci) (blocks.rowSum z)
    simpa only [Matrix.sum_apply, Matrix.one_apply, reverseEndCoarsePassage, passageBlock] using row
  · intro co z y
    have blocked := restrictProbePassage_transparent Δ coordinateCopy_isometry
      (reverseEndPassage L) (fun _ : C => 1) (reverseEndPassage_identity_flip L laws) z y
    by_cases same : z = y <;>
      simpa [same, Matrix.mulVec, dotProduct, passageBlock, reverseEndCoarsePassage]
        using congrFun blocked co

/-- If `M` is an isometry with `M j i = 1`, then `M` sends the basis vector at `i` to the basis
    vector at `j`. -/
theorem isometry_at_unit_entry {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix B A ℂ) (iso : Mᴴ * M = 1) (i : A) (j : B) (entry : M j i = 1) :
    M *ᵥ Pi.single i 1 = Pi.single j 1 := by
  let v := M.col i
  have norm : star v ⬝ᵥ v = 1 := by
    have h := congrFun (congrFun iso i) i
    simpa only [v, dotProduct, Pi.star_apply, Matrix.col_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h
  have val : v j = 1 := entry
  have zero : star (v - Pi.single j 1) ⬝ᵥ (v - Pi.single j 1) = 0 := by
    simp only [star_sub, Pi.star_single, star_one, sub_dotProduct, dotProduct_sub, norm,
      dotProduct_single_one, single_one_dotProduct, Pi.sub_apply, Pi.star_apply, val, Pi.single_eq_same, sub_self]
  have eq := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp zero)
  rwa [Matrix.mulVec_single_one]

/-- The named matched original colour remains matched in the
unphased coarse diagonal. -/
theorem reverseEndCoarsePassage_at_matched
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ w)
    (y : I) (c : C) (matchAt : L *ᵥ Pi.single (y,c) 1 = Pi.single (c,y) 1) :
    reverseEndCoarsePassage L *ᵥ Pi.single (y,c) 1 = Pi.single (c,y) 1 := by
  have read (k : I) : passageBlock L k y c c = if k = y then 1 else 0 := by
    have h := congrFun matchAt (c,k)
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, passageBlock, Pi.single_apply] using h
  have h := reverseEndCoarsePassage_rightAction L laws keeps y y c c c
  simp only [read, ite_true, carryCoarseDelta, mul_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ] at h
  exact isometry_at_unit_entry (reverseEndCoarsePassage L)
    ((reverseEndPassage_blocks laws).restrictProbe Δ coordinateCopy_isometry keeps).unitary.1
    (y,c) (c,y) h.symm

/-- The reverse cable carries the coarse COPY cup on the
invariant diagonal. -/
theorem reverseEndCoarsePassage_cup
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock (reverseEndPassage L) z y *ᵥ (Δ *ᵥ v) = Δ *ᵥ w)
    (z y : I) (c d : C) :
    (∑ a : I, ∑ h : C,
      passageBlock (reverseEndCoarsePassage L) a y c h *
        passageBlock (reverseEndCoarsePassage L) z a d h) =
      if z = y then δ c d else 0 := by
  let G := reverseEndCoarsePassage L
  let S := secondProbeExchange G
  have blocks := (reverseEndPassage_blocks laws).restrictProbe Δ coordinateCopy_isometry keeps
  have unit := reverseEndCoarsePassage_units L laws keeps
  obtain ⟨sIso, sCoiso⟩ := reindexPassage_unitary (Equiv.prodComm I C) (Equiv.prodComm C I)
    G blocks.unitary.1 blocks.unitary.2
  have sBlocks : CheckerboardBlockProjections S :=
    checkerboardBlockProjections_of_copyNatural S sIso sCoiso
      (reverseEndCoarsePassage_copyRight L laws keeps) (fun c => by
        ext z y
        simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock, S, secondProbeExchange,
          Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap, G] using unit.second c z y)
  change (∑ a, ∑ h, passageBlock S c h a y * passageBlock S d h z a) = _
  calc
    _ = ∑ h, (passageBlock S d h * passageBlock S c h) z y := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      simp only [sBlocks.columnProduct]
      by_cases same : c = d
      · subst d
        have row := congrArg (fun A : Matrix I I ℂ => A z y) (sBlocks.rowSum c)
        simpa only [ite_true, Matrix.sum_apply, Matrix.one_apply, carryCoarseDelta] using row
      · simp [same, Ne.symm same, carryCoarseDelta]

end SymPlGH.CopyPartition
