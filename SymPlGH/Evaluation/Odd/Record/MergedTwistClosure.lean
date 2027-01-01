module

public import SymPlGH.Evaluation.Odd.Record.MergedMovedCups
public import SymPlGH.Evaluation.Odd.Record.TwistCodeLegs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labelled twisted resolutions realized physically in a merged frame

Lemma 13.27 and Lemma 15.23 (a slot edge reversed by the new gap uses its inverse twist), read in the
labelled frame of Section 14: `C_X(γ_(r,i) ⊗ 1) = (1 ⊗ γ_(σ_X r,i)) h` (the copies move with their
slots); the probe `D_r` is opened at
the right copy `i` by `β_(r,i)^*`, moved through one reference segment by `χ_(D_r)` and merged at the left copy `j` by
`β_(r,j)`; at an adjoint the list is inverted and the two types are interchanged (Lemma 13.27).

* `twistedResolution_act_inv`, `RecordCodeLegs.twResRev_eq`: the labelled twisted reversed resolution is the labelled
  reversed resolution conjugated by the twist of the FIRST reference, `(A_t ⊗ 1) resRev (A_t ⊗ 1)^*`, by the twist
  laws.
* `MergedFrame.conj_slotLeft`, `MergedFrame.conj_z`: a unitary automorphism of the product of the regular part moves a
  merge with its image.
* `MergedTwist`: the twists of the datum read in `ℂ` move the images of the line coordinates,
  `A_t γ_j(c) = γ_(σ_t j)(π_t c)`; so `A_t^* L(c, j) A_t = L(π_(t⁻¹) c, σ_(t⁻¹) j)` and
  `A_t z(c, j) A_t^* = z(π_t c, σ_t j)` (`MergedTwist.adj_slotLeft`, `MergedTwist.z_adj`), and so for the ordered
  products of the merges of a block (`MergedTwist.adj_leftRev`, `MergedTwist.zFwd_adj`).
* `mergedCups_twRes`, `mergedCups_twResRev`: the opened moved cups read the labelled twisted resolution (the right end
  of the cup of the line `j` moved by `π_(t⁻¹)` into the place `σ_(t⁻¹)` of its place) and the labelled twisted
  reversed resolution (the left end moved by `π_t` into the place `σ_t` of its place).
* `MergedTwistMembers`, `mergedMemberFrame_twistClosure`: with the moved cups members, the labelled twisted
  resolutions are realized physically at the member frame of the merged frame (`TwistClosure`), with the new legs,
  attachments and leg reductions of the labelled resolutions; `resMemberFrame_twistClosure`: at the member frame of a
  slot resolution.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.MergedFrame

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- **A unitary automorphism of the product moves a left merge with its image**: `B L(c, j) B^* = m(B γ_j(c) ⊗ ·)`. -/
theorem conj_slotLeft (B : Matrix (Fin k) (Fin k) ℂ) (hB : B * MF.Fr.mul = MF.Fr.mul * (B ⊗ₖ B))
    (hBu : B * Bᴴ = 1) (c : MF.P) (j : MF.Q) :
    B * MF.slotLeft c j * Bᴴ = MF.Fr.mul * insertLeftUnit (B * MF.image c j) := by
  refine ext_cols fun w => ?_
  rw [slotLeft_def]
  calc B * (MF.Fr.mul * insertLeftUnit (MF.image c j)) * Bᴴ * w
      = B * (MF.Fr.mul * insertLeftUnit (MF.image c j) * (Bᴴ * w)) := by simp only [Matrix.mul_assoc]
    _ = B * MF.Fr.mul * columnTensor (MF.image c j) (Bᴴ * w) := by rw [mulLeft_vec, Matrix.mul_assoc]
    _ = MF.Fr.mul * columnTensor (B * MF.image c j) (B * (Bᴴ * w)) := by
        rw [hB, Matrix.mul_assoc, kronecker_mul_columnTensor]
    _ = MF.Fr.mul * insertLeftUnit (B * MF.image c j) * w := by
        rw [← Matrix.mul_assoc B, hBu, Matrix.one_mul, mulLeft_vec]

/-- **A unitary automorphism of the product moves a merge with its image**: `B z(c, j) B^* = m(· ⊗ B γ_j(c))`. -/
theorem conj_z (B : Matrix (Fin k) (Fin k) ℂ) (hB : B * MF.Fr.mul = MF.Fr.mul * (B ⊗ₖ B)) (hBu : B * Bᴴ = 1)
    (c : MF.P) (j : MF.Q) : B * MF.z c j * Bᴴ = MF.Fr.mul * insertRightUnit (B * MF.image c j) := by
  refine ext_cols fun w => ?_
  rw [z_def]
  calc B * (MF.Fr.mul * insertRightUnit (MF.image c j)) * Bᴴ * w
      = B * (MF.Fr.mul * insertRightUnit (MF.image c j) * (Bᴴ * w)) := by simp only [Matrix.mul_assoc]
    _ = B * MF.Fr.mul * columnTensor (Bᴴ * w) (MF.image c j) := by rw [mulRight_vec, Matrix.mul_assoc]
    _ = MF.Fr.mul * columnTensor (B * (Bᴴ * w)) (B * MF.image c j) := by
        rw [hB, Matrix.mul_assoc, kronecker_mul_columnTensor]
    _ = MF.Fr.mul * insertRightUnit (B * MF.image c j) * w := by
        rw [← Matrix.mul_assoc B, hBu, Matrix.one_mul, mulRight_vec]

end SymPlGH.Evaluation.Frames.MergedFrame

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation}

/-! ## The twisted reversed resolution on the first reference -/

section Datum

variable {R : RecordDatum L} {H : Type} [Group H] {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **The twisted resolution of the inverse list is twisted on the first factor** (Lemma 13.27 rule 1):
`Π^t_(t g⁻¹) = (A_t ⊗ 1) Π_(g⁻¹) (A_t ⊗ 1)^*`. -/
theorem twistedResolution_act_inv (laws : R.Laws) (hA : TwistLaws R A act) (t : H) (g : R.Perms) :
    twistedResolution R A t (act t g⁻¹) =
      (A t ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * R.resolution g⁻¹ * R.adj (A t ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) := by
  have key : R.pi (act t g⁻¹) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t) =
      A t * R.pi g⁻¹ * (R.adj (A t) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) := by
    rw [R.pi_eq, R.pi_eq, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← hA.slotAction,
      ← Matrix.mul_assoc (A t), hA.mul_hom, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hA.mul_adj]
  unfold twistedResolution RecordDatum.resolution
  calc R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t) * (R.adj (R.pi (act t g⁻¹)) * R.pi (act t g⁻¹)) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t)
      = R.adj (R.pi (act t g⁻¹) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t)) *
          (R.pi (act t g⁻¹) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t)) := by
        rw [R.adj_mul]
        simp only [Matrix.mul_assoc]
    _ = R.adj (A t * R.pi g⁻¹ * (R.adj (A t) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) *
          (A t * R.pi g⁻¹ * (R.adj (A t) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) := by rw [key]
    _ = _ := by
        simp only [R.adj_mul, R.adj_kronecker, R.adj_adj laws, R.adj_one, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R.adj (A t)) (A t), hA.adj_mul, Matrix.one_mul]

/-- **The labelled twisted reversed resolution is the labelled reversed resolution with the twist on the first
reference** (Section 14 rule 1, Lemma 15.23): `twResRev_t = (A_t ⊗ 1) resRev (A_t ⊗ 1)^*`. -/
theorem RecordCodeLegs.twResRev_eq {laws : R.Laws} {q : ℕ} (CL : RecordCodeLegs R laws q) (hA : TwistLaws R A act)
    (t : H) (u : Fin CL.resWord.length → Fin q) :
    CL.twResRev A act t u =
      (A t ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * CL.resRev u * R.adj (A t ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) := by
  by_cases h : ∃ g, CL.resBlock g = u
  · obtain ⟨g, rfl⟩ := h
    rw [CL.twResRev_block A act t g, CL.resRev_block g, twistedResolution_act_inv laws hA t g]
  · have h' : ∀ g, CL.resBlock g ≠ u := fun g e => h ⟨g, e⟩
    rw [CL.twResRev_off A act t u h', CL.resRev_off u h', Matrix.mul_zero, Matrix.zero_mul]

end Datum

/-! ## A twist of a merged frame -/

section Merged

variable (D : RecordDatum L) {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim)
  {H : Type} [Group H] (A : H → Matrix D.Reg D.Reg L.K)

/-- **A twist of a merged frame** (Section 14: the copies move with their slots): the twists of the datum, read in
`ℂ`, move the images of the line coordinates, `A_t γ_j(c) = γ_(σ_t j)(π_t c)`. -/
structure MergedTwist where
  /-- The move of the line coordinates at a twist. -/
  π : H → MF.P → MF.P
  /-- The move of the places at a twist. -/
  σ : H → MF.Q → MF.Q
  /-- The twist moves the images of the line coordinates. -/
  move : ∀ t c j, (A t).map L.complexEmbedding * MF.image c j = MF.image (π t c) (σ t j)

variable {D MF A} {act : H → D.Perms → D.Perms}

namespace MergedTwist

variable (tw : MergedTwist D MF A) (laws : D.Laws) (hA : TwistLaws D A act)
  (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))

include laws hA in
/-- The twists read in `ℂ` are unitary. -/
theorem map_mul_adj (t : H) :
    (A t).map L.complexEmbedding * ((A t).map L.complexEmbedding)ᴴ = 1 := by
  have h := congrArg (fun M : Matrix D.Reg D.Reg L.K => M.map L.complexEmbedding) (hA.mul_adj t)
  have hadj : (D.adj (A t)).map L.complexEmbedding = ((A t).map L.complexEmbedding)ᴴ := by
    ext i j
    simp only [Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      laws.conj_embedding]
    rfl
  simp only [Matrix.map_mul, hadj, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

include laws hA in
/-- The adjoint of a twist read in `ℂ` is the twist of the inverse lift. -/
theorem map_adj_eq (t : H) : ((A t).map L.complexEmbedding)ᴴ = (A t⁻¹).map L.complexEmbedding := by
  rw [← hA.adj_eq t]
  ext i j
  simp only [Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    laws.conj_embedding]
  rfl

include hA hmul in
/-- The twists read in `ℂ` are automorphisms of the product of the regular part. -/
theorem map_mul_hom (t : H) : (A t).map L.complexEmbedding * MF.Fr.mul =
    MF.Fr.mul * ((A t).map L.complexEmbedding ⊗ₖ (A t).map L.complexEmbedding) := by
  have hm : D.mul.map L.complexEmbedding = MF.Fr.mul := by
    ext r ⟨r₁, r₂⟩
    exact hmul r r₁ r₂
  have h := congrArg (fun M : Matrix D.Reg (D.Reg × D.Reg) L.K => M.map L.complexEmbedding) (hA.mul_hom t)
  have hk : ((A t) ⊗ₖ (A t)).map L.complexEmbedding =
      (A t).map L.complexEmbedding ⊗ₖ (A t).map L.complexEmbedding := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply]
  simp only [Matrix.map_mul, hk, hm] at h
  exact h

include laws hA hmul in
/-- **The twist moves the left merges** (Section 14): `A_t^* L(c, j) A_t = L(π_(t⁻¹) c, σ_(t⁻¹) j)`. -/
theorem adj_slotLeft (t : H) (c : MF.P) (j : MF.Q) :
    ((A t).map L.complexEmbedding)ᴴ * MF.slotLeft c j * (A t).map L.complexEmbedding =
      MF.slotLeft (tw.π t⁻¹ c) (tw.σ t⁻¹ j) := by
  have hB := MF.conj_slotLeft ((A t⁻¹).map L.complexEmbedding) (map_mul_hom hA hmul t⁻¹)
    (map_mul_adj laws hA t⁻¹) c j
  rw [map_adj_eq laws hA t⁻¹, inv_inv, tw.move] at hB
  rw [map_adj_eq laws hA t, hB]
  rfl

include laws hA hmul in
/-- **The twist moves the merges** (Section 14): `A_t z(c, j) A_t^* = z(π_t c, σ_t j)`. -/
theorem z_adj (t : H) (c : MF.P) (j : MF.Q) :
    (A t).map L.complexEmbedding * MF.z c j * ((A t).map L.complexEmbedding)ᴴ = MF.z (tw.π t c) (tw.σ t j) := by
  rw [MF.conj_z _ (map_mul_hom hA hmul t) (map_mul_adj laws hA t) c j, tw.move]
  rfl

include laws hA hmul in
/-- The twist moves the reverse product of the left merges of a block. -/
theorem adj_leftRev (t : H) : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q),
    ((A t).map L.complexEmbedding)ᴴ * MF.leftRev x js * (A t).map L.complexEmbedding =
      MF.leftRev (fun i => tw.π t⁻¹ (x i)) (fun i => tw.σ t⁻¹ (js i))
  | 0, x, js => by
    show ((A t).map L.complexEmbedding)ᴴ * 1 * (A t).map L.complexEmbedding = 1
    rw [Matrix.mul_one]
    exact mul_eq_one_comm.mp (map_mul_adj laws hA t)
  | p + 1, x, js => by
    show ((A t).map L.complexEmbedding)ᴴ * (MF.leftRev (Fin.tail x) (Fin.tail js) * MF.slotLeft (x 0) (js 0)) *
        (A t).map L.complexEmbedding =
      MF.leftRev (Fin.tail fun i => tw.π t⁻¹ (x i)) (Fin.tail fun i => tw.σ t⁻¹ (js i)) *
        MF.slotLeft (tw.π t⁻¹ (x 0)) (tw.σ t⁻¹ (js 0))
    have hu := map_mul_adj laws hA t
    calc ((A t).map L.complexEmbedding)ᴴ * (MF.leftRev (Fin.tail x) (Fin.tail js) * MF.slotLeft (x 0) (js 0)) *
          (A t).map L.complexEmbedding
        = (((A t).map L.complexEmbedding)ᴴ * MF.leftRev (Fin.tail x) (Fin.tail js) *
            (A t).map L.complexEmbedding) * (((A t).map L.complexEmbedding)ᴴ * MF.slotLeft (x 0) (js 0) *
              (A t).map L.complexEmbedding) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((A t).map L.complexEmbedding) ((A t).map L.complexEmbedding)ᴴ, hu,
            Matrix.one_mul]
      _ = _ := by
          rw [adj_leftRev t (Fin.tail x) (Fin.tail js), tw.adj_slotLeft laws hA hmul t]
          rfl

include laws hA hmul in
/-- The twist moves the forward product of the merges of a block. -/
theorem zFwd_adj (t : H) : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q),
    (A t).map L.complexEmbedding * MF.zFwd x js * ((A t).map L.complexEmbedding)ᴴ =
      MF.zFwd (fun i => tw.π t (x i)) (fun i => tw.σ t (js i))
  | 0, x, js => by
    show (A t).map L.complexEmbedding * 1 * ((A t).map L.complexEmbedding)ᴴ = 1
    rw [Matrix.mul_one]
    exact map_mul_adj laws hA t
  | p + 1, x, js => by
    show (A t).map L.complexEmbedding * (MF.z (x 0) (js 0) * MF.zFwd (Fin.tail x) (Fin.tail js)) *
        ((A t).map L.complexEmbedding)ᴴ =
      MF.z (tw.π t (x 0)) (tw.σ t (js 0)) *
        MF.zFwd (Fin.tail fun i => tw.π t (x i)) (Fin.tail fun i => tw.σ t (js i))
    have hu := mul_eq_one_comm.mp (map_mul_adj laws hA t)
    calc (A t).map L.complexEmbedding * (MF.z (x 0) (js 0) * MF.zFwd (Fin.tail x) (Fin.tail js)) *
          ((A t).map L.complexEmbedding)ᴴ
        = ((A t).map L.complexEmbedding * MF.z (x 0) (js 0) * ((A t).map L.complexEmbedding)ᴴ) *
            ((A t).map L.complexEmbedding * MF.zFwd (Fin.tail x) (Fin.tail js) *
              ((A t).map L.complexEmbedding)ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((A t).map L.complexEmbedding)ᴴ ((A t).map L.complexEmbedding), hu,
            Matrix.one_mul]
      _ = _ := by
          rw [zFwd_adj t (Fin.tail x) (Fin.tail js), tw.z_adj laws hA hmul t]
          rfl

end MergedTwist

/-! ## The twisted resolutions read by the moved cups -/

variable (D MF A) (slotOf : Fin D.slotWidth → MF.Q) (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)
  (hslot : Function.Injective slotOf)

include typed hslot in
/-- **The moved cups read the labelled twisted resolution** (Lemma 13.27): the code cups between the merges of the
new lines into the first frame at the places of their leg values and the left merges into the second frame, with the
right end of the cup of the line `j` moved by `π_(t⁻¹)` into the place `σ_(t⁻¹)` of its place, are `twRes_t u`. -/
theorem mergedCups_twRes (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (hA : TwistLaws D A act) (tw : MergedTwist D MF A) (t : H) (u : TypedLegs (slotLegs D) (resSorts D)) :
    ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) ⊗ₖ
          MF.leftRev (fun j => tw.π t⁻¹ (c' j)) (fun j => tw.σ t⁻¹ (lineSlot D slotOf j))) =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).twRes A t u.1).map L.complexEmbedding := by
  have hres := mergedCups_res D laws MF slotOf typed hslot hmul hact onto u
  have hmap : ((RecordCodeLegs.ofSlots D (le_refl _) laws).twRes A t u.1).map L.complexEmbedding =
      ((1 : Matrix D.Reg D.Reg ℂ) ⊗ₖ ((A t).map L.complexEmbedding)ᴴ) *
        ((RecordCodeLegs.ofSlots D (le_refl _) laws).res u.1).map L.complexEmbedding *
          ((1 : Matrix D.Reg D.Reg ℂ) ⊗ₖ (A t).map L.complexEmbedding) := by
    have hadj : ∀ {X Y : Type} (M : Matrix X Y L.K), (D.adj M).map L.complexEmbedding =
        (M.map L.complexEmbedding)ᴴ := fun M => by
      ext i j
      simp only [Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        laws.conj_embedding]
      rfl
    have hk : ((1 : Matrix D.Reg D.Reg L.K) ⊗ₖ A t).map L.complexEmbedding =
        (1 : Matrix D.Reg D.Reg ℂ) ⊗ₖ (A t).map L.complexEmbedding := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
    have e : (RecordCodeLegs.ofSlots D (le_refl _) laws).twRes A t u.1 =
        D.adj ((1 : Matrix D.Reg D.Reg L.K) ⊗ₖ A t) * (RecordCodeLegs.ofSlots D (le_refl _) laws).res u.1 *
          ((1 : Matrix D.Reg D.Reg L.K) ⊗ₖ A t) := rfl
    rw [e, Matrix.map_mul, Matrix.map_mul, hadj, hk, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hmap, ← hres, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← tw.adj_leftRev laws hA hmul t c' (lineSlot D slotOf)]

include typed hslot in
/-- **The moved reversed cups read the labelled twisted reversed resolution** (Lemma 13.27 rule 1): the code cups
between the merges of the left ends into the unit state of the first frame, moved by `π_t` into the place `σ_t` of
the place of the line, and the left merges of the right ends into the second frame at the places of their leg values,
are `twResRev_t u`. -/
theorem mergedCups_twResRev (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (hA : TwistLaws D A act) (tw : MergedTwist D MF A) (t : H) (u : TypedLegs (slotLegs D) (resSorts D)) :
    ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.zFwd (fun j => tw.π t (c j)) (fun j => tw.σ t (lineSlot D slotOf j)) ⊗ₖ
          MF.leftFwd c' (legSlots D slotOf (resSorts D) u)) =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).twResRev A act t u.1).map L.complexEmbedding := by
  have hres : ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P,
      (∏ j, MF.cup (c j) (c' j)) •
        (MF.zFwd c (lineSlot D slotOf) ⊗ₖ MF.leftFwd c' (legSlots D slotOf (resSorts D) u)) =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).resRev u.1).map L.complexEmbedding := by
    rw [MF.cups_fwd]
    exact mergedTests_resRev D laws MF slotOf typed hslot onto hmul hact u
  have hmap : ((RecordCodeLegs.ofSlots D (le_refl _) laws).twResRev A act t u.1).map L.complexEmbedding =
      ((A t).map L.complexEmbedding ⊗ₖ (1 : Matrix D.Reg D.Reg ℂ)) *
        ((RecordCodeLegs.ofSlots D (le_refl _) laws).resRev u.1).map L.complexEmbedding *
          (((A t).map L.complexEmbedding)ᴴ ⊗ₖ (1 : Matrix D.Reg D.Reg ℂ)) := by
    have hadj : ∀ {X Y : Type} (M : Matrix X Y L.K), (D.adj M).map L.complexEmbedding =
        (M.map L.complexEmbedding)ᴴ := fun M => by
      ext i j
      simp only [Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        laws.conj_embedding]
      rfl
    have hk : (A t ⊗ₖ (1 : Matrix D.Reg D.Reg L.K)).map L.complexEmbedding =
        (A t).map L.complexEmbedding ⊗ₖ (1 : Matrix D.Reg D.Reg ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
    rw [(RecordCodeLegs.ofSlots D (le_refl _) laws).twResRev_eq hA t u.1, Matrix.map_mul, Matrix.map_mul, hadj,
      hk, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hmap, ← hres, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← tw.zFwd_adj laws hA hmul t c (lineSlot D slotOf)]

/-! ## The physical realization -/

variable (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

/-- **The moved cups of the twists as members**: at every twist `t`, the cups of the labelled resolution with the
right end of the cup of the line `j` moved by `π_(t⁻¹)` into the place `σ_(t⁻¹)` of its place, and the cups of the
labelled reversed resolution with the left end moved by `π_t` into the place `σ_t` of its place. -/
structure MergedTwistMembers (tw : MergedTwist D MF A) : Prop where
  twRes : ∀ (t : H) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (mergedMovedCupPB D MF (fun j => tw.σ t⁻¹ (lineSlot D slotOf j)) (tw.π t⁻¹) τ₁ τ₂)
  twResRev : ∀ (t : H) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
      (mergedMovedRevCupPB D MF (fun j => tw.σ t (lineSlot D slotOf j)) (tw.π t) τ₁ τ₂)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The labelled twisted resolutions realized physically at the member frame of a merged frame** (Lemma 13.27 and
Section 14 rule 3): for a twist of the merged frame with its moved cups as members, at every twist the labelled
twisted resolution and the labelled twisted reversed resolution hold physically, with the new legs, attachments and
leg reductions of the labelled resolution and of the labelled reversed resolution. -/
theorem mergedMemberFrame_twistClosure (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (hA : TwistLaws D A act) (tw : MergedTwist D MF A) (mem : MergedTwistMembers D MF A slotOf Mem tw) :
    TwistClosure (RecordCodeLegs.ofSlots D (le_refl _) laws) A act (MMF).toPhysical where
  twRes t := mergedMemberFrame_movedCups D MF slotOf _ _ typed hslot Mem _
    (mergedCups_twRes D MF A slotOf typed hslot laws hmul hact onto hA tw t)
    (fun w hw => (RecordCodeLegs.ofSlots D (le_refl _) laws).twRes_off A t w fun g h =>
      hw fun j => h ▸ ofSlots_resBlock_mem D laws g j)
    (mem.twRes t)
  twResRev t := mergedMemberFrame_movedRevCups D MF slotOf _ _ typed hslot Mem _
    (mergedCups_twResRev D MF A slotOf typed hslot laws hmul hact onto hA tw t)
    (fun w hw => (RecordCodeLegs.ofSlots D (le_refl _) laws).twResRev_off A act t w fun g h =>
      hw fun j => h ▸ ofSlots_resBlock_mem D laws g j)
    (mem.twResRev t)

end Merged

/-! ## The case of a slot resolution -/

section Copy

variable (D : RecordDatum L) (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts}
  (R : F.SlotResolution sort D.rdim) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (slotOf : Fin D.slotWidth → Fin (n + 2)) (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  {H : Type} [Group H] (A : H → Matrix D.Reg D.Reg L.K) {act : H → D.Perms → D.Perms}

/-- **The labelled twisted resolutions realized physically at the member frame of a slot resolution**: the case of its
merged frame, whose images are the compressed slot images. -/
theorem resMemberFrame_twistClosure (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂))
    (hact : SlotActionTie D F R slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotOf u = j)
    (hA : TwistLaws D A act) (tw : MergedTwist D (R.toMergedFrame full) A)
    (mem : MergedTwistMembers D (R.toMergedFrame full) A slotOf Mem tw) :
    TwistClosure (RecordCodeLegs.ofSlots D (le_refl _) laws) A act
      (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical :=
  mergedMemberFrame_twistClosure D (R.toMergedFrame full) A slotOf typed hslot Mem laws hmul
    ((slotActionTie_iff D F R slotOf full).1 hact) onto hA tw mem

end Copy

end SymPlGH.Evaluation.Odd.Record
