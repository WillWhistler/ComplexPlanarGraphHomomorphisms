module

public import SymPlGH.Evaluation.Odd.Selection.SuperTransport
public import SymPlGH.Algebra.SuperStar.StarCorner
public import SymPlGH.Algebra.Super.CommutantExpectation

/-!
# Nonzero loops of the graded blocks (Lemma 15.17)

See Lemma 15.17.

The route: the corner of a graded block `z_a` is read in a homogeneous orthonormal basis of its
range (`HomCorner`: an isometry `V` with `V Vᴴ = z_a` intertwining the parities); there the block
is a graded-simple graded `*`-subalgebra `A_a` of the matrices (`cornerSub`, `cornerSub_gradedSimple`:
its supercentre is the corner of the supercentre of `B`, which is `ℂ z_a`). The reconstruction of
`Algebra/Super/Split.lean` (`avg_reconstruct`: `∑_j v_j Avg(v_jᴴ x) = κ x` with `Avg` landing in the
graded commutant, the decomposition `X = B_a · L(X)` of the text) applied to a nonzero element of
`z_a C_g z_a` gives a nonzero element of the graded commutant in `z_a C_g z_a`
(`exists_gloop_ne_zero`), for every `g` fixing the block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators ComplexOrder

section Isometry

variable {n : Type} [Fintype n]

/-- A projection is `V Vᴴ` for an isometry `V`. -/
theorem exists_projection_isometry' (P : Matrix n n ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    ∃ (k : ℕ) (V : Matrix n (Fin k) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  let e := Fintype.equivFin n
  obtain ⟨k, V', h1, h2⟩ := SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra.exists_projection_isometry
    (P.submatrix e.symm e.symm) (by rw [conjTranspose_submatrix, hP])
    (by rw [submatrix_mul_equiv, hPP])
  refine ⟨k, V'.submatrix e id, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, h1]; rfl
  · ext i j
    have := congrFun (congrFun h2 (e i)) (e j)
    simpa [Matrix.mul_apply, conjTranspose_submatrix] using this

end Isometry

namespace SuperCutAlgebra

variable {A : SuperCutAlgebra}

/-- **A homogeneous orthonormal basis of the range of an even projection.** -/
structure HomCorner (A : SuperCutAlgebra) (z : Matrix A.ι A.ι ℂ) where
  κ : Type
  [fin : Fintype κ]
  [dec : DecidableEq κ]
  par' : κ → ZMod 2
  V : Matrix A.ι κ ℂ
  iso : Vᴴ * V = 1
  range : V * Vᴴ = z
  even : gradingOp A.par * V = V * gradingOp par'

attribute [instance] HomCorner.fin HomCorner.dec

/-- The even and the odd coordinate projections. -/
def evenProj (A : SuperCutAlgebra) : Matrix A.ι A.ι ℂ := (1 / 2 : ℂ) • (1 + A.γ)
/-- The projection `(1 - γ)/2` onto the odd part of the graded algebra. -/
def oddProj (A : SuperCutAlgebra) : Matrix A.ι A.ι ℂ := (1 / 2 : ℂ) • (1 - A.γ)

/-- The parity operator fixes the even projection. -/
theorem γ_evenProj : A.γ * evenProj A = evenProj A := by
  rw [evenProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, A.γ_invol, add_comm]

/-- The parity operator negates the odd projection. -/
theorem γ_oddProj : A.γ * oddProj A = -oddProj A := by
  rw [oddProj, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, A.γ_invol, ← smul_neg, neg_sub]

/-- The even projection is self-adjoint. -/
theorem evenProj_herm : (evenProj A)ᴴ = evenProj A := by
  simp [evenProj, conjTranspose_smul, conjTranspose_add, A.γ_herm]

/-- The odd projection is self-adjoint. -/
theorem oddProj_herm : (oddProj A)ᴴ = oddProj A := by
  simp [oddProj, conjTranspose_smul, conjTranspose_sub, A.γ_herm]

/-- The even and odd projections sum to one. -/
theorem evenProj_add_oddProj : evenProj A + oddProj A = 1 := by
  rw [evenProj, oddProj, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : Matrix A.ι A.ι ℂ),
    smul_smul]; norm_num

/-- The even and odd projections are orthogonal. -/
theorem evenProj_mul_oddProj : evenProj A * oddProj A = 0 := by
  rw [evenProj, oddProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, A.γ_invol, Matrix.one_mul]
  simp

/-- The even projection is idempotent. -/
theorem evenProj_idem : evenProj A * evenProj A = evenProj A := by
  have h := congrArg (evenProj A * ·) (evenProj_add_oddProj (A := A))
  simp only [Matrix.mul_add, evenProj_mul_oddProj, add_zero, Matrix.mul_one] at h
  exact h

/-- The odd projection is idempotent. -/
theorem oddProj_idem : oddProj A * oddProj A = oddProj A := by
  have h := congrArg (· * oddProj A) (evenProj_add_oddProj (A := A))
  simp only [Matrix.add_mul, evenProj_mul_oddProj, zero_add, Matrix.one_mul] at h
  exact h

/-- Elements commuting with the parity operator commute with the even projection. -/
theorem comm_evenProj {z : Matrix A.ι A.ι ℂ} (hz : A.γ * z * A.γ = z) :
    z * evenProj A = evenProj A * z := by
  have hγ : z * A.γ = A.γ * z := by
    conv_lhs => rw [← hz]
    rw [Matrix.mul_assoc, A.γ_invol, Matrix.mul_one]
  rw [evenProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, hγ]

/-- Elements commuting with the parity operator commute with the odd projection. -/
theorem comm_oddProj {z : Matrix A.ι A.ι ℂ} (hz : A.γ * z * A.γ = z) :
    z * oddProj A = oddProj A * z := by
  have hγ : z * A.γ = A.γ * z := by
    conv_lhs => rw [← hz]
    rw [Matrix.mul_assoc, A.γ_invol, Matrix.mul_one]
  rw [oddProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, hγ]

/-- An even self-adjoint idempotent has a homogeneous orthonormal basis of its range. -/
theorem exists_homCorner {z : Matrix A.ι A.ι ℂ} (hzh : zᴴ = z) (hzz : z * z = z)
    (hze : A.γ * z * A.γ = z) : Nonempty (HomCorner A z) := by
  obtain ⟨P0, hP0⟩ : ∃ P, P = z * evenProj A := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P, P = z * oddProj A := ⟨_, rfl⟩
  have c0 := comm_evenProj hze
  have c1 := comm_oddProj hze
  have h0 : P0ᴴ = P0 := by rw [hP0, conjTranspose_mul, evenProj_herm, hzh, ← c0]
  have h1 : P1ᴴ = P1 := by rw [hP1, conjTranspose_mul, oddProj_herm, hzh, ← c1]
  have i0 : P0 * P0 = P0 := by
    rw [hP0, Matrix.mul_assoc, ← Matrix.mul_assoc (evenProj A), ← c0, Matrix.mul_assoc,
      evenProj_idem, ← Matrix.mul_assoc, hzz]
  have i1 : P1 * P1 = P1 := by
    rw [hP1, Matrix.mul_assoc, ← Matrix.mul_assoc (oddProj A), ← c1, Matrix.mul_assoc,
      oddProj_idem, ← Matrix.mul_assoc, hzz]
  have γP0 : A.γ * P0 = P0 := by rw [hP0, c0, ← Matrix.mul_assoc, γ_evenProj]
  have γP1 : A.γ * P1 = -P1 := by rw [hP1, c1, ← Matrix.mul_assoc, γ_oddProj, Matrix.neg_mul]
  obtain ⟨k0, V0, a0, b0⟩ := exists_projection_isometry' P0 h0 i0
  obtain ⟨k1, V1, a1, b1⟩ := exists_projection_isometry' P1 h1 i1
  have V0e : V0 = P0 * V0 := by rw [← b0, Matrix.mul_assoc, a0, Matrix.mul_one]
  have V1e : V1 = P1 * V1 := by rw [← b1, Matrix.mul_assoc, a1, Matrix.mul_one]
  have g0 : A.γ * V0 = V0 := by rw [V0e, ← Matrix.mul_assoc, γP0]
  have g1 : A.γ * V1 = -V1 := by rw [V1e, ← Matrix.mul_assoc, γP1, Matrix.neg_mul]
  have P01 : P0ᴴ * P1 = 0 := by
    rw [h0, hP0, hP1]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (evenProj A), ← c0, Matrix.mul_assoc,
      evenProj_mul_oddProj, Matrix.mul_zero, Matrix.mul_zero]
  have V01 : V0ᴴ * V1 = 0 := by
    rw [V0e, V1e, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P0ᴴ, P01,
      Matrix.zero_mul, Matrix.mul_zero]
  have V10 : V1ᴴ * V0 = 0 := by
    have := congrArg conjTranspose V01
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  refine ⟨⟨Fin k0 ⊕ Fin k1, Sum.elim (fun _ => 0) (fun _ => 1), Matrix.fromCols V0 V1, ?_, ?_, ?_⟩⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, a0, a1, V01, V10,
      fromBlocks_one]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, b0, b1, hP0, hP1]
    rw [← Matrix.mul_add, evenProj_add_oddProj, Matrix.mul_one]
  · rw [mul_fromCols]
    change Matrix.fromCols (A.γ * V0) (A.γ * V1) = _
    rw [g0, g1]
    ext i (j | j) <;> simp [gradingOp, Matrix.fromCols, sgn_zero, sgn_one, Matrix.mul_diagonal]

namespace HomCorner

variable {z : Matrix A.ι A.ι ℂ} (H : HomCorner A z)

/-- The adjoint of `V` intertwines the two parity operators. -/
theorem even_adj : H.Vᴴ * gradingOp A.par = gradingOp H.par' * H.Vᴴ := by
  have := congrArg conjTranspose H.even
  rwa [conjTranspose_mul, conjTranspose_mul, gradingOp_herm, gradingOp_herm] at this

/-- The parity conjugation of a compressed matrix is the compression of its parity conjugation. -/
theorem conj_γ (X : Matrix H.κ H.κ ℂ) :
    gradingOp A.par * (H.V * X * H.Vᴴ) * gradingOp A.par =
      H.V * (gradingOp H.par' * X * gradingOp H.par') * H.Vᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H.even, Matrix.mul_assoc _ H.Vᴴ, H.even_adj]
  simp only [Matrix.mul_assoc]

/-- Compression by `V` intertwines conjugation by the two parity operators. -/
theorem conjAdj_γ (Y : Matrix A.ι A.ι ℂ) :
    gradingOp H.par' * (H.Vᴴ * Y * H.V) * gradingOp H.par' =
      H.Vᴴ * (gradingOp A.par * Y * gradingOp A.par) * H.V := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← H.even_adj, Matrix.mul_assoc _ H.V, ← H.even]
  simp only [Matrix.mul_assoc]

/-- Conjugation by `V` carries even parts to even parts. -/
theorem evenPart_conj (X : Matrix H.κ H.κ ℂ) :
    evenPart A.par (H.V * X * H.Vᴴ) = H.V * evenPart H.par' X * H.Vᴴ := by
  rw [evenPart, evenPart, H.conj_γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul]

/-- Conjugation by `V` carries odd parts to odd parts. -/
theorem oddPart_conj (X : Matrix H.κ H.κ ℂ) :
    oddPart A.par (H.V * X * H.Vᴴ) = H.V * oddPart H.par' X * H.Vᴴ := by
  rw [oddPart, oddPart, H.conj_γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul]

/-- Compression by `V` carries even parts to even parts. -/
theorem evenPart_conjAdj (Y : Matrix A.ι A.ι ℂ) :
    evenPart H.par' (H.Vᴴ * Y * H.V) = H.Vᴴ * evenPart A.par Y * H.V := by
  rw [evenPart, evenPart, H.conjAdj_γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul]

/-- Compression by `V` carries odd parts to odd parts. -/
theorem oddPart_conjAdj (Y : Matrix A.ι A.ι ℂ) :
    oddPart H.par' (H.Vᴴ * Y * H.V) = H.Vᴴ * oddPart A.par Y * H.V := by
  rw [oddPart, oddPart, H.conjAdj_γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul]

/-- The corner projection fixes the corner isometry. -/
theorem zV : z * H.V = H.V := by
  calc z * H.V = H.V * H.Vᴴ * H.V := by rw [H.range]
    _ = H.V := by rw [Matrix.mul_assoc, H.iso, Matrix.mul_one]

/-- The adjoint corner isometry absorbs the corner projection. -/
theorem Vz : H.Vᴴ * z = H.Vᴴ := by
  calc H.Vᴴ * z = H.Vᴴ * (H.V * H.Vᴴ) := by rw [H.range]
    _ = H.Vᴴ := by rw [← Matrix.mul_assoc, H.iso, Matrix.one_mul]

variable (hz : A.EvenCentral z)
include hz

/-- Multiplying a compressed matrix by a grade zero element compresses the product. -/
theorem mul_vac (E : Matrix H.κ H.κ ℂ) {u : Matrix A.ι A.ι ℂ} (hu : u ∈ A.part 0) :
    H.V * E * H.Vᴴ * u = H.V * (E * (H.Vᴴ * u * H.V)) * H.Vᴴ := by
  have h : H.Vᴴ * u = H.Vᴴ * u * H.V * H.Vᴴ := by
    rw [Matrix.mul_assoc (H.Vᴴ * u) H.V H.Vᴴ, H.range, Matrix.mul_assoc, ← hz.1.2 u hu,
      ← Matrix.mul_assoc, H.Vz]
  conv_lhs => rw [Matrix.mul_assoc _ H.Vᴴ u, h]
  simp only [Matrix.mul_assoc]

/-- A grade zero element times a compressed matrix compresses the product. -/
theorem vac_mul (E : Matrix H.κ H.κ ℂ) {u : Matrix A.ι A.ι ℂ} (hu : u ∈ A.part 0) :
    u * (H.V * E * H.Vᴴ) = H.V * ((H.Vᴴ * u * H.V) * E) * H.Vᴴ := by
  have h : u * H.V = H.V * (H.Vᴴ * u * H.V) := by
    calc u * H.V = u * (z * H.V) := by rw [H.zV]
      _ = z * u * H.V := by rw [← Matrix.mul_assoc, ← hz.1.2 u hu]
      _ = H.V * H.Vᴴ * u * H.V := by rw [H.range]
      _ = H.V * (H.Vᴴ * u * H.V) := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]

/-- An element of the corner supercommuting with the corner of the vacuum supercommutes with the
vacuum. -/
theorem gComm_of_corner {W : Matrix H.κ H.κ ℂ}
    (hW : ∀ y ∈ A.part 0, Supercommutes H.par' W (H.Vᴴ * y * H.V)) :
    H.V * W * H.Vᴴ ∈ A.gComm := by
  intro y hy
  have hy0 : y ∈ A.part 0 := hy
  have he : evenPart A.par y ∈ A.part 0 := evenPart_mem (A := A.vacuumSub) hy
  have ho : oddPart A.par y ∈ A.part 0 := oddPart_mem (A := A.vacuumSub) hy
  obtain ⟨h1, h2, h3⟩ := hW y hy0
  rw [H.evenPart_conjAdj] at h2
  rw [H.oddPart_conjAdj] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [H.evenPart_conj, H.mul_vac hz _ hy0, H.vac_mul hz _ hy0, h1]
  · rw [H.oddPart_conj, H.mul_vac hz _ he, H.vac_mul hz _ he, h2]
  · rw [H.oddPart_conj, H.mul_vac hz _ ho, H.vac_mul hz _ ho, h3, Matrix.mul_neg,
      Matrix.neg_mul]

omit hz in
/-- **The corner of the vacuum** in the homogeneous coordinates of the range of `z`. -/
def cornerSub (hz0 : z ∈ A.part 0) : GradedStarSub H.par' where
  carrier :=
    { carrier := {x | ∃ b ∈ A.part 0, x = H.Vᴴ * b * H.V}
      mul_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
        refine ⟨b * z * b', ?_, ?_⟩
        · have h1 := A.mul_mem hb hz0; rw [add_zero] at h1
          have h2 := A.mul_mem h1 hb'; rwa [add_zero] at h2
        · rw [show H.Vᴴ * b * H.V * (H.Vᴴ * b' * H.V) = H.Vᴴ * (b * (H.V * H.Vᴴ) * b') * H.V by
            simp only [Matrix.mul_assoc], H.range]
      one_mem' := ⟨1, A.one_mem, by rw [Matrix.mul_one, H.iso]⟩
      add_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨b + b', (A.part 0).add_mem hb hb', by rw [Matrix.mul_add, Matrix.add_mul]⟩
      zero_mem' := ⟨0, (A.part 0).zero_mem, by simp⟩
      algebraMap_mem' := fun c => ⟨c • 1, (A.part 0).smul_mem c A.one_mem, by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, H.iso]⟩ }
  star_mem := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨bᴴ, ?_, ?_⟩
    · have := A.star_mem hb; rwa [neg_zero] at this
    · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  graded_mem := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨gradingOp A.par * b * gradingOp A.par, A.part_γ hb, H.conjAdj_γ b⟩

end HomCorner

/-- **The corner of a graded block is graded-simple.** -/
theorem cornerSub_gradedSimple (a : Fin A.superBlocks.r) (H : HomCorner A (A.z a)) :
    GradedSimple (H.cornerSub (A.superBlocks.central a).1) := by
  have hz := A.superBlocks.p_mem a
  rintro _ ⟨b, hb, rfl⟩ hc
  have hw : H.V * (H.Vᴴ * b * H.V) * H.Vᴴ ∈ A.gComm :=
    H.gComm_of_corner hz fun y hy => hc _ ⟨y, hy, rfl⟩
  have hwz : H.V * (H.Vᴴ * b * H.V) * H.Vᴴ = A.z a * b * A.z a := by
    rw [show H.V * (H.Vᴴ * b * H.V) * H.Vᴴ = H.V * H.Vᴴ * b * (H.V * H.Vᴴ) by
      simp only [Matrix.mul_assoc], H.range]
  have hmem : A.z a * b * A.z a ∈ A.gloop a 0 := by
    refine ⟨?_, ?_, hwz ▸ hw⟩
    · have h1 := A.mul_mem (A.superBlocks.central a).1 hb; rw [add_zero] at h1
      have h2 := A.mul_mem h1 (A.superBlocks.central a).1; rwa [add_zero] at h2
    · simp only [← Matrix.mul_assoc, A.superBlocks.idem]
      rw [Matrix.mul_assoc _ (A.z a) (A.z a), A.superBlocks.idem]
  obtain ⟨t, ht⟩ := gloop_zero_eq hmem
  refine ⟨t, ?_⟩
  have e : H.Vᴴ * (H.V * (H.Vᴴ * b * H.V) * H.Vᴴ) * H.V = H.Vᴴ * b * H.V := by
    simp only [← Matrix.mul_assoc, H.iso, Matrix.one_mul]
    simp only [Matrix.mul_assoc, H.iso, Matrix.mul_one]
  rw [← e, hwz, ht, Matrix.mul_smul, Matrix.smul_mul, H.Vz, H.iso]

/-- The parity twist commutes with compression. -/
theorem HomCorner.twist_conj {z : Matrix A.ι A.ι ℂ} (H : HomCorner A z) (p : ZMod 2)
    (Y : Matrix H.κ H.κ ℂ) : H.V * twist H.par' p Y * H.Vᴴ = twist A.par p (H.V * Y * H.Vᴴ) := by
  unfold twist; split_ifs
  · rfl
  · exact (H.conj_γ Y).symm

/-- Compression by the corner isometry is multiplicative. -/
theorem HomCorner.conj_mul {z : Matrix A.ι A.ι ℂ} (H : HomCorner A z) (P Q : Matrix H.κ H.κ ℂ) :
    H.V * (P * Q) * H.Vᴴ = (H.V * P * H.Vᴴ) * (H.V * Q * H.Vᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H.Vᴴ H.V, H.iso, Matrix.one_mul]

/-- **(Lemma 15.17).** `L_{ag} ≠ 0` for every `g` fixing the graded block `a`. -/
theorem exists_gloop_ne_zero {a : Fin A.superBlocks.r} {g : A.G}
    (hg : A.superBlocks.move g a = a) : ∃ x ∈ A.gloop a g, x ≠ 0 := by
  have hz := A.superBlocks.p_mem a
  have hz0 : A.z a ∈ A.part 0 := hz.1.1
  have zc : ∀ c ∈ A.part g, c * A.z a = A.z a * c := fun c hc => by
    rw [(A.split g).mul_eq_theta_mul hz.1 hc, A.superBlocks.theta_eq, hg]
  let s := A.split g
  have hsum : ∑ j, (A.z a * s.x j) * (s.y j * A.z a) = A.z a := by
    have e : A.z a * (∑ j, s.x j * s.y j) * A.z a =
        ∑ j, (A.z a * s.x j) * (s.y j * A.z a) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.mul_assoc]
    rw [← e, s.sum, Matrix.mul_one, A.superBlocks.idem]
  obtain ⟨j, hj⟩ : ∃ j, A.z a * s.x j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply A.superBlocks.ne_zero a
    exact hsum.symm.trans (Finset.sum_eq_zero fun j _ => by rw [hno j, Matrix.zero_mul])
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = A.z a * s.x j := ⟨_, rfl⟩
  rw [← hx0] at hj
  have x0c : A.z a * x0 * A.z a = x0 := by
    calc A.z a * x0 * A.z a = A.z a * (A.z a * (s.x j * A.z a)) := by
          rw [hx0]; simp only [Matrix.mul_assoc]
      _ = A.z a * (A.z a * (A.z a * s.x j)) := by rw [zc _ (s.x_mem j)]
      _ = x0 := by
          rw [hx0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, A.superBlocks.idem, A.superBlocks.idem]
  obtain ⟨H⟩ := exists_homCorner (A.superBlocks.herm a) (A.superBlocks.idem a) hz.2
  have hA' := cornerSub_gradedSimple a H
  obtain ⟨b⟩ := exists_homBasis (H.cornerSub hz0)
  obtain ⟨a0⟩ : Nonempty H.κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply A.superBlocks.ne_zero a
    have e : H.V * H.Vᴴ = 0 := by ext i i'; simp [Matrix.mul_apply]
    exact H.range.symm.trans e
  have hV0 : ∀ v ∈ (H.cornerSub hz0).carrier, H.V * v * H.Vᴴ ∈ A.part 0 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [show H.V * (H.Vᴴ * c * H.V) * H.Vᴴ = H.V * H.Vᴴ * c * (H.V * H.Vᴴ) by
      simp only [Matrix.mul_assoc], H.range]
    have h1 := A.mul_mem hz0 hc; rw [add_zero] at h1
    have h2 := A.mul_mem h1 hz0; rwa [add_zero] at h2
  have back : ∀ Y : Matrix H.κ H.κ ℂ, H.Vᴴ * (H.V * Y * H.Vᴴ) * H.V = Y := by
    intro Y
    simp only [← Matrix.mul_assoc, H.iso, Matrix.one_mul]
    simp only [Matrix.mul_assoc, H.iso, Matrix.mul_one]
  set X := H.Vᴴ * x0 * H.V with hX
  have VX : H.V * X * H.Vᴴ = x0 := by
    rw [hX, show H.V * (H.Vᴴ * x0 * H.V) * H.Vᴴ = H.V * H.Vᴴ * x0 * (H.V * H.Vᴴ) by
      simp only [Matrix.mul_assoc], H.range, x0c]
  have X0 : X ≠ 0 := fun h => hj (by rw [← VX, h]; simp)
  have kne : (b.k : ℂ) ≠ 0 := by
    have h1 : (1 : Matrix H.κ H.κ ℂ) ∈ Submodule.span ℂ (Set.range b.v) := by
      rw [b.span]; exact (H.cornerSub hz0).carrier.one_mem
    intro hk
    have hk' : b.k = 0 := by exact_mod_cast hk
    have : Set.range b.v = ∅ := by
      rw [Set.range_eq_empty_iff]
      exact ⟨fun i => by have := i.2; omega⟩
    rw [this, Submodule.span_empty, Submodule.mem_bot] at h1
    have := congrFun (congrFun h1 a0) a0
    simp at this
  have hrec := avg_reconstruct (H.cornerSub hz0) b.v b.pv b.mem b.hom b.orth b.span hA' a0 X
  obtain ⟨j', hj'⟩ : ∃ j', avgL H.par' b.v b.pv ((b.v j')ᴴ * X) ≠ 0 := by
    by_contra hno
    push Not at hno
    simp only [hno, Matrix.mul_zero, Finset.sum_const_zero] at hrec
    have : Nonempty H.κ := ⟨a0⟩
    have hc : (Fintype.card (Fin b.k) : ℂ) / (Fintype.card H.κ : ℂ) ^ 2 ≠ 0 := by
      rw [Fintype.card_fin]
      exact div_ne_zero kne (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero))
    exact X0 ((smul_eq_zero.mp hrec.symm).resolve_left hc)
  set W := avgL H.par' b.v b.pv ((b.v j')ᴴ * X) with hWdef
  have hW : W ∈ gradedCommutant H.par' (H.cornerSub hz0).carrier :=
    avgL_mem (H.cornerSub hz0) b.v b.pv b.mem b.hom b.orth b.span _
  refine ⟨H.V * W * H.Vᴴ, ⟨?_, ?_, H.gComm_of_corner hz fun y hy => hW _ ⟨y, hy, rfl⟩⟩, ?_⟩
  · rw [hWdef, avgL_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [H.conj_mul, H.conj_mul, H.twist_conj, H.conj_mul, VX]
    have hvi := hV0 _ (b.mem i)
    have hvi' : H.V * (b.v i)ᴴ * H.Vᴴ ∈ A.part 0 := by
      have := hV0 _ ((H.cornerSub hz0).star_mem _ (b.mem i)); exact this
    have hvj' : H.V * (b.v j')ᴴ * H.Vᴴ ∈ A.part 0 := hV0 _ ((H.cornerSub hz0).star_mem _ (b.mem j'))
    have hx0 : x0 ∈ A.part g := by
      rw [hx0]; have := A.mul_mem hz0 (s.x_mem j); rwa [zero_add] at this
    have t1 := A.mul_mem hvj' hx0
    rw [zero_add] at t1
    have t2 := A.mul_mem hvi (twist_mem_part (b.pv i) t1)
    rw [zero_add] at t2
    have t3 := A.mul_mem t2 hvi'
    rwa [add_zero] at t3
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H.zV, Matrix.mul_assoc, H.Vz]
  · intro h0
    apply hj'
    rw [← back W, h0]
    simp

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
