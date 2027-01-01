module

public import SymPlGH.Evaluation.Odd.Fine.CodeCross
public import SymPlGH.Evaluation.Odd.Fine.Atoms
public import SymPlGH.Problem.Native.NativeAnchoredProbeRange
public import SymPlGH.Problem.Marked.MarkedSupportedChoi
public import SymPlGH.Problem.NativeFine.NativeFineCodeCable
public import SymPlGH.Core.AdjacentGramChoi

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total-zero projections of the fine lifts and their naturality (Lemma 15.16, Section 13)

Lemma 15.16 (a total-zero projection `P_B` on `B` (the
vacuum projection when `B` is one letter); in the construction of the lift: `P_B` passes the S-host and the
seed cables, since it fixes the tensor of the units, which the host and the old passages pass literally,
and Section 13 applies), Section 13 (transport of ranges).

* `ResiduePalette.commutes_projection_of_placedAnchoredRange` (Lemma 13.3 at a palette): an actual
  orthogonal projection `Q` on a host word fixing a nonzero vector `η` commutes with every actual
  unitary passage `T` of a probe through the host that flips `η` and a nonzero vector of the probe:
  `T (1 ⊗ Q) = (Q ⊗ 1) T`.
* At a `FineCodeData`: the vacuum projection `P_0` (`vacuumProj`) and the total-zero projection of
  the word `D D`, `P_DD = ∑ₓ P_xᵀ ⊗ P_x` over the atoms `P_x` of the maximal code (`totalZeroPair`).
  `P_DD` is `r` times the rotation of the Hilbert–Schmidt projection onto the code
  (`totalZeroPair_eq_choi`), so it is actual; both projections fix the tensor of the units, and
  `P_DD` fixes the cup; both are fixed by the grade-reversing duality (`vacuumProj_transpose`,
  `totalZeroPair_selfMate`).
* Naturality (Lemma 13.3): `P_0` commutes with every passage of a fine strand through the strand it acts
  on and with the passage of the strand it acts on (`exch_vacuumProj`, `exch_vacuumProj_passing`);
  `P_DD` commutes with the cable of every fine strand through the pair it acts on and with the
  cable of that pair through every fine strand (`cable_totalZeroPair`,
  `cable_totalZeroPair_passing`, `cable_totalZeroPair_S`); `P_0` commutes with the passages of the
  codes through its strand (`pass_vacuumProj`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "emb" => P.field.complexEmbedding

/-- **Lemma 13.3 at a palette** (Section 13, transport of ranges): an actual orthogonal projection `Q`
on a host word fixing a nonzero vector `η` commutes with every actual unitary passage `T` of a
probe through the host which flips `η` and a nonzero vector `ε` of the probe. -/
theorem commutes_projection_of_placedAnchoredRange {a b : ℕ} {host : Fin a → Bool} {probe : Fin b → Bool}
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    (K : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (Q : Matrix I I ℂ) (adj : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (T : Matrix (I × D) (D × I) ℂ) (tIso : Tᴴ * T = 1)
    (η : I → ℂ) (ε : D → ℂ) (ηLive : η ≠ 0) (εLive : ε ≠ 0) (anchor : Q *ᵥ η = η)
    (hostFlip : ∀ x : D → ℂ, T *ᵥ (fun p => x p.1 * η p.2) = fun p => η p.1 * x p.2)
    (probeFlip : ∀ x : I → ℂ, T *ᵥ (fun p => ε p.1 * x p.2) = fun p => x p.1 * ε p.2)
    (projection : Q ∈ R.currentCodeMapBank host host 0 0 K K)
    (wire : (1 : Matrix D D ℂ) ∈ R.currentCodeMapBank probe probe 0 0 J J)
    (actual : T ∈ R.currentCodeMapBank (Fin.append probe host) (Fin.append host probe) 0 0
      (orderedProductChart J K) (orderedProductChart K J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ z, emb (conj z) = star (emb z))
    (edge : ∀ x y, emb (P.block x y ^ (M.period - 1)) = star (emb (P.block x y)))
    (left : ∀ m x, emb (P.leftFields.get (M.leftLabel m) x) = star (emb (P.leftFields.get m x)))
    (right : ∀ m x, emb (P.rightFields.get (M.rightLabel m) x) = star (emb (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    T * ((1 : Matrix D D ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix D D ℂ)) * T := by
  obtain ⟨GQ, q, qLive, readQ⟩ := projection
  obtain ⟨GE, e, eLive, readE⟩ := wire
  obtain ⟨GT, g, gLive, readG⟩ := actual
  have readE' : GE.table.map emb = emb e • (J * Jᴴ) := by simpa only [Matrix.mul_one] using readE
  obtain ⟨H, readH⟩ := exists_placedProbeRangeMarginal K J kIso jIso Q T GQ GE GT M emb conj
    keep edge left right q e g readQ readE' readG
  have nLive : emb (Fintype.card D : P.field.K) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scaleLive := mul_ne_zero ((map_ne_zero emb).mpr
    (mul_ne_zero gLive (mul_ne_zero (mul_ne_zero eLive qLive) ((map_ne_zero conj).mpr gLive)))) nLive
  have powers := H.finite_serialPowerRays_of_supportedRead emb K kIso (anchoredProjectionMarginal T Q)
    _ (by rwa [map_mul]) readH finite
  exact anchoredProjection_commute_of_two_units T Q tIso adj idem η ε ηLive εLive anchor
    hostFlip probeFlip powers

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The vacuum projection `P_0`** of a fine strand: the vacuum atom of its maximal code. -/
def vacuumProj (i : Bool) : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ :=
  (d.D i).codeAtom (d.root i)

/-- **The total-zero projection `P_DD` of the word `D D`** of a fine strand (Lemma 15.16):
`∑ₓ P_xᵀ ⊗ P_x` over the atoms `P_x` of the maximal code. -/
def totalZeroPair (i : Bool) :
    Matrix (FineProbeLabel S T i × FineProbeLabel S T i) (FineProbeLabel S T i × FineProbeLabel S T i) ℂ :=
  ∑ x, ((d.D i).codeAtom x)ᵀ ⊗ₖ (d.D i).codeAtom x

/-- Entries of the total-zero projection of a fine lift as a sum over the code atoms. -/
theorem totalZeroPair_apply (i : Bool) (a b c e : FineProbeLabel S T i) :
    d.totalZeroPair i (a, b) (c, e) = ∑ x, (d.D i).codeAtom x c a * (d.D i).codeAtom x b e := by
  simp only [totalZeroPair, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

/-- The vacuum projection of each fine lift is Hermitian. -/
theorem vacuumProj_hermitian (i : Bool) : (d.vacuumProj i).IsHermitian :=
  (d.D i).codeAtom_hermitian _

/-- The vacuum projection of each fine lift is idempotent. -/
theorem vacuumProj_idem (i : Bool) : IsIdempotentElem (d.vacuumProj i) := by
  change (d.D i).codeAtom _ * (d.D i).codeAtom _ = (d.D i).codeAtom _
  rw [(d.D i).codeAtom_mul]
  simp

/-- The total-zero projection of each fine lift is Hermitian. -/
theorem totalZeroPair_hermitian (i : Bool) : (d.totalZeroPair i).IsHermitian := by
  unfold totalZeroPair
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := ((d.D i).codeAtom_hermitian x).eq
  rw [Matrix.conjTranspose_kronecker, h]
  congr 1
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.transpose_apply]
  exact congrFun (congrFun h b) a

/-- The total-zero projection of each fine lift is idempotent. -/
theorem totalZeroPair_idem (i : Bool) : IsIdempotentElem (d.totalZeroPair i) := by
  unfold IsIdempotentElem totalZeroPair
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, (d.D i).codeAtom_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy, Ne.symm hy]
  · simp

/-- `P_DD` is `r` times the rotation of the Hilbert–Schmidt projection onto the maximal code, `r`
the common rank of the atoms (`FineCodeData.sizes`). -/
theorem totalZeroPair_eq_choi (i : Bool) :
    d.totalZeroPair i = ((d.D i).size (d.root i) : ℂ) • adjacentChoiOperator (d.D i).commutantChannel := by
  rw [← d.B_projection i]
  ext ⟨a, b⟩ ⟨c, e⟩
  have len : (d.D i).atomColumnLength (d.root i) * star ((d.D i).atomColumnLength (d.root i)) =
      ((d.D i).size (d.root i) : ℂ) := by
    simp only [SplitExpectationModel.atomColumnLength, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hlen := (d.D i).atomColumnLength_ne_zero (d.root i)
  rw [totalZeroPair_apply]
  simp only [adjacentChoiOperator, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, FineCodeData.B, SplitExpectationModel.uniformAtomChart,
    SplitExpectationModel.atomColumnMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have herm : star ((d.D i).codeAtom x e b) = (d.D i).codeAtom x b e :=
    congrFun (congrFun ((d.D i).codeAtom_hermitian x).eq b) e
  rw [herm, ← len, star_inv₀]
  have h1 := star_ne_zero.mpr hlen
  field_simp

/-- **`P_DD` is actual**: on the two sites of the strand with the chart of the pair. -/
theorem totalZeroPair_actual (i : Bool) :
    d.totalZeroPair i ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i))
      (neutralChannelWord (d.F.shore i)) 0 0 (orderedProductChart (d.F.chart i) (d.F.chart i))
      (orderedProductChart (d.F.chart i) (d.F.chart i)) := by
  obtain ⟨G, s, sLive, read⟩ :=
    X.palette.currentCodeMapBank_adjacentChoi (d.F.chart i) (d.real i) (d.code i)
  have nz : ((d.D i).size (d.root i) : X.presentation.field.K) ≠ 0 := by
    have : ((d.D i).size (d.root i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((d.D i).size_pos _).ne'
    intro h
    apply this
    have := congrArg X.presentation.field.complexEmbedding h
    rwa [map_natCast, map_zero] at this
  refine ⟨G, s / ((d.D i).size (d.root i) : X.presentation.field.K), div_ne_zero sLive nz, ?_⟩
  rw [read, d.totalZeroPair_eq_choi, Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_div₀, map_natCast,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ((d.D i).size_pos _).ne')]

/-- The vacuum projection of each fine lift lies in the current code map bank. -/
theorem vacuumProj_actual (i : Bool) :
    d.vacuumProj i ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => d.F.shore i) (fun _ : Fin 1 => d.F.shore i)
      0 0 (d.F.chart i) (d.F.chart i) :=
  d.vacuum i

/-- `P_0` fixes the unit of the strand. -/
theorem vacuumProj_fix (i : Bool) : d.vacuumProj i *ᵥ (fun _ => 1) = fun _ => 1 := by
  have h := d.line i (d.root i)
  simp only [↓reduceIte] at h
  exact h

/-- The transpose of a code atom applied to the all-ones vector is the all-ones vector at the root
    block and zero elsewhere. -/
theorem codeAtom_transpose_one (i : Bool) (x : Fin (d.D i).blockCount) :
    ((d.D i).codeAtom x)ᵀ *ᵥ (fun _ => (1 : ℂ)) = (if x = d.root i then fun _ => (1 : ℂ) else 0 : FineProbeLabel S T i →
        ℂ) := by
  have h := d.line i x
  funext a
  have ha := congrFun h a
  have herm : ∀ c, (d.D i).codeAtom x c a = star ((d.D i).codeAtom x a c) := fun c =>
    (congrFun (congrFun ((d.D i).codeAtom_hermitian x).eq c) a).symm
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, herm, Pi.one_apply] at ha ⊢
  rw [← star_sum, ha]
  split_ifs <;> simp

/-- `A ⊗ₖ B` applied to the all-ones vector is the product of the row sums. -/
theorem kronecker_mulVec_one {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ)
    (B : Matrix β β ℂ) :
    (A ⊗ₖ B) *ᵥ (fun _ => (1 : ℂ)) = fun p => (A *ᵥ fun _ => 1) p.1 * (B *ᵥ fun _ => 1) p.2 := by
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, mul_one, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- `P_DD` fixes the tensor of the units of the two letters. -/
theorem totalZeroPair_fix (i : Bool) : d.totalZeroPair i *ᵥ (fun _ => 1) = fun _ => 1 := by
  unfold totalZeroPair
  rw [Matrix.sum_mulVec]
  simp only [kronecker_mulVec_one, d.codeAtom_transpose_one]
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single (d.root i)]
  · simp only [↓reduceIte, one_mul]
    exact congrFun (d.vacuumProj_fix i) p.2
  · intro x _ hx
    simp [hx]
  · simp

/-- `P_0` is fixed by the transpose: the vacuum atom is the real class average. -/
theorem vacuumProj_transpose (i : Bool) : (d.vacuumProj i)ᵀ = d.vacuumProj i := by
  obtain ⟨classes, -, -, avg, -⟩ := d.flatAtoms i
  ext a b
  have herm : d.vacuumProj i b a = star (d.vacuumProj i a b) :=
    (congrFun (congrFun (d.vacuumProj_hermitian i).eq b) a).symm
  have real : star (d.vacuumProj i a b) = d.vacuumProj i a b := by
    simp only [vacuumProj, avg, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.transpose_apply, herm, real]

/-- **`P_DD` is fixed by the grade-reversing duality** of the pair: in the nested cup the two
letters are exchanged and each is transposed. -/
theorem totalZeroPair_selfMate (i : Bool) (a b c e : FineProbeLabel S T i) :
    d.totalZeroPair i (a, b) (c, e) = d.totalZeroPair i (e, c) (b, a) := by
  rw [totalZeroPair_apply, totalZeroPair_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _


/-- The passed unit flips: `R (x ⊗ 1) = 1 ⊗ x` for the passage of the strand `s` through `t`. -/
theorem exch_hostFlip (s t : Bool) (x : FineProbeLabel S T s → ℂ) :
    d.exch s t *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) = fun p => (fun _ => (1 : ℂ)) p.1 * x p.2 := by
  funext ⟨u, v⟩
  have h := (d.F.exchange s t).units.second
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul, ← Finset.sum_mul, h u v]
  simp

/-- The passing unit flips: `R (1 ⊗ y) = y ⊗ 1` for the passage of the strand `s` through `t`. -/
theorem exch_probeFlip (s t : Bool) (y : FineProbeLabel S T t → ℂ) :
    d.exch s t *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
  funext ⟨u, v⟩
  have h := (d.F.exchange s t).units.first
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul]
  calc ∑ a, ∑ b, d.exch s t (u, v) (a, b) * y b = ∑ b, (∑ a, d.exch s t (u, v) (a, b)) * y b := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ b, (if u = b then 1 else 0) * y b := Finset.sum_congr rfl fun b _ => by rw [h u v b]
    _ = y u := by simp

/-- The exchanges of the fine lifts lie in the current code map bank. -/
theorem exch_actual (s t : Bool) :
    d.exch s t ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore s) (fun _ : Fin 1 => d.F.shore t))
      (Fin.append (fun _ : Fin 1 => d.F.shore t) (fun _ : Fin 1 => d.F.shore s)) 0 0
      (orderedProductChart (d.F.chart s) (d.F.chart t)) (orderedProductChart (d.F.chart t) (d.F.chart s)) :=
  ⟨(d.F.exchange s t).placement, (d.F.exchange s t).scale, (d.F.exchange s t).scaleLive,
    (d.F.exchange s t).read⟩

include d in
/-- The all-ones vector is nonzero. -/
theorem unit_ne_zero (i : Bool) : (fun _ => (1 : ℂ) : FineProbeLabel S T i → ℂ) ≠ 0 := by
  have := d.nonempty i
  intro h
  exact one_ne_zero (congrFun h (Classical.arbitrary _))

include d in
/-- The entry list of the identity matrix on probe labels is nonzero. -/
theorem entries_one_ne_zero (i : Bool) :
    entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ≠ 0 := by
  have := d.nonempty i
  intro h
  have := congrFun h (Classical.arbitrary _, Classical.arbitrary _)
  simp [entries] at this

/-- A unitary carries a commutation to its adjoint. -/
theorem adjoint_comm_of_comm {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (A : Matrix n n ℂ) (B : Matrix m m ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (h : U * A = B * U) : Uᴴ * B = A * Uᴴ := by
  calc Uᴴ * B = Uᴴ * (B * U) * Uᴴ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, coiso, Matrix.mul_one]
    _ = Uᴴ * (U * A) * Uᴴ := by rw [h]
    _ = A * Uᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]

/-- **`P_0` passes every fine passage through the strand it acts on** (Lemma 13.3): `R (1 ⊗ P_0) =
(P_0 ⊗ 1) R`; at `s = t = false` this is the self-passage `R_L`, at `s = true, t = false` the
host passage `T^*` of `D_R` through `D_L`. -/
theorem exch_vacuumProj (s t : Bool) :
    d.exch s t * ((1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ⊗ₖ d.vacuumProj t) =
      (d.vacuumProj t ⊗ₖ (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ)) * d.exch s t := by
  have := d.nonempty s
  exact X.palette.commutes_projection_of_placedAnchoredRange (d.F.chart t) (d.F.chart s)
    (d.F.isometry t) (d.F.isometry s) (d.vacuumProj t) (d.vacuumProj_hermitian t) (d.vacuumProj_idem t)
    (d.exch s t) (d.F.exchange s t).iso (fun _ => 1) (fun _ => 1) (d.unit_ne_zero t) (d.unit_ne_zero s)
        (d.vacuumProj_fix t)
    (d.exch_hostFlip s t) (d.exch_probeFlip s t) (d.vacuumProj_actual t) (d.F.wire s) (d.exch_actual s t)
    X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)

/-- **`P_0` passes the passages of the strand it acts on** (Lemma 13.3): `R (P_0 ⊗ 1) = (1 ⊗ P_0) R`;
at `s = false, t = true` this is the four-cycle `S` of the S-host. -/
theorem exch_vacuumProj_passing (s t : Bool) :
    d.exch s t * (d.vacuumProj s ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ d.vacuumProj s) * d.exch s t := by
  have := d.nonempty t
  have iso := (d.F.exchange s t).iso
  have coiso := (d.F.exchange s t).coiso
  have hostFlip : ∀ y : FineProbeLabel S T t → ℂ, (d.exch s t)ᴴ *ᵥ (fun p => y p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * y p.2 := by
    intro y
    rw [← d.exch_probeFlip s t y, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have probeFlip : ∀ x : FineProbeLabel S T s → ℂ, (d.exch s t)ᴴ *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * x p.2) =
      fun p => x p.1 * (fun _ => (1 : ℂ)) p.2 := by
    intro x
    rw [← d.exch_hostFlip s t x, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have adj := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep
    (d.exch_actual s t)
  have h := X.palette.commutes_projection_of_placedAnchoredRange (d.F.chart s) (d.F.chart t)
    (d.F.isometry s) (d.F.isometry t) (d.vacuumProj s) (d.vacuumProj_hermitian s) (d.vacuumProj_idem s)
    (d.exch s t)ᴴ (by rw [Matrix.conjTranspose_conjTranspose, coiso]) (fun _ => 1) (fun _ => 1) (d.unit_ne_zero s)
    (d.unit_ne_zero t) (d.vacuumProj_fix s) hostFlip probeFlip (d.vacuumProj_actual s) (d.F.wire t) adj
    X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)
  have h' := adjoint_comm_of_comm (d.exch s t)ᴴ _ _ (by rw [Matrix.conjTranspose_conjTranspose, coiso])
    (by rw [Matrix.conjTranspose_conjTranspose, iso]) h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

/-- The identity on the pair of a fine strand lies in the current code map bank. -/
theorem pair_wire (i : Bool) :
    (1 : Matrix (FineProbeLabel S T i × FineProbeLabel S T i) (FineProbeLabel S T i × FineProbeLabel S T i) ℂ) ∈
      X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i)) (neutralChannelWord (d.F.shore i)) 0 0
        (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i)) := by
  have h := X.palette.currentCodeMapBank_parallel (d.F.wire i) (d.F.wire i)
  have z : Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent) = 0 := by
    funext k
    exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) k
  rw [Matrix.one_kronecker_one, z] at h
  exact h

/-- **The cable of a fine strand through a pair is natural for `P_0` on the passing strand.** -/
theorem cable_vacuumProj_passing (p c : Bool) :
    mixedProbePassage (d.exch p c) (d.exch p c) *
        (d.vacuumProj p ⊗ₖ (1 : Matrix (FineProbeLabel S T c × FineProbeLabel S T c)
          (FineProbeLabel S T c × FineProbeLabel S T c) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T c × FineProbeLabel S T c) (FineProbeLabel S T c × FineProbeLabel S T c) ℂ)
        ⊗ₖ d.vacuumProj p) * mixedProbePassage (d.exch p c) (d.exch p c) := by
  have := d.nonempty c
  have flips := d.F.endomorphismPassage_flips p c
  have u := mixedProbePassage_unitary (d.exch p c) (d.exch p c) (d.F.exchange p c).iso (d.F.exchange p c).coiso
      (d.F.exchange p c).iso (d.F.exchange p c).coiso
  have hostFlip : ∀ x : FineProbeLabel S T c × FineProbeLabel S T c → ℂ,
      (mixedProbePassage (d.exch p c) (d.exch p c))ᴴ *ᵥ (fun q => x q.1 * (fun _ => (1 : ℂ)) q.2) =
        fun q => (fun _ => (1 : ℂ)) q.1 * x q.2 := by
    intro x
    rw [← flips.2 x, Matrix.mulVec_mulVec, u.1, Matrix.one_mulVec]
  have probeFlip : ∀ y : FineProbeLabel S T p → ℂ,
      (mixedProbePassage (d.exch p c) (d.exch p c))ᴴ *ᵥ (fun q => entries 1 q.1 * y q.2) =
        fun q => y q.1 * entries 1 q.2 := by
    intro y
    rw [← flips.1 y, Matrix.mulVec_mulVec, u.1, Matrix.one_mulVec]
  have adj := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep
    (d.F.paid_endomorphismPassage p c)
  have h := X.palette.commutes_projection_of_placedAnchoredRange (d.F.chart p)
    (orderedProductChart (d.F.chart c) (d.F.chart c)) (d.F.isometry p)
    (orderedProductChart_isometry _ _ (d.F.isometry c) (d.F.isometry c))
    (d.vacuumProj p) (d.vacuumProj_hermitian p) (d.vacuumProj_idem p)
    (mixedProbePassage (d.exch p c) (d.exch p c))ᴴ (by rw [Matrix.conjTranspose_conjTranspose, u.2])
    (fun _ => 1) (entries 1) (d.unit_ne_zero p) (d.entries_one_ne_zero c) (d.vacuumProj_fix p)
    hostFlip probeFlip (d.vacuumProj_actual p) (d.pair_wire c) adj
    X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)
  have h' := adjoint_comm_of_comm _ _ _ (by rw [Matrix.conjTranspose_conjTranspose, u.2])
    (by rw [Matrix.conjTranspose_conjTranspose, u.1]) h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

/-- **`P_0` passes the code passages** (Lemma 15.16): `γ (1 ⊗ P_0) = (P_0 ⊗ 1) γ` for the passage `γ`
of the code of `c` through the strand `p`. -/
theorem pass_vacuumProj (c p : Bool) :
    d.pass c p * ((1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ) ⊗ₖ d.vacuumProj p) =
      (d.vacuumProj p ⊗ₖ (1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ)) * d.pass c p := by
  have hM := d.cable_vacuumProj_passing p c
  have hs : d.strandPass p c * (d.vacuumProj p ⊗ₖ (1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ)) =
      ((1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ) ⊗ₖ d.vacuumProj p) * d.strandPass p c := by
    set P0 := d.vacuumProj p
    set B := d.B c
    set M := mixedProbePassage (d.exch p c) (d.exch p c)
    have e1 : ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ B) *
        (P0 ⊗ₖ (1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ)) =
        (P0 ⊗ₖ (1 : Matrix (FineProbeLabel S T c × FineProbeLabel S T c)
          (FineProbeLabel S T c × FineProbeLabel S T c) ℂ)) *
          ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ B) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one]
    have e2 : (B ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))ᴴ *
        ((1 : Matrix (FineProbeLabel S T c × FineProbeLabel S T c)
          (FineProbeLabel S T c × FineProbeLabel S T c) ℂ) ⊗ₖ P0) =
        ((1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ) ⊗ₖ P0) *
          (B ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    simp only [strandPass, restrictBetweenCurrentCharts]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, ← Matrix.mul_assoc M, hM, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (1 ⊗ₖ P0), e2, Matrix.mul_assoc]
  have hP := d.vacuumProj_hermitian p
  have := congrArg Matrix.conjTranspose hs
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP.eq] at this
  exact this.symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
