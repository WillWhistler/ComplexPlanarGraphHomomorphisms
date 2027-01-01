module

public import SymPlGH.Even.Resources.Banks
public import SymPlGH.Problem.NativeFine.NativeFineExchangeShores
public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType
public import SymPlGH.Problem.FirstWhiteOriginalHostPacket

/-!
# Replay banks of an even cyclic datum

, layers (Section 14): the even datum and its
checkerboard expansion, Section 14, the prescribed carries and
the host passage in both charts (Section 14) and the
bank (Section 14).

`banksOfCyclic` takes a framed cyclic presentation, positive order, a compatible
conjugation on the frame field and cyclic FRT, and produces simultaneous
`ReplayBanks` packages on `D` and `D.transpose` at the same tag and entry periods.
Each package contains both uniform code models, their two `NativeBankShoreData`, the
right carriers and the actual original host chart.
-/

@[expose] public section

namespace SymPlGH.TwoSorted
open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped Classical Matrix

open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
variable {q period phase : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R)
local notation "lc" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "rc" => rightCarryColour q q
local notation "emb" => D.presentation.field.complexEmbedding
local notation "pal" => D.residuePalette

/-- Section 14: both uniform code models of a frame, their shore bank data, the
right entrance carriers and the original host packet chart. -/
structure ReplayBanks (period phase : ℕ) where
  /-- The left uniform code model. -/
  A : NativeUniformCodeModel pal false lc emb
  /-- The right uniform code model. -/
  B : NativeUniformCodeModel pal true rc emb
  /-- Bank data on the left shore. -/
  left : NativeBankShoreData A
  /-- Bank data on the right shore. -/
  right : NativeBankShoreData B
  /-- The right entrance carriers for the right control. -/
  carry : D.RightEntranceCarriers right.control period phase
  /-- The original host packet chart against the left control. -/
  chart : carry.OriginalHostPacketChart left.control

set_option maxHeartbeats 2400000 in
/-- Section 14: replay banks of a Hadamard frame with blocks of order dividing
`phase`, framed orders dividing `period`, a compatible conjugation and finite rays. -/
theorem banksOfFrame (pos : 0 < q) (big : 1 < period) (live : 0 < phase) (dvd : phase ∣ period)
    (L : D.leftFramedOrder ∣ period) (R' : D.rightFramedOrder ∣ period)
    (roots : ∀ i j, D.presentation.block i j ^ phase = 1)
    (had : D.presentation.complexMatrix.IsHadamard)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compat : ∀ z, emb (conj z) = star (emb z))
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays pal w).Finite) :
    Nonempty (ReplayBanks D period phase) := by
  let : Nonempty (Fin q) := ⟨⟨0,pos⟩⟩
  have positive : 0 < period := by omega
  have full (i j) : D.presentation.block i j ^ period = 1 := by
    obtain ⟨t, ht⟩ := dvd
    rw [ht, pow_mul, roots, one_pow]
  choose leftLabel left_grade leftRead using D.exists_leftFramedConjugate
  choose rightLabel right_grade rightRead using D.exists_rightFramedConjugate
  let M : MarkedMirrorPlacement pal :=
    ⟨period,positive,L,R',leftLabel,rightLabel,left_grade,right_grade⟩
  have edge (i j) : emb (D.presentation.block i j ^ (M.period-1)) =
      star (emb (D.presentation.block i j)) := by
    rw [map_pow]
    exact (finiteOrderPhase_conjugate_eq_power _ period positive
      (by rw [← map_pow, full, map_one])).symm
  obtain ⟨X,x,hx,readX⟩ :=
    exists_nativeNeutralLeftIdentity_of_hadamard pal pos period positive R' L full had
  obtain ⟨Y,y,hy,readY⟩ := exists_nativeNeutralLeftIdentity_of_hadamard
    D.residuePalette.transpose pos period positive L R' (fun i j => full j i) had.transpose
  let left : CheckerboardEncoderControl pal false lc emb :=
    ⟨(by
      rintro (i|i) h
      · exact ⟨i,rfl⟩
      · cases h), X, Units.mk0 x hx, readX,
      M, conj, compat, edge, leftRead, rightRead⟩
  let right : CheckerboardEncoderControl pal true rc emb :=
    ⟨rightCarryColour_complete q q, Y.swapShores, Units.mk0 y hy,
      fun i j => (Y.table_swapShores (fun _ => Sum.inl i) (fun _ => Sum.inl j)).trans (readY i j),
      M, conj, compat, edge, leftRead, rightRead⟩
  obtain ⟨A, a, _⟩ := bankFromControl left (fun _ => rfl) finite
  obtain ⟨B, b, _⟩ := bankFromControl right (fun _ => rfl) finite
  obtain ⟨carry⟩ := carriersFromControl D b.control pos big live dvd L R' roots had finite
  exact ⟨⟨A, B, a, b, carry, (carry.exists_originalHostPacketChart a.control).some⟩⟩

set_option maxHeartbeats 2400000 in
/-- Section 14 at an even cyclic datum: simultaneous replay banks on `D` and on
`D.transpose` at the same tag period and entry period. -/
theorem banksOfCyclic (C : FramedCyclicPresentation D phase) (pos : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compat : ∀ z, emb (conj z) = star (emb z))
    (raw : C.HasFiniteRawType) :
    Nonempty (ReplayBanks D C.tagPeriod phase) ∧
    Nonempty (ReplayBanks D.transpose C.tagPeriod phase) := by
  have finite {n : ℕ} (w : Fin n → Bool) : (ResidueBoundaryGadget.rays pal w).Finite := by
    rw [← ResidueBoundaryGadget.phaseLoosened_rays_eq pal phase w C.entryPeriodic]
    exact C.finite_markedRays_of_rawType raw w
  have other {n : ℕ} (w : Fin n → Bool) :
      (ResidueBoundaryGadget.rays D.transpose.residuePalette w).Finite := by
    apply (D.finite_transposedFramedRays w).mpr
    exact ResidueBoundaryGadget.finite_rays_transpose pal (fun i => !w i) w
      (fun i => (Bool.not_not _).symm) (finite _)
  have had : D.presentation.complexMatrix.IsHadamard := C.local_isHadamard pos
  have tr : D.transpose.presentation.complexMatrix = D.presentation.complexMatrixᵀ := by
    ext i j
    exact congrArg emb (D.transpose_block i j)
  refine ⟨banksOfFrame D pos C.two_le C.entryPositive C.entryDivides C.leftDivides C.rightDivides
    C.entryPeriodic had conj compat finite, ?_⟩
  apply banksOfFrame D.transpose pos C.two_le C.entryPositive C.entryDivides
    C.rightDivides C.leftDivides _ _ conj compat other
  · intro i j
    rw [D.transpose_block]
    exact C.entryPeriodic j i
  · rw [tr]
    exact had.transpose

end SymPlGH.TwoSorted
