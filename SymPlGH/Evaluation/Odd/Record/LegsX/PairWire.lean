module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFusedCoupon
public import SymPlGH.Evaluation.Odd.Record.Member.MemberPlacement

/-!
# The identity of a fused letter is a bank member at its chart

Section 15 (strands), Theorems 13.30 and 15.22 (the identities of the placed letters are members).

Every typed word has a marked operator reading `q ^ m` times the identity, for some `m` (`exists_wireOp_pow`): the
parallel product of the theta wires of its letters. Since `q ^ m` is the reading of an element of the field, the
identity itself is a bank member at the pin chart of the word, read through any coordinates
(`one_mem_bank_pinChart`). In particular the identity of a fused letter is a bank member at `pairChart`
(`pairChart_wire`), the field `letterWire` of `SlotPlacementData` at the fused letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (emb : P.field.K →+* ℂ)

/-- **Strands with a power of `q`**: every typed word has a marked operator reading `q ^ m` times the identity. -/
theorem exists_wireOp_pow (T : ThetaData R emb) :
    ∀ W : Word (Letter R), ∃ (G : Op W W) (m : ℕ), readTable emb G = ((q : ℂ) ^ m) • 1
  | .empty => by
    refine ⟨(UniformNeutralMarkedOperator.empty R false).castWordsAndCurrents
      (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0)
      (funext fun i => i.elim0), 0, ?_⟩
    funext y x
    refine (congrArg emb ((congrFun (congrFun (MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _)
      (colours .empty y)) (colours .empty x)).trans
        (UniformNeutralMarkedOperator.table_empty R false _ _))).trans ?_
    simp [Subsingleton.elim y x]
  | .letter a => by
    obtain ⟨G, m, _, read⟩ := exists_thetaWire R emb T.period T.positive T.leftDiv T.rightDiv
      T.hadamard T.torsion a.1 a.2
    refine ⟨G, m, ?_⟩
    funext y x
    refine (read (colours (.letter a) y) (colours (.letter a) x)).trans ?_
    have typed : ∀ j, shoreSide (colours (.letter a) y j) = a.1 := fun j => colours_typed _ y j
    split_ifs with hc
    · obtain ⟨_, eq⟩ := hc
      have := colours_injective _ eq
      subst this
      simp
    · by_cases same : y = x
      · subst same
        exact (hc ⟨typed, rfl⟩).elim
      · simp [same]
  | .tensor X Y => by
    obtain ⟨G, m, readG⟩ := exists_wireOp_pow T X
    obtain ⟨H, m', readH⟩ := exists_wireOp_pow T Y
    refine ⟨tensorOp G H, m + m', ?_⟩
    rw [readTable_tensorOp, readG, readH, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, pow_add]

variable {emb}

/-- **The identity is a bank member at the pin chart of a word**, read through any coordinates. -/
theorem one_mem_bank_pinChart (T : ThetaData R P.field.complexEmbedding) (W : Word (Letter R)) {I : Type}
    [Fintype I] [DecidableEq I] (e : I ≃ Index (fun _ : Letter R => q) W) :
    (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (shores W) (shores W) (currents W) (currents W)
      ((wordPinChart W).submatrix id e) ((wordPinChart W).submatrix id e) := by
  obtain ⟨G, m, hG⟩ := exists_wireOp_pow P.field.complexEmbedding T W
  obtain ⟨G', s, hs, ht⟩ := mem_bank_of_readTable G (typedChart_wordPinChart W) (typedChart_wordPinChart W)
    (wordPinChart_typed W) (wordPinChart_typed W) hG
  have hq : (q : P.field.K) ≠ 0 := fun h => by
    have := congrArg P.field.complexEmbedding h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    exact T.colours.ne' this
  have h1 : (1 : Matrix (Index (fun _ : Letter R => q) W) (Index (fun _ : Letter R => q) W) ℂ) ∈
      R.currentCodeMapBank (shores W) (shores W) (currents W) (currents W) (wordPinChart W) (wordPinChart W) := by
    refine ⟨G', s * (q : P.field.K) ^ m, mul_ne_zero hs (pow_ne_zero _ hq), ?_⟩
    rw [ht, map_mul, map_pow, map_natCast, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h2 := R.currentCodeMapBank_recastCuts h1 rfl rfl rfl rfl rfl rfl e e
    (A' := (wordPinChart W).submatrix id e) (B' := (wordPinChart W).submatrix id e) rfl rfl
  rwa [Matrix.submatrix_one_equiv] at h2

end SymPlGH.Evaluation.Odd.Typed

namespace SymPlGH.Evaluation.Odd.Record.LegsX

open SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Frames

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period]
variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}

/-- **The identity of a fused letter is a bank member at its chart** (the field `letterWire` of `SlotPlacementData`
at the fused letters). -/
theorem pairChart_wire (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (srt : Fin 2 → XS.base.sorts)
    (rs : (k : Fin 2) → ReaderSystem XS.base.slots (srt k))
    (reader : ∀ k, Fin (rs k).n →
      Matrix (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k))
        (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k)) XS.L.K)
    (C : FramedCyclicPresentation D period) (positive : 0 < qP) (k : Fin 2) :
    (1 : Matrix (Fin (((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).letterDim k))
      (Fin (((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).letterDim k)) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (XS.pairOf k)))
        (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (XS.pairOf k)))
        (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (XS.pairOf k)))
        (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (XS.pairOf k)))
        (pairChart XS srt rs reader k) (pairChart XS srt rs reader k) :=
  one_mem_bank_pinChart (thetaData C positive) _
    (((XS.pairGroupingSys srt rs reader).fuseData.coord k).trans
      (chargeWordIndex (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (XS.pairOf k)).symm)

end SymPlGH.Evaluation.Odd.Record.LegsX
