module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWireCoords
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCoordsSys

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fused letter of the right shore carries its cup to the nested cup of its wire word

Lemma 15.17 (the source identification of the fused letter of the right shore), Section 15 (the
genuine cups), Lemma 13.25.

The cup of the fused letter of the right shore is the nested pairing of the coordinates of its pair, the cups of the
charged datum being genuine (`cupOne_apply`); the source identification `S` is `Ū ⊗ U` on these coordinates. For a
unitary source the sum over the pair collapses (`sum_pair_carry`), so `S ⊗ S` carries the cup of the letter to the
nested cup of `[V^v, V]` (`fusedSourceIso_carry`), the `hcarry` of `letterCable_fused_cup` at `wemb 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker


/-- A sum of a source over a pair against the nested pairing is the nested pairing, for a unitary source. -/
theorem sum_pair_carry {K : Type*} [CommRing K] (cj : K →+* K) {q : ℕ} {d : Type*} [Fintype d]
    (pc : d ≃ Fin q × (Fin q × Unit)) (UL : Matrix (Fin q) (Fin q) K)
    (hu : ∀ i j, ∑ x, UL i x * cj (UL j x) = if i = j then 1 else 0) (a0 a1 b0 b1 : Fin q) :
    ∑ i, ∑ j, ((cj (UL a0 (pc i).1) * UL a1 (pc i).2.1) * (cj (UL b0 (pc j).1) * UL b1 (pc j).2.1)) *
        ((if (pc j).2.1 = (pc i).1 then 1 else 0) * ((if (pc j).1 = (pc i).2.1 then 1 else 0) * 1)) =
      (if b1 = a0 then 1 else 0) * (if b0 = a1 then 1 else 0) := by
  rw [← pc.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  have hin : ∀ p : Fin q × (Fin q × Unit), ∑ j, ((cj (UL a0 p.1) * UL a1 p.2.1) *
      (cj (UL b0 (pc j).1) * UL b1 (pc j).2.1)) *
      ((if (pc j).2.1 = p.1 then 1 else 0) * ((if (pc j).1 = p.2.1 then 1 else 0) * 1)) =
      (cj (UL a0 p.1) * UL a1 p.2.1) * (cj (UL b0 p.2.1) * UL b1 p.1) := by
    intro p
    rw [← pc.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2.1 (fun y _ hy => by
      rw [Fintype.sum_prod_type]; simp [hy]) (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1 (fun y _ hy => by simp [hy]) (by simp)]
    simp
  simp only [hin]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have e1 := hu b1 a0
  have e2 := hu a1 b0
  calc ∑ x, ∑ y, cj (UL a0 x) * UL a1 y * (cj (UL b0 y) * UL b1 x)
      = (∑ x, UL b1 x * cj (UL a0 x)) * (∑ y, UL a1 y * cj (UL b0 y)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
        rw [e1, e2]
        by_cases h1 : b1 = a0 <;> by_cases h2 : a1 = b0 <;> simp [h1, h2, eq_comm]

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open RecordDatum (ocomp otensor oid ocup oadj wire wireDual wemb)

/-- The cup of the fused letter of the right shore, on the doubled word `[wemb 1] ++ [wemb 1]`. -/
abbrev cupOne : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim
    ([wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)] ++ [wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 :
        Fin 2)]))
    (WordIdx (X.adjoinWireDatum E false).letterDim []) X.L.K :=
  (X.adjoinWireDatum E false).cup (wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))

/-- The cup of a charged letter is the diagonal. -/
theorem base_cup_delta (a : Fin (Charged.dLetters period)) (x y : Fin qP) :
    X.base.cup a (x, (y, ())) () = if y = x then 1 else 0 :=
  chargedResolvedLift_cup_genuine period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed letterSort R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W))
    (pointReaders R.toSlotFrame pts rdr) X.h X.e X.L X.f X.conj X.hf a x y

/-- The coordinates of the fused letter of the right shore, those of its pair. -/
abbrev pairCoordOne : Fin ((X.adjoinWireDatum E false).letterDim (wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin
    2))) ≃
    Fin qP × (Fin qP × Unit) :=
  X.fusedCoord E 1

/-- The entries of the cup of the fused letter `1` in the coordinates of its pair. -/
theorem cupOne_apply
    (i j : Fin ((X.adjoinWireDatum E false).letterDim (wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)))) :
    X.cupOne R E (i, (j, ())) () =
      (if (X.pairCoordOne R E j).2.1 = (X.pairCoordOne R E i).1 then 1 else 0) *
        ((if (X.pairCoordOne R E j).1 = (X.pairCoordOne R E i).2.1 then 1 else 0) * 1) := by
  have h1 := X.fusedShore_cupSys E.srt E.rs E.readerL true i j
  have h2 := X.fusedShore_cupMatSys E.srt E.rs E.readerL true (X.pairCoordOne R E i).1 (X.pairCoordOne R E i).2.1
    (X.pairCoordOne R E j).1 (X.pairCoordOne R E j).2.1
  refine h1.trans (Eq.trans ?_ (h2.symm.trans ?_))
  · rfl
  · exact congrArg₂ (· * ·) (X.base_cup_delta R (Charged.dletter period true Degree.one) _ _)
      (congrArg₂ (· * ·) (X.base_cup_delta R (Charged.dletter period true Degree.negOne) _ _)
        (Matrix.one_apply_eq (α := X.L.K) ()))

/-- The cup of the wire letter is the diagonal. -/
theorem wireCup_apply (a b : Fin qP) :
    (X.adjoinWireDatum E false).cup wire (a, (b, ())) () = if b = a then 1 else 0 :=
  X.base_cup_delta R (Charged.dletter period false (ExpansionTable.pairDegV period false)) a b

/-- The cup of the dual wire letter is the diagonal. -/
theorem wireDualCup_apply (a b : Fin qP) :
    (X.adjoinWireDatum E false).cup wireDual (a, (b, ())) () = if b = a then 1 else 0 :=
  X.base_cup_delta R (Charged.ddual period (Charged.dletter period false (ExpansionTable.pairDegV period false)))
    a b

/-- The entries of the carried cup of the fused letter `1` through the fused source matrix. -/
theorem carryOne_entry (UL : Matrix (Fin qP) (Fin qP) X.L.K) (a0 a1 b0 b1 : Fin qP) :
    (((X.fusedSourceMat R E UL ⊗ₖ X.fusedSourceMat R E UL).submatrix
      (appendEquiv (X.adjoinWireDatum E false).letterDim [wireDual, wire] [wireDual, wire])
      (appendEquiv (X.adjoinWireDatum E false).letterDim [wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]
        [wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)])) * X.cupOne R E) (a0, (a1, (b0, (b1, ())))) () =
      ∑ i, ∑ j, (X.fusedSourceMat R E UL (a0, (a1, ())) (i, ()) * X.fusedSourceMat R E UL (b0, (b1, ())) (j, ())) *
        X.cupOne R E (i, (j, ())) () := by
  rw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [Fintype.sum_unique]
  rfl

/-- For a unitary `UL`, the carried cup of the fused letter `1` through the fused source matrix is the nested cup of
the wire word. -/
theorem carryOne_value (UL : Matrix (Fin qP) (Fin qP) X.L.K)
    (hu : UL * (X.adjoinWireDatum E false).adj UL = 1) (a0 a1 b0 b1 : Fin qP) :
    ∑ i, ∑ j, (X.fusedSourceMat R E UL (a0, (a1, ())) (i, ()) * X.fusedSourceMat R E UL (b0, (b1, ())) (j, ())) *
        X.cupOne R E (i, (j, ())) () = (if b1 = a0 then 1 else 0) * (if b0 = a1 then 1 else 0) := by
  have hu' : ∀ i j, ∑ x, UL i x * (X.adjoinWireDatum E false).conj (UL j x) = if i = j then 1 else 0 :=
    fun i j => (Matrix.mul_apply).symm.trans ((congrFun (congrFun hu i) j).trans (Matrix.one_apply))
  calc ∑ i, ∑ j, (X.fusedSourceMat R E UL (a0, (a1, ())) (i, ()) * X.fusedSourceMat R E UL (b0, (b1, ())) (j, ())) *
        X.cupOne R E (i, (j, ())) ()
      = ∑ i, ∑ j, (X.fusedSourceMat R E UL (a0, (a1, ())) (i, ()) * X.fusedSourceMat R E UL (b0, (b1, ())) (j, ())) *
        ((if (X.pairCoordOne R E j).2.1 = (X.pairCoordOne R E i).1 then 1 else 0) *
          ((if (X.pairCoordOne R E j).1 = (X.pairCoordOne R E i).2.1 then 1 else 0) * 1)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [X.cupOne_apply R E i j]
    _ = _ := sum_pair_carry (X.adjoinWireDatum E false).conj (X.pairCoordOne R E) UL hu' a0 a1 b0 b1

/-- The nested cup of `[V^v, V]` before the outer cup, as a matrix: the cup of `V^v` beside `V`. -/
abbrev innerMat : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim
      ([wireDual] ++ ([wire, (X.adjoinWireDatum E false).dual wire] ++ [(X.adjoinWireDatum E false).dual wireDual])))
    (WordIdx (X.adjoinWireDatum E false).letterDim ([wireDual] ++ ([] ++ [(X.adjoinWireDatum E false).dual wireDual])))
    X.L.K :=
  ((1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [wireDual])
      (WordIdx (X.adjoinWireDatum E false).letterDim [wireDual]) X.L.K) ⊗ₖ
    (((X.adjoinWireDatum E false).cup wire ⊗ₖ
      (1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [(X.adjoinWireDatum E false).dual wireDual])
        (WordIdx (X.adjoinWireDatum E false).letterDim [(X.adjoinWireDatum E false).dual wireDual]) X.L.K)).submatrix
      (appendEquiv (X.adjoinWireDatum E false).letterDim [wire, (X.adjoinWireDatum E false).dual wire]
        [(X.adjoinWireDatum E false).dual wireDual])
      (appendEquiv (X.adjoinWireDatum E false).letterDim [] [(X.adjoinWireDatum E false).dual wireDual]))).submatrix
    (appendEquiv (X.adjoinWireDatum E false).letterDim [wireDual]
      ([wire, (X.adjoinWireDatum E false).dual wire] ++ [(X.adjoinWireDatum E false).dual wireDual]))
    (appendEquiv (X.adjoinWireDatum E false).letterDim [wireDual] ([] ++ [(X.adjoinWireDatum E false).dual wireDual]))

/-- The cup of `V^v`, on the word `[V^v] ++ ([] ++ [V])`. -/
abbrev cupWireMat : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim
      ([wireDual] ++ ([] ++ [(X.adjoinWireDatum E false).dual wireDual])))
    (WordIdx (X.adjoinWireDatum E false).letterDim [])
    X.L.K :=
  (X.adjoinWireDatum E false).cup wireDual

/-- The entries of the nested cup of the wire word, as a double sum. -/
theorem carryOne_rhs_sum (a0 a1 b0 b1 : Fin qP) :
    (X.innerMat R E * X.cupWireMat R E) (a0, (a1, (b0, (b1, ())))) () =
      ∑ p : Fin qP, ∑ r : Fin qP, ((1 : Matrix (Fin qP × Unit) (Fin qP × Unit) X.L.K) (a0, ()) (p, ()) *
        ((X.adjoinWireDatum E false).cup wire (a1, (b0, ())) () *
          (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) X.L.K) (b1, ()) (r, ()))) *
        (X.adjoinWireDatum E false).cup wireDual (p, (r, ())) () := by
  rw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  erw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [Fintype.sum_unique]
  rfl

/-- The nested cup of the wire word is the product of two diagonals. -/
theorem carryOne_rhs (a0 a1 b0 b1 : Fin qP) :
    (X.innerMat R E * X.cupWireMat R E) (a0, (a1, (b0, (b1, ())))) () =
      (if b1 = a0 then 1 else 0) * (if b0 = a1 then 1 else 0) := by
  have hw : ∀ a b : Fin qP, (X.fusedWireSys E.srt E.rs E.readerL false).xcup wireDual (a, (b, ())) () =
      if b = a then 1 else 0 :=
    X.wireDualCup_apply R E
  have hd : ∀ a b : Fin qP, (X.fusedWireSys E.srt E.rs E.readerL false).xcup wire (a, (b, ())) () =
      if b = a then 1 else 0 :=
    X.wireCup_apply R E
  rw [X.carryOne_rhs_sum R E]
  simp only [hw, hd, Matrix.one_apply, Prod.mk.injEq, and_true]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : a0 = b1 ↔ b1 = a0 := eq_comm
  by_cases h1 : b1 = a0 <;> by_cases h2 : b0 = a1 <;> simp [e1, h1, h2]

/-- **The source identification of the fused letter of the right shore carries its cup to the nested cup of its
wire word** (Lemmas 13.25 and 15.17): `(S ⊗ S) cup = cup_{V^v} ≫ V^v ◁ (cup_V ▷ V)`, for a unitary source. -/
theorem fusedSourceIso_carry {U : Matrix (Fin qP) (Fin qP) ℂ} (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    ocomp (X.adjoinWireDatum_laws E false) (otensor (X.adjoinWireDatum_laws E false)
        (X.fusedSourceIso R E (X.adjoinWireDatum_laws E false) UL)
        (X.fusedSourceIso R E (X.adjoinWireDatum_laws E false) UL))
      (ocup (X.adjoinWireDatum_laws E false) (wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))) =
    ocomp (X.adjoinWireDatum_laws E false)
      (otensor (X.adjoinWireDatum_laws E false) (oid (X.adjoinWireDatum_laws E false) [wireDual])
        (otensor (X.adjoinWireDatum_laws E false) (ocup (X.adjoinWireDatum_laws E false) wire)
          (oid (X.adjoinWireDatum_laws E false) [(X.adjoinWireDatum E false).dual wireDual])))
      (ocup (X.adjoinWireDatum_laws E false) wireDual) := by
  have hu : UL * (X.adjoinWireDatum E false).adj UL = 1 :=
    RecordDatum.mul_adj_eq_one_of_emb (X.adjoinWireDatum_laws E false) hUL hU.2
  have hm : ((X.fusedSourceMat R E UL ⊗ₖ X.fusedSourceMat R E UL).submatrix
      (appendEquiv (X.adjoinWireDatum E false).letterDim [wireDual, wire] [wireDual, wire])
      (appendEquiv (X.adjoinWireDatum E false).letterDim [wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]
        [wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)])) * X.cupOne R E = X.innerMat R E * X.cupWireMat R E
            := by
    ext x u
    obtain ⟨a0, a1, b0, b1, ⟨⟩⟩ := x
    obtain ⟨⟩ := u
    exact (X.carryOne_entry R E UL a0 a1 b0 b1).trans ((X.carryOne_value R E UL hu a0 a1 b0 b1).trans
      (X.carryOne_rhs R E a0 a1 b0 b1).symm)
  have hL := RecordDatum.otensor_ocomplete (X.adjoinWireDatum_laws E false) (X.fusedSourceMat R E UL)
    (X.fusedSourceMat R E UL)
  have hR1 := RecordDatum.otensor_ocomplete (X.adjoinWireDatum_laws E false)
    ((X.adjoinWireDatum E false).cup wire)
    (1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [(X.adjoinWireDatum E false).dual wireDual])
      (WordIdx (X.adjoinWireDatum E false).letterDim [(X.adjoinWireDatum E false).dual wireDual]) X.L.K)
  have hR2 := RecordDatum.otensor_ocomplete (X.adjoinWireDatum_laws E false)
    (1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [wireDual])
      (WordIdx (X.adjoinWireDatum E false).letterDim [wireDual]) X.L.K)
    (((X.adjoinWireDatum E false).cup wire ⊗ₖ
      (1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [(X.adjoinWireDatum E false).dual wireDual])
        (WordIdx (X.adjoinWireDatum E false).letterDim [(X.adjoinWireDatum E false).dual wireDual]) X.L.K)).submatrix
      (appendEquiv (X.adjoinWireDatum E false).letterDim [wire, (X.adjoinWireDatum E false).dual wire]
        [(X.adjoinWireDatum E false).dual wireDual])
      (appendEquiv (X.adjoinWireDatum E false).letterDim [] [(X.adjoinWireDatum E false).dual wireDual]))
  refine ((congrArg (fun t => ocomp (X.adjoinWireDatum_laws E false) t
    (RecordDatum.ocomplete (X.adjoinWireDatum_laws E false) (X.cupOne R E))) hL).trans
    ((RecordDatum.ocomp_ocomplete (X.adjoinWireDatum_laws E false) _ _).trans ?_))
  rw [hm]
  refine (RecordDatum.ocomp_ocomplete (X.adjoinWireDatum_laws E false) (X.innerMat R E)
    (X.cupWireMat R E)).symm.trans ?_
  refine congrArg (fun t => ocomp (X.adjoinWireDatum_laws E false) t
    (RecordDatum.ocomplete (X.adjoinWireDatum_laws E false) (X.cupWireMat R E))) ?_
  exact hR2.symm.trans (congrArg (otensor (X.adjoinWireDatum_laws E false)
    (RecordDatum.ocomplete (X.adjoinWireDatum_laws E false) 1)) hR1.symm)

end ResolvedChargedData
end SymPlGH.Evaluation.Odd.Record
