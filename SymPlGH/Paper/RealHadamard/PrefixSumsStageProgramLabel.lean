module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageProgramWord

/-!
# The label stage in polynomial time

For Lemma 49.4: the label stage. The class read at a flat vertex by a node of the label stage
has a code below `q + 1` computed from the reading order of the labels and the values of the
complete label blocks (`labelPin_eq`). Every factor of a term of the label stage is a table of
that code and the degree, or a call of the sheet program: the class ratios (`fp_classRatios`),
the zero sheet at the boundary of the vertex being read (`fp_labelSheet`) and the explicit Ising
sums (`fp_isingFull`). The value of the label stage is then computed by `labelProgram`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured
open scoped BigOperators

local notation "Bits" => PlanarHom.Complexity.BitEncoding

abbrev PrefixSumsStageProgramLabel.Nb := PlanarHom.Complexity.BitEncoding.nat
open PrefixSumsStageProgramLabel
abbrev PrefixSumsStageProgramLabel.Ub := PlanarHom.Complexity.BitEncoding.unaryNat
abbrev PrefixSumsStageProgramLabel.Bb := PlanarHom.Complexity.BitEncoding.bool

/-! ### The code of a read class -/

/-- The code of the class read at the flat vertex `w` (`0` for none, `c + 1` for the class `c`):
the value of its label block when the block is complete and below `q`, the class `d` of the vertex
being read, and none for a vertex not yet reached. -/
def pinCode (q : ℕ) (C vals : List ℕ) (d w : ℕ) : ℕ :=
  if C.idxOf w < vals.length then
    (if vals.getD (C.idxOf w) 0 < q then vals.getD (C.idxOf w) 0 + 1 else 0)
  else if C.idxOf w = vals.length then d + 1 else 0

/-- The class of a code. -/
def decodePin (q o : ℕ) : Option (Fin q) :=
  if h : o - 1 < q ∧ 0 < o then some ⟨o - 1, h.1⟩ else none

theorem pinCode_lt {q : ℕ} (C vals : List ℕ) {d : ℕ} (hd : d < q) (w : ℕ) :
    pinCode q C vals d w < q + 1 := by
  unfold pinCode
  split_ifs <;> omega

theorem length_readValues (b : ℕ) (x : List Bool) : (readValues b x).length = x.length / b := by
  simp [readValues]

theorem getD_readValues (b : ℕ) (x : List Bool) {i : ℕ} (hi : i < x.length / b) :
    (readValues b x).getD i 0 = bitsValue (chunkOf b x i) := by
  simp [readValues, List.getD_eq_getElem?_getD, hi]

/-- **The class read at a vertex is decoded from its code.** -/
theorem labelPin_eq {q : ℕ} (C : List ℕ) (x : List Bool) (d : Fin q) (w : ℕ) :
    labelPin C (q + 1) x d w = decodePin q (pinCode q C (readValues (q + 1) x) d.val w) := by
  unfold labelPin pinCode
  rw [length_readValues]
  by_cases h1 : C.idxOf w < x.length / (q + 1)
  · rw [ite_eq_left h1, ite_eq_left h1, getD_readValues _ _ h1]
    by_cases h2 : bitsValue (chunkOf (q + 1) x (C.idxOf w)) < q
    · rw [dite_eq_left h2, ite_eq_left h2]
      unfold decodePin
      rw [dite_eq_left (by omega)]
      simp
    · rw [dite_eq_right h2, ite_eq_right h2]
      simp [decodePin]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : C.idxOf w = x.length / (q + 1)
    · rw [ite_eq_left h2, ite_eq_left h2]
      unfold decodePin
      rw [dite_eq_left (by omega)]
      simp
    · rw [ite_eq_right h2, ite_eq_right h2]
      simp [decodePin]

/-- The code of the read class, computed from the order, the block values, the class of the
vertex being read and the vertex. -/
theorem fp_labelPinCode {α : Type} {ea : Bits α} (q : ℕ) {C vals : α → List ℕ} {d w : α → ℕ}
    (hC : FP ea Nb.list C) (hv : FP ea Nb.list vals) (hd : FP ea Nb d) (hw : FP ea Nb w) :
    FP ea Nb (fun a => pinCode q (C a) (vals a) (d a) (w a)) := by
  have hidx : FP ea Nb (fun a => (C a).idxOf (w a)) :=
    (hw.pair hC).comp PlanarHom.GraphComponentMachines.fp_index
  have hlen : FP ea Nb (fun a => (vals a).length) := hv.comp (ListCodecMachines.fp_length _)
  have hget : FP ea Nb (fun a => (vals a).getD ((C a).idxOf (w a)) 0) :=
    (hv.pair hidx).comp (PlanarHom.FisherCodeMachines.fp_getD Nb 0)
  have hin := FP.ite (PlanarHom.RadialPotts.Numeric.fp_lt hget (fp_const _ _ q))
    (PlanarHom.RadialPotts.Numeric.fp_add hget (fp_const _ _ 1)) (fp_const ea Nb 0)
  have hout := FP.ite (PlanarHom.RadialPotts.Numeric.fp_eq hidx hlen)
    (PlanarHom.RadialPotts.Numeric.fp_add hd (fp_const _ _ 1)) (fp_const ea Nb 0)
  exact FP.ite (PlanarHom.RadialPotts.Numeric.fp_lt hidx hlen) hin hout

/-! ### Class ratios are periodic in the degree -/

section Ratio

variable {F : ExactFieldPresentation} {l' r' q : ℕ} (D : TwinPhaseCompletionData F l' r' q q)

theorem classRatio_mod_left (o : Option (Fin q)) (d : ℕ) :
    classRatio D.leftClass D.leftPhase o d = classRatio D.leftClass D.leftPhase o (d % D.period) :=
        by
  cases o with
  | none => rfl
  | some c =>
    simp only [classRatio]
    cases classRep D.leftClass c with
    | none => rfl
    | some y =>
      simp only
      rw [← zeroMoment_mod_left D]
      congr 1
      conv_lhs => rw [← Nat.mod_add_div d D.period]
      rw [pow_add, pow_mul, D.leftPhase_pow, one_pow, mul_one]

theorem classRatio_mod_right (o : Option (Fin q)) (d : ℕ) :
    classRatio D.rightClass D.rightPhase o d =
      classRatio D.rightClass D.rightPhase o (d % D.period) := by
  cases o with
  | none => rfl
  | some c =>
    simp only [classRatio]
    cases classRep D.rightClass c with
    | none => rfl
    | some y =>
      simp only
      rw [← zeroMoment_mod_right D]
      congr 1
      conv_lhs => rw [← Nat.mod_add_div d D.period]
      rw [pow_add, pow_mul, D.rightPhase_pow, one_pow, mul_one]

/-- The class ratio of a code at a degree, on the left shore. -/
def ratioLeft (o d : ℕ) : F.K := classRatio D.leftClass D.leftPhase (decodePin q o) d

/-- The class ratio of a code at a degree, on the right shore. -/
def ratioRight (o d : ℕ) : F.K := classRatio D.rightClass D.rightPhase (decodePin q o) d

/-- The class ratio of a code at a unary degree, on either shore (codes from `q + 1` on read as
the code `0` at degree `0`). -/
def ratioFlat (n o d i : ℕ) : F.K :=
  if i < n then (if o < q + 1 then ratioLeft D o d else ratioLeft D 0 0)
  else (if o < q + 1 then ratioRight D o d else ratioRight D 0 0)

theorem fp_ratioFlat {α : Type} {ea : Bits α} {n o i : α → ℕ} {d : α → ℕ}
    (hn : FP ea Nb n) (ho : FP ea Nb o) (hd : FP ea Ub d) (hi : FP ea Nb i) :
    FP ea (numberFieldEncoding F.planarHomBasis) (fun a => ratioFlat D (n a) (o a) (d a) (i a)) :=
  FP.ite (PlanarHom.RadialPotts.Numeric.fp_lt hi hn)
    ((ho.pair hd).comp (fp_periodicTable2 (numberFieldEncoding F.planarHomBasis)
      (ratioLeft D) (q + 1) D.period D.period_pos fun _ d => classRatio_mod_left D _ d))
    ((ho.pair hd).comp (fp_periodicTable2 (numberFieldEncoding F.planarHomBasis)
      (ratioRight D) (q + 1) D.period D.period_pos fun _ d => classRatio_mod_right D _ d))

end Ratio

/-! ### Tables of a code on either shore -/

theorem fp_flatTable {α β : Type} {ea : Bits α} (eb : Bits β) (q : ℕ) (fL fR : ℕ → β) (dflt : β)
    {n o i : α → ℕ} (hn : FP ea Nb n) (ho : FP ea Nb o) (hi : FP ea Nb i) :
    FP ea eb (fun a => if i a < n a then (if o a < q + 1 then fL (o a) else dflt)
      else (if o a < q + 1 then fR (o a) else dflt)) :=
  FP.ite (PlanarHom.RadialPotts.Numeric.fp_lt hi hn) (ho.comp (fp_natTable eb fL dflt (q + 1)))
    (ho.comp (fp_natTable eb fR dflt (q + 1)))

/-- The context of a term of the label stage: left count, label order, block values and the
class of the vertex being read. -/
abbrev labelCtx : Bits (ℕ × (List ℕ × (List ℕ × ℕ))) := Nb.prod (Nb.list.prod (Nb.list.prod Nb))

section Proj

variable {β : Type} (eb : Bits β)

theorem fp_lcN : FP (labelCtx.prod eb) Nb (fun p => p.1.1) :=
  (fp_fst labelCtx eb).comp (fp_fst Nb (Nb.list.prod (Nb.list.prod Nb)))

theorem fp_lcC : FP (labelCtx.prod eb) Nb.list (fun p => p.1.2.1) :=
  ((fp_fst labelCtx eb).comp (fp_snd Nb (Nb.list.prod (Nb.list.prod Nb)))).comp
    (fp_fst Nb.list (Nb.list.prod Nb))

theorem fp_lcV : FP (labelCtx.prod eb) Nb.list (fun p => p.1.2.2.1) :=
  (((fp_fst labelCtx eb).comp (fp_snd Nb (Nb.list.prod (Nb.list.prod Nb)))).comp
    (fp_snd Nb.list (Nb.list.prod Nb))).comp (fp_fst Nb.list Nb)

theorem fp_lcD : FP (labelCtx.prod eb) Nb (fun p => p.1.2.2.2) :=
  (((fp_fst labelCtx eb).comp (fp_snd Nb (Nb.list.prod (Nb.list.prod Nb)))).comp
    (fp_snd Nb.list (Nb.list.prod Nb))).comp (fp_snd Nb.list Nb)

end Proj

/-! ### The label stage -/

section Label

variable {F : ExactFieldPresentation} {l r l' r' e q m n : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H)

theorem fp_labelDigits : FP stageBits Bb.list
    (fun z : PlaneInput × List Bool => labelDigits (e := e) z.1 z.2) :=
  ((PlanarHom.RadialPotts.Numeric.fp_mul (fp_const _ _ e) (fp_stagePlane.comp fp_vertexCount)).pair
    fp_stageNode).comp (PlanarHom.ListDropMachines.fp_drop Bb false)

theorem fp_labelValues : FP stageBits Nb.list
    (fun z : PlaneInput × List Bool => readValues (q + 1) (labelDigits (e := e) z.1 z.2)) :=
  ((fp_labelDigits (e := e)).comp (WritesAs.list writesAs_bool)).comp
    ((FP.ofLocalProgram (readValuesProgram (q + 1))).comp readsAs_nat.list)

theorem fp_labelCtx (d : ℕ) : FP stageBits labelCtx (fun z : PlaneInput × List Bool =>
    (z.1.val.leftVertices, (orderC z.1, (readValues (q + 1) (labelDigits (e := e) z.1 z.2), d)))) :=
  (fp_stagePlane.comp fp_leftCount).pair ((fp_stagePlane.comp fp_orderC).pair
    ((fp_labelValues (e := e) (q := q)).pair (fp_const _ _ d)))

/-! ### Class ratios -/

theorem classRatios_flat (g : PlaneInput) (u : List Bool) (d : Fin q) :
    classRatios (e := e) (D := D) g u d = ∏ w : Fin (g.val.leftVertices + g.val.rightVertices),
      ratioFlat D g.val.leftVertices
        (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val w.val)
        (sideDegree g (flatVertexEquiv g w)) w.val := by
  unfold classRatios
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : (Fin.castAdd g.val.rightVertices a).val < g.val.leftVertices := by simp
    have he : flatVertexEquiv g (Fin.castAdd g.val.rightVertices a) = .inl a := by simp
    unfold ratioFlat ratioLeft
    rw [ite_eq_left h1, ite_eq_left (pinCode_lt _ _ d.isLt _), he, ← labelPin_eq]
  · refine Finset.prod_congr rfl fun b _ => ?_
    have h1 : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
    have he : flatVertexEquiv g (Fin.natAdd g.val.leftVertices b) = .inr b := by simp
    unfold ratioFlat ratioRight
    rw [ite_eq_right h1, ite_eq_left (pinCode_lt _ _ d.isLt _), he, ← labelPin_eq]

/-- **The class ratios of a node of the label stage in polynomial time.** -/
theorem fp_classRatios (d : Fin q) : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool => classRatios (e := e) (D := D) z.1 z.2 d) := by
  have hw : FP (labelCtx.prod (Ub.prod Nb)) Nb (fun p => p.2.2) := (fp_snd _ _).comp (fp_snd _ _)
  have hdeg : FP (labelCtx.prod (Ub.prod Nb)) Ub (fun p => p.2.1) := (fp_snd _ _).comp (fp_fst _ _)
  exact (fp_vertexProd Prod.fst fp_stagePlane _ (fp_labelCtx (e := e) (q := q) d.val)
      F.planarHomBasis
    (fun c deg w => ratioFlat D c.1 (pinCode q c.2.1 c.2.2.1 c.2.2.2 w) deg w)
    (fp_ratioFlat D (fp_lcN _) (fp_labelPinCode q (fp_lcC _) (fp_lcV _) (fp_lcD _) hw) hdeg
        hw)).congr
    fun z => (classRatios_flat z.1 z.2 d).symm

/-! ### The zero sheet at the boundary of the vertex being read -/

/-- The pin of a code at a flat vertex: the representative of the decoded class. -/
def repFlat (D : TwinPhaseCompletionData F l' r' q q) (nL o w : ℕ) : Option ℕ :=
  if w < nL then (if o < q + 1 then ((decodePin q o).bind (classRep D.leftClass)).map Fin.val else
      none)
  else (if o < q + 1 then ((decodePin q o).bind (classRep D.rightClass)).map Fin.val else none)

/-- The two-power label of a code at a flat vertex. -/
def betaFlat (row column : Fin q ≃ Fin m × Fin n) (c₀ : Fin q) (nL o w : ℕ) : ℕ :=
  if w < nL then (if o < q + 1 then ((row ((decodePin q o).getD c₀)).2 : ℕ) else 0)
  else (if o < q + 1 then ((column ((decodePin q o).getD c₀)).2 : ℕ) else 0)

theorem labelSheet_flat (c₀ : Fin q) (g : PlaneInput) (u : List Bool) (d : Fin q) :
    labelSheet SP hH g (e := e) (row := row) (column := column) c₀ u d =
      (sheetFormulaProgram SP hH).run ((g,
        ((List.ofFn fun w : Fin (g.val.leftVertices + g.val.rightVertices) => repFlat D
            g.val.leftVertices
          (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val w.val)
              w.val).take
            g.val.leftVertices,
         (List.ofFn fun w : Fin (g.val.leftVertices + g.val.rightVertices) => repFlat D
             g.val.leftVertices
          (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val w.val)
              w.val).drop
            g.val.leftVertices)),
        (codeBoundary (greedyRun (flatCode g.val).vertices (flatCode g.val).edges)
            (readValues (q + 1) (labelDigits (e := e) g u)).length,
          (List.ofFn fun w : Fin (g.val.leftVertices + g.val.rightVertices) =>
            betaFlat row column c₀ g.val.leftVertices
              (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val w.val)
                  w.val,
          codeUnread (greedyRun (flatCode g.val).vertices (flatCode g.val).edges)
            (readValues (q + 1) (labelDigits (e := e) g u)).length))) := by
  have hL : (List.ofFn fun i => (repPins D.leftClass (leftClassRead (e := e) g u d) i).map Fin.val)
      =
      List.ofFn fun i : Fin g.val.leftVertices => repFlat D g.val.leftVertices
        (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val
          (Fin.castAdd g.val.rightVertices i).val) (Fin.castAdd g.val.rightVertices i).val := by
    congr 1
    funext i
    unfold repFlat
    rw [ite_eq_left (by simp), ite_eq_left (pinCode_lt _ _ d.isLt _), ← labelPin_eq]
    rfl
  have hR : (List.ofFn fun j => (repPins D.rightClass (rightClassRead (e := e) g u d) j).map
      Fin.val) =
      List.ofFn fun j : Fin g.val.rightVertices => repFlat D g.val.leftVertices
        (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val
          (Fin.natAdd g.val.leftVertices j).val) (Fin.natAdd g.val.leftVertices j).val := by
    congr 1
    funext j
    unfold repFlat
    rw [ite_eq_right (by simp), ite_eq_left (pinCode_lt _ _ d.isLt _), ← labelPin_eq]
    rfl
  have hβ : labelBeta (row := row) (column := column) c₀ (orderC g) (labelDigits (e := e) g u) d
      g.val.leftVertices (g.val.leftVertices + g.val.rightVertices) =
      List.ofFn fun w : Fin (g.val.leftVertices + g.val.rightVertices) =>
        betaFlat row column c₀ g.val.leftVertices
          (pinCode q (orderC g) (readValues (q + 1) (labelDigits (e := e) g u)) d.val w.val) w.val
              := by
    unfold labelBeta
    congr 1
    funext w
    unfold betaFlat
    by_cases hw : w.val < g.val.leftVertices
    · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left (pinCode_lt _ _ d.isLt _), labelPin_eq]
    · rw [ite_eq_right hw, ite_eq_right hw, ite_eq_left (pinCode_lt _ _ d.isLt _), labelPin_eq]
  unfold labelSheet
  rw [← sheetFormulaProgram_run SP hH, hL, hR, hβ, take_ofFn_add, drop_ofFn_add, length_readValues]

/-- **The zero sheet of a node of the label stage in polynomial time.** -/
theorem fp_labelSheet (c₀ : Fin q) (d : Fin q) : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool =>
      labelSheet SP hH z.1 (e := e) (row := row) (column := column) c₀ z.2 d) := by
  have hw : FP (labelCtx.prod (Ub.prod Nb)) Nb (fun p => p.2.2) := (fp_snd _ _).comp (fp_snd _ _)
  have ho := fp_labelPinCode q (fp_lcC (Ub.prod Nb)) (fp_lcV _) (fp_lcD _) hw
  have hctx := fp_labelCtx (e := e) (q := q) d.val
  have hrep := fp_vertexList Prod.fst fp_stagePlane _ hctx (optionBits Nb 0)
    (fun c _ w => repFlat D c.1 (pinCode q c.2.1 c.2.2.1 c.2.2.2 w) w)
    ((fp_flatTable (optionBits Nb 0) q (fun o => ((decodePin q o).bind (classRep D.leftClass)).map
        Fin.val)
      (fun o => ((decodePin q o).bind (classRep D.rightClass)).map Fin.val) none (fp_lcN _) ho
          hw).congr
      fun _ => rfl)
  have hbeta := fp_vertexList Prod.fst fp_stagePlane _ hctx Nb
    (fun c _ w => betaFlat row column c₀ c.1 (pinCode q c.2.1 c.2.2.1 c.2.2.2 w) w)
    ((fp_flatTable Nb q (fun o => ((row ((decodePin q o).getD c₀)).2 : ℕ))
      (fun o => ((column ((decodePin q o).getD c₀)).2 : ℕ)) 0 (fp_lcN _) ho hw).congr fun _ => rfl)
  have hnL := fp_stagePlane.comp fp_leftCount
  have hL := (hnL.pair hrep).comp (PlanarHom.PositiveBlockProgram.fp_take _ none)
  have hR := (hnL.pair hrep).comp (PlanarHom.ListDropMachines.fp_drop _ none)
  have hj := (fp_labelValues (e := e) (q := q)).comp (ListCodecMachines.fp_length _)
  have hin := fp_localPair (hj.comp writesAs_nat) (fp_stagePlane.comp fp_flatGreedy)
  have hk := hin.comp (FP.ofLocalProgram codeBoundaryProgram)
  have hU := hin.comp ((FP.ofLocalProgram codeUnreadProgram).comp readsAs_nat.list)
  exact (fp_callSheet (sheetFormulaProgram SP hH) fp_stagePlane hL hR hk hbeta hU).congr
    fun z => (labelSheet_flat SP hH c₀ z.1 z.2 d).symm

/-! ### The Ising sums once every bit is read -/

/-- The signs of the words at a flat vertex. -/
def fullSigns (c : ℕ × (ℕ × (List ℕ × List Bool))) (d v : ℕ) : F.K :=
  ∏ ν : Fin e, if (flatSite S.leftSite S.rightSite c.1 d v ν && fullBit c.2.2.1 c.2.1 c.2.2.2 v ν)
      = true
    then -1 else 1

/-- The word factor of an edge between two flat vertices. -/
def edgeWord (c : ℕ × (ℕ × (List ℕ × List Bool))) (a t : ℕ) : F.K :=
  ∏ ν : Fin e, if fullBit c.2.2.1 c.2.1 c.2.2.2 a ν = fullBit c.2.2.1 c.2.1 c.2.2.2 t ν then 1
    else S.coupling ν

theorem isingFull_flat (g : PlaneInput) (u : List Bool) :
    isingFull S g u =
      (∏ w : Fin (g.val.leftVertices + g.val.rightVertices), fullSigns S
        (g.val.leftVertices, (g.val.leftVertices + g.val.rightVertices, (orderW g, u)))
        (sideDegree g (flatVertexEquiv g w)) w.val) *
      ∏ ε : Fin g.val.edges.length, edgeWord S
        (g.val.leftVertices, (g.val.leftVertices + g.val.rightVertices, (orderW g, u)))
        (edgeLeft g ε).val (g.val.leftVertices + (edgeRight g ε).val) := by
  unfold isingFull
  congr 1
  · rw [prod_sides_flat]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold wordSignIn fullSigns
    refine Finset.prod_congr rfl fun ν _ => ?_
    induction w using Fin.addCases with
    | left a =>
      have h1 : (Fin.castAdd g.val.rightVertices a).val < g.val.leftVertices := by simp
      have he : flatVertexEquiv g (Fin.castAdd g.val.rightVertices a) = .inl a := by simp
      rw [he]
      simp only [flatSite, h1, ite_true, Bool.and_eq_true]
      rfl
    | right b =>
      have h1 : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
      have he : flatVertexEquiv g (Fin.natAdd g.val.leftVertices b) = .inr b := by simp
      rw [he]
      simp only [flatSite, h1, ite_false, Bool.and_eq_true]
      rfl

theorem fp_fullBit {α : Type} {ea : Bits α} {W : α → List ℕ} {N : α → ℕ} {u : α → List Bool}
    {v : α → ℕ} (hW : FP ea Nb.list W) (hN : FP ea Nb N) (hu : FP ea Bb.list u) (hv : FP ea Nb v)
    (ν : Fin e) : FP ea Bb (fun a => fullBit (W a) (N a) (u a) (v a) ν) := by
  have hidx : FP ea Nb (fun a => ν.val * N a + (W a).idxOf (v a)) :=
    PlanarHom.RadialPotts.Numeric.fp_add
      (PlanarHom.RadialPotts.Numeric.fp_mul (fp_const _ _ ν.val) hN)
      ((hv.pair hW).comp PlanarHom.GraphComponentMachines.fp_index)
  exact ((hu.pair hidx).comp (PlanarHom.FisherCodeMachines.fp_getD Bb false)).congr fun a => rfl

section BitProj

variable {β : Type} (eb : Bits β)

theorem fp_bcN : FP (bitCtx.prod eb) Nb (fun p => p.1.1) :=
  (fp_fst bitCtx eb).comp (fp_fst Nb (Nb.prod (Nb.list.prod Bb.list)))

theorem fp_bcV : FP (bitCtx.prod eb) Nb (fun p => p.1.2.1) :=
  ((fp_fst bitCtx eb).comp (fp_snd Nb (Nb.prod (Nb.list.prod Bb.list)))).comp
    (fp_fst Nb (Nb.list.prod Bb.list))

theorem fp_bcW : FP (bitCtx.prod eb) Nb.list (fun p => p.1.2.2.1) :=
  (((fp_fst bitCtx eb).comp (fp_snd Nb (Nb.prod (Nb.list.prod Bb.list)))).comp
    (fp_snd Nb (Nb.list.prod Bb.list))).comp (fp_fst Nb.list Bb.list)

theorem fp_bcU : FP (bitCtx.prod eb) Bb.list (fun p => p.1.2.2.2) :=
  (((fp_fst bitCtx eb).comp (fp_snd Nb (Nb.prod (Nb.list.prod Bb.list)))).comp
    (fp_snd Nb (Nb.list.prod Bb.list))).comp (fp_snd Nb.list Bb.list)

end BitProj

/-- **The explicit Ising sums in polynomial time.** -/
theorem fp_isingFull : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool => isingFull S z.1 z.2) := by
  have hd : FP (bitCtx.prod (Ub.prod Nb)) Ub (fun p => p.2.1) := (fp_snd _ _).comp (fp_fst _ _)
  have hv : FP (bitCtx.prod (Ub.prod Nb)) Nb (fun p => p.2.2) := (fp_snd _ _).comp (fp_snd _ _)
  have hφ : FP (bitCtx.prod (Ub.prod Nb)) (numberFieldEncoding F.planarHomBasis)
      (fun p => fullSigns S p.1 p.2.1 p.2.2) := by
    refine fp_finsetProd F.planarHomBasis _ Finset.univ _ fun ν _ => ?_
    exact fp_iteBool (fp_band (fp_flatSite S.leftSite S.rightSite S.period S.period_pos
      S.leftSite_mod S.rightSite_mod ν (fp_bcN _) hd hv)
      (fp_fullBit (fp_bcW _) (fp_bcV _) (fp_bcU _) hv ν)) (fp_const _ _ _) (fp_const _ _ _)
  have ha : FP (bitCtx.prod (Nb.prod Nb)) Nb (fun p => p.2.1) := (fp_snd _ _).comp (fp_fst _ _)
  have ht : FP (bitCtx.prod (Nb.prod Nb)) Nb (fun p => p.2.2) := (fp_snd _ _).comp (fp_snd _ _)
  have hψ : FP (bitCtx.prod (Nb.prod Nb)) (numberFieldEncoding F.planarHomBasis)
      (fun p => edgeWord S p.1 p.2.1 p.2.2) := by
    refine fp_finsetProd F.planarHomBasis _ Finset.univ _ fun ν _ => ?_
    have heq := ((fp_fullBit (fp_bcW _) (fp_bcV _) (fp_bcU _) ha ν).pair
      (fp_fullBit (fp_bcW _) (fp_bcV _) (fp_bcU _) ht ν)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => decide (b.1 = b.2))
    exact FP.ite heq (fp_const _ _ _) (fp_const _ _ _)
  have hV := fp_vertexProd Prod.fst fp_stagePlane _ fp_bitCtx F.planarHomBasis (fullSigns S) hφ
  have hE := fp_edgeProd Prod.fst fp_stagePlane _ fp_bitCtx F.planarHomBasis (edgeWord S) hψ
  exact ((hV.pair hE).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication _)).congr
    fun z => (isingFull_flat S z.1 z.2).symm

/-! ### The program of the label stage -/

/-- **A term of the label stage in polynomial time.** -/
theorem fp_labelTerm (c₀ : Fin q) (d : Fin q) : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool =>
      labelTerm S SP hH z.1 (row := row) (column := column) c₀ z.2 d) := by
  have hmul := PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis
  exact ((((fp_stagePlane.comp (fp_scaleFactor' S)).pair (((fp_classRatios (e := e) d).pair
    (fp_labelSheet SP hH c₀ d)).comp hmul)).comp hmul).pair (fp_isingFull S)).comp hmul

/-- **The label stage in polynomial time.** -/
theorem fp_labelStage (c₀ : Fin q) : FP stageBits (numberFieldEncoding F.planarHomBasis)
    (fun z : PlaneInput × List Bool =>
      labelValue S SP hH z.1 (row := row) (column := column) c₀ z.2) := by
  have hx := fp_labelDigits (e := e)
  have hlen : FP stageBits Nb (fun z : PlaneInput × List Bool => (labelDigits (e := e) z.1
      z.2).length) :=
    hx.comp (ListCodecMachines.fp_length _)
  have hsum : FP stageBits (numberFieldEncoding F.planarHomBasis) (fun z : PlaneInput × List Bool =>
      ∑ d : Fin q,
        if (digits (q + 1) d.val).take ((labelDigits (e := e) z.1 z.2).length % (q + 1)) =
            (labelDigits (e := e) z.1 z.2).drop
              ((labelDigits (e := e) z.1 z.2).length / (q + 1) * (q + 1)) then
          labelTerm S SP hH z.1 (row := row) (column := column) c₀ z.2 d
        else 0) := by
    refine fp_finsetSum F.planarHomBasis _ Finset.univ _ fun d _ => ?_
    have htake := ((PlanarHom.RadialPotts.Numeric.fp_mod hlen (fp_const _ _ (q + 1))).pair
      (fp_const _ _ (digits (q + 1) d.val))).comp (PlanarHom.PositiveBlockProgram.fp_take Bb false)
    have hdrop := ((PlanarHom.RadialPotts.Numeric.fp_mul (PlanarHom.RadialPotts.Numeric.fp_div hlen
      (fp_const _ _ (q + 1))) (fp_const _ _ (q + 1))).pair hx).comp
        (PlanarHom.ListDropMachines.fp_drop Bb false)
    exact FP.ite ((htake.pair hdrop).comp fp_eq_lists) (fp_labelTerm S SP hH c₀ d) (fp_const _ _ 0)
  have hvalid : FP stageBits Bb (fun z : PlaneInput × List Bool =>
      readValid q (q + 1) (labelDigits (e := e) z.1 z.2)) :=
    (hx.comp (WritesAs.list writesAs_bool)).comp (FP.ofLocalProgram (readValidProgram (q + 1) (q :=
        q)))
  refine (FP.ite (fp_stagePlane.comp (fp_zeroCase D)) (fp_const _ _ 0)
    (fp_iteBool hvalid hsum (fp_const _ _ 0))).congr fun z => ?_
  unfold labelValue
  by_cases hz : ZeroCase z.1 D
  · rw [ite_eq_left hz, ite_eq_left hz]
  · rw [ite_eq_right hz, ite_eq_right hz]
    by_cases hv : LabelsValid (q + 1) q (labelDigits (e := e) z.1 z.2)
    · rw [ite_eq_left ((readValid_iff _ _).mpr hv), ite_eq_left hv]
    · rw [ite_eq_right (mt (readValid_iff _ _).mp hv), ite_eq_right hv]

/-- **The program of the label stage** (for Lemma 49.4, the label stage): on a plane two-sorted
input and a node of the label stage, the value `labelValue`. -/
def labelProgram (c₀ : Fin q) : Program (PlaneInput × List Bool) F.K
    (SymPlGH.prodBitEncoding publicInputBits pathBits)
    (SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation) :=
  Program.ofPolytime _ _
    (fun z => labelValue S SP hH z.1 (row := row) (column := column) c₀ z.2)
    ((fp_labelStage S SP hH c₀).comp
      ((FP.ofLocalProgram_toFin (SymPlGH.GHStatement.ghFieldAnswerToPublic F)).congr fun _ => rfl))

/-- **The run of the label-stage program.** -/
theorem labelProgram_run (c₀ : Fin q) (g : PlaneInput) (u : List Bool) :
    (labelProgram S SP hH c₀).run (g, u) = labelValue S SP hH g (row := row) (column := column) c₀
        u :=
  rfl

end Label

end SymPlGH.Paper.RealHadamard
