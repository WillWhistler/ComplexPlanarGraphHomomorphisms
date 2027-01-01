module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerAssemblyFP
public import SymPlGH.Paper.Witnesses.OrdinaryEulerStatement
public import SymPlGH.Paper.Witnesses.OrdinaryPinProgram

/-!
# Pinned evaluation of ordinary sheets with all odd moments zero

Ordinary sheets with all odd moments zero: pinned one-face evaluation, for Theorem 48.2. The algorithm, on a pinned
plane input `I`:

1. sums over the colours `x` of one more pin at the source of the face edge;
2. on each term `I'`: inconsistent pins give zero; a free vertex of odd degree gives zero (its
   class weight is an odd moment); otherwise it draws the paths through the pins of odd degree
   (`J`, all degrees even), evaluates the sorted sheet on the sorted input of `J`, and divides by
   the scalars of the value formula, all in the common exact field of the even case;
3. reads the result back in the coefficient field.

The sorted evaluator is only called on sorted inputs: on the other inputs the machine passes the
input with its colours renamed, whose value is not used.

`pinned_even_moments_transfer` is the statement `PinnedEvenMomentsTransfer`, and
`pinnedSheetEvaluation_ordinary_of_evenMoments` its conclusion under the same hypotheses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.RadialPotts.Numeric (fp_lt)
open scoped BigOperators Matrix

local notation "Bits" => PlanarHom.Complexity.BitEncoding

private abbrev N := BitEncoding.nat
private abbrev U := BitEncoding.unaryNat
private abbrev NP := N.prod N

variable {q : ℕ}

/-! ### One more pin on the face -/

/-- **One more pin at the source of the face edge**: summing over its colour gives the pinned
value. -/
theorem pinnedValue_eq_sum_addFacePin (P : Presentation q) (input : PinnedFaceInput q) :
    pinnedValue P input = ∑ x, pinnedValue P (input.addFacePin x) := by
  classical
  unfold pinnedValue
  change _ = ∑ x : Fin q, ∑ σ : Fin input.graph.vertices → Fin q,
    (if ∀ p ∈ (input.faceVertex, x) :: input.pins, σ p.1 = p.2 then
      ∏ e : Fin input.graph.edges.length, P.interaction.table
          (σ ((codeGraph input.graph input.valid).src e))
        (σ ((codeGraph input.graph input.valid).dst e)) else 0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  symm
  rw [Finset.sum_eq_single (σ input.faceVertex)]
  · simp only [List.mem_cons, forall_eq_or_imp, true_and]
  · intro x _ hx
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ite_eq_right_iff.mpr fun h => absurd h.1.symm hx
  · simp

/-! ### The sorted input as a word -/

namespace PinnedFaceInput

theorem rawOutInput_eq_sortedInput (J : PinnedFaceInput q)
    (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) (period T₂ : ℕ)
    (hp : 2 ≤ period) (hpin : J.pins ≠ []) (o : ℕ) :
    Double.rawOutInput (rawQueryRecord period T₂ J.pathsData).1
        (rawQueryRecord period T₂ J.pathsData).2.1
        (rawQueryRecord period T₂ J.pathsData).2.2 =
      encodePinnedFaceInput (J.sortedInput even period T₂ hp hpin o) := by
  rw [J.rawQueryRecord_eq period T₂ even]
  unfold sortedInput
  rw [Double.encode_outInput]
  have hpos := J.sortedPins_pos hpin
  congr 1
  · apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_ofFn]
    change _ = ((J.readJ even).left (.inl (J.facePorts _))).val
    rw [(J.readJ even).oldAt, facePorts_apply]
    rfl
  · unfold sortedPins'
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact Prod.ext ((J.readJ even).oldAt p.1).symm rfl

end PinnedFaceInput

/-! ### The tests -/

/-- The input is consistent, has a pin, and every free vertex has even degree. -/
def GoodInput (I : PinnedFaceInput q) : Prop :=
  I.Consistent ∧ (∀ v, I.pinOf v = none → ¬ Odd ((codeGraph I.graph I.valid).degree v)) ∧ I.pins ≠
      []

/-- The test for `GoodInput` on the plain data. -/
def goodTest (I : PinnedFaceInput q) : Bool :=
  !pinsClash I.pathsData.2 && !EulerRaw.freeOdd I.pathsData && decide (0 < I.pathsData.2.length)

theorem freeOdd_eq_false_iff (I : PinnedFaceInput q) :
    EulerRaw.freeOdd I.pathsData = false ↔
      ∀ v, I.pinOf v = none → ¬ Odd ((codeGraph I.graph I.valid).degree v) := by
  unfold EulerRaw.freeOdd
  rw [I.graphOf_pathsData, decide_eq_false_iff_not, not_lt, Nat.le_zero, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  constructor
  · intro h v hv hodd
    have hm := h v.val (List.mem_reverse.mpr (List.mem_range.mpr v.isLt))
    have hc : ¬ ((I.pathsData.2.map Prod.fst).contains v.val = true) := by
      rw [I.contains_pins_iff v, hv]; simp
    have hd : QueryRaw.degreeN I.graph v.val % 2 = 1 := by
      rw [I.degreeN_eq v, ← PinnedFaceInput.codeDegree_eq_degree]; exact Nat.odd_iff.mp hodd
    unfold QueryRaw.degreeN at hd
    exact hm (by rw [Bool.and_eq_true]; exact ⟨by simpa using hc, decide_eq_true hd⟩)
  · intro h v hv hm
    have hv' : v < I.graph.vertices := List.mem_range.mp (List.mem_reverse.mp hv)
    rw [Bool.and_eq_true] at hm
    obtain ⟨hc, hd⟩ := hm
    have hc' : ¬ ((I.pathsData.2.map Prod.fst).contains v = true) := by simpa using hc
    have hd' := of_decide_eq_true hd
    have hfree : I.pinOf ⟨v, hv'⟩ = none :=
      Option.not_isSome_iff_eq_none.mp fun hs => hc' ((I.contains_pins_iff ⟨v, hv'⟩).mpr hs)
    refine h ⟨v, hv'⟩ hfree ?_
    rw [PinnedFaceInput.codeDegree_eq_degree, ← I.degreeN_eq ⟨v, hv'⟩]
    exact Nat.odd_iff.mpr hd'

theorem goodTest_iff (I : PinnedFaceInput q) : goodTest I = true ↔ GoodInput I := by
  unfold goodTest GoodInput
  have h1 : pinsClash I.pathsData.2 = !decide I.Consistent := by
    rw [pinsClash_eq]
    change (!rawConsistent I.pinPairs) = _
    rw [rawConsistent_record]
  have h2 : (0 < I.pathsData.2.length) ↔ I.pins ≠ [] := by
    change 0 < I.pinPairs.length ↔ _
    rw [PinnedFaceInput.pinPairs, List.length_map, List.length_pos_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, h1, Bool.not_not,
    decide_eq_true_eq, h2]
  rw [freeOdd_eq_false_iff, and_assoc]

theorem fp_goodTest : FP (pinnedBits q) BitEncoding.bool (goodTest (q := q)) := by
  have hI := fp_pathsData (q := q)
  have hpins := hI.comp QueryRaw.fp_pins
  have hc := PathsData.fp_not (hpins.comp fp_pinsClash)
  have hf := PathsData.fp_not (hI.comp EulerRaw.fp_freeOdd)
  have hl := fp_lt (fp_const _ N 0) (hpins.comp
      (PlanarHom.Complexity.ListCodecMachines.fp_length NP))
  exact (PathsData.fp_and (PathsData.fp_and hc hf) hl).congr fun I => rfl

/-! ### The algorithm -/

section Algorithm

variable (P : Presentation q) {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
  (odd : OddMomentsVanish L) (frt : (EdgeProblem.ordinary P).FRT)
  (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) (tri : TriangleLaw L.core G)
  (period : ℕ) (hp : 2 ≤ period) (payment : ℂ) (live : payment ≠ 0)
  (bundle : ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1))
  (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
  (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
  (V : EvenField P L F Λ)

open scoped Classical in
/-- The input passed to the sorted evaluator: the sorted input of the input with its paths
when the input is good, the input with renamed colours otherwise. -/
def sortedQuery (I : PinnedFaceInput q) : PinnedFaceInput (q + L.order) :=
  if h : GoodInput I then
    (I.pathInput (oddMarks I)).sortedInput (I.even_pathInput h.2.1) period
        (L.period / 2) hp h.2.2 L.order
  else I.mapPins (Fin.castAdd L.order)

/-- The word of `sortedQuery`, as the machine writes it. -/
def sortedWord (I : PinnedFaceInput q) : List Alphabet :=
  if goodTest I = true then
    Double.rawOutInput (rawQueryRecord period (L.period / 2) (I.pathInput (oddMarks I)).pathsData).1
      (rawQueryRecord period (L.period / 2) (I.pathInput (oddMarks I)).pathsData).2.1
      (rawQueryRecord period (L.period / 2) (I.pathInput (oddMarks I)).pathsData).2.2
  else encodePinnedFaceInput (I.mapPins (Fin.castAdd L.order))

theorem sortedWord_eq (I : PinnedFaceInput q) :
    sortedWord P period (L := L) I = encodePinnedFaceInput
        (sortedQuery P period hp (L := L) I) := by
  unfold sortedWord sortedQuery
  by_cases h : GoodInput I
  · simp only [(goodTest_iff I).mpr h, h, ↓reduceIte, ↓reduceDIte]
    exact PinnedFaceInput.rawOutInput_eq_sortedInput _ _ _ _ _ _ _
  · have h' : ¬ goodTest I = true := fun h' => h ((goodTest_iff I).mp h')
    simp only [Bool.not_eq_true] at h'
    simp only [h', h, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

theorem fp_sortedQuery :
    FP (pinnedBits q) (pinnedBits (q + L.order)) (sortedQuery P period hp (L := L)) := by
  have h1 := ((fp_pathInput_oddMarks (q := q)).comp (fp_queryRecord period (L.period / 2))).comp
    Double.writesWord_rawOutInput
  have h2 : FP (pinnedBits q) wordBits (fun I : PinnedFaceInput q =>
      encodePinnedFaceInput (I.mapPins (Fin.castAdd L.order))) :=
    (fp_mapPins (Fin.castAdd L.order)).transportOutput fun _ => rfl
  have hw := FP.ite (p := fun I : PinnedFaceInput q => goodTest I = true)
    (fp_goodTest.congr fun _ => by simp) h1 h2
  refine hw.transportOutput fun I => ?_
  change wordBits.encode (sortedWord P period (L := L) I) = _
  rw [sortedWord_eq P period hp I]
  rfl

end Algorithm

/-! ### The constants in the common field -/

section Constants

variable {P : Presentation q} {L : OrdLift P} {F : ExactFieldPresentation}
  {Λ : Matrix (Fin L.order) (Fin L.order) ℂ} (V : EvenField P L F Λ)

theorem getD_map_range_of_lt {K : Type} [Zero K] (n : ℕ) (f : ℕ → K) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- `√n` in the common field: a row sum of `Λ`. -/
def evenSq : V.E.K := ∑ α, V.block ⟨0, L.order_pos⟩ α

/-- The payment of the conjugate bundle in the common field. -/
def evenPay (period : ℕ) : V.E.K :=
  V.conj (V.block ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩) / V.block ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩ ^
      (period - 1)

/-- The scale `c` in the common field: a diagonal entry over the square of its phase. -/
def evenScale : V.E.K :=
  if h : 0 < q then V.ιP (P.interaction.table ⟨0, h⟩ ⟨0, h⟩) / V.phase ⟨0, h⟩ ^ 2 else 1

/-- The phase of the colour numbered `y`, zero off the colours. -/
def evenPhaseN (y : ℕ) : V.E.K := if h : y < q then V.phase ⟨y, h⟩ else 0

/-- The table of the powers of the phases below the period. -/
def evenPhaseTable : List V.E.K :=
  (List.range (q * L.period)).map fun i => evenPhaseN V (i / L.period) ^ (i % L.period)

/-- The table of the powers of `√n` below the half period. -/
def evenSqTable : List V.E.K := (List.range (L.period / 2)).map fun k => evenSq V ^ k

/-- The entry of the colours numbered `a` and `b`, zero off the colours. -/
def evenEntryN (a b : ℕ) : V.E.K :=
  if h : a < q ∧ b < q then V.ιP (P.interaction.table ⟨a, h.1⟩ ⟨b, h.2⟩) else 0

/-- The table of the entries. -/
def evenEntryTable : List V.E.K := (List.range (q * q)).map fun i => evenEntryN V (i / q) (i % q)

theorem tableIndex_lt {y j n m : ℕ} (hy : y < m) (hj : j < n) : y * n + j < m * n := by
  have : (y + 1) * n ≤ m * n := Nat.mul_le_mul_right n hy
  rw [Nat.add_mul, one_mul] at this
  omega

theorem tableIndex_div {y j n : ℕ} (hj : j < n) : (y * n + j) / n = y := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]

theorem tableIndex_mod {y j n : ℕ} (hj : j < n) : (y * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem evenPhaseTable_read (y : ℕ) (hy : y < q) (k : ℕ) :
    V.E.complexEmbedding ((evenPhaseTable V).getD (y * L.period + k % L.period) 0) =
      L.rowPhase ⟨y, hy⟩ ^ k := by
  have hT := L.toPeriodicLift.period_pos
  have hk := Nat.mod_lt k hT
  unfold evenPhaseTable
  rw [getD_map_range_of_lt _ _ (tableIndex_lt hy hk), tableIndex_div hk, tableIndex_mod hk]
  unfold evenPhaseN
  simp only [hy, ↓reduceDIte]
  rw [map_pow, V.readPhase]
  conv_rhs => rw [← Nat.mod_add_div k L.period, pow_add, pow_mul,
    L.toPeriodicLift.rowPhase_pow_period, one_pow, mul_one]

theorem evenEntryTable_eq (a b : ℕ) (ha : a < q) (hb : b < q) :
    (evenEntryTable V).getD (a * q + b) 0 = V.ιP (P.interaction.table ⟨a, ha⟩ ⟨b, hb⟩) := by
  unfold evenEntryTable
  rw [getD_map_range_of_lt _ _ (tableIndex_lt ha hb), tableIndex_div hb, tableIndex_mod hb]
  unfold evenEntryN
  simp only [ha, hb, and_self, ↓reduceDIte]

theorem evenSq_read {G : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
    (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) :
    V.E.complexEmbedding (evenSq V) = (Real.sqrt L.order : ℂ) := by
  unfold evenSq
  rw [map_sum]
  simp only [V.readBlock, hΛ, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    rowSum_of_unitary G hGu hcol, mul_one]

theorem evenSqTable_read {G : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
    (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) (k : ℕ) (hk : k < L.period / 2) :
    V.E.complexEmbedding ((evenSqTable V).getD k 0) = (Real.sqrt L.order : ℂ) ^ k := by
  unfold evenSqTable
  rw [getD_map_range_of_lt _ _ hk, map_pow, evenSq_read V hΛ hGu hcol]

theorem evenPay_read (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (frt : (EdgeProblem.ordinary P).FRT)
    {G : Matrix (Fin L.order) (Fin L.order) ℂ} (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
    (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G) (period : ℕ) (payment : ℂ)
    (bundle : ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1)) :
    V.E.complexEmbedding (evenPay V period) = payment := by
  have unit := regular_unit L hdiag h2 frt G Λ hΛ hGu tri ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩
  have hz : Λ ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at unit; exact zero_ne_one unit
  unfold evenPay
  rw [map_div₀, map_pow, V.readConj, V.readBlock, bundle]
  field_simp

theorem evenScale_read (hdiag : ∀ a, L.core a a = 1) (hq : 0 < q) :
    V.E.complexEmbedding (evenScale V) = L.scale := by
  unfold evenScale
  simp only [hq, ↓reduceDIte]
  rw [map_div₀, map_pow, V.readP, V.readPhase, L.entry, ← L.class_eq, ← L.phase_eq, hdiag]
  have hb : L.rowPhase ⟨0, hq⟩ ≠ 0 := PinnedFaceInput.ne_zero_of_torsion (L.rowPhase_torsion _)
  field_simp

end Constants

/-! ### The answer and its machine -/

section Answer

variable (P : Presentation q) {L : OrdLift P} {F : ExactFieldPresentation}
    {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}
  (B : Fin q → Fin L.order → F.K) (V : EvenField P L F Λ) (period : ℕ) (hp : 2 ≤ period)

/-- The value computed on a good input, in the common field: the sorted value on the sorted
query times the scalars of the value formula. -/
def evenAnswer (I : PinnedFaceInput q) : V.E.K :=
  if goodTest I = true then
    (evenScale V ^ (QueryRaw.graphOf (I.pathInput (oddMarks I)).pathsData).edges.length *
        ((evenSq V)⁻¹ ^ (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.2.1 *
          evenPay V period ^ (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.2.2) *
        V.ιF (pinnedValue (EdgeProblem.sorted F B).member.2 (sortedQuery P period hp (L := L) I))) /
      (EulerRaw.pathProd (fun a b => (evenEntryTable V).getD (a * q + b) 0)
          (QueryRaw.graphOf I.pathsData).edges.length (I.pathInput (oddMarks I)).pathsData *
        (((L.order : V.E.K) / evenPay V period) ^
            (QueryRaw.emitted (I.pathInput (oddMarks I)).pathsData).2.2.1 *
          EulerRaw.factorProd (fun y k => (evenPhaseTable V).getD (y * L.period + k % L.period) 0)
            (fun k => (evenSqTable V).getD k 0) (L.rowSize : V.E.K) L.period period (L.period / 2)
            (I.pathInput (oddMarks I)).pathsData))
  else 0

theorem fp_evenAnswer (sorted : PinnedSheetEvaluation (EdgeProblem.sorted F B)) :
    FP (pinnedBits q) (numberFieldEncoding V.E.planarHomBasis) (evenAnswer P B V period hp) := by
  let bE := V.E.planarHomBasis
  let NF := numberFieldEncoding bE
  have hI := fp_pathsData (q := q)
  have hJ := (fp_pathInput_oddMarks (q := q)).comp fp_pathsData
  have hE : FP (pinnedBits q) U (fun I : PinnedFaceInput q =>
      (QueryRaw.graphOf (I.pathInput (oddMarks I)).pathsData).edges.length) :=
    (hJ.comp QueryRaw.fp_graphEdges).comp (PlanarHom.ListUnaryLengthMachine.fp_length NP)
  have hled := (fp_pathInput_oddMarks (q := q)).comp fp_queryLedger
  have hl1 := hled.comp (fp_fst U (U.prod U))
  have hl2 := hled.comp ((fp_snd U (U.prod U)).comp (fp_fst U U))
  have hl3 := hled.comp ((fp_snd U (U.prod U)).comp (fp_snd U U))
  have pow : ∀ (c : V.E.K) {e : PinnedFaceInput q → ℕ}, FP (pinnedBits q) U e →
      FP (pinnedBits q) NF (fun I => c ^ e I) := fun c e he =>
    (he.pair (fp_const _ NF c)).comp (PlanarHom.MaterializedPowerMachines.fp_power bE)
  have mul : ∀ {f g : PinnedFaceInput q → V.E.K}, FP (pinnedBits q) NF f → FP (pinnedBits q) NF g →
      FP (pinnedBits q) NF (fun I => f I * g I) := fun hf hg =>
    (hf.pair hg).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication bE)
  have hZ := ((fp_sortedQuery P period hp (L := L)).comp
    (fp_of_hasPolynomialTimeAlgorithm F sorted)).comp
    (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding F.planarHomBasis bE V.ιF)
  have hnum := mul (mul (pow (evenScale V) hE)
      (mul (pow (evenSq V)⁻¹ hl2) (pow (evenPay V period) hl3))) hZ
  have hpath := (hI.pair hJ).comp (EulerRaw.fp_pathProd bE (evenEntryTable V) q)
  have hfac := hJ.comp (EulerRaw.fp_factorProd bE (evenPhaseTable V) (evenSqTable V)
      (L.rowSize : V.E.K)
    L.period period (L.period / 2))
  have hden := mul hpath (mul (pow ((L.order : V.E.K) / evenPay V period) hl1) hfac)
  have hdiv := (hnum.pair hden).comp (PlanarHom.FixedFieldArithmetic.fp_division bE)
  exact (FP.ite (p := fun I : PinnedFaceInput q => goodTest I = true)
      (fp_goodTest.congr fun _ => by simp)
    hdiv (fp_const _ NF 0)).congr fun I => rfl

end Answer

/-! ### Correctness and the statement -/

section Final

variable (P : Presentation q) {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
  (odd : OddMomentsVanish L) (frt : (EdgeProblem.ordinary P).FRT)
  {G Λ : Matrix (Fin L.order) (Fin L.order) ℂ} (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) (tri : TriangleLaw L.core G)
  {period : ℕ} (hp : 2 ≤ period) {payment : ℂ} (live : payment ≠ 0)
  (bundle : ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1))
  {F : ExactFieldPresentation} {B : Fin q → Fin L.order → F.K}
  (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
  (V : EvenField P L F Λ)

include hdiag h2 frt hΛ hGu hcol tri live bundle hB in
/-- **On a good input the answer is the pinned value** read in the common field. -/
theorem evenAnswer_eq (I : PinnedFaceInput q) (h : GoodInput I) :
    evenAnswer P B V period hp I = V.ιP (pinnedValue P I) := by
  obtain ⟨hc, hfree, hpin⟩ := h
  obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hpin
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  have hgood : goodTest I = true := (goodTest_iff I).mpr ⟨hc, hfree, hpin⟩
  have hv := PinnedFaceInput.iota_pinnedValue_eq P hdiag h2 frt G Λ hΛ hGu hcol tri period hp
      payment live
    bundle F B hB V.E.complexEmbedding V.ιP.toRingHom V.ιF.toRingHom V.readP V.readF
    (evenScale V) (evenSq V) (evenPay V period) (L.order : V.E.K) (L.rowSize : V.E.K)
    (evenScale_read V hdiag hq) (evenSq_read V hΛ hGu hcol)
    (evenPay_read V hdiag h2 frt hΛ hGu tri period payment bundle) (map_natCast _ _)
        (map_natCast _ _)
    (fun y k => (evenPhaseTable V).getD (y * L.period + k % L.period) 0)
        (fun k => (evenSqTable V).getD k 0)
    (evenPhaseTable_read V) (evenSqTable_read V hΛ hGu hcol)
    (fun a b => (evenEntryTable V).getD (a * q + b) 0) (evenEntryTable_eq V) I hc hfree hpin
  rw [show V.ιP (pinnedValue P I) = V.ιP.toRingHom (pinnedValue P I) from rfl, hv]
  unfold evenAnswer sortedQuery
  have hG : GoodInput I := ⟨hc, hfree, hpin⟩
  simp only [hgood, hG, ↓reduceIte, ↓reduceDIte]
  rw [I.graphOf_pathsData]
  rfl

include odd in
/-- Off the good inputs with a pin, the pinned value is zero. -/
theorem pinnedValue_eq_zero_of_not_good (I : PinnedFaceInput q) (hpin : I.pins ≠ [])
    (h : ¬ GoodInput I) :
    pinnedValue P I = 0 := by
  unfold GoodInput at h
  by_cases hc : I.Consistent
  · have : ¬ ∀ v, I.pinOf v = none → ¬ Odd ((codeGraph I.graph I.valid).degree v) :=
      fun hf => h ⟨hc, hf, hpin⟩
    push Not at this
    obtain ⟨v, hv, hodd⟩ := this
    exact PinnedFaceInput.pinnedValue_eq_zero_of_freeOdd P L odd I v hv hodd
  · exact pinnedValue_eq_zero P I hc

include hdiag h2 odd frt hΛ hGu hcol tri hp live bundle hB V in
/-- **Pinned one-face evaluation of an ordinary sheet with all odd moments zero**, from pinned
one-face evaluation of its sorted sheet, for one period and payment of the conjugate bundle and
one common field. -/
theorem pinnedOneFaceEvaluation_of_evenField
    (sorted : PinnedSheetEvaluation (EdgeProblem.sorted F B)) :
    PinnedOneFaceEvaluation P := by
  obtain ⟨ret, hret, hfpr⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis V.E.planarHomBasis V.ιP.toLinearMap V.ιP.injective
  have hterm := (fp_evenAnswer P B V period hp sorted).comp hfpr
  have hterm_eq : ∀ I : PinnedFaceInput q, I.pins ≠ [] → ret (evenAnswer P B V period hp I) =
      pinnedValue P I := by
    intro I hpin
    by_cases h : GoodInput I
    · rw [evenAnswer_eq P hdiag h2 frt hΛ hGu hcol tri hp live bundle hB V I h]
      exact hret _
    · have h' : ¬ goodTest I = true := fun h' => h ((goodTest_iff I).mp h')
      unfold evenAnswer
      simp only [Bool.not_eq_true] at h'
      simp only [h', Bool.false_eq_true, ↓reduceIte, map_zero]
      exact (pinnedValue_eq_zero_of_not_good P odd I hpin h).symm
  have hsum : ∀ l : List (Fin q), FP (pinnedBits q) (numberFieldEncoding P.field.planarHomBasis)
      (fun I : PinnedFaceInput q => (l.map fun x => ret
          (evenAnswer P B V period hp (I.addFacePin x))).sum) := by
    intro l
    induction l with
    | nil => exact (fp_const _ _ 0).congr fun _ => rfl
    | cons x l ih =>
      exact ((((fp_addFacePin x).comp hterm).pair ih).comp
        (PlanarHom.FixedFieldArithmetic.fp_addition P.field.planarHomBasis)).congr fun I => by simp
  rw [pinnedOneFaceEvaluation_iff_fp]
  refine (hsum (List.finRange q)).congr fun I => ?_
  rw [pinnedValue_eq_sum_addFacePin P I, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  exact hterm_eq _ (List.cons_ne_nil _ _)

end Final

/-- **Pinned evaluation of an ordinary sheet with all odd moments zero** (for Theorem 48.2):
under the hypotheses of `PinnedEvenMomentsTransfer`, pinned one-face evaluation of the sorted
sheet gives pinned one-face evaluation of the ordinary sheet. -/
theorem pinnedSheetEvaluation_ordinary_of_evenMoments {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) (odd : OddMomentsVanish L)
    (frt : (EdgeProblem.ordinary P).FRT)
    (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (F : ExactFieldPresentation)
    (B : Fin q → Fin L.order → F.K)
    (hΛ : Λ = (Real.sqrt L.order : ℂ) • G) (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1)
    (tri : TriangleLaw L.core G)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
    (sorted : PinnedSheetEvaluation (EdgeProblem.sorted F B)) :
    PinnedSheetEvaluation (EdgeProblem.ordinary P) := by
  obtain ⟨period, hp, payment, live, bundle⟩ := exists_regular_bundle P hdiag h2 frt G Λ hΛ hGu tri
  obtain ⟨V⟩ := exists_evenField P L F Λ B hB
  exact pinnedOneFaceEvaluation_of_evenField P hdiag h2 odd frt hΛ hGu hcol tri hp live bundle hB V
      sorted

/-- **The statement `PinnedEvenMomentsTransfer` holds** (for Theorem 48.2, ordinary sheets with all odd moments
zero). -/
theorem pinned_even_moments_transfer : PinnedEvenMomentsTransfer :=
  fun P L hdiag h2 odd frt G Λ F B hΛ hGu hcol tri hB sorted =>
    pinnedSheetEvaluation_ordinary_of_evenMoments P L hdiag h2 odd frt G Λ F B hΛ hGu hcol tri hB
        sorted

end SymPlGH.Paper.Witnesses
