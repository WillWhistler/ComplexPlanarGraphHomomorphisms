module

public import SymPlGH.Evaluation.Odd.Fine.InitialReader
public import SymPlGH.Evaluation.Odd.Fine.ScaledBank
public import SymPlGH.Problem.CurrentCodeMapBankChargedTrace
public import SymPlGH.Core.FinAppendZero

@[expose] public section

attribute [local simp] Function.swap

/-!
# The padded cable through a charged word (Lemma 15.16, Steps 1–2)

The proof of Lemma 15.16, with `C := Y ⊗ Yᵛ = End(Y)`, `k := dim Y`, `R : D ⊗ C → C ⊗ D`
the cable of `c` and of its genuine mate and `R_(p_t)` the right multiplication by `p_t` on `C`, and the padding.

A word `C` followed by its dual has zero total current, but its individual ports may carry nonzero currents. Here the
word of `C` carries a list of port currents `current` on its two occurrences, and the strand carries zero:

* `FineCodeData.densityChannel_mem_charged`: for every bank member `P` on `C ⊗ D` at the currents `current` on `C`,
  the channel with the Kraus operators the `D`-blocks of `P` is in the bank of the pair of the strand. With
  `B = (P ⊗ 1)(1 ⊗ cup)`, the closure of `C` in `B B^*`, at the same currents on its two occurrences
  (`currentCodeMapBank_traceFirstCharged`), is the Choi matrix of the channel with the pair read in the opposite
  order; the quarter turn and the half turn of the pair give the channel;
* `FineCodeData.ChargedPaddedCable`: the cable `R : D ⊗ C → C ⊗ D` of the strand through `C` and the right
  multiplication by a state `p`, placed at the currents of `C`; `densityPlus_mem`, `rays` (the closure of `C` in
  `P⁺` is `k a⁺`, a bank member at the site of the strand, so its powers lie on finitely many rays) and `front` (the
  density channel of `P⁺` is in the bank of the pair);
* `FineCodeData.initialReader_of_chargedCable`: the initial reader of Lemma 15.16, from a charged padded
  cable;
* `mem_of_scaled_fix`: a member up to an unknown nonzero complex scale (`ScaledMem`) that fixes a vector `w` is an
  exact member when the coordinates of `J w` are read in the field and one of them is nonzero: the scale is read off
  at that coordinate, after closing.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- Zero currents on two lists of ports append to zero currents. -/
theorem currents_append_zero {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 :=
  SymPlGH.finAppend_zero_zero a b

private theorem emptyPacketChart_isometry {l r : ℕ} :
    (emptyPacketChart (l := l) (r := r))ᴴ * emptyPacketChart (l := l) (r := r) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [emptyPacketChart, Matrix.mul_apply]

/-- `P` on `C ⊗ D` with its input on the strand bent up by the cup of the strand, beside the wire of
`C`: the map `C → C ⊗ D ⊗ D`, `B (c, (y, x)) c' = P (c, y) (c', x)`. -/
private def bentDensity {ν δ : Type} [Fintype ν] [DecidableEq ν] [Fintype δ] [DecidableEq δ]
    (P : Matrix (ν × δ) (ν × δ) ℂ) : Matrix (ν × (δ × δ)) (ν × Unit) ℂ :=
  ((P ⊗ₖ (1 : Matrix δ δ ℂ)).submatrix id (Equiv.prodAssoc ν δ δ).symm).submatrix
      (Equiv.prodAssoc ν δ δ).symm id *
    ((1 : Matrix ν ν ℂ) ⊗ₖ (coordinateCupColumn : Matrix (δ × δ) Unit ℂ))

private theorem bentDensity_apply {ν δ : Type} [Fintype ν] [DecidableEq ν] [Fintype δ] [DecidableEq δ]
    (P : Matrix (ν × δ) (ν × δ) ℂ) (c c' : ν) (y x : δ) (u : Unit) :
    bentDensity P (c, (y, x)) (c', u) = P (c, y) (c', x) := by
  rw [bentDensity, Matrix.mul_apply, Finset.sum_eq_single (c', (x, x))]
  · simp [coordinateCupColumn]
  · rintro ⟨c'', z, w⟩ _ hq
    simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Matrix.kronecker_apply,
      Matrix.one_apply, coordinateCupColumn, Matrix.of_apply]
    by_cases h1 : c'' = c'
    · by_cases h2 : z = w
      · by_cases h3 : x = w
        · exact (hq (by rw [h1, h2, ← h3])).elim
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp

/-- The closure of `C` in the Gram of the bent density is the Gram of the `D`-blocks of `P`, with the
pair read in the opposite order. -/
private theorem traceFirst_bentDensity {υ δ : Type} [Fintype υ] [DecidableEq υ] [Fintype δ] [DecidableEq δ]
    (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) :
    traceFirstFactor (bentDensity P * (bentDensity P)ᴴ) =
      (densityKraus P * (densityKraus P)ᴴ).submatrix (Equiv.prodComm δ δ) (Equiv.prodComm δ δ) := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  simp only [traceFirstFactor_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    bentDensity_apply, Fintype.sum_unique, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    densityKraus, Matrix.of_apply]

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

set_option maxHeartbeats 1600000 in
/-- **The density channel of a bank member on a charged `C ⊗ D` is in the bank of the pair** (the proof of
Lemma 15.16, the same argument for `P⁺`): for a word `C` with port currents `current`, an isometric chart and
its wire, and every
`P` in the bank from `C` followed by the strand `i` to the same, at the currents of `C` and zero on the strand, the
channel whose Kraus operators are the `D`-blocks of `P`, normalized by a nonzero mass, is in the bank of the pair of the
strand. The closure of `C` carries the same currents on its two occurrences. -/
theorem densityChannel_mem_charged (d : FineCodeData X CR CL) (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
    {n : ℕ} {word : Fin n → Bool} {current : Fin n → X.palette.PortCurrent}
    {chart : Matrix (Fin n → Fin q ⊕ Fin q) (υ × υ) ℂ} (iso : chartᴴ * chart = 1)
    (wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word current current chart chart)
    {P : Matrix ((υ × υ) × FineProbeLabel S T i) ((υ × υ) × FineProbeLabel S T i) ℂ}
    (placed : P ∈ X.palette.currentCodeMapBank (Fin.append word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append current 0) (Fin.append current 0)
      (orderedProductChart chart (d.F.chart i)) (orderedProductChart chart (d.F.chart i)))
    {m : ℕ} (hm : m ≠ 0) :
    normalizedGramChannel (densityKraus P) m ∈ X.palette.currentCodeMapBank
      (neutralChannelWord (d.F.shore i)) (neutralChannelWord (d.F.shore i)) 0 0
      (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i)) := by
  have := d.nonempty i
  have cup := X.palette.currentCodeMapBank_fineCup (side := d.F.shore i) (d.F.chart i) (d.real i) (d.F.wire i)
  have opened := X.palette.currentCodeMapBank_parallel wire cup
  have split := placed
  rw [← currents_append_zero (R := X.palette) 0 1] at split
  have widened := X.palette.currentCodeMapBank_assocOutputRight
    (X.palette.currentCodeMapBank_assocInputRight (X.palette.currentCodeMapBank_parallel split (d.F.wire i)))
  simp only [currents_append_zero] at widened
  have pairIso := orderedProductChart_isometry (d.F.chart i) (d.F.chart i) (d.F.isometry i) (d.F.isometry i)
  have wideIso := orderedProductChart_isometry chart _ iso pairIso
  have bent := X.palette.currentCodeMapBank_series (by convert wideIso) opened widened
  change bentDensity P ∈ _ at bent
  have back := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep bent
  have gram := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry chart _ iso emptyPacketChart_isometry) back bent
  have closed := X.palette.currentCodeMapBank_traceFirstCharged iso gram
  rw [traceFirst_bentDensity] at closed
  have turned := X.palette.currentCodeMapBank_adjacentChoi (side := d.F.shore i) (d.F.chart i) (d.real i) closed
  have choi : adjacentChoiOperator ((densityKraus P * (densityKraus P)ᴴ).submatrix (Equiv.prodComm _ _)
      (Equiv.prodComm _ _)) = (adjacentChoiOperator (densityKraus P * (densityKraus P)ᴴ))ᵀ := by
    ext ⟨a, b⟩ ⟨c, e⟩
    rfl
  rw [choi] at turned
  have flipped := X.palette.currentCodeMapBank_transposeNeutral (side := d.F.shore i) (d.F.chart i) (d.real i)
    turned
  rw [Matrix.transpose_transpose] at flipped
  obtain ⟨G, s, live, table⟩ := flipped
  let _ : CharZero X.presentation.field.K := X.presentation.field.charZero
  have mLive : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨G, s * (m : X.presentation.field.K), mul_ne_zero live (Nat.cast_ne_zero.mpr hm), ?_⟩
  rw [table, map_mul, map_natCast, normalizedGramChannel, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_assoc, mul_inv_cancel₀ mLive, mul_one]

/-- **The padded cable of a fine strand through a charged word** (the proof of Lemma 15.16, and its padding): a word for
`C = Y ⊗ Yᵛ` with port currents `current`, an isometric chart and its wire, the cable `R : D ⊗ C → C ⊗ D` in the bank of
the fine palette at the currents of `C` and zero on the strand, and the right multiplication by the state `p` on `C`. -/
structure ChargedPaddedCable (d : FineCodeData X CR CL) (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (p : Matrix υ υ ℂ) where
  /-- The length of the word of `C`. -/
  length : ℕ
  /-- The word of `C`. -/
  word : Fin length → Bool
  /-- The port currents of `C`. -/
  current : Fin length → X.palette.PortCurrent
  /-- The chart of `C`. -/
  chart : Matrix (Fin length → Fin q ⊕ Fin q) (υ × υ) ℂ
  isometry : chartᴴ * chart = 1
  wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word current current chart chart
  /-- The cable of the strand through `C`, from the strand followed by `C` to `C` followed by the strand. -/
  cable : R ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
    (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 current) (Fin.append current 0)
    (orderedProductChart (d.F.chart i) chart) (orderedProductChart chart (d.F.chart i))
  /-- The right multiplication by the state on `C`. -/
  state : rightMul p ∈ X.palette.currentCodeMapBank word word current current chart chart

namespace ChargedPaddedCable

variable {d : FineCodeData X CR CL} {i : Bool} {υ : Type} [Fintype υ] [DecidableEq υ]
  {R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ} {p : Matrix υ υ ℂ}

/-- **`P⁺ = R (1 ⊗ R_p) R^*` is in the bank on `C` followed by the strand** (Lemma 15.16, Step 1): the adjoint of the
cable, the state beside the wire of the strand, and the cable, in series. -/
theorem densityPlus_mem (c : d.ChargedPaddedCable i R p) :
    densityPlus R p ∈ X.palette.currentCodeMapBank (Fin.append c.word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append c.word (fun _ : Fin 1 => d.F.shore i)) (Fin.append c.current 0) (Fin.append c.current 0)
      (orderedProductChart c.chart (d.F.chart i)) (orderedProductChart c.chart (d.F.chart i)) := by
  have back := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep c.cable
  have middle := X.palette.currentCodeMapBank_parallel (d.F.wire i) c.state
  have iso := orderedProductChart_isometry (d.F.chart i) c.chart (d.F.isometry i) c.isometry
  have first := X.palette.currentCodeMapBank_series (by convert iso) back middle
  have second := X.palette.currentCodeMapBank_series (by convert iso) first c.cable
  rw [densityPlus, Matrix.mul_assoc]
  exact second

/-- **The powers of `a⁺` lie on finitely many rays** (the proof of Lemma 15.16, the same argument
for `P⁺`): `a⁺ = k⁻¹ Tr_C
P⁺` closes the charged strand `C` of `P⁺` between adjacent ends, at the same currents on its two occurrences, a bank
member on the site of the strand, so its serial powers are read at one fixed boundary. -/
theorem rays [Nonempty υ] (c : d.ChargedPaddedCable i R p) : FinitePowerRays (aMinus (oppositeCable R) p) := by
  obtain ⟨G, s, live, table⟩ := X.palette.currentCodeMapBank_traceFirstCharged c.isometry c.densityPlus_mem
  have k0 : (Fintype.card υ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have same : aMinus (oppositeCable R) p = (Fintype.card υ : ℂ)⁻¹ • traceFirstFactor (densityPlus R p) := by
    ext x x'
    simp only [aMinus, traceC, Matrix.smul_apply, Matrix.of_apply, densityMinus_oppositeCable,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, traceFirstFactor_apply, smul_eq_mul]
    push_cast
    rfl
  rw [same]
  exact G.finite_serialPowerRays_of_supportedRead X.presentation.field.complexEmbedding (d.F.chart i)
    (d.F.isometry i) _ (X.presentation.field.complexEmbedding s * (Fintype.card υ : ℂ))
    (mul_ne_zero ((map_ne_zero _).mpr live) k0)
    (by rw [table, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ k0, mul_one])
    (X.finite _)

/-- **The density channel of `P⁺` is in the bank of the pair** (Lemma 15.16, Step 1). -/
theorem front [Nonempty υ] (c : d.ChargedPaddedCable i R p) :
    normalizedGramChannel (densityKraus (densityPlus R p)) (Fintype.card υ) ∈
      X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i)) (neutralChannelWord (d.F.shore i)) 0 0
        (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i)) :=
  d.densityChannel_mem_charged i c.isometry c.wire c.densityPlus_mem Fintype.card_ne_zero

end ChargedPaddedCable

end FineCodeData

section Scale

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

end Scale

end SymPlGH.Evaluation.Odd.Fine
