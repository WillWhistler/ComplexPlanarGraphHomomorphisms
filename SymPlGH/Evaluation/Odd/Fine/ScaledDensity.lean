module

public import SymPlGH.Evaluation.Odd.Fine.ChargedCable
public import SymPlGH.Evaluation.Odd.Fine.LiteralDensity
public import SymPlGH.Evaluation.Odd.Record.PaletteMates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The initial reader from scaled members (Lemma 15.16, Steps 1–2)

Lemma 15.16 (the density channel of `P^+`, the initial reader, and for `d` in the vacuum range
`P_0 D` the identity `R(d ⊗ p_t) = p_t ⊗ d`).

The cable `R` of a fine strand through a charged word `C` and the right multiplication by the state may be known as
bank members only up to unknown nonzero complex scales. Then `P⁺ = R (1 ⊗ R_p) R^*` is a member up to a scale `c`, and
the powers of `a⁺` lie on finitely many rays. The closure of `C` in `P⁺` is `k` times the identity of the strand
(`tracePlus_eq`), so the closure of `c P⁺` is `c k` times the wire of the strand: the scale `c k` is a value of the
coefficient field (`exists_field_of_smul_mem`), and `P⁺` is a member.

* `FineCodeData.densityPlus_scaledMem`: `P⁺` is a scaled member on `C` followed by the strand;
* `FineCodeData.rays_of_scaled`: the powers of `a⁺` lie on finitely many rays;
* `FineCodeData.densityPlus_mem_of_scaled`: **`P⁺` is a member**;
* `FineCodeData.initialReader_of_scaled`: **the initial reader and `z_0 = p` from the scaled cable and state**;
* `FineCodeData.vacuum_passes_of_scaled`: **the density passes the vacuum range literally**, `R(x ⊗ p) = p ⊗ x` when
  `P_0 x = x`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
  {R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ} {p : Matrix υ υ ℂ}
  {n : ℕ} {word : Fin n → Bool} {current : Fin n → X.palette.PortCurrent}
  {chart : Matrix (Fin n → Fin q ⊕ Fin q) (υ × υ) ℂ}

/-- **`P⁺` from a scaled cable and a scaled state is a scaled member** on `C` followed by the strand: the adjoint of
the cable, the state beside the wire of the strand, and the cable, in series. -/
theorem densityPlus_scaledMem (iso : chartᴴ * chart = 1)
    (cable : R ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 current) (Fin.append current 0)
      (orderedProductChart (d.F.chart i) chart) (orderedProductChart chart (d.F.chart i)))
    (state : rightMul p ∈ X.palette.ScaledMem word word current current chart chart) :
    densityPlus R p ∈ X.palette.ScaledMem (Fin.append word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append current 0) (Fin.append current 0)
      (orderedProductChart chart (d.F.chart i)) (orderedProductChart chart (d.F.chart i)) := by
  have back := ResiduePalette.scaledMem_adjoint
    (fun hm => X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep hm) cable
  have middle := ResiduePalette.scaledMem_parallel (ResiduePalette.scaledMem_of_mem (d.F.wire i)) state
  have hiso := orderedProductChart_isometry (d.F.chart i) chart (d.F.isometry i) iso
  have first := ResiduePalette.scaledMem_series hiso back middle
  have second := ResiduePalette.scaledMem_series hiso first cable
  rw [densityPlus, Matrix.mul_assoc]
  exact second

/-- **The powers of `a⁺` lie on finitely many rays** when `P⁺` is a scaled member: the closure of `C` in a nonzero
multiple of `P⁺` is a bank member on the site of the strand. -/
theorem rays_of_scaled [Nonempty υ] (iso : chartᴴ * chart = 1)
    (plus : densityPlus R p ∈ X.palette.ScaledMem (Fin.append word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append current 0) (Fin.append current 0)
      (orderedProductChart chart (d.F.chart i)) (orderedProductChart chart (d.F.chart i))) :
    FinitePowerRays (aMinus (oppositeCable R) p) := by
  obtain ⟨c, hc, hplus⟩ := plus
  obtain ⟨G, s, live, table⟩ := X.palette.currentCodeMapBank_traceFirstCharged iso hplus
  have k0 : (Fintype.card υ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have same : aMinus (oppositeCable R) p = (Fintype.card υ : ℂ)⁻¹ • traceFirstFactor (densityPlus R p) := by
    ext x x'
    simp only [aMinus, traceC, Matrix.smul_apply, Matrix.of_apply, densityMinus_oppositeCable,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, traceFirstFactor_apply, smul_eq_mul]
    push_cast
    rfl
  have hT : traceFirstFactor (c • densityPlus R p) =
      (c * Fintype.card υ) • ((Fintype.card υ : ℂ)⁻¹ • traceFirstFactor (densityPlus R p)) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ k0, mul_one]
    ext x x'
    simp only [traceFirstFactor_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [same]
  rw [hT] at table
  exact G.finite_serialPowerRays_of_supportedRead X.presentation.field.complexEmbedding (d.F.chart i)
    (d.F.isometry i) _ (X.presentation.field.complexEmbedding s * (c * Fintype.card υ))
    (mul_ne_zero ((map_ne_zero _).mpr live) (mul_ne_zero hc k0))
    (by rw [table, Matrix.mul_smul, Matrix.smul_mul, smul_smul]) (X.finite _)

/-- **`P⁺` is a member** when it is a scaled member: the closure of `C` in `P⁺` is `k` times the identity of the
strand, so the closure of `c P⁺` is `c k` times the wire of the strand, and `c k` is a value of the coefficient
field. -/
theorem densityPlus_mem_of_scaled [Nonempty υ] (unitary : Rᴴ * R = 1) (unitary' : R * Rᴴ = 1)
    (flip : UnitFlip R (fun _ => 1)) (hp : IsOrthProjection p) (tp : trace p = 1) (iso : chartᴴ * chart = 1)
    (plus : densityPlus R p ∈ X.palette.ScaledMem (Fin.append word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append current 0) (Fin.append current 0)
      (orderedProductChart chart (d.F.chart i)) (orderedProductChart chart (d.F.chart i))) :
    densityPlus R p ∈ X.palette.currentCodeMapBank (Fin.append word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append current 0) (Fin.append current 0)
      (orderedProductChart chart (d.F.chart i)) (orderedProductChart chart (d.F.chart i)) := by
  have := d.nonempty i
  have rays := d.rays_of_scaled i iso plus
  obtain ⟨c, hc, hplus⟩ := plus
  have closed := X.palette.currentCodeMapBank_traceFirstCharged iso hplus
  have k0 : (Fintype.card υ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have tr : traceFirstFactor (c • densityPlus R p) =
      (c * Fintype.card υ) • (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
    ext y y'
    rw [traceFirstFactor_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, tracePlus_eq R unitary unitary' flip hp tp rays y y']
    split_ifs <;> ring
  rw [tr] at closed
  have live : d.F.chart i * (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) * (d.F.chart i)ᴴ ≠ 0 := by
    intro h0
    have h1 : (d.F.chart i)ᴴ * (d.F.chart i * (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) *
        (d.F.chart i)ᴴ) * d.F.chart i = 1 := by
      rw [Matrix.mul_one, ← Matrix.mul_assoc, d.F.isometry i, Matrix.one_mul, d.F.isometry i]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    have e := congrFun (congrFun h1 (Classical.arbitrary (FineProbeLabel S T i)))
      (Classical.arbitrary (FineProbeLabel S T i))
    simp at e
  obtain ⟨t, ht⟩ := ResiduePalette.exists_field_of_smul_mem (d.F.wire i) closed live
  refine ResiduePalette.mem_of_smul_mem_field hc hplus (t := t / (Fintype.card υ : X.presentation.field.K)) ?_
  rw [map_div₀, map_natCast, ht, mul_div_assoc, div_self k0, mul_one]

/-- **The initial reader at the fine data from a scaled cable and a scaled state** (Lemma 15.16, Steps 1–2): for a
unitary cable `R` with the cup naturality and the unit flip, a scaled member from the strand followed by a charged word
`C` to `C` followed by the strand, and the right multiplication by the state `p` (an orthogonal projection of trace one)
a scaled member on `C`, `P⁺ = ∑_a W_a ⊗ P_a` over the atoms of the maximal code, the initial reader holds and
`z_0 = p`. -/
theorem initialReader_of_scaled [Nonempty υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (unitary : Rᴴ * R = 1) (unitary' : R * Rᴴ = 1) (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v)
    (flip : UnitFlip R (fun _ => 1)) {p : Matrix υ υ ℂ} (hp : IsOrthProjection p) (tp : trace p = 1)
    (iso : chartᴴ * chart = 1)
    (wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word current current chart chart)
    (cable : R ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 current) (Fin.append current 0)
      (orderedProductChart (d.F.chart i) chart) (orderedProductChart chart (d.F.chart i)))
    (state : rightMul p ∈ X.palette.ScaledMem word word current current chart chart) :
    ∃ W : Fin (d.s i) → Matrix (υ × υ) (υ × υ) ℂ,
      densityPlus R p = ∑ a, W a ⊗ₖ (d.D i).codeAtom a ∧
      (∀ v, R *ᵥ tens v (vecOf p) = ∑ a, tens' (W a *ᵥ idVec) ((d.D i).codeAtom a *ᵥ v)) ∧
      W (d.root i) *ᵥ idVec = vecOf p := by
  have plus := d.densityPlus_scaledMem i iso cable state
  have rays := d.rays_of_scaled i iso plus
  have exact := d.densityPlus_mem_of_scaled i unitary unitary' flip hp tp iso plus
  exact d.initialReader_of_bank i R unitary unitary' cup flip hp tp rays
    (d.densityChannel_mem_charged i iso wire exact Fintype.card_ne_zero)

/-- **The density passes the vacuum range literally, from a scaled cable and a scaled state**
(Lemma 15.16): `R(x ⊗ p) = p ⊗ x` whenever `P_0 x = x`. -/
theorem vacuum_passes_of_scaled [Nonempty υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (unitary : Rᴴ * R = 1) (unitary' : R * Rᴴ = 1) (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v)
    (flip : UnitFlip R (fun _ => 1)) {p : Matrix υ υ ℂ} (hp : IsOrthProjection p) (tp : trace p = 1)
    (iso : chartᴴ * chart = 1)
    (wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word current current chart chart)
    (cable : R ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 current) (Fin.append current 0)
      (orderedProductChart (d.F.chart i) chart) (orderedProductChart chart (d.F.chart i)))
    (state : rightMul p ∈ X.palette.ScaledMem word word current current chart chart)
    {x : FineProbeLabel S T i → ℂ} (vacuum : (d.D i).codeAtom (d.root i) *ᵥ x = x) :
    R *ᵥ tens x (vecOf p) = tens' (vecOf p) x := by
  obtain ⟨W, -, reader, root⟩ :=
    d.initialReader_of_scaled i R unitary unitary' cup flip hp tp iso wire cable state
  rw [reader x, Finset.sum_eq_single (d.root i)]
  · rw [root, vacuum]
  · intro a _ ha
    rw [d.codeAtom_vacuum i vacuum a]
    funext c
    simp [ha, tens']
  · intro h
    exact absurd (Finset.mem_univ _) h

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
