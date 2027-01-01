module

public import SymPlGH.Paper.BandNetwork
public import SymPlGH.Paper.ResidualBand

/-!
# The two bands as networks (Lemma 36.1)

For a separated chart with labels `a = (g, p, s, k)` (outer label, residual label, bit vector,
hidden label) and the Hadamard factor `H` with all signs equal to `1` (the gauged core `gcore`):

* `bitBand`: the band over the bits (36.band),
  `bd(Y)(a, a') = [g = g'] [s = s'] 2^{-e} Σ_j Σ_{s₁} Σ_{k₁, k₂} P_j(k, k₁)
    Y((g, p, s₁, k₁), (g, p', s₁, k₂)) P_j(k₂, k')`;
* `residualLabelBand`: the band over the residual labels (36.bandres), of parity `ε`,
  `bd_ε(Y)(a, a') = [g = g'] [p = p'] i^{-ε|s+s'|} Σ_j Σ_{p₁} Σ_{k₁, k₂} P_j(k, k₁)
    Y((g, p₁, s, k₁), (g, p₁, s', k₂)) P_j(k₂, k')`;
* `bitTrace`: Lemma 36.1. (a) `h⁴ 2^{3e} s bd(Y)` is the value of the network of the band over
  the bits; the band over the bits is read from the four-index tensor `bandTensor`, which, as a
  function of `a, a', y', y` in this cyclic order, is a limit of even gadget values with rational
  entries. (b) `h⁴ s² 2^e bd_ε(Y)` is the value of the network of the band over the residual
  labels, for `ε ∈ {0, 1}`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Residual

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **The band over the bits** (36.band): zero unless the two indices have the same outer label
and the same bit vector; there the sum over the bit vectors of the entries of `Y` with equal bit
vectors on the two sides, divided by `2^e`, projected on each hidden character on both sides. -/
def bitBand (C : SeparatedChart P L X) (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (a a' : Fin L.order) : ℂ :=
  if (C.label a).1 = (C.label a').1 ∧ (C.label a).2.2.1 = (C.label a').2.2.1 then
    ((2 : ℂ) ^ C.e)⁻¹ * ∑ j, ∑ s₁, ∑ k₁, ∑ k₂,
      hiddenProj C (C.label a).1 j (C.label a).2.2.2 k₁ *
        Y (colour C (C.label a).1 (C.label a).2.1 s₁ k₁)
          (colour C (C.label a).1 (C.label a').2.1 s₁ k₂) *
        hiddenProj C (C.label a).1 j k₂ (C.label a').2.2.2
  else 0

/-- **The band over the residual labels** (36.bandres) of parity `ε`: zero unless the two indices
have the same outer label and the same residual label; there `i^{-ε|s+s'|}` times the sum over the
residual labels of the entries of `Y` with equal residual labels on the two sides, projected on each
hidden character on both sides. -/
def residualLabelBand (C : SeparatedChart P L X) (ε : ℕ)
    (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order) : ℂ :=
  if (C.label a).1 = (C.label a').1 ∧ (C.label a).2.1 = (C.label a').2.1 then
    conj (matchPhase (C.label a).2.2.1 (C.label a').2.2.1) ^ ε * ∑ j, ∑ p₁, ∑ k₁, ∑ k₂,
      hiddenProj C (C.label a).1 j (C.label a).2.2.2 k₁ *
        Y (colour C (C.label a).1 p₁ (C.label a).2.2.1 k₁)
          (colour C (C.label a).1 p₁ (C.label a').2.2.1 k₂) *
        hiddenProj C (C.label a).1 j k₂ (C.label a').2.2.2
  else 0

/-- The band over the bits is the channel of the band. -/
theorem bitBand_eq_bandChannel (C : SeparatedChart P L X)
    (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order) :
    bitBand C Y a a' = bandChannel C Y a a' := by
  obtain ⟨⟨g, p, x, k⟩, rfl⟩ : ∃ l, C.label.symm l = a := ⟨C.label a, by simp⟩
  obtain ⟨⟨g', p', x', k'⟩, rfl⟩ : ∃ l, C.label.symm l = a' := ⟨C.label a', by simp⟩
  have hu : C.label.symm (g, p, x, k) = colour C g p x k := rfl
  have hv : C.label.symm (g', p', x', k') = colour C g' p' x' k' := rfl
  rw [hu, hv, bandChannel_colour]
  unfold bitBand
  simp only [label_colour]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    congr 1
    have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
    have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
    have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s₁ _ =>
      Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [hiddenProj, curVec, map_div₀, Complex.conj_ofReal]
    rw [← hsq]
    field_simp
  · rfl

/-- The network of the band over the bits on the gauged core is the network on the core. -/
theorem bitNetwork_eq_bandNet (C : SeparatedChart P L X)
    (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order) :
    ∑ y, ∑ y', ∑ y₁, ∑ y₂, fIndicator C a y * fIndicator C y₁ y₂ *
        conj (gcore C a a') * gcore C a y₁ * conj (gcore C a' y₁) *
        gcore C y y' * conj (gcore C y y₂) * gcore C y' y₂ * Y y y' =
      Band.bandNet C Y a a' := by
  have hg : ∀ u, C.gauge u * C.gauge u = 1 := fun u => by
    rcases C.gauge_sign u with h | h <;> rw [h] <;> norm_num
  have hc : ∀ u, conj (C.gauge u) = C.gauge u := fun u => by
    rcases C.gauge_sign u with h | h <;> rw [h] <;> simp
  have hF : ∀ u v, fIndicator C u v = fIndicator C v u := fun u v => by
    unfold fIndicator; simp only [eq_comm]
  unfold Band.bandNet Band.bandQ
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  simp only [gcore, map_mul, hc]
  rw [hF y₁ y₂]
  have hg2 : ∀ u, C.gauge u ^ 2 = 1 := fun u => by rw [sq, hg]
  ring_nf
  simp only [hg2, mul_one]

/-- **Lemma 36.1** (the two bands as networks). Suppose that the problem is not `#P`-hard, let `X`
be an extremal pump with the separated chart `C` (all signs equal to `1`: the Hadamard factor is
the gauged core `gcore`), with the unit diagonal of the core.

(a) For every matrix `Y` on indices,
`h⁴ 2^{3e} s bd(Y)(a, a') = Σ_{y, y', y₁, y₂} 1_F(a, y) 1_F(y₁, y₂) conj H(a, a') H(a, y₁)
  conj H(a', y₁) H(y, y') conj H(y, y₂) H(y', y₂) Y(y, y')`.
The band over the bits is read from its four-index tensor `bandTensor`,
`bd(Y)(a, a') = Σ_{y, y'} bandTensor(a, a', y, y') Y(y, y')`, and that tensor, as a function of
`a, a', y', y` in this cyclic order, is a limit of even gadget values with four arguments, with
rational entries.

(b) For every matrix `Y` on indices and `ε ∈ {0, 1}`,
`h⁴ s² 2^e bd_ε(Y)(a, a') = Σ_{y, y', y₁, y₂} 1_G(a, y) 1_G(y₁, y₂) conj H(a, a') H(a, y₁)
  conj H(a', y₁) H(y, y')^{1-ε} conj H(y, y₂) H(y', y₂) Y(y, y')`. -/
theorem bitTrace (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    (∀ (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order),
      (C.h : ℂ) ^ 4 * (2 : ℂ) ^ (3 * C.e) * (C.s : ℂ) * bitBand C Y a a' =
        ∑ y, ∑ y', ∑ y₁, ∑ y₂, fIndicator C a y * fIndicator C y₁ y₂ *
          conj (gcore C a a') * gcore C a y₁ * conj (gcore C a' y₁) *
          gcore C y y' * conj (gcore C y y₂) * gcore C y' y₂ * Y y y') ∧
    (∀ (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order),
      bitBand C Y a a' = ∑ y, ∑ y', bandTensor C a a' y y' * Y y y') ∧
    (fun x : Fin 4 → Fin L.order => bandTensor C (x 0) (x 1) (x 3) (x 2)) ∈ ApproxEven P L 4 ∧
    (∀ x : Fin 4 → Fin L.order, ∃ r : ℚ, bandTensor C (x 0) (x 1) (x 3) (x 2) = r) ∧
    (∀ ε : ℕ, ε < 2 → ∀ (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order),
      (C.h : ℂ) ^ 4 * (C.s : ℂ) ^ 2 * (2 : ℂ) ^ C.e * residualLabelBand C ε Y a a' =
        ∑ y, ∑ y', ∑ y₁, ∑ y₂, codeG C ![a, y] * codeG C ![y₁, y₂] *
          conj (gcore C a a') * gcore C a y₁ * conj (gcore C a' y₁) *
          gcore C y y' ^ (1 - ε) * conj (gcore C y y₂) * gcore C y' y₂ * Y y y') := by
  refine ⟨fun Y a a' => ?_, fun Y a a' => ?_, ?_, fun x => ?_, fun ε hε Y a a' => ?_⟩
  · rw [bitNetwork_eq_bandNet, Band.bandNet_eq, bitBand_eq_bandChannel]
    push_cast
    ring
  · rw [bitBand_eq_bandChannel, bandChannel_eq_kernel]
  · have ht := bandApproxCyclic C nh hX hdiag
    refine ApproxEven.congr (ApproxEven.rotate (a := 2) (ApproxEven.reflect ht)) fun x => ?_
    rfl
  · exact Band.bandTensor_rational C _ _ _ _
  · have hr : residualBand C ε Y a a' =
        ∑ y, ∑ y', ∑ y₁, ∑ y₂, codeG C ![a, y] * codeG C ![y₁, y₂] *
          conj (gcore C a a') * gcore C a y₁ * conj (gcore C a' y₁) *
          gcore C y y' ^ (1 - ε) * conj (gcore C y y₂) * gcore C y' y₂ * Y y y' := by
      unfold residualBand
      rw [Nat.mod_eq_of_lt hε]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
        Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      ring
    rw [← hr]
    obtain ⟨⟨g, p, x, k⟩, rfl⟩ : ∃ l, C.label.symm l = a := ⟨C.label a, by simp⟩
    obtain ⟨⟨g', p', x', k'⟩, rfl⟩ : ∃ l, C.label.symm l = a' := ⟨C.label a', by simp⟩
    have hu : C.label.symm (g, p, x, k) = colour C g p x k := rfl
    have hv : C.label.symm (g', p', x', k') = colour C g' p' x' k' := rfl
    rw [hu, hv, residualBand_colour, Nat.mod_eq_of_lt hε]
    unfold residualLabelBand
    simp only [label_colour]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      ring
    · ring

end SymPlGH.Paper.Residual
