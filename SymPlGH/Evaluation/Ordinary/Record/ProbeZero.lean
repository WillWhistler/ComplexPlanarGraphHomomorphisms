module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeZero
public import SymPlGH.Evaluation.Ordinary.ProbePasses
public import SymPlGH.Evaluation.Ordinary.ProbeChargeGroup

/-!
# The zero case from the passage of the aggregate probe

Lemma 17.9 with Lemmas 17.8 and 17.9. The value of every input is a nonzero
multiple of a costate passed by the aggregate probe applied to the product state of its consumed lines
(`ProbePresentation`). Every line state moves the probe by its transport, and the product state of a
word moves it by the composite (`lineState_moves`). If the total charge of the consumed lines, read on
the probe, is not trivial, the composite transport moves a column of the pinching, and the costate
vanishes on the product state (`core_state_eq_zero`): the value is zero (`hzero_of_probePresentation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Geometry PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped BigOperators

variable {N q : ℕ} (P : Presentation q) (ι' : P.field.K →+* ℂ) {n : ℕ} (D : TriangleData n)
  (C : CodeAtoms (Fin n))

/-- **The probe-natural presentation of the values** (Lemma 17.9): the value of
every input, read in `ℂ`, is a nonzero multiple of a costate passed by the aggregate probe, applied
to the product state of its consumed lines. -/
def ProbePresentation (hN : 0 < N) (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (Yof : LineLetter N → Word Unit) (tof : ∀ ℓ, cI D (codePK C) (Yof ℓ) → ℂ) : Prop :=
  ∀ G : NonemptyConnectedPublicGraphInput,
    ∃ (Dc : Matrix (cI D (codePK C) .empty) (cI D (codePK C) (lineWord Yof (consumedLines hN (code G).2.1))) ℂ)
      (c : ℂ), c ≠ 0 ∧ ProjPasses D (codePK C) (pinchChannel C) Dc ∧
        ι' (value P G.val.val) = c * (Dc *ᵥ lineState D C tof (consumedLines hN (code G).2.1)) ()

variable {D C}

/-- The composite transport of a word of lines: the first letter first. -/
def lineTransportList (T : LineLetter N → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    List (LineLetter N) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ
  | [] => LinearMap.id
  | ℓ :: l => lineTransportList T l ∘ₗ T ℓ

/-- **The product state of a word of lines moves the probe by the composite transport.** -/
theorem lineState_moves {Yof : LineLetter N → Word Unit} {tof : ∀ ℓ, cI D (codePK C) (Yof ℓ) → ℂ}
    {T : LineLetter N → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hmoves : ∀ ℓ, ProbeMoves (D := D) (PK := codePK C) C (Yof ℓ) (tof ℓ) ⇑(T ℓ))
    (hmem : ∀ ℓ, ∀ X ∈ probeComm C, T ℓ X ∈ probeComm C) :
    ∀ l : List (LineLetter N), ProbeMoves (D := D) (PK := codePK C) C (lineWord Yof l) (lineState D C tof l)
      ⇑(lineTransportList T l)
  | [] => by
    intro X _ y x'
    have e0 : ∀ (k : Fin n × Fin n) (y₀ : cI D (codePK C) .empty),
        cpair D (codePK C) .empty (y, x') (k, y₀) = if x' = k then 1 else 0 :=
      fun k y₀ => crossing_right_empty_apply _ _ pair y x' k y₀
    simp only [lineWord, lineState, lineTransportList, e0, ite_mul, one_mul, zero_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_unique, LinearMap.id_apply]
    rw [Finset.sum_eq_single x']
    · have hc : (Finset.univ : Finset (cI D (codePK C) .empty)).card = 1 := rfl
      simp only [ite_true, Finset.sum_const, nsmul_eq_mul]
      convert one_mul (X x'.1 x'.2)
      exact_mod_cast hc
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  | ℓ :: l => by
    have h := ProbeMoves.tensor (T₁ := ⇑(T ℓ)) (T₂ := ⇑(lineTransportList T l)) (hmoves ℓ) (hmem ℓ)
      (lineState_moves hmoves hmem l)
    exact h

/-- The charge of a word of lines, read on the probe, is the composite transport. -/
theorem chargeOf_apply_transport {Gc : Type} [CommGroup Gc]
    (φ : Gc →* (probeComm C ≃ₗ[ℂ] probeComm C)) (charge : LineLetter N → Gc)
    {T : LineLetter N → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφT : ∀ ℓ (x : probeComm C), (φ (charge ℓ) x : Matrix (Fin n) (Fin n) ℂ) = T ℓ x) :
    ∀ (l : List (LineLetter N)) (x : probeComm C),
      (φ (chargeOf charge l) x : Matrix (Fin n) (Fin n) ℂ) = lineTransportList T l x
  | [], x => by
    simp [chargeOf, lineTransportList]
  | ℓ :: l, x => by
    have e : chargeOf charge (ℓ :: l) = chargeOf charge l * charge ℓ := by
      simp [chargeOf, mul_comm]
    rw [e, map_mul, LinearEquiv.mul_apply, chargeOf_apply_transport φ charge hφT l]
    change lineTransportList T l ((φ (charge ℓ) x : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [hφT]
    rfl

/-- **The zero case from the passage of the aggregate probe** (Lemma 17.9):
with the probe-natural presentation of the values and the charges of the lines read on the probe,
every input of nontrivial total charge has value zero. This is the hypothesis `hzero` of
`ordinaryValueIdentity` for the collection by the probe charge. -/
theorem hzero_of_probePresentation (hN : 0 < N)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    {Yof : LineLetter N → Word Unit} {tof : ∀ ℓ, cI D (codePK C) (Yof ℓ) → ℂ}
    {Gc : Type} [CommGroup Gc] (φ : Gc →* (probeComm C ≃ₗ[ℂ] probeComm C)) (hφ : Function.Injective φ)
    (charge : LineLetter N → Gc)
    {T : LineLetter N → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hmoves : ∀ ℓ, ProbeMoves (D := D) (PK := codePK C) C (Yof ℓ) (tof ℓ) ⇑(T ℓ))
    (hmem : ∀ ℓ, ∀ X ∈ probeComm C, T ℓ X ∈ probeComm C)
    (hφT : ∀ ℓ (x : probeComm C), (φ (charge ℓ) x : Matrix (Fin n) (Fin n) ℂ) = T ℓ x)
    (hP : ProbePresentation P ι' D C hN code Yof tof) :
    ∀ G', chargeOf charge (consumedLines hN (code G').2.1) ≠ 1 → value P G'.val.val = 0 := by
  intro G' hG
  obtain ⟨Dc, c, -, hD, hval⟩ := hP G'
  have hσ : φ (chargeOf charge (consumedLines hN (code G').2.1)) ≠ 1 :=
    fun h => hG (hφ (h.trans (map_one φ).symm))
  obtain ⟨x, hx⟩ : ∃ x : probeComm C, φ (chargeOf charge (consumedLines hN (code G').2.1)) x ≠ x := by
    by_contra hall
    push Not at hall
    exact hσ (LinearEquiv.ext hall)
  have hne : lineTransportList T (consumedLines hN (code G').2.1) x ≠ (x : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← chargeOf_apply_transport φ charge hφT _ x]
    exact fun h => hx (Subtype.ext h)
  have hcol : ∃ q, lineTransportList T (consumedLines hN (code G').2.1) (pairColumn (pinchChannel C) q) ≠
      pairColumn (pinchChannel C) q := by
    by_contra hall
    push Not at hall
    apply hne
    rw [probeComm_eq_sum_columns x.2, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, ← pinchColumn_eq C, hall q]
  obtain ⟨q, hq⟩ := hcol
  have h0 := core_state_eq_zero hD (lineState_moves hmoves hmem _) (pinchColumn_mem C q) hq ()
  have h0' : (Dc *ᵥ lineState D C tof (consumedLines hN (code G').2.1)) () = 0 := h0
  rw [h0', mul_zero] at hval
  exact ι'.injective (hval.trans (map_zero ι').symm)

end SymPlGH.Evaluation.Ordinary.TypedRecord
