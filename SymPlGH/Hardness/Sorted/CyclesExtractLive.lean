module

public import SymPlGH.Hardness.Sorted.CyclesExtractChain
public import SymPlGH.Hardness.Sorted.CyclesExtractRecovery

/-!
# The extraction language is live at zero

See Lemma 27.12. The entry sum of the gate is its signature at
the empty set (`sum_extractionGateTable`), which is `1` for a one-bit
signature of a factorization; the entry sum of the scaled Ising binary of
scale `(1+ρ)/4` and ratio `(1-ρ)/(1+ρ)` is `1`. So the pinned value at
zero of every instance of the extraction language is nonzero
(`chainLang_live`), as the zero-pin recovery requires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge SymPlGH.Core SymPlGH.Problem.CSP
open SymPlGH.SheetSelector
open scoped BigOperators Classical

/-- The entry sum of the gate is its signature at the empty set. -/
theorem sum_extractionGateTable {K : Type} [Field K] [CharZero K] {n : ℕ} (φ' : Finset (Fin n) → K) :
    ∑ x : Fin n → Fin 2, extractionGateTable φ' x = φ' ∅ := by
  unfold extractionGateTable inverseWalshTable
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hx : ∀ s : Cube n, ∑ x : Fin n → Fin 2, (fun s => φ' (cubeSupport s)) s *
      booleanCharacter s (finTwoEquiv ∘ x) =
      φ' (cubeSupport s) * (if ∀ i, s i = false then (2 : K) ^ n else 0) := by
    intro s
    rw [← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv) _
      (fun bits => booleanCharacter (K := K) s bits) (fun x => rfl)).trans ?_
    convert sum_booleanCharacter (K := K) s using 2
    · exact Finset.univ_eq_univ' _ _
    · rw [Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun s _ => hx s)]
  have hsupp : cubeSupport (fun _ : Fin n => false) = ∅ := by
    ext i; simp [cubeSupport]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [hsupp]
    simp
    field_simp
  · intro b _ hb
    have : ¬ ∀ i, b i = false := fun h => hb (funext h)
    simp [this]
  · simp

/-- The entry sum of the scaled Ising binary. -/
theorem sum_scaledIsing (P : Presentation 2) (s z : P.K) :
    ∑ x : Fin 2 → Fin 2, scaledIsingBinaryTable P s z (x 0) (x 1) = 2 * s + 2 * (s * z) := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, scaledIsingBinaryTable]
  ring

/-- **The extraction language is live at zero.** -/
theorem chainLang_live (P2 : Presentation 2) {n : ℕ} (φ' : Finset (Fin n) → P2.K) (ρ' : P2.K)
    (h0 : φ' ∅ ≠ 0) (hρ1 : 1 + ρ' ≠ 0) : ZeroPinLive P2 (chainLang P2 φ' ρ') := by
  have : CharZero P2.K := algebraRat.charZero P2.K
  intro input well
  apply zeroPinConstant_ne_zero
  intro c
  change (∑ bits : Fin ((chainLang P2 φ' ρ').arity (input.labelAt well c)) → Fin 2,
    (chainLang P2 φ' ρ').signature (input.labelAt well c) bits) ≠ 0
  generalize input.labelAt well c = ℓ
  obtain ⟨v, hv⟩ := ℓ
  match v, hv with
  | 0, _ =>
    change (∑ x : Fin 2 → Fin 2, scaledIsingBinaryTable P2 ((1 + ρ') / 4) ((1 - ρ') / (1 + ρ'))
      (x 0) (x 1)) ≠ 0
    rw [sum_scaledIsing]
    field_simp
    ring_nf
    norm_num
  | 1, _ =>
    change (∑ x : Fin n → Fin 2, extractionGateTable φ' x) ≠ 0
    rw [sum_extractionGateTable]
    exact h0

end SymPlGH.Hardness.Sorted.Cycles.Extract
