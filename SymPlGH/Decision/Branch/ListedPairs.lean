module

public import SymPlGH.Decision.Branch.CycSatSpec
public import SymPlGH.Decision.Branch.CycDenoteRight

/-!
# The listed field pairs live on the labels

Lemma 45.1 (the saturated pairs of the code) and Theorem 42.1 (every
nonzero replicated placement is included): at a certificate describing an outcome of Lemma 45.1, a listed pair of either
shore whose pattern is not zero has a nonzero value at one of the `n` labels (`codeLeft_label`, `codeRight_label`). The
generators are the patterns of the nonzero moments, nonzero at a label since the class moment is not zero at some
class (`CertMatches`); the unit and every product have patterns of length `n`; the saturation keeps the property.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement

/-- A pattern that is not zero has a value at one of its first `n` entries. -/
def OnLabels (n : ℕ) (p : ℕ × Pat) : Prop := patZero p.2 = false → ∃ x < n, (p.2.getD x none).isSome

/-- A pattern that is not zero has a value at one of its entries. -/
theorem exists_some_of_patZero : ∀ l : Pat, patZero l = false → ∃ i < l.length, (l.getD i none).isSome
  | [], h => by simp [patZero] at h
  | none :: l, h => by
    obtain ⟨i, hi, hs⟩ := exists_some_of_patZero l (by simpa [patZero] using h)
    exact ⟨i + 1, by simp; omega, by simpa using hs⟩
  | some _ :: _, _ => ⟨0, by simp, rfl⟩

/-- A pair whose pattern has at most `n` entries lives on the labels below `n`. -/
theorem onLabels_of_length {n : ℕ} {p : ℕ × Pat} (h : p.2.length ≤ n) : OnLabels n p := by
  intro hz
  obtain ⟨i, hi, hs⟩ := exists_some_of_patZero p.2 hz
  exact ⟨i, by omega, hs⟩

/-- If all generators live on the labels below `n`, so does every member of the saturation. -/
theorem onLabels_saturate {G M n : ℕ} {gens : List (ℕ × Pat)} (hgens : ∀ g ∈ gens, OnLabels n g) :
    ∀ p ∈ saturate G M n gens, OnLabels n p := by
  intro p hp
  rw [saturate_eq] at hp
  refine iterate_induction (fun S => ∀ p ∈ S, OnLabels n p) _ ?_ _ _ ?_ p hp
  · intro S hS q hq
    rcases mem_satStep G M n S hq with hq | ⟨a, -, b, -, rfl⟩
    · exact hS q hq
    · exact onLabels_of_length (by simp [pairMul, patMul])
  · intro q hq
    rcases mem_satInit n hq with rfl | hq
    · exact onLabels_of_length (by simp [onePat])
    · exact hgens q hq

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The generators of a shore are on the labels: the pattern of a nonzero moment has a value at the label of a class
where the class moment is not zero. -/
theorem shoreGens_onLabels {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) (side : Bool) (g : ℕ) :
    ∀ v ∈ shoreGens g w.period (w.moments.getD (if side then 1 else 0) []), OnLabels w.n v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  have hj' := List.mem_range.1 hj
  unfold OnLabels
  cases hf : (w.moments.getD (if side then 1 else 0) []).getD j none with
  | none => intro hz; simp [patZero] at hz
  | some f =>
    intro _
    have hm := (h.2.2.2.2.2.2.2.2.2.2.2.2 side j hj').2 f hf
    obtain ⟨i₀, -, hne, hx⟩ := hm
    have hn : P.n = w.n := h.2.2.1
    let sp := if side then P.column.symm else P.row.symm
    obtain ⟨⟨a, x⟩, hax⟩ : ∃ ax, sp ax = i₀ := ⟨(if side then P.column else P.row) i₀, by
      by_cases hs : side <;> simp [sp, hs]⟩
    refine ⟨x.val, hn ▸ x.isLt, ?_⟩
    simp only [Option.getD_some]
    have h1 := ((hx x).1).not.2 (fun hall => hne (by rw [← hax]; exact hall a))
    cases hfx : f.getD x.val none with
    | none => exact absurd hfx h1
    | some e => rfl

/-- **A listed pair of the shore `L` that is not zero is not zero on the labels.** -/
theorem codeLeft_label {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) :
    ∀ p ∈ codeLeft w, OnLabels w.n p :=
  onLabels_saturate (shoreGens_onLabels h false _)

/-- **A listed pair of the shore `R` that is not zero is not zero on the labels.** -/
theorem codeRight_label {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) :
    ∀ p ∈ codeRight w, OnLabels w.n p :=
  onLabels_saturate (shoreGens_onLabels h true _)

end SymPlGH.Decision.Branch
