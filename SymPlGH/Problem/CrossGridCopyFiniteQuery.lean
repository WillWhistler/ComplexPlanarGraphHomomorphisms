module

public import SymPlGH.Problem.CrossKernelNormalization
public import SymPlGH.Problem.UnitNormProductMask

/-!
# Grid-copy edges from a coherent phase–Ising block

All bit factors have magnitude less than one. The unit-magnitude
entries are exactly the equal grid labels, and retain their
original phases. Positive parallel interpolation adjoins a
copy-edge label with the same endpoint rule as the original.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact

variable {l r k₁ k₂ d : ℕ} {J K : Type} [Fintype J] [Field K]
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (β : Fin d → J → Multiplicative ℤ) (z : J → Kˣ)
variable (Φ : Fin l → Fin r → K)

/-- The cross block with its phase and kernel, with no level amplitudes. -/
def phaseIsingCrossInteraction : Matrix (Fin (l + r)) (Fin (l + r)) K :=
  symmetricBlock (fun x y => Φ x y * crossIsingKernel eL eR β z x y)

/-- The same phase on matching grid colours, and zero elsewhere. -/
def crossGridCopyInteraction : Matrix (Fin (l + r)) (Fin (l + r)) K :=
  symmetricBlock (fun x y => if (eL x).2 = (eR y).2 then Φ x y else 0)

variable (ι : K →+* ℂ)
variable (phase : ∀ x y, ‖ι (Φ x y)‖ = 1)
variable (coherent : ∀ j, ‖ι (laurentValue z (β j))‖ < 1)

include phase coherent in
private theorem crossPhaseKernel_norm (x : Fin l) (y : Fin r) :
    ‖ι (Φ x y * crossIsingKernel eL eR β z x y)‖ ≤ 1 ∧
      (‖ι (Φ x y * crossIsingKernel eL eR β z x y)‖ = 1 ↔
        (eL x).2 = (eR y).2) := by
  classical
  let weight (j : Fin d) : ℝ :=
    if (eL x).2 j = (eR y).2 j then 1 else ‖ι (laurentValue z (β j))‖
  have hweight (j : Fin d) : 0 ≤ weight j ∧ weight j ≤ 1 := by
    by_cases equal : (eL x).2 j = (eR y).2 j
    · simp [weight, equal]
    · exact ⟨by simp [weight, equal], by simpa [weight, equal] using (coherent j).le⟩
  have hval : ‖ι (Φ x y * crossIsingKernel eL eR β z x y)‖ =
      ∏ j : Fin d, weight j := by
    simp only [map_mul, norm_mul, phase, one_mul, crossIsingKernel, map_prod,
      norm_prod, weight, apply_ite, map_one, norm_one]
  rw [hval]
  refine ⟨Finset.prod_le_one₀ (fun j _ => (hweight j).1) (fun j _ => (hweight j).2), ?_⟩
  constructor
  · intro unit
    funext j
    by_contra different
    have le : (∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, weight i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hweight i).1) (fun i _ => (hweight i).2)
    rw [← Finset.mul_prod_erase Finset.univ weight (Finset.mem_univ j)] at unit
    have tooSmall : weight j < 1 := by simpa only [weight, ite_eq_right different] using coherent j
    have bound : weight j * (∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, weight i) ≤ weight j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left le (hweight j).1
    exact tooSmall.not_ge (unit ▸ bound)
  · intro equal
    apply Finset.prod_eq_one
    intro j _
    simp [weight, equal]

include phase coherent in
/-- Unit-magnitude filtering on the full symmetric alphabet has
exactly the claimed copy table, including the zero same-shore blocks. -/
theorem phaseIsingCross_copyMask :
    (∀ p : Fin (l + r) × Fin (l + r),
      ‖ι (phaseIsingCrossInteraction eL eR β z Φ p.1 p.2)‖ ≤ 1) ∧
    (fun p : Fin (l + r) × Fin (l + r) =>
      unitNormPart ι (fun ij => phaseIsingCrossInteraction eL eR β z Φ ij.1 ij.2) p) =
    (fun p => crossGridCopyInteraction eL eR Φ p.1 p.2) := by
  let M (x : Fin l) (y : Fin r) := Φ x y * crossIsingKernel eL eR β z x y
  let Copy (x : Fin l) (y : Fin r) := if (eL x).2 = (eR y).2 then Φ x y else 0
  have cross (x : Fin l) (y : Fin r) :
      ‖ι (M x y)‖ ≤ 1 ∧ (if ‖ι (M x y)‖ = 1 then M x y else 0) = Copy x y := by
    obtain ⟨hbound, hunit⟩ := crossPhaseKernel_norm eL eR β z Φ ι phase coherent x y
    refine ⟨hbound, ?_⟩
    change (if ‖ι (Φ x y * crossIsingKernel eL eR β z x y)‖ = 1 then M x y else 0) = _
    by_cases he : (eL x).2 = (eR y).2
    · rw [ite_eq_left (hunit.mpr he)]
      simp [Copy, M, crossIsingKernel, he]
    · rw [ite_eq_right (hunit.not.mpr he)]
      simp [Copy, he]
  have full (i j : Fin (l + r)) :
      ‖ι (symmetricBlock M i j)‖ ≤ 1 ∧
      (if ‖ι (symmetricBlock M i j)‖ = 1 then symmetricBlock M i j else 0) =
        symmetricBlock Copy i j := by
    refine Fin.addCases ?_ ?_ i
    · intro x
      refine Fin.addCases ?_ ?_ j
      · intro y
        simp
      · intro y
        simpa only [symmetricBlock_left_right] using cross x y
    · intro x
      refine Fin.addCases ?_ ?_ j
      · intro y
        simpa only [symmetricBlock_right_left] using cross y x
      · intro y
        simp
  exact ⟨fun p => (full p.1 p.2).1, funext (fun p => (full p.1 p.2).2)⟩

include phase coherent in
/-- A named coherent phase–Ising table pays for its phase-preserving
copy edge, alongside every original companion and prescribed domain. -/
def crossGridCopyAppendStructuredFiniteQuery
    [Algebra ℚ K] {b u dt dimension : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (U : Fin u → Fin (l + r) → K) (D : Fin dt → Set (Fin (l + r)))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (named : M old = phaseIsingCrossInteraction eL eR β z Φ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (crossGridCopyInteraction eL eR Φ)) (extendedUnaries U D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let A (p : Fin (l + r) × Fin (l + r)) := M old p.1 p.2
  obtain ⟨hbound, hmask⟩ := phaseIsingCross_copyMask eL eR β z Φ ι phase coherent
  have relation : HasProductMaps A (fun p => crossGridCopyInteraction eL eR Φ p.1 p.2) := by
    have eq : unitNormPart ι A = fun p => crossGridCopyInteraction eL eR Φ p.1 p.2 := by
      simpa only [A, named] using hmask
    rw [← eq]
    apply unitNormPart_hasProductMaps
    exact fun p => by simpa only [A, named] using hbound p
  refine domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1) D B T
    (B old) (crossGridCopyInteraction eL eR Φ) old (fun _ _ h => h) ?_ relation
  intro i j zero
  rw [← congrFun hmask (i, j)]
  exact unitNormPart_zero ι _ (congrFun (congrFun named i) j ▸ zero)

end SymPlGH.TwoSorted
