module

public import SymPlGH.Structure.Frame.Theorem
public import SymPlGH.Paper.Standalone.CSPHard.Main

@[expose] public section

attribute [local simp] Function.swap

/-!
# Ising families on a cube, in both settings (Theorem 21.8)

Theorem 21.8 of the paper: in either of the two settings there is a partition of the bits into
groups such that the component `𝒴` through the all-ones matrix is the tied Ising family of the
groups; and, in either setting, every limit of binary gadget values with nonzero trace lies in
`𝒴`, every member of `𝒴` is symmetric, and the couplings of the given Ising product are equal on
each group.

The three closing assertions use only a tied binary frame on a closed set that contains the
strict Ising point (`TiedBinaryFrame.moreover`). Setting 1 is the closure of the binary values of a
balanced plane palette with one strict closure point (`SettingOne`); Setting 2 is a signature set
on the cube closed under conjugate reflection with a strict Ising binary gadget (`SettingTwo`).
`isingFamilies_both_settings` proves both.
-/

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.MixedTriangles SymPlGH.TwoSorted
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube tensor tensor_pos unitBit tensor_unitBit)
open PlanarHom.Structures PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH SymPlGH.Reduction.Exact SymPlGH.Structure.Frame
open scoped Classical Matrix BigOperators ComplexConjugate
open SymPlGH.Paper.Standalone.CSPHard SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles

/-- **The closing assertions of Theorem 21.8** for a tied binary frame: if its set contains a
point `T` whose complex reading is `∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` with `0 < rⱼ < 1`, then every member of the
set with nonzero trace lies in the component through the all-ones matrix, every member of that
component is symmetric, and the parameters `rⱼ` are equal on each group. -/
theorem TiedBinaryFrame.moreover (F : ExactFieldPresentation) {d g : ℕ} {group : Fin d → Fin g}
    (frame : TiedBinaryFrame group F.K) (T : CubeMatrix d F.K) (member : T ∈ frame.matrices)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    (∀ Z ∈ frame.matrices, Z.trace ≠ 0 → Z ∈ matrixAllOnesComponent frame.matrices frame.ones) ∧
      (∀ Z ∈ matrixAllOnesComponent frame.matrices frame.ones, Zᵀ = Z) ∧
      (∀ i j, group i = group j → r i = r j) := by
  have : CharZero F.K := F.charZero
  have shape (Z : CubeMatrix d F.K) (inside : Z ∈ matrixAllOnesComponent frame.matrices frame.ones) :
      IsTiedProductDiagonal group (binaryFourier Z) := (frame.component Z).mp inside
  refine ⟨fun Z inside live => ?_, fun Z inside => ?_, ?_⟩
  · exact matrixAllOnesComponent_absorb_of_trace_ne_zero _ _ frame.closed frame.cone frame.series
      frame.entrywise frame.identity_mem_component Z inside live
  · obtain ⟨c, w, rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group Z
      (shape Z inside)
    ext x y
    simp only [Matrix.transpose_apply, tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hxy : x i = y i
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]
  · intro i j tie
    let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
    have inside : T ∈ matrixAllOnesComponent frame.matrices frame.ones :=
      matrixAllOnesComponent_mem_of_positive_entries frame.matrices frame.ones frame.closed
        frame.entrywise T member F.complexEmbedding _ (tensor_pos (fun k => (strict k).1)) read
    obtain ⟨c, w, form⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group T
      (shape T inside)
    let z : Cube d := fun _ => false
    have base : F.complexEmbedding (T z z) = 1 := by
      rw [read]
      simp [z, PlanarHom.Boolean.tensor_diag]
    have baseLive : T z z ≠ 0 := by
      intro zero
      rw [zero, map_zero] at base
      exact zero_ne_one base
    have weightLive (k : Fin d) : w (group k, true) ≠ 0 := by
      intro zero
      have h := tiedTwoWeight_unitBit group c w k
      rw [← form, zero, mul_zero] at h
      apply baseLive
      have prod : T z z = c * ∏ l, w (group l, true) := by
        rw [form]
        simp [tiedTwoWeightMatrix, tiedBinaryWeight, z]
      rw [prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) zero)
    have flip (k : Fin d) : T z (unitBit k) = T z z * w (group k, false) / w (group k, true) := by
      rw [eq_div_iff (weightLive k), form]
      exact tiedTwoWeight_unitBit group c w k
    have readK (k : Fin d) : F.complexEmbedding (T z (unitBit k)) = (r k : ℂ) := by
      rw [read, tensor_unitBit]
    have equal : T z (unitBit i) = T z (unitBit j) := by
      rw [flip, flip, tie]
    have := congrArg F.complexEmbedding equal
    rw [readK, readK] at this
    exact_mod_cast this

/-- **Theorem 21.8, Setting 1.** In a nonhard balanced plane palette on the cube `Fin d → Bool`,
let `T` be a binary of the closure of the binary gadget values whose complex reading is the
Ising product `∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` with `0 < rⱼ < 1` in the given bits. Then there are groups of
the bits whose tied Ising family is the component `𝒴` through the all-ones matrix (a
`TiedBinaryFrame` on the closure); every member of the closure with nonzero trace lies in `𝒴`;
every member of `𝒴` is symmetric; and the parameters `rⱼ` are equal on each group. -/
def SettingOne : Prop :=
  ∀ {d b t h : ℕ} (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → CubeMatrix d F.K) (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b),
    ¬ IsTuringHard host →
    (∀ l i, charge (sides l i) = charge (sides l 0)) →
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host) →
    ∀ (T : CubeMatrix d F.K),
      T ∈ mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
        (Set.range (Code.cycleTable M sides)) →
    ∀ (r : Fin d → ℝ), (∀ i, 0 < r i ∧ r i < 1) →
    (∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) →
    ∃ (g : ℕ) (group : Fin d → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧
      frame.matrices = mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
        (Set.range (Code.cycleTable M sides)) ∧
      (∀ Z ∈ frame.matrices, Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent frame.matrices frame.ones) ∧
      (∀ Z ∈ matrixAllOnesComponent frame.matrices frame.ones, Zᵀ = Z) ∧
      (∀ i j, group i = group j → r i = r j)

/-- **Theorem 21.8, Setting 2.** For a signature set on `𝔽₂ᵉ`, `e ≥ 1`, over an exact field
closed under conjugation, closed under conjugate reflection, whose problem `Pl-#CSP` is not
`#P`-hard, with a binary gadget value `f = c ∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` (`c ≠ 0`, `0 < rⱼ < 1`): there are
groups of the bits whose tied Ising family is the component `𝒴` through the all-ones matrix of
the closure of the binary gadget values (a `TiedBinaryFrame` on the closure `frameZero`), with
the matchgate products of the nonzero gadgets; every member of the closure with nonzero trace
lies in `𝒴`; every member of `𝒴` is symmetric; and the couplings `rⱼ` are equal on each group. -/
def SettingTwo : Prop :=
  ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)), 0 < e →
    (∀ z ∈ coeffField F, conj z ∈ coeffField F) →
    SymPlGH.Paper.Standalone.CSPHard.MirrorClosed F cube atoms →
    ∀ (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e),
      SymPlGH.Hardness.Sorted.Cycles.GenPal (coeffField F)
        (SymPlGH.Paper.Standalone.CSPHard.atomTensors F cube atoms) 2 f →
    ∀ (c : ℂ) (r : Fin e → ℝ), c ∈ coeffField F → c ≠ 0 → (∀ j, 0 < r j ∧ r j < 1) →
    (∀ x y : Cube e, f [x, y] = c * (tensor r x y : ℂ)) →
    ¬ SymPlGH.Statement.IsTuringHard (SymPlGH.Paper.Standalone.CSPHard.cspPresentation F atoms) →
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧
      frame.matrices = SymPlGH.Hardness.Sorted.Cycles.frameZero F
        (SymPlGH.Paper.Standalone.CSPHard.atomTensors F cube atoms) ∧
      SymPlGH.Paper.Standalone.CSPHard.MatchgateProducts grp (coeffField F)
        (SymPlGH.Paper.Standalone.CSPHard.atomTensors F cube atoms) ∧
      (∀ Z ∈ frame.matrices, Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent frame.matrices frame.ones) ∧
      (∀ Z ∈ matrixAllOnesComponent frame.matrices frame.ones, Zᵀ = Z) ∧
      (∀ i j, grp i = grp j → r i = r j)

theorem settingOne : SettingOne := by
  intro d b t h host F M charge sides nonhard common access T member r strict read
  obtain ⟨g, group, frame, onto, same, -, -, -⟩ :=
    frame_of_strictClosurePoint host F M charge sides nonhard common access T member r strict read
  exact ⟨g, group, frame, onto, same,
    TiedBinaryFrame.moreover F frame T (same ▸ member) r strict read⟩

theorem settingTwo : SettingTwo := by
  intro F e d cube atoms he hS mirror f hf c r hc hc0 strict read nh
  · let pal := atomTensors F cube atoms
    have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e),
        l.length = n → f l ∈ coeffField F := fun hf => atomTensors_val F cube atoms hf
    have hg : GenPal (coeffField F) pal 2 (fun l => c⁻¹ * f l) :=
      GenPal.smul c⁻¹ ((coeffField F).inv_mem hc) hf
    have hval : ∀ x y : Cube e, c⁻¹ * f [x, y] ∈ coeffField F := fun x y =>
      (GenFree.to_gen_mem (PumpOne.GenPal.to_gen_free' (fun _ : Fin e => ()) hg)).val hS hpal [x, y]
        rfl
    choose A hA using fun x y => RingHom.mem_fieldRange.mp (hval x y)
    let Am : CubeMatrix e F.K := fun x y => A x y
    have member : Am ∈ frameZero F pal := mem_frameZero_of_genPal hg fun x y => (hA x y).symm
    have readA : ∀ x y, F.complexEmbedding (Am x y) = (tensor r x y : ℂ) := fun x y => by
      change F.complexEmbedding (A x y) = _
      rw [hA x y, read x y, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    have half := uniformHalf_mem_frameZero F pal Am member r strict readA
    obtain ⟨m, grp, frame, surj, hframe⟩ :=
      exists_frame_of_half (cspPresentation F atoms) nh F pal cube
        (csp_atom_access F cube atoms mirror) hS hpal half
    exact ⟨m, grp, frame, surj, hframe,
      tied_frame F cube grp atoms he hS mirror frame hframe nh,
      TiedBinaryFrame.moreover F frame Am (hframe ▸ member) r strict readA⟩

/-- **Theorem 21.8 (Ising families on `𝔽₂ᵉ`)**, in both settings: a tied Ising family as the
component through the all-ones matrix, and, in either setting, every limit of binary gadget
values with nonzero trace lies in it, every member of it is symmetric, and the couplings of the
given Ising product are equal on each group. -/
theorem isingFamilies_both_settings : SettingOne ∧ SettingTwo :=
  ⟨settingOne, settingTwo⟩

end SymPlGH.Paper.IsingFamilies
