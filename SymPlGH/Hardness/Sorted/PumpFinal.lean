module

public import SymPlGH.Hardness.Sorted.PumpAssemble
public import SymPlGH.Hardness.Sorted.CyclesFrameClass
public import SymPlGH.Hardness.Sorted.PumpNative
public import SymPlGH.Hardness.Sorted.PumpAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The native pump exclusion assembled

Theorem 28.6 and Lemma 29.5. For one gadget at one block: the palette of
Theorem 28.6 (any palette containing the threaded tensor `T`, with values in
the exact field) has a tied binary frame on its tied-free binaries once
the uniform half point and the positive tests are given
(`exists_frame_frameZero`); the class of the palette with the tied edges
of that frame (`PlaneClass.ofFrame`) contains `T`; if this class has the
hypotheses of Theorem 27.1 (`FourLegCycles`: cut binaries and the Boolean step),
the gadget's compression carries a threaded tensor in a class
(`threadedInClass_of_frame`). With the weighted cube in the
polynomial closure of such gadgets at one block, this excludes the native
pump (`sortedNativePumpExclusion_of`).
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted

open Channel Cycles
open PlanarHom.Boolean (Cube)
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Rectangular
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.IsingProbes SymPlGH
open scoped ComplexConjugate Matrix

variable {e : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **(Lemma 29.5) at one gadget**: a nonzero threaded tensor in a palette
with values in the exact field, with the threading identities for the compression `Gl`,
lies in a class with the Cycles hypotheses as soon as the frame inputs
are given and every class of the palette built on a frame of its
tied-free binaries has the Cycles hypotheses. -/
theorem threadedInClass_of_frame (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones)
    (chart : ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y)
    (hcycles : ∀ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K)
      (hframe : frame.matrices = frameZero F pal),
      FourLegCycles (PlaneClass.ofFrame F pal hS hpal frame hframe))
    {T : Cycles.Tensor e} (hT : T ∈ pal 4) (hnz : ∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0)
    {Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ} {w : Fin e → ℝ} {c : ℂ}
    (hw : ∀ i, w i ≠ 0) (hc : c ≠ 0)
    (hI : Thread.CrossIdentity w (fun x t y b => T [x, t, y, b]) c Gl ∨
      Thread.ParIdentity w (fun x t t' y => T [x, t, t', y]) c Gl) :
    ThreadedInClass Gl := by
  obtain ⟨m, grp, frame, -, hframe⟩ := exists_frame_frameZero F pal half chart
  exact ⟨w, c, T, m, grp, PlaneClass.ofFrame F pal hS hpal frame hframe, hw, hc, GenMem.atom hT, hnz,
    hcycles m grp frame hframe, hI⟩

/-- **The uniform half point from the bit edge** of the palette: the
compressed bit edge `a² W(ρ)` with exact values and `0 < ρ < 1` is a
strict Ising point of the tied-free frame up to the scalar `a²`. -/
theorem half_of_bitEdge (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) {a : ℕ}
    {ρ : Fin e → ℝ} (hD : Pump.bitEdgeAtom a ρ ∈ pal 2) (ha : a ≠ 0)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1) (T : CubeMatrix e F.K)
    (hT : ∀ x y, F.complexEmbedding (T x y) = Pump.bitEdgeAtom a ρ [x, y]) :
    uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones := by
  have hmem : T ∈ frameZero F pal := mem_frameZero_of_genPal (GenPal.atom hD) fun x y => (hT x y).symm
  have ha' : ((a : F.K) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha)
  refine uniformHalf_mem_frameZero F pal (((a : F.K) ^ 2)⁻¹ • T) (frameZero_smul hmem _) ρ hρ
    fun x y => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hT, map_inv₀, map_pow, map_natCast]
  simp only [Pump.bitEdgeAtom, List.getD_cons_zero, List.getD_cons_succ]
  have ha'' : ((a : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha)
  rw [← mul_assoc, inv_mul_cancel₀ ha'', one_mul]
  simp [frameTable, PlanarHom.Boolean.tensor, PlanarHom.Boolean.W]

end SymPlGH.Hardness.Sorted
