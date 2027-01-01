module

public import SymPlGH.Problem.Native.NativeUniformAtomAnchor
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedBinaryPower
public import SymPlGH.Problem.Marked.MarkedBoundaryUnitPadding
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Core.ProjectiveCoefficientExtension
public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Evaluation.Structural.FlatAtoms
public import SymPlGH.Paper.WireLabelsAbsoluteValues

/-!
# Flat atoms of a native uniform code model

A native uniform code model (`NativeUniformCodeModel`) carries the common least expectation `E` of
a neutral two-site cut of one shore, its split into blocks of multiplicity one and one size, and a
plane marked placement of `E` up to a nonzero scalar of the coefficient field. Its blocks are the
atoms of a code (`NativeUniformCodeModel.codeAtoms`), with the vacuum atom fixing the vector `1`.

This file proves that the two adjacent readings of `E`,
`Bm(x, y) = ∑_a P_a(x, x) P_a(y, y) / d` and `F(x, y) = ∑_a |P_a(x, y)|² / d`, have finitely many rays
of pointwise powers whenever the plane gadgets at the four-leg neutral contour have finitely many
rays (`NativeUniformCodeModel.codeAtoms_flatInput`). Every step stays plane:

* the placement of `E` is a four-port gadget; merging two adjacent ports into one vertex twice
  (after a rotation of the boundary for `F`) gives a two-port gadget reading `Bm` or `F` up to the
  scalar (`ResidueBoundaryGadget.exists_mergedBinary`);
* parallel copies of a two-port gadget, merged at both ends, give its pointwise powers
  (`ResidueBoundaryGadget.exists_tensor_power`);
* two isolated vertices bring a two-port gadget back to four ports
  (`ResidueBoundaryGadget.withBoundaryPadding`), so the finitely many rays at four legs bound the
  rays of the powers (`ResidueBoundaryGadget.finitePointwiseRays_of_binaryRead`).

Hence the atoms have diagonal entries `1 / s` and nonzero entries of absolute value `1 / s`, `s` the
number of atoms (`NativeUniformCodeModel.codeAtom_diag_eq`,
`NativeUniformCodeModel.codeAtom_norm_eq_of_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Evaluation.Structural Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

namespace ResidueBoundaryGadget

private theorem append_const {a b : ℕ} (side : Bool) :
    (Fin.append (fun _ : Fin a => side) (fun _ : Fin b => side) : Fin (a+b) → Bool) = fun _ => side := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- A rotation of the boundary of a four-port gadget by one port. -/
theorem exists_rotatedQuarter {side : Bool} (T : ResidueBoundaryGadget R (fun _ : Fin 4 => side)) :
    ∃ ρ : ResidueBoundaryGadget R (fun _ : Fin 4 => side),
      ∀ p : Fin 4 → Colour, ρ.tensor p = T.tensor ![p 3, p 0, p 1, p 2] := by
  let T' : ResidueBoundaryGadget R (fun _ : Fin (1+3) => side) := T
  refine ⟨T'.rotateMarkedBoundary, fun p => ?_⟩
  rw [rotateMarkedBoundary_tensor]
  change T.tensor _ = T.tensor _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Merging adjacent ports.** Identifying the last two ports of a four-port gadget, and then
its first two ports, into one vertex each gives a plane two-port gadget. -/
theorem exists_mergedBinary {side : Bool} (T : ResidueBoundaryGadget R (fun _ : Fin 4 => side)) :
    ∃ g : ResidueBoundaryGadget R (fun _ : Fin 2 => side),
      ∀ q : Fin 2 → Colour, g.tensor q = T.tensor ![q 1, q 1, q 0, q 0] := by
  let T₀ : ResidueBoundaryGadget R (fun _ : Fin (2+(1+1)) => side) := T
  have w₁ : copyGatherWord (fun _ : Fin (2+(1+1)) => side) side = fun _ : Fin (2+1) => side :=
    append_const side
  let T₁ : ResidueBoundaryGadget R (fun _ : Fin (2+1) => side) :=
    w₁ ▸ T₀.gatherMarkedCopy side (fun _ => rfl)
  have t₁ : ∀ p, T₁.tensor p = T.tensor (copyGatherPins (b := 1) p) := by
    intro p
    rw [castMarkedWord_tensor, gatherMarkedCopy_tensor]
  let T₂ : ResidueBoundaryGadget R (fun _ : Fin (1+(1+1)) => side) :=
    T₁.rotateMarkedBoundary (a := 2) (b := 1)
  have t₂ : ∀ p, T₂.tensor p = T₁.tensor (p ∘ finAddFlip) := fun p =>
    rotateMarkedBoundary_tensor (a := 2) (b := 1) T₁ p
  have w₃ : copyGatherWord (fun _ : Fin (1+(1+1)) => side) side = fun _ : Fin 2 => side :=
    append_const side
  refine ⟨w₃ ▸ T₂.gatherMarkedCopy side (fun _ => rfl), fun q => ?_⟩
  rw [castMarkedWord_tensor, gatherMarkedCopy_tensor, t₂, t₁]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Powers of a two-port read have finitely many rays.** If a plane two-port gadget reads a
function `h` up to a nonzero scalar, and the plane gadgets at four legs of the same shore have
finitely many rays, then the pointwise powers of `h` lie on finitely many rays: the powers are
parallel copies merged at both ends, padded by two isolated vertices. -/
theorem finitePointwiseRays_of_binaryRead {side : Bool} {X : Type}
    (g : ResidueBoundaryGadget R (fun _ : Fin 2 => side))
    (finite : (rays R (fun _ : Fin 4 => side)).Finite)
    (z : Fin 2 → Colour) (fit : ∀ i, shoreSide (z i) = side)
    (embed : P.field.K →+* ℂ) (pins : X → Fin 2 → Colour) (h : X → ℂ) (c : ℂ) (live : c ≠ 0)
    (read : ∀ x, embed (g.tensor (pins x)) = c * h x) : FinitePointwiseRays h := by
  choose powers table using g.exists_tensor_power
  have w : (Fin.append (fun _ : Fin 2 => side) (fun _ : Fin 2 => side) : Fin (2+2) → Bool) =
      fun _ : Fin 4 => side := append_const side
  let padded (k : ℕ) : ResidueBoundaryGadget R (fun _ : Fin 4 => side) :=
    w ▸ (powers k).withBoundaryPadding (padding := fun _ : Fin 2 => side)
  let L : ((Fin 4 → Colour) → P.field.K) →ₗ[P.field.K] (X → P.field.K) :=
    LinearMap.funLeft P.field.K P.field.K (fun x => (Fin.append (pins x) z : Fin (2+2) → Colour))
  have readL (k : ℕ) : L (padded k).tensor = fun x => g.tensor (pins x) ^ (k+1) := by
    funext x
    change (padded k).tensor (Fin.append (pins x) z) = _
    rw [castMarkedWord_tensor, withBoundaryPadding_tensor _ _ _ fit, table]
  have finiteK := finite_linearRead_rays padded L finite
  let S := Set.range (fun k => L (padded k).tensor)
  let lift (ray : Submodule P.field.K (X → P.field.K)) : Submodule ℂ (X → ℂ) :=
    Submodule.span ℂ ((fun f : X → P.field.K => embed ∘ f) '' (ray : Set (X → P.field.K)))
  apply (finiteK.image lift).subset
  rintro _ ⟨k, rfl⟩
  refine ⟨projectiveRay P.field.K (L (padded k).tensor), ⟨_, ⟨k, rfl⟩, rfl⟩, ?_⟩
  change Submodule.span ℂ _ = _
  rw [span_coefficientMap_ray]
  have scaled : embed ∘ L (padded k).tensor = c ^ (k+1) • h ^ (k+1) := by
    funext x
    rw [readL]
    simp only [Function.comp_apply, map_pow, read, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_pow]
  rw [scaled, projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ live)]

end ResidueBoundaryGadget

namespace NativeUniformCodeModel

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

/-- The vacuum atom: the unique atom of the code fixing the vector `1`. -/
def codeVacuum : Fin C.split.blockCount :=
  Classical.choose C.existsUnique_uniformCodeAtom.exists

theorem codeVacuum_spec (a : Fin C.split.blockCount) :
    C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = C.codeVacuum then 1 else 0 :=
  Classical.choose_spec C.existsUnique_uniformCodeAtom.exists a

/-- **The atoms of the code** of a native uniform code model: the block projections of the split
of the common expectation, orthogonal projections of one rank summing to the identity, with the
vacuum atom fixing the vector `1`. -/
def codeAtoms : CodeAtoms I where
  A := Fin C.split.blockCount
  vac := C.codeVacuum
  P := C.split.codeAtom
  idem a := by rw [C.split.codeAtom_mul, ite_eq_left rfl]
  herm a := (C.split.codeAtom_hermitian a).eq
  orth h := by rw [C.split.codeAtom_mul, ite_eq_right h]
  total := C.split.codeAtom_sum
  d := C.split.size C.codeVacuum
  d_pos := C.split.size_pos _
  rank a := by
    rw [C.split.codeAtom_trace, C.oneMultiplicity, mul_one, C.uniformSize a C.codeVacuum]
  dim := by
    have t := congrArg Matrix.trace C.split.codeAtom_sum
    rw [Matrix.trace_sum, Matrix.trace_one] at t
    simp only [C.split.codeAtom_trace, C.oneMultiplicity, mul_one,
      fun a => C.uniformSize a C.codeVacuum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
    exact_mod_cast t
  unit := by
    have := C.codeVacuum_spec C.codeVacuum
    rw [ite_eq_left rfl] at this
    exact this

theorem codeAtoms_P : C.codeAtoms.P = C.split.codeAtom := rfl

theorem codeAtoms_d : C.codeAtoms.d = C.split.size C.codeVacuum := rfl

/-- The common commutant projection in the atoms:
`E_D((x, x'), (y, y')) = ∑_a P_a(x, x') P̄_a(y, y') / d`. -/
theorem commutantChannel_apply (p q : I × I) :
    C.split.commutantChannel p q =
      ∑ a, C.split.codeAtom a p.1 p.2 * star (C.split.codeAtom a q.1 q.2) /
        (C.split.size C.codeVacuum : ℂ) := by
  rw [← C.split.uniformAtomChart_projection C.codeVacuum C.oneMultiplicity
    (fun a => C.uniformSize a C.codeVacuum)]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, SplitExpectationModel.uniformAtomChart,
    Matrix.smul_apply, SplitExpectationModel.atomColumnMatrix, Matrix.of_apply, smul_eq_mul,
    star_mul', star_inv₀, SplitExpectationModel.atomColumnLength, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpos : (0 : ℝ) ≤ (C.split.size C.codeVacuum : ℝ) := Nat.cast_nonneg _
  have sq : ((Real.sqrt (C.split.size C.codeVacuum) : ℂ)) * (Real.sqrt (C.split.size C.codeVacuum))
      = (C.split.size C.codeVacuum : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos, Complex.ofReal_natCast]
  have ne : (Real.sqrt (C.split.size C.codeVacuum) : ℂ) ≠ 0 :=
    C.split.atomColumnLength_ne_zero C.codeVacuum
  rw [← sq]
  field_simp

/-- The diagonal entries of the common commutant projection do not vanish. -/
theorem commutantChannel_diag_ne_zero (i : I) :
    C.split.commutantChannel (i, i) (i, i) ≠ 0 := by
  rw [commutantChannel_apply]
  have hd : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  rw [← Finset.sum_div, div_ne_zero_iff]
  refine ⟨?_, hd⟩
  have terms : ∀ a, C.split.codeAtom a i i * star (C.split.codeAtom a i i) =
      ((Complex.normSq (C.split.codeAtom a i i) : ℝ) : ℂ) := fun a => by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [terms]
  rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  intro zero
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg _).mp zero
  have total := congrFun (congrFun C.split.codeAtom_sum i) i
  rw [Matrix.sum_apply, Matrix.one_apply_eq] at total
  have : ∑ a, C.split.codeAtom a i i = 0 :=
    Finset.sum_eq_zero fun a _ => Complex.normSq_eq_zero.mp (each a (Finset.mem_univ a))
  exact zero_ne_one (this.symm.trans total)

private theorem channelContour_eq :
    operatorContour (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side) = fun _ : Fin 4 => side := by
  funext i
  fin_cases i <;> rfl

/-- **The adjacent readings of the native code are flat**: if the plane gadgets at the four-leg
neutral contour of the shore have finitely many rays, the pointwise powers of `Bm` and `F` lie on
finitely many rays. -/
theorem codeAtoms_flatInput
    (finite : (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite) :
    C.codeAtoms.FlatInput := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have entry : ∀ p q : I × I,
      embed (G.gadget.tensor ![colour q.2, colour q.1, colour p.1, colour p.2]) =
        embed s * C.split.commutantChannel p q := by
    intro p q
    have h := congrFun (congrFun read p) q
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [← h]
    change embed (G.gadget.tensor _) = embed (G.gadget.tensor _)
    congr 2
    funext i
    fin_cases i <;> rfl
  let Γ : ResidueBoundaryGadget R (fun _ : Fin 4 => side) := channelContour_eq ▸ G.gadget
  have Γt : ∀ v, Γ.tensor v = G.gadget.tensor v := fun v =>
    ResidueBoundaryGadget.castMarkedWord_tensor channelContour_eq G.gadget v
  have finite' : (ResidueBoundaryGadget.rays R (fun _ : Fin 4 => side)).Finite := by
    rw [← channelContour_eq]
    exact finite
  have embedLive : embed s ≠ 0 := (map_ne_zero embed).mpr live
  have typed : ∀ i, shoreSide (colour i) = side := by
    intro i
    by_contra wrong
    have e := entry (i, i) (i, i)
    have zero : G.gadget.tensor ![colour i, colour i, colour i, colour i] = 0 := by
      unfold ResidueBoundaryGadget.tensor
      exact ite_eq_right fun all => wrong (all 0)
    rw [zero, map_zero] at e
    exact C.commutantChannel_diag_ne_zero i
      ((mul_eq_zero.mp e.symm).resolve_left embedLive)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have fit : ∀ j, shoreSide ((fun _ : Fin 2 => colour i₀) j) = side := fun _ => typed i₀
  have diag : ∀ a (y : I), star (C.split.codeAtom a y y) = C.split.codeAtom a y y := by
    intro a y
    have := congrFun (congrFun (C.split.codeAtom_hermitian a).eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  constructor
  · obtain ⟨g, hg⟩ := ResidueBoundaryGadget.exists_mergedBinary Γ
    refine ResidueBoundaryGadget.finitePointwiseRays_of_binaryRead g finite' _ fit embed
      (fun p => ![colour p.1, colour p.2]) _ (embed s) embedLive (fun p => ?_)
    rw [hg, Γt]
    have e := entry (p.1, p.1) (p.2, p.2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e ⊢
    rw [e, commutantChannel_apply]
    simp only [CodeAtoms.bm, codeAtoms, diag]
    rfl
  · obtain ⟨ρ, hρ⟩ := ResidueBoundaryGadget.exists_rotatedQuarter Γ
    obtain ⟨g, hg⟩ := ResidueBoundaryGadget.exists_mergedBinary ρ
    refine ResidueBoundaryGadget.finitePointwiseRays_of_binaryRead g finite' _ fit embed
      (fun p => ![colour p.2, colour p.1]) _ (embed s) embedLive (fun p => ?_)
    rw [hg, hρ, Γt]
    have e := entry p p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e ⊢
    convert e using 2
    · congr 1
    · rw [commutantChannel_apply]
      simp only [CodeAtoms.fm, codeAtoms]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj]

/-- **Flat diagonal of the native atoms**: under finite type at the four-leg neutral contour, every
atom has diagonal entries `1 / s`, `s` the number of atoms. -/
theorem codeAtom_diag_eq
    (finite : (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite)
    (a : Fin C.split.blockCount) (x : I) :
    C.split.codeAtom a x x = 1 / (C.split.blockCount : ℂ) := by
  have h := C.codeAtoms.diag_eq (C.codeAtoms_flatInput finite) a x
  refine h.trans ?_
  have card : C.codeAtoms.s = C.split.blockCount := Fintype.card_fin C.split.blockCount
  rw [card]

/-- **Absolute values of the native atoms**: under finite type at the four-leg neutral contour,
every nonzero entry of every atom has absolute value `1 / s`, `s` the number of atoms. -/
theorem codeAtom_norm_eq_of_ne_zero
    (finite : (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite)
    (a : Fin C.split.blockCount) {x y : I} (live : C.split.codeAtom a x y ≠ 0) :
    ‖C.split.codeAtom a x y‖ = 1 / (C.split.blockCount : ℝ) := by
  have h := C.codeAtoms.norm_eq_of_ne_zero (C.codeAtoms_flatInput finite) a (x := x) (y := y) live
  refine h.trans ?_
  have card : C.codeAtoms.s = C.split.blockCount := Fintype.card_fin C.split.blockCount
  rw [card]

end NativeUniformCodeModel

end SymPlGH.TwoSorted
