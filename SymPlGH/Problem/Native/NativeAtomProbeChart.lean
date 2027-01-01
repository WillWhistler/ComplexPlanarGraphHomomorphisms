module

public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Problem.Native.NativeCodeKrausAtoms
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe

/-!
# The common atom probe has its native supported identity

Equal physical ranks give one common normalization of all atom
columns. Their orthogonal projection is the native code
projection, so the probe identity uses the original placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom
local notation "D" => C.split
local notation "pins" => physicalChannelNumbering colour
local notation "host" => MarkedRectangularOperator.neutralChannelWord side

/-- Read the unnormalized atoms in physical row-column order. -/
def codeAtomMatrix : Matrix (I×I) Atom ℂ := Matrix.of fun p a => P₀ a p.1 p.2

/-- The common positive Hilbert-Schmidt length of the atoms. -/
def codeAtomLength (anchor : Atom) : ℂ := (Real.sqrt ((D).size anchor : ℝ) : ℂ)

/-- The orthonormal chart on the actual supported probe. -/
def codeAtomProbeChart (anchor : Atom) : Matrix (I×I) Atom ℂ :=
  (C.codeAtomLength anchor)⁻¹ • C.codeAtomMatrix

/-- Each numbered column is its original atom divided by the
same positive Hilbert-Schmidt length. -/
theorem codeAtomProbeChart_scaled (anchor a : Atom) :
    entries (P₀ a) = C.codeAtomLength anchor • (C.codeAtomProbeChart anchor).col a :=
  C.split.uniformAtomChart_scaled anchor a

/-- The common atoms have orthonormal normalized columns. -/
theorem codeAtomProbeChart_isometry (anchor : Atom) :
    (C.codeAtomProbeChart anchor)ᴴ * C.codeAtomProbeChart anchor = 1 :=
  C.split.uniformAtomChart_isometry anchor C.oneMultiplicity (fun a => C.uniformSize a anchor)

/-- The occupied chart has exactly the native common projection
on the physical matrix host. -/
theorem codeAtomProbeChart_projection (anchor : Atom) :
    C.codeAtomProbeChart anchor * (C.codeAtomProbeChart anchor)ᴴ = (D).commutantChannel :=
  C.split.uniformAtomChart_projection anchor C.oneMultiplicity (fun a => C.uniformSize a anchor)

/-- Include the normalized atom chart in the complete typed cut. -/
def physicalCodeAtomProbeChart (anchor : Atom) : Matrix (Fin 2 → Fin l ⊕ Fin r) Atom ℂ :=
  physicalPinChart pins * C.codeAtomProbeChart anchor

/-- The original typed probe still has an isometric placement. -/
theorem physicalCodeAtomProbeChart_isometry (anchor : Atom) :
    (C.physicalCodeAtomProbeChart anchor)ᴴ * C.physicalCodeAtomProbeChart anchor = 1 := by
  let K := physicalPinChart pins
  let B := C.codeAtomProbeChart anchor
  change (K*B)ᴴ*(K*B) = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Bᴴ*(Kᴴ*K)*B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [physicalPinChart_isometry pins,Matrix.mul_one,C.codeAtomProbeChart_isometry anchor]

/-- Hermiticity of the original projections makes the normalized
code chart self-dual on the actual physical pair. -/
theorem physicalCodeAtomProbeChart_selfDual (anchor : Atom) :
    reverseDualProbeChart (C.physicalCodeAtomProbeChart anchor) = C.physicalCodeAtomProbeChart anchor := by
  let J := C.physicalCodeAtomProbeChart anchor
  let B := C.codeAtomProbeChart anchor
  let α := C.codeAtomLength anchor
  have selected (i : I×I) (a : Atom) : J (pins i) a = B i a := by
    change (physicalPinChart pins * B) (pins i) a = _
    simp [Matrix.mul_apply,physicalPinChart,(pins).injective.eq_iff,ite_mul]
  have reversedPins (i j : I) : pins (i,j) ∘ Fin.rev = pins (j,i) := by
    funext k
    fin_cases k <;> rfl
  have zero (p : Fin 2 → Fin l ⊕ Fin r) (a : Atom) (outside : p ∉ Set.range pins) : J p a = 0 := by
    change (physicalPinChart pins * B) p a = 0
    simp only [Matrix.mul_apply,physicalPinChart,Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (fun h => outside ⟨i,h.symm⟩),zero_mul]
  ext p a
  change star (J (p ∘ Fin.rev) a) = J p a
  by_cases inside : p ∈ Set.range pins
  · obtain ⟨⟨i,j⟩,rfl⟩ := inside
    rw [reversedPins,selected,selected]
    have real : star α = α := Complex.conj_ofReal _
    have entry := congrFun (congrFun ((D).codeAtom_hermitian a) i) j
    change star (α⁻¹ * P₀ a j i) = α⁻¹ * P₀ a i j
    rw [star_mul,star_inv₀,real,show star (P₀ a j i) = P₀ a i j from entry,mul_comm]
  · have other : p ∘ Fin.rev ∉ Set.range pins := by
      rintro ⟨⟨i,j⟩,h⟩
      apply inside
      refine ⟨(j,i),?_⟩
      have same := congrArg (· ∘ Fin.rev) h
      rw [reversedPins] at same
      have reset : (p ∘ Fin.rev) ∘ Fin.rev = p := by
        funext k
        simp only [Function.comp_apply,Fin.rev_rev]
      exact same.trans reset
    rw [zero _ _ inside,zero _ _ other,star_zero]

/-- The full physical probe identity is the original exact
placement of the common code projection. -/
theorem exists_nativeCodeAtomProbeIdentity
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) (anchor : Atom) :
    let J := C.physicalCodeAtomProbeChart anchor
    ∃ (G : MarkedRectangularOperator R host host 0 0) (s : P.field.K),
      s ≠ 0 ∧ G.table.map embed = embed s • (J*Jᴴ) := by
  obtain ⟨G,s,live,h⟩ := C.codePlacement
  have read := nativeChannelTable_support colour embed complete G (D).commutantChannel s h
  refine ⟨G,s,live,?_⟩
  rw [← C.codeAtomProbeChart_projection anchor] at read
  simpa only [physicalCodeAtomProbeChart,Matrix.conjTranspose_mul,Matrix.mul_assoc] using read

end SymPlGH.TwoSorted.NativeUniformCodeModel
