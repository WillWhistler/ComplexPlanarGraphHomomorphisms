module

public import SymPlGH.Even.Support.TableLetters
public import SymPlGH.Problem.Native.NativeInverseBankVacuum
public import SymPlGH.Problem.NativeFine.NativeFineDiagram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The genuine dual of a bank current is a bank current

Section 14 (the genuine dual `M^∨ := M^* = {X^* : X ∈ M}` of a current `M` is a saturated current, the
inverse current of `M`, and the bank is closed under `M ↦ M^∨`), used in Theorem 42.2 (the
inclusions hold also on duals).

The genuine dual cut of the current of a label reads the reversed conjugate of its chart. Reversing the two sites
exchanges the two channel indices, so the dual chart is the physical chart of the conjugate transposed atoms; by
`carriedAtomProbeChart_inverseEntry` these are the atoms of the inverse representative `Vᴴ`, in permuted order. The
current of `Vᴴ` is a based current (`exists_nativeBasedCurrentInverse`), so its label is a label of the bank whose
selected chart has the same range. Hence the range of the dual chart lies in the range of the chart of the inverse
label, and the comparison of the two charts is a native isometry (`labelDual_dominated`): its read is the product
of the two native range projections.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix NativeObject MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

local notation "Atom" => Fin C₀.split.blockCount
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

omit [Nonempty I] in
/-- Reversing the two sites of a channel colouring exchanges the two channel indices. -/
theorem channelPin_rev (z : Fin 2 → Fin l ⊕ Fin r) (q : I × I) : K (z ∘ Fin.rev) q = K z q.swap := by
  obtain ⟨i, j⟩ := q
  have swap : ∀ a b : I, physicalChannelNumbering colour (a, b) ∘ Fin.rev = physicalChannelNumbering colour (b, a) := by
    intro a b
    funext k
    fin_cases k <;> rfl
  have twice : ∀ w : Fin 2 → Fin l ⊕ Fin r, (w ∘ Fin.rev) ∘ Fin.rev = w := fun w => by
    funext k
    simp
  have key : z ∘ Fin.rev = physicalChannelNumbering colour (i, j) ↔ z = physicalChannelNumbering colour (j, i) := by
    constructor
    · intro h
      rw [← swap, ← h, twice]
    · intro h
      rw [h, swap]
  simp only [physicalPinChart, Matrix.of_apply, key, Prod.swap_prod_mk]

omit [Nonempty I] in
/-- The channel pin is real. -/
theorem star_channelPin (z : Fin 2 → Fin l ⊕ Fin r) (p : I × I) : star (K z p) = K z p := by
  simp only [physicalPinChart, Matrix.of_apply]
  split_ifs <;> simp

omit [Nonempty I] in
/-- **The reversed conjugate of a channel chart** is the channel chart of the conjugate transposed coordinates. -/
theorem reverseDual_channelChart (J : Matrix (I × I) Atom ℂ) :
    reverseDualProbeChart (K * J) = K * Matrix.of (fun (p : I × I) (b : Atom) => star (J p.swap b)) := by
  ext z a
  simp only [reverseDualProbeChart, Matrix.of_apply, Matrix.mul_apply, star_sum, star_mul', star_channelPin,
    channelPin_rev]
  exact Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun p => rfl

/-- **The genuine dual of a bank current is dominated by the current of a label of the bank** (Section 14): the
inverse current. -/
theorem labelDual_dominated (x : B.Label) :
    ∃ y : B.Label, Dominated (ofCut (B.labelPacketCut x).dual) (fun _ : Unit => shoreLetter D B y) := by
  classical
  let M := x.selected
  have line : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := C₀.carriedCurrent_atomPermutation_of_channel B.control B.finiteHost B.root line M
  obtain ⟨V, hV⟩ := C₀.exists_nativeBasedCurrentInverse B.control B.finiteHost M p atoms
  let y := ActualCurrentBank.label V
  refine ⟨y, ?_⟩
  set JM := C₀.carriedAtomProbeChart M.representative B.root with hJM
  set Jy := C₀.carriedAtomProbeChart (ActualCurrentBank.selected y).representative B.root with hJy
  set v : Matrix (I × I) Atom ℂ := Matrix.of (fun (q : I × I) (b : Atom) => star (JM q.swap b)) with hv
  -- the dual chart and the chart of the inverse label
  have dualChart : (B.labelPacketCut x).dual.chart = K * v := by
    change reverseDualProbeChart (B.labelPacketCut x).chart = _
    rw [B.labelPacketCut_chart]
    exact reverseDual_channelChart (J := JM)
  have labelChart : (B.labelPacketCut y).chart = K * Jy := B.labelPacketCut_chart y
  -- every column of `v` is a column of the chart of `Vᴴ`, hence in the range of `Jy`
  have column : ∀ b : Atom, ∃ w : Atom → ℂ, ∀ q, v q b = (Jy *ᵥ w) q := by
    intro b
    have mem : (fun q => v q b) ∈ V.occupiedRange := by
      refine ⟨Pi.single (p b) 1, ?_⟩
      funext q
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, hV]
      obtain ⟨i, j⟩ := q
      exact C₀.carriedAtomProbeChart_inverseEntry B.root M.representative M.iso p atoms i j b
    have range : V.occupiedRange = (ActualCurrentBank.selected y).occupiedRange :=
      (ActualCurrentBank.selected_range y).symm
    rw [range] at mem
    obtain ⟨w, hw⟩ := mem
    exact ⟨w, fun q => (congrFun hw q).symm⟩
  choose w hw using column
  have factor : v = Jy * Matrix.of (fun (c : Atom) (b : Atom) => w b c) := by
    ext q b
    rw [hw b q]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply]
  have jyIso : Jyᴴ * Jy = 1 := C₀.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected y).iso
    (ActualCurrentBank.selected y).coiso B.root
  have kIso : Kᴴ * K = 1 := physicalPinChart_isometry _
  have rangeIncl : (B.labelPacketCut y).chart * (B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart =
      (B.labelPacketCut x).dual.chart := by
    rw [labelChart, dualChart, factor]
    calc K * Jy * (K * Jy)ᴴ * (K * (Jy * Matrix.of (fun (c : Atom) (b : Atom) => w b c)))
        = K * Jy * (Jyᴴ * (Kᴴ * K) * Jy) * Matrix.of (fun (c : Atom) (b : Atom) => w b c) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = K * (Jy * Matrix.of (fun (c : Atom) (b : Atom) => w b c)) := by
          rw [kIso, Matrix.mul_one, jyIso, Matrix.mul_one, Matrix.mul_assoc]
  refine Dominated.of_isometry () ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart) ?_ ?_
  · refine mem_hom_iff.2 ?_
    change (B.labelPacketCut y).chart * ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart) *
        (B.labelPacketCut x).dual.chartᴴ ∈
      nativeSpan D.residuePalette (neutralChannelWord side ∘ Fin.rev) (neutralChannelWord side)
        (fun j => -(0 : Fin 2 → D.residuePalette.PortCurrent) j.rev) 0
    have hd : (B.labelPacketCut x).dual.chart * (B.labelPacketCut x).dual.chartᴴ ∈
        nativeSpan D.residuePalette (neutralChannelWord side ∘ Fin.rev) (neutralChannelWord side ∘ Fin.rev)
          (fun j => -(0 : Fin 2 → D.residuePalette.PortCurrent) j.rev)
          (fun j => -(0 : Fin 2 → D.residuePalette.PortCurrent) j.rev) := (ofCut (B.labelPacketCut x).dual).proj
    have hy : (B.labelPacketCut y).chart * (B.labelPacketCut y).chartᴴ ∈
        nativeSpan D.residuePalette (neutralChannelWord side ∘ Fin.rev) (neutralChannelWord side)
          (fun j => -(0 : Fin 2 → D.residuePalette.PortCurrent) j.rev) 0 := by
      refine mem_nativeSpan_transfer (shoreLetter D B y).proj rfl ?_ rfl ?_ rfl
      · show neutralChannelWord side = neutralChannelWord side ∘ Fin.rev
        rw [neutralChannelWord_constant]
        rfl
      · show (0 : Fin 2 → D.residuePalette.PortCurrent) = _
        funext j
        simp
    have e : (B.labelPacketCut y).chart * ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart) *
        (B.labelPacketCut x).dual.chartᴴ = (B.labelPacketCut y).chart * (B.labelPacketCut y).chartᴴ *
          ((B.labelPacketCut x).dual.chart * (B.labelPacketCut x).dual.chartᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    exact nativeSpan_series hd hy
  · have h : ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart)ᴴ *
        ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart) = (1 : Matrix Atom Atom ℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (B.labelPacketCut x).dual.chartᴴ * (B.labelPacketCut y).chart *
            ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart)
          = (B.labelPacketCut x).dual.chartᴴ * ((B.labelPacketCut y).chart * (B.labelPacketCut y).chartᴴ *
              (B.labelPacketCut x).dual.chart) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [rangeIncl]; exact (B.labelPacketCut x).dual.isometry
    exact h

end SymPlGH.Even.Support
