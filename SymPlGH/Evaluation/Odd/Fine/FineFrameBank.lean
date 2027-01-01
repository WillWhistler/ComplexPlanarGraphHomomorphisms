module

public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank
public import SymPlGH.Evaluation.Odd.Fine.FineBankTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bank of frame matrices of the fine strand (Lemma 15.16)

Lemma 15.16 (the maximal codes pass every fine word) and Lemmas 13.19 and 13.25.

At the fine palette of a support pair:

* each maximal code is placed on its channel word at the atom chart `(J ⊗ J) B` (`codePl`), each
  strand on its site at its chart (`strandPl`); a line letter is placed as its code (`linePl`);
* the identity of the empty word is a member: the uniform state of a strand pair and its adjoint compose
  to a nonzero natural multiple of it (`emptyWire`);
* the passage of a code through a strand is a member (the compression of the mixed cable,
  `pass_mem`), and the passage of a code through a code is the compression of the successive passage
  through the pair of the second code by its atom chart (`cross_mem`).

These give the bank of frame matrices of the strands and the lines (`lineFrameBank`), its opened bank by
compression, and its transport along the merges to the opened bank of the fine strand on the strands and
the copies (`fineOpenedBank`). The rays of the bank at the charts of the frame beside the words are finite
because the boundary gadgets of the palette have finitely many rays on every word (`raysFinite`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Kronecker

/-- Appending two zero port currents gives the zero current. -/
theorem zeroAppend_currents {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- A map of the current code bank at zero currents stays in the bank after appending zero
    currents. -/
theorem bank_appendZero {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {a b c e : ℕ}
    {I J : Type} [Fintype I] [Fintype J] {u : Fin (a + b) → Bool} {v : Fin (c + e) → Bool}
    {A : Matrix (Fin (a + b) → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin (c + e) → Fin l ⊕ Fin r) J ℂ}
    {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v 0 0 A B) :
    M ∈ R.currentCodeMapBank u v (Fin.append (0 : Fin a → R.PortCurrent) 0)
      (Fin.append (0 : Fin c → R.PortCurrent) (0 : Fin e → R.PortCurrent)) A B := by
  rwa [zeroAppend_currents a b, zeroAppend_currents c e]

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- The fine palette is closed under adjoints. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.adjoint_closed (X : SupportFinePalette H S T) :
    X.palette.AdjointClosed := fun hm =>
  X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep hm

namespace FineCodeData

variable (d : FineCodeData X CR CL)

local notation "K[" b "]" => orderedProductChart (d.F.chart b) (d.F.chart b)
local notation "Hc[" b "]" => orderedProductChart (d.F.chart b) (d.F.chart b) * d.B b
local notation "nw[" b "]" => neutralChannelWord (d.F.shore b)
local notation "site[" b "]" => (fun _ : Fin 1 => d.F.shore b)

/-- The pair charts of the fine strand are isometries. -/
theorem pairChart_iso (b : Bool) : (K[b])ᴴ * K[b] = 1 :=
  orderedProductChart_isometry _ _ (d.F.isometry b) (d.F.isometry b)

/-- The code charts of the fine strand are isometries. -/
theorem codeChart_iso (b : Bool) : (Hc[b])ᴴ * Hc[b] = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (d.B b)ᴴ, ← Matrix.mul_assoc (K[b])ᴴ, d.pairChart_iso b,
    Matrix.one_mul, d.B_isometry b]

/-- The atom chart enters the pair chart. -/
theorem code_enter (b : Bool) :
    d.B b ∈ X.palette.currentCodeMapBank nw[b] nw[b] 0 0 Hc[b] K[b] := by
  have h := (X.palette.currentCodeMapBank_rechart (u := nw[b]) (v := nw[b]) (p := 0) (q := 0) K[b] K[b]
    (d.B b) (1 : Matrix _ _ ℂ) (d.B b)).mpr (by rw [Matrix.one_mul, d.B_projection b]; exact d.code b)
  rwa [Matrix.mul_one] at h

/-- The pair chart leaves to the atom chart. -/
theorem code_exit (b : Bool) :
    (d.B b)ᴴ ∈ X.palette.currentCodeMapBank nw[b] nw[b] 0 0 K[b] Hc[b] := by
  have h := (X.palette.currentCodeMapBank_rechart (u := nw[b]) (v := nw[b]) (p := 0) (q := 0) K[b] K[b]
    (1 : Matrix _ _ ℂ) (d.B b) (d.B b)ᴴ).mpr
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one, d.B_projection b]; exact d.code b)
  rwa [Matrix.mul_one] at h

/-- The identity of a code at its atom chart. -/
theorem code_wire (b : Bool) :
    (1 : Matrix (Fin (d.s b)) (Fin (d.s b)) ℂ) ∈ X.palette.currentCodeMapBank nw[b] nw[b] 0 0 Hc[b] Hc[b] :=
  (X.palette.currentCodeMapBank_rechart K[b] K[b] (d.B b) (d.B b) 1).mpr
    (by rw [Matrix.mul_one, d.B_projection b]; exact d.code b)

/-- **A maximal code placed on its channel word** at its atom chart. -/
def codePl (b : Bool) : PortPlacement X.palette (d.codeFamily.X b) where
  n := 2
  shore := nw[b]
  current := 0
  chart := Hc[b]
  typed := typed_of_wire (d.code_wire b)
  iso := d.codeChart_iso b
  wire := d.code_wire b

/-- **A strand placed on its site** at its chart. -/
def strandPl (b : Bool) : PortPlacement X.palette (FineProbeLabel S T b) where
  n := 1
  shore := site[b]
  current := 0
  chart := d.F.chart b
  typed := typed_of_wire (d.F.wire b)
  iso := d.F.isometry b
  wire := d.F.wire b

/-- The strands at their sites and the lines placed as their codes. -/
def linePl : ∀ l : Bool ⊕ Bool, PortPlacement X.palette (d.lineTy l)
  | .inl b => d.strandPl b
  | .inr b => d.codePl b

include d in
/-- **The identity of the empty word is a member**: the uniform state of a strand pair and its
adjoint compose to the number of labels of the pair. -/
theorem emptyWire : (1 : Matrix Unit Unit ℂ) ∈ X.palette.currentCodeMapBank
    (shores (.empty : Word (Letter X.palette))) (shores (.empty : Word (Letter X.palette)))
    (currents (.empty : Word (Letter X.palette))) (currents (.empty : Word (Letter X.palette)))
    (emptyChart q) (emptyChart q) := by
  have := d.nonempty false
  let v : Matrix (FineProbeLabel S T false × FineProbeLabel S T false) Unit ℂ := Matrix.of fun _ _ => 1
  have hv : v ∈ _ := d.uniformState false
  have hw := X.palette.currentCodeMapBank_series (by convert d.pairChart_iso false) hv
    (X.adjoint_closed hv)
  have e : vᴴ * v = ((Fintype.card (FineProbeLabel S T false × FineProbeLabel S T false) : ℕ) : ℂ) •
      (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [v, Matrix.mul_apply]
  rw [e] at hw
  have h1 := bank_of_natCast_smul Fintype.card_ne_zero hw
  have h2 := X.palette.currentCodeMapBank_recastCuts h1 rfl rfl
    (u' := shores (.empty : Word (Letter X.palette))) (v' := shores (.empty : Word (Letter X.palette)))
    (p' := currents (.empty : Word (Letter X.palette))) (q' := currents (.empty : Word (Letter X.palette)))
    (A' := emptyChart q) (B' := emptyChart q)
    (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0)
    (Equiv.refl Unit) (Equiv.refl Unit) rfl rfl
  simpa using h2

/-- **The passage of a code through a strand is a member** (Lemma 15.16, the compression of the
mixed cable). -/
theorem pass_mem (c p : Bool) :
    d.pass c p ∈ X.palette.currentCodeMapBank (Fin.append nw[c] site[p]) (Fin.append site[p] nw[c]) 0 0
      (orderedProductChart Hc[c] (d.F.chart p)) (orderedProductChart (d.F.chart p) Hc[c]) := by
  have := d.nonempty
  obtain ⟨_, hC, _⟩ := d.F.paid_fineMixedCodePassage p c (d.D c) (d.root c) (d.one c)
    (fun a => d.sizes c a (d.root c)) (d.code c) X.mirror X.conj X.keep X.edge X.left X.right
    (d.finite_word c)
  exact hC

/-- **The passage of a code through a code is a member** (Lemma 15.16): the successive passage
through the pair of the second code, entered and left at its atom chart. -/
theorem cross_mem (s t : Bool) :
    d.cross s t ∈ X.palette.currentCodeMapBank (Fin.append nw[s] nw[t]) (Fin.append nw[t] nw[s])
      (Fin.append (0 : Fin 2 → X.palette.PortCurrent) 0) (Fin.append (0 : Fin 2 → X.palette.PortCurrent) 0)
      (orderedProductChart Hc[s] Hc[t]) (orderedProductChart Hc[t] Hc[s]) := by
  have pst := bank_appendZero (a := 2) (b := 1) (c := 1) (e := 2) (d.pass_mem s t)
  have hN := X.palette.currentCodeMapBank_successiveCarrierPassage (d.codeChart_iso s) (d.F.isometry t)
    (d.F.isometry t) pst pst (d.F.wire t) (d.F.wire t)
  rw [zeroAppend_currents 1 1] at hN
  have first := X.palette.currentCodeMapBank_parallel (d.code_wire s) (d.code_enter t)
  have mid := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.codeChart_iso s) (d.pairChart_iso t)) first hN
  have last := X.palette.currentCodeMapBank_parallel (d.code_exit t) (d.code_wire s)
  have h := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.pairChart_iso t) (d.codeChart_iso s)) mid last
  have e : d.cross s t = ((d.B t)ᴴ ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) *
      (successiveCarrierPassage (d.pass s t) (d.pass s t) *
        ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ d.B t)) := by
    rw [cross, Frames.restrictProbePassage_eq_mul, Matrix.mul_assoc]
  rw [e]
  convert h using 2

/-- **The passages of the codes through the strands and the lines are members** at their ports. -/
theorem line_slot_passes : ∀ (l : Bool ⊕ Bool) (s : Bool),
    (d.lineCar l).pass s ∈ X.palette.ScaledMem (Fin.append (d.codePl s).shore (d.linePl l).shore)
      (Fin.append (d.linePl l).shore (d.codePl s).shore) (Fin.append (d.codePl s).current (d.linePl l).current)
      (Fin.append (d.linePl l).current (d.codePl s).current)
      (orderedProductChart (d.codePl s).chart (d.linePl l).chart)
      (orderedProductChart (d.linePl l).chart (d.codePl s).chart)
  | .inl b, s => ResiduePalette.scaledMem_of_mem
      (bank_appendZero (a := 2) (b := 1) (c := 1) (e := 2) (d.pass_mem s b))
  | .inr t, s => ResiduePalette.scaledMem_of_mem (d.cross_mem s t)

/-- The palette data of the fine codes, strands and lines. -/
def lineData : PaletteFrameData X.palette d.codeFamily d.lineTy :=
  PaletteFrameData.ofPlacements d.codePl d.linePl d.emptyWire

/-- The line data of the fine strand passes its slots. -/
theorem lineData_slotPasses : d.lineData.SlotPasses d.lineCar :=
  PaletteFrameData.slotPasses_ofPlacements _ _ _ d.line_slot_passes

variable {n : ℕ} (sort : Fin (n + 2) → Bool)

/-- **The bank of frame matrices of the strands and the lines** at the fine palette. -/
def lineFrameBank (fin : d.lineData.RaysFinite sort) : FrameBank (sort := sort) (Y := d.lineTy) d.lineCar :=
  d.lineData.frameBank sort X.adjoint_closed d.lineData_slotPasses fin

variable {sort} {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ}
  {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The opened bank of the fine strand** on the strands and the copies (Lemma 15.16): the
compression of the bank of frame matrices of the strands and the lines, transported along the merges. -/
def fineOpenedBank : OpenedBank R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) :=
  d.bankOfLineBank R hV hp pass full (FrameBank.compress R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
    (d.lineFrameBank sort (d.lineData.raysFinite sort X.finite)))

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
