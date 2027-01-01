module

public import SymPlGH.Paper.Section15StepsLiftsLocalNeutral
public import SymPlGH.Paper.Section15StepsLiftsPassesOnGen

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (10d): the local neutral relation at wires given as ranges of projections

Let `T₁`, `T₂` be wires of the fine palette with currents, `Q₁`, `Q₂` realisable projections on them and `c₁`, `c₂`
realisable passages of the fine classes on the ranges of `Q₁`, `Q₂` with transparent vectors in the ranges. For a
realisable nonzero map `f` between the ranges and a string of fine classes of one side and their duals, the object
`(c₂, c̄₁)` passes the bent vector of `f` up to a map of the part of grade zero (`local_passesVectorOn`): Lemma
15.31 at the wire `T₂ ⊗ T̄₁`, read on the ranges.

* `PassageOnRange.mate`, `mate_rangeCompressPass`: the mate of a passage on the range of `Q` is a passage on the range
  of `Qᵀ`, and compression by `J` and the mate interchange (the mate compressed by `J̄`).
* `rangeCompressPass_isPassage`: the compression of a passage on the range is a passage.
* `stringPass_pairPass`: the passage of a string through `T₂ ⊗ T̄₁`, letter by letter, is `(c₂ X, c̄₁ X)`.
* `transparent_pairPass`: the pair passes `t₂ ⊗ t̄₁` when `c₂` passes `t₂` and `c₁` passes `t₁`.
* `passesVectorOn_of_compPass`: passing a vector of the range, read back from the compression.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Ranges

variable {Tw U D : Type} [Fintype Tw] [DecidableEq Tw] [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]

end Ranges

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]

end Strings

section Pair

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]

end Pair

section Local

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
  {k₁ k₂ : ℕ} {w₁ : Fin k₁ → Bool} {w₂ : Fin k₂ → Bool}
  {p₁ : Fin k₁ → X.palette.PortCurrent} {p₂ : Fin k₂ → X.palette.PortCurrent}
  {H₁ : Matrix (Fin k₁ → Fin q ⊕ Fin q) T₁ ℂ} {H₂ : Matrix (Fin k₂ → Fin q ⊕ Fin q) T₂ ℂ}
  (iso₁ : H₁ᴴ * H₁ = 1) (iso₂ : H₂ᴴ * H₂ = 1)
  {Q₁ : Matrix T₁ T₁ ℂ} {Q₂ : Matrix T₂ T₂ ℂ}
  (hQ₁ : Q₁ ∈ X.palette.currentCodeMapBank w₁ w₁ p₁ p₁ H₁ H₁)
  (hQ₂ : Q₂ ∈ X.palette.currentCodeMapBank w₂ w₂ p₂ p₂ H₂ H₂)
  {c₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ}
  {c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ}
  (hc₁ : ∀ b, PassageOnRange Q₁ (c₁ b)) (hc₂ : ∀ b, PassageOnRange Q₂ (c₂ b))
  (hc₁r : ∀ b, c₁ b ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w₁)
    (Fin.append w₁ (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p₁) (Fin.append p₁ 0)
    (orderedProductChart (d.F.chart b) H₁) (orderedProductChart H₁ (d.F.chart b)))
  (hc₂r : ∀ b, c₂ b ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w₂)
    (Fin.append w₂ (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p₂) (Fin.append p₂ 0)
    (orderedProductChart (d.F.chart b) H₂) (orderedProductChart H₂ (d.F.chart b)))
  {s₁ : T₁ → ℂ} {s₂ : T₂ → ℂ} (hs₁ : Q₁ *ᵥ s₁ = s₁) (hs₂ : Q₂ *ᵥ s₂ = s₂) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
  (hs₁t : ∀ b, Transparent (c₁ b) s₁) (hs₂t : ∀ b, Transparent (c₂ b) s₂)
  {f : Matrix T₂ T₁ ℂ} (hf : f ∈ X.palette.currentCodeMapBank w₁ w₂ p₁ p₂ H₁ H₂) (hf0 : f ≠ 0)
  (hfQ : Q₂ * f * Q₁ = f)

end Local

section OnRange

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- The chart of a string with the list adjoined. -/
abbrev listedChartGen (T : List Bool) : WordChart LP (G × strType q T) :=
  (K.listChart sort).tensor (K.legString T)

theorem finePassOfOn_onRangeGen {T : List Bool} {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn K sort (shoreFineWires M d) pc T Q) (b : Bool) :
    PassageOnRange Q (finePassOfOnGen (K := K) W b) := by
  cases b
  · exact W.onRangeL
  · exact W.onRangeR

theorem finePassOfOn_seedGen {T : List Bool} {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn K sort (shoreFineWires M d) pc T Q) (b : Bool) :
    Transparent (finePassOfOnGen (K := K) W b) W.seed := by
  cases b
  · exact W.seed_transparentL
  · exact W.seed_transparentR

/-- **The passages of a wire that the fine classes pass on a range are realisable in the fine palette**, at the
lifted currents. -/
theorem finePassOfOn_memGen (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr) {T : List Bool}
    {Q : Matrix (G × strType q T) (G × strType q T) ℂ}
    (W : FinePassesOn K sort (shoreFineWires M d) pc T Q) (b : Bool) :
    finePassOfOnGen (K := K) W b ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (listedChartGen (K := K) (M := M) (sort := sort) T).side)
      (Fin.append (listedChartGen (K := K) (M := M) (sort := sort) T).side (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChartGen (K := K) (M := M) (sort := sort) T).current i)))
      (Fin.append (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChartGen (K := K) (M := M) (sort := sort) T).current i)) 0)
      (orderedProductChart (d.F.chart b) (listedChartGen (K := K) (M := M) (sort := sort) T).chart)
      (orderedProductChart (listedChartGen (K := K) (M := M) (sort := sort) T).chart (d.F.chart b)) := by
  have e1 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : WordChart LP Y), B.current = 0 →
      (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        (((listedChartGen (K := K) (M := M) (sort := sort) T).tensor B).current i)) =
      Fin.append (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChartGen (K := K) (M := M) (sort := sort) T).current i)) 0 := by
    intro Y _ _ B hB
    show (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
      (Fin.append (listedChartGen (K := K) (M := M) (sort := sort) T).current B.current i)) = _
    rw [hB, SymPlGH.Evaluation.Odd.Record.liftCurrent_append, SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun]
  have e2 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : WordChart LP Y), B.current = 0 →
      (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((B.tensor (listedChartGen (K := K) (M := M) (sort := sort) T)).current i)) =
      Fin.append 0 (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((listedChartGen (K := K) (M := M) (sort := sort) T).current i)) := by
    intro Y _ _ B hB
    show (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
      (Fin.append B.current (listedChartGen (K := K) (M := M) (sort := sort) T).current i)) = _
    rw [hB, SymPlGH.Evaluation.Odd.Record.liftCurrent_append, SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun]
  cases b
  · have h := lxfer.mem_lift W.realL
    rw [e1 (shoreFineWires M d).wordL rfl, e2 (shoreFineWires M d).wordL rfl] at h
    have h2 := M.X.palette.currentCodeMapBank_adjoint M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep h
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordL,
      WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h2
    exact h2
  · have h := lxfer.mem_lift W.realR
    rw [e1 (shoreFineWires M d).wordR rfl, e2 (shoreFineWires M d).wordR rfl] at h
    have h2 := M.X.palette.currentCodeMapBank_adjoint M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep h
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordR,
      WordChart.tensor_chart _ (shoreFineWires M d).wordR] at h2
    exact h2

/-- **The local neutral relation at wires that the fine classes pass on ranges** (10d): for realisable `f` between
the ranges, `f ≠ 0`, and a string of fine classes of one side and their duals, the object `(c₂ X, c̄₁ X)` passes the
bent vector of `f` up to a map of the part of grade zero. -/
theorem local_neutral_onRangeGen (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    {T₁ T₂ : List Bool} {Q₁ : Matrix (G × strType q T₁) (G × strType q T₁) ℂ}
    {Q₂ : Matrix (G × strType q T₂) (G × strType q T₂) ℂ}
    (W₁ : FinePassesOn K sort (shoreFineWires M d) pc T₁ Q₁)
    (W₂ : FinePassesOn K sort (shoreFineWires M d) pc T₂ Q₂)
    (f : Matrix (G × strType q T₂) (G × strType q T₁) ℂ) (hf : K.Realisable sort T₁ T₂ f)
    (hfQ : Q₂ * f * Q₁ = f) (hf0 : f ≠ 0) (b : Bool) (δ : List Bool) (Pz : GradeZeroString d (sideString b δ)) :
    ∃ V : Matrix (stringWire d (sideString b δ)) (stringWire d (sideString b δ)) ℂ,
      PassesVectorOn Pz.P (objectPassPair (stringPass d (finePassOfOnGen (K := K) W₂) (sideString b δ))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (finePassOfOnGen (K := K) W₁ b)) (sideString b δ)))
        (bentVec f) V := by
  have hQ₁ := lxfer.mem_lift W₁.Q_real
  have hQ₂ := lxfer.mem_lift W₂.Q_real
  have hfF := lxfer.mem_lift hf
  exact local_passesVectorOn d (listedChartGen (K := K) (M := M) (sort := sort) T₁).iso (listedChartGen (K := K) (M := M) (sort := sort) T₂).iso
    hQ₁ hQ₂ (finePassOfOn_onRangeGen (K := K) W₁) (finePassOfOn_onRangeGen (K := K) W₂) (finePassOfOn_memGen lxfer W₁) (finePassOfOn_memGen lxfer W₂)
    W₁.seed_mem W₂.seed_mem W₁.seed_ne W₂.seed_ne (finePassOfOn_seedGen (K := K) W₁) (finePassOfOn_seedGen (K := K) W₂) hfF hf0 hfQ b δ Pz

end OnRange

end SymPlGH.Paper.Section15Steps
