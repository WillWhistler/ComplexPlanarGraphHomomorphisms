module

public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete

/-!
# Section 15.11, Lemma 15.38 (7g), the duals: products of strings and of their duals are wires that the fine classes
pass as Lemma 15.31 requires

A wire that the fine classes of the side `b` pass as Lemma 15.31 requires (`SideWire d b`) is a wire `𝒯` of the fine
palette, with a realisable identity, and a realisable passage `c` of the fine wire of the side through `𝒯` that is
unitary, natural for the product and carries `𝟙` across (`IsPassage`), with a nonzero transparent vector. Its mate
`c̄` is realisable and the pair passes the cup of `𝒯` (`SideWire.mate_mem`, `SideWire.mate_cup`).

* `SideWire.ofRange`: the range of a realisable projection `Q` of a wire, passed on the range by a realisable passage
  with a transparent vector in the range, compressed by an isometry `ι` with `ι ι^* = Q`;
* `SideWire.prodSide`: the product of two such wires, passed one after the other, with the tensor product of the vectors;
* `SideWire.dualSide`: the dual wire, passed by the mate, with the conjugate vector;
* `Corner.returningStringWire`, `Corner.StringWord.wire`, `Corner.duals`: **Lemma 15.38, the duals**: every string returning
  to the place `p`, and every product of such strings and of their duals, is such a wire for the fine classes of rows,
  with the product of the seeds and of their conjugates as its transparent vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {Sx Tx : Finset (Fin q)} {X : SupportFinePalette Hc Sx Tx}
  {CR : MaskedHadamardClassNumbering Hc Sx} {CL : MaskedHadamardClassNumbering Hcᵀ Tx} (d : FineCodeData X CR CL)

/-- **A wire that the fine classes of the side `b` pass as Lemma 15.31 requires**: a wire `𝒯` (a word with
currents, an isometric chart and a realisable identity), a realisable passage of the fine wire of the side through
`𝒯` that is unitary, natural for the product and carries `𝟙` across, and a nonzero transparent vector. -/
structure SideWire (b : Bool) where
  len : ℕ
  word : Fin len → Bool
  cur : Fin len → X.palette.PortCurrent
  Tw : Type
  [fin : Fintype Tw]
  [dec : DecidableEq Tw]
  chart : Matrix (Fin len → Fin q ⊕ Fin q) Tw ℂ
  iso : chartᴴ * chart = 1
  wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank word word cur cur chart chart
  pass : Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  passage : SymPlGH.Paper.StepsDualYB.IsPassage pass
  pass_mem : pass ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) word)
    (Fin.append word (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 cur) (Fin.append cur 0)
    (orderedProductChart (d.F.chart b) chart) (orderedProductChart chart (d.F.chart b))
  vec : Tw → ℂ
  vec_ne : vec ≠ 0
  vec_transparent : Transparent pass vec

attribute [instance] SideWire.fin SideWire.dec

namespace SideWire

variable {d} {b : Bool}

theorem real_chart (b : Bool) : (d.F.chart b).map star = d.F.chart b := by
  ext x j; exact d.real b x j

/-- **The mate is realisable**: the passage of the fine wire through the dual wire `𝒯̄`. -/
theorem mate_mem (W : SideWire d b) :
    SymPlGH.Paper.StepsDualYB.mate W.pass ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (W.word ∘ Fin.rev))
      (Fin.append (W.word ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (fun i => -W.cur i.rev)) (Fin.append (fun i => -W.cur i.rev) 0)
      (orderedProductChart (d.F.chart b) (reverseDualProbeChart W.chart))
      (orderedProductChart (reverseDualProbeChart W.chart) (d.F.chart b)) := by
  rw [FinePassedWire.mate_eq_opposite (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage W.passage)]
  exact X.palette.currentCodeMapBank_oppositeProbe (real_chart (d := d) b) W.pass_mem

/-- **The pair of the passage and its mate passes the cup of `𝒯`.** -/
theorem mate_cup (W : SideWire d b) (x : fineWire d b → ℂ) :
    successiveCarrierPassage W.pass (SymPlGH.Paper.StepsDualYB.mate W.pass) *ᵥ
        (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2 := by
  have h := cup_transparent_mate_right (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage W.passage)
  funext ⟨w, a⟩
  have hc : ∀ b', ∑ s : W.Tw × W.Tw,
      successiveCarrierPassage W.pass (SymPlGH.Paper.StepsDualYB.mate W.pass) (w, a) (b', s) *
        (if s.1 = s.2 then 1 else 0) = if a = b' then (if w.1 = w.2 then 1 else 0) else 0 := by
    intro b'
    have := congrFun (h a b') w
    simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply,
      SymPlGH.Paper.StepsDualYB.mateCup] at this
    rw [this]
    split_ifs <;> simp [SymPlGH.Paper.StepsDualYB.mateCup, *]
  show ∑ r, successiveCarrierPassage W.pass (SymPlGH.Paper.StepsDualYB.mate W.pass) (w, a) r *
      (x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) = (if w.1 = w.2 then 1 else 0) * x a
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun b' _ => ?_).trans (show ∑ b', x b' * (if a = b' then
    (if w.1 = w.2 then (1 : ℂ) else 0) else 0) = _ from ?_)
  · rw [← hc b', Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp

/-- **The range of a realisable projection, compressed**: a wire `T` of the fine palette, a realisable projection `Q`
on it, a realisable passage of the side on the range of `Q` and a nonzero transparent vector in the range give a
wire that the fine classes pass, on the range, by the compression with an isometry `ι`, `ι ι^* = Q`. -/
def ofRange {k : ℕ} {w : Fin k → Bool} {p : Fin k → X.palette.PortCurrent} {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    {H : Matrix (Fin k → Fin q ⊕ Fin q) T₀ ℂ} (iso : Hᴴ * H = 1) {Q : Matrix T₀ T₀ ℂ}
    (hQ : Q ∈ X.palette.currentCodeMapBank w w p p H H) {c : Matrix (T₀ × fineWire d b) (fineWire d b × T₀) ℂ}
    (hc : PassageOnRange Q c)
    (hcm : c ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart (d.F.chart b) H) (orderedProductChart H (d.F.chart b)))
    {s : T₀ → ℂ} (hs : Q *ᵥ s = s) (hs0 : s ≠ 0) (hst : Transparent c s) : SideWire d b :=
  haveI : Nonempty (fineWire d b) := FineCodeData.nonempty d b
  have hQp := hc.proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQp.1 hQp.2
  { len := k
    word := w
    cur := p
    Tw := Fin (SymPlGH.Decision.Spaces.Pair.isoRank Q)
    chart := H * SymPlGH.Decision.Spaces.Pair.isoMat Q
    iso := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, iso, Matrix.one_mul, hJ.1]
    wire := X.palette.currentCodeMapBank_rangeWire (by rw [hJ.2]; exact hQ)
    pass := rangeCompressPass (SymPlGH.Decision.Spaces.Pair.isoMat Q) c
    passage := rangeCompressPass_isPassage hJ hc
    pass_mem := rangeCompressPass_bank d hJ b hc hcm
    vec := (SymPlGH.Decision.Spaces.Pair.isoMat Q)ᴴ *ᵥ s
    vec_ne := by
      intro h0; apply hs0
      rw [← hs, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    vec_transparent := by
      intro a a'
      rw [passageBlock_rangeCompressPass, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _
        (SymPlGH.Decision.Spaces.Pair.isoMat Q), hJ.2, hs, hst a a']
      split_ifs <;> simp }

/-- **The product of two wires that the fine classes pass**: the fine classes pass `𝒯₁` and then `𝒯₂`, and the
tensor product of the two transparent vectors is transparent. -/
def prodSide (W₁ W₂ : SideWire d b) : SideWire d b :=
  have pb₁ := SymPlGH.Paper.StepsDualYB.blocks_of_isPassage W₁.passage
  have pb₂ := SymPlGH.Paper.StepsDualYB.blocks_of_isPassage W₂.passage
  { len := W₁.len + W₂.len
    word := Fin.append W₁.word W₂.word
    cur := Fin.append W₁.cur W₂.cur
    Tw := W₁.Tw × W₂.Tw
    chart := orderedProductChart W₁.chart W₂.chart
    iso := orderedProductChart_isometry _ _ W₁.iso W₂.iso
    wire := by
      have h := X.palette.currentCodeMapBank_parallel W₁.wire W₂.wire
      rwa [Matrix.one_kronecker_one] at h
    pass := successiveCarrierPassage W₁.pass W₂.pass
    passage := (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2
      ⟨(pb₁.successiveCarrier pb₂).hermitian, (pb₁.successiveCarrier pb₂).idempotent,
        (pb₁.successiveCarrier pb₂).rowSum, (pb₁.successiveCarrier pb₂).columnSum⟩
    pass_mem := X.palette.currentCodeMapBank_successiveCarrierPassage (d.F.isometry b) W₁.iso W₂.iso W₁.pass_mem
      W₂.pass_mem W₁.wire W₂.wire
    vec := Evaluation.Frames.tensorVec W₁.vec W₂.vec
    vec_ne := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp W₁.vec_ne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp W₂.vec_ne
      intro h0
      have := congrFun h0 (i, j)
      simp only [Evaluation.Frames.tensorVec, Pi.zero_apply] at this
      exact mul_ne_zero hi hj this
    vec_transparent := W₁.vec_transparent.successive W₂.vec_transparent }

/-- **The dual wire**: the fine classes pass `𝒯̄` by the mate, and the conjugate vector is transparent. -/
def dualSide (W : SideWire d b) : SideWire d b :=
  { len := W.len
    word := W.word ∘ Fin.rev
    cur := fun i => -W.cur i.rev
    Tw := W.Tw
    chart := reverseDualProbeChart W.chart
    iso := reverseDualProbeChart_isometry W.chart W.iso
    wire := X.palette.currentCodeMapBank_dualWire W.wire
    pass := SymPlGH.Paper.StepsDualYB.mate W.pass
    passage := SymPlGH.Paper.StepsDualYB.mate_isPassage W.passage
    pass_mem := W.mate_mem
    vec := star W.vec
    vec_ne := by
      intro h0; apply W.vec_ne
      funext t
      have := congrFun h0 t
      simpa using this
    vec_transparent := W.vec_transparent.star_mate }

theorem prodSide_vec (W₁ W₂ : SideWire d b) : (prodSide W₁ W₂).vec = Evaluation.Frames.tensorVec W₁.vec W₂.vec := rfl
theorem prodSide_pass (W₁ W₂ : SideWire d b) : (prodSide W₁ W₂).pass = successiveCarrierPassage W₁.pass W₂.pass := rfl
theorem dualSide_vec (W : SideWire d b) : (dualSide W).vec = star W.vec := rfl
theorem dualSide_pass (W : SideWire d b) : (dualSide W).pass = SymPlGH.Paper.StepsDualYB.mate W.pass := rfl

end SideWire

end Generic

section Rows

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left) (N : ℕ) (r : Fin (N + 1))

local notation "LP" => FramedCyclicPresentation.localPalette D period

namespace Corner

/-- The chart of a string with the list of the coarse classes of columns adjoined. -/
abbrev rowChart (T : List Bool) : WordChart LP (CodeFamily.Tup (shoreFamily M) (listR (N + 1)) × strType q T) :=
  ((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T)

include xfer roots conj keep positive in
/-- **The string returning to the place `p` is cut by a realisable projection.** -/
theorem rowReturning_realisable (T : List Bool) :
    (rowChart M N T).Realisable (rowChart M N T) (returning (shoreKindCharts M) (listR (N + 1))
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR (N + 1)) r S.charts.right.referenceClass) T) := by
  have pb := kindList_slotPoint_realisable M xfer roots (listR (N + 1)) r S.charts.right.referenceClass
    (Or.inr ⟨rfl, HEq.rfl⟩)
  have hH := legString_wire (M := M) C positive T
  have La := (kindList_listLeft_realisable M xfer roots (listR (N + 1)) _ pb).tensor hH
  have Ra := kindList_adjRight_realisable M xfer conj keep (listR (N + 1)) _
    (kindList_listRight_realisable M xfer roots conj keep (listR (N + 1)) _ pb) ((shoreKindCharts M).strCarrier T)
    ((shoreKindCharts M).legString T) hH (fun s => strCarrier_pass_mem_side M xfer C positive s T)
  exact Ra.comp La

include lxfer xfer roots conj keep positive in
/-- **The passage of the fine classes of rows through a string is realisable in the fine palette.** -/
theorem rowPass_mem (T : List Bool) :
    Corner.stringPass M (N + 1) r T ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore false) (rowChart M N T).side)
      (Fin.append (rowChart M N T).side (fun _ : Fin 1 => d.F.shore false))
      (Fin.append 0 (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr ((rowChart M N T).current i)))
      (Fin.append (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr ((rowChart M N T).current i)) 0)
      (orderedProductChart (d.F.chart false) (rowChart M N T).chart)
      (orderedProductChart (rowChart M N T).chart (d.F.chart false)) := by
  have e1 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : WordChart LP Y), B.current = 0 →
      (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        (((rowChart M N T).tensor B).current i)) =
      Fin.append (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((rowChart M N T).current i)) 0 := by
    intro Y _ _ B hB
    show (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
      (Fin.append (rowChart M N T).current B.current i)) = _
    rw [hB, SymPlGH.Evaluation.Odd.Record.liftCurrent_append, SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun]
  have e2 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : WordChart LP Y), B.current = 0 →
      (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((B.tensor (rowChart M N T)).current i)) =
      Fin.append 0 (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
        ((rowChart M N T).current i)) := by
    intro Y _ _ B hB
    show (fun i => SymPlGH.Evaluation.Odd.Record.liftCurrent LP hl hr
      (Fin.append B.current (rowChart M N T).current i)) = _
    rw [hB, SymPlGH.Evaluation.Odd.Record.liftCurrent_append, SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun]
  have h := lxfer.mem_lift (stringPass_adjoint_realisable M xfer roots conj keep positive d N r T)
  rw [e1 (shoreFineWires M d).wordL rfl, e2 (shoreFineWires M d).wordL rfl] at h
  have h2 := M.X.palette.currentCodeMapBank_adjoint M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep h
  rw [WordChart.tensor_chart (shoreFineWires M d).wordL, WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h2
  have e3 : (show Matrix ((CodeFamily.Tup (shoreFamily M) (listR (N + 1)) × strType q T) × (shoreFineWires M d).SL)
      ((shoreFineWires M d).SL × (CodeFamily.Tup (shoreFamily M) (listR (N + 1)) × strType q T)) ℂ from
        Corner.stringPass M (N + 1) r T)ᴴᴴ = Corner.stringPass M (N + 1) r T :=
    Matrix.conjTranspose_conjTranspose _
  rw [e3] at h2
  exact h2

include lxfer xfer roots conj keep positive in
/-- **A string returning to the place is a wire that the fine classes of rows pass as Lemma 15.31 requires**: the
range of the realisable projection `l(p) r(p)` of `𝒩 ⊗ T`, passed by `c_T` (Lemma 15.38), with the seed `w̃_T`. -/
def returningStringWire (T : List Bool) : SideWire d false :=
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive N r
  have hk : 0 < N + 1 := Nat.succ_pos N
  have hs := stringPass_seeds M (N + 1) r hfin hk T
  SideWire.ofRange (rowChart M N T).iso (lxfer.mem_lift (rowReturning_realisable M xfer roots conj keep positive N r T))
    (stringPass_onRange M (N + 1) r hfin hk T) (rowPass_mem M lxfer xfer roots conj keep positive d N r T)
    hs.1 hs.2.1 hs.2.2

/-- The isometry onto the string returning to the place. -/
abbrev stringIso (T : List Bool) : Matrix (CodeFamily.Tup (shoreFamily M) (listR (N + 1)) × strType q T)
    (Fin (SymPlGH.Decision.Spaces.Pair.isoRank (returning (shoreKindCharts M) (listR (N + 1))
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR (N + 1)) r S.charts.right.referenceClass) T))) ℂ :=
  SymPlGH.Decision.Spaces.Pair.isoMat (returning (shoreKindCharts M) (listR (N + 1))
    (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR (N + 1)) r S.charts.right.referenceClass) T)

include lxfer xfer roots conj keep positive in
/-- **The wire of a string is the string returning to the place**: its points are the range of `l(p) r(p)` by the
isometry `ι` (`ι^* ι = 1`, `ι ι^* = l(p) r(p)`), its passage is `c_T` read through `ι`, and its transparent vector is
the seed `w̃_T`, `ι w = w̃_T`. -/
theorem returningStringWire_spec (T : List Bool) :
    (stringIso M N r T)ᴴ * stringIso M N r T = 1 ∧
      stringIso M N r T * (stringIso M N r T)ᴴ = returning (shoreKindCharts M) (listR (N + 1))
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR (N + 1)) r S.charts.right.referenceClass) T ∧
      (returningStringWire M lxfer xfer roots conj keep positive d N r T).pass =
        rangeCompressPass (stringIso M N r T) (Corner.stringPass M (N + 1) r T) ∧
      stringIso M N r T *ᵥ (returningStringWire M lxfer xfer roots conj keep positive d N r T).vec =
        stringSeed M (N + 1) r T := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive N r
  have hk : 0 < N + 1 := Nat.succ_pos N
  have hc := stringPass_onRange M (N + 1) r hfin hk T
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  have hQ := hc.proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  have hs := stringPass_seeds M (N + 1) r hfin hk T
  refine ⟨hJ.1, hJ.2, rfl, ?_⟩
  show stringIso M N r T *ᵥ ((stringIso M N r T)ᴴ *ᵥ stringSeed M (N + 1) r T) = _
  rw [Matrix.mulVec_mulVec, hJ.2, hs.1]

/-- **Products of strings returning to the place and of their duals.** -/
inductive StringWord
  | str (T : List Bool)
  | dualOf (w : StringWord)
  | prodOf (w w' : StringWord)

/-- **The wire of a product of strings and of their duals**, passed letter by letter. -/
def StringWord.wire : StringWord → SideWire d false
  | .str T => returningStringWire M lxfer xfer roots conj keep positive d N r T
  | .dualOf w => (StringWord.wire w).dualSide
  | .prodOf w w' => (StringWord.wire w).prodSide (StringWord.wire w')

/-- **The product of the seeds and of their conjugates**, on the wire of a product of strings. -/
def StringWord.seed : (w : StringWord) → (StringWord.wire M lxfer xfer roots conj keep positive d N r w).Tw → ℂ
  | .str T => (stringIso M N r T)ᴴ *ᵥ stringSeed M (N + 1) r T
  | .dualOf w => star (StringWord.seed w)
  | .prodOf w w' => Evaluation.Frames.tensorVec (StringWord.seed w) (StringWord.seed w')

/-- **Lemma 15.38 (7g), the duals.** Every string returning to the place `p`, and every product of such strings and
of their duals, is a wire that the fine classes of rows pass as Lemma 15.31 requires: the passage is realisable,
unitary, natural for the product and carries `𝟙` across, its mate is realisable and the pair passes the cup, and the
product of the seeds and of their conjugates is a nonzero transparent vector. -/
theorem duals (w : StringWord) :
    SymPlGH.Paper.StepsDualYB.IsPassage (StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass ∧
      (StringWord.wire M lxfer xfer roots conj keep positive d N r w).vec =
        StringWord.seed M lxfer xfer roots conj keep positive d N r w ∧
      StringWord.seed M lxfer xfer roots conj keep positive d N r w ≠ 0 ∧
      Transparent (StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass
        (StringWord.seed M lxfer xfer roots conj keep positive d N r w) ∧
      (∀ x : fineWire d false → ℂ,
        successiveCarrierPassage (StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass
          (SymPlGH.Paper.StepsDualYB.mate (StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass) *ᵥ
            (fun t => x t.1 * (if t.2.1 = t.2.2 then 1 else 0)) =
          fun t => (if t.1.1 = t.1.2 then 1 else 0) * x t.2) := by
  have hv : (StringWord.wire M lxfer xfer roots conj keep positive d N r w).vec =
      StringWord.seed M lxfer xfer roots conj keep positive d N r w := by
    induction w with
    | str T => rfl
    | dualOf w ih => exact congrArg star ih
    | prodOf w w' ih ih' =>
      show Evaluation.Frames.tensorVec _ _ = Evaluation.Frames.tensorVec _ _
      rw [ih, ih']
  refine ⟨(StringWord.wire M lxfer xfer roots conj keep positive d N r w).passage, hv, ?_, ?_,
    (StringWord.wire M lxfer xfer roots conj keep positive d N r w).mate_cup⟩
  · rw [← hv]; exact (StringWord.wire M lxfer xfer roots conj keep positive d N r w).vec_ne
  · rw [← hv]; exact (StringWord.wire M lxfer xfer roots conj keep positive d N r w).vec_transparent

end Corner

end Rows

end SymPlGH.Paper.Section15Steps
