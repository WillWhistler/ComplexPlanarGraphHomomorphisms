module

public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Evaluation.Odd.Structure.OuterSelfPassages
public import SymPlGH.Evaluation.Odd.Structure.FineReadings
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeInputs
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts
public import SymPlGH.Evaluation.Odd.Structure.ChargeCarrierPassages
public import SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs
public import SymPlGH.Problem.Placed.PlacedFineCopy
public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank
public import SymPlGH.Evaluation.Frames.Point
public import SymPlGH.Core.FinAppendZero
public import Mathlib.Data.Fintype.Card

/-!
# The outer codes on the local palette of a support pair

Corollary 15.10 (the class projections are actual), Theorem 15.11 (the outer codes, their
self-passages and the literal mixed exchange), Lemmas 15.16 and 15.8 (the fine palette and the transfer of
its placed operators to the original palette), Section 13 (the unit and the COPY product of a code are
actual), Theorem 15.22.

* `exists_fineBank_exact`: at a support pair of a cyclic datum with finite raw type and conjugation roots, there is a
  fine palette whose bank members are bank members of the local palette at the same charts, the port currents
  reduced modulo the local moduli (`reduceCurrent`). The scalar of the transferred operator is read in the local
  field because every scalar of the fine field is.
* The outer code of the shore `s` is placed on one pin of that shore at current zero (`outerCodeWord`), read by its
  class chart (`outerCodeChart`): the right code by the right pins and the class inclusion of the right numbering,
  the left code by the left pins and the class inclusion of the left numbering.
* At the local palette: the class charts are isometric (`outerCodeChart_iso`), their identities are members
  (`outerCode_wire`, Corollary 15.10), the unit and the COPY product of each code are members (`outerCode_unit`,
  `outerCode_mul`, Section 13, with the square root of the class size from the conjugation roots), and every crossing
  of the outer code family is a member (`outerCode_cross`: the self-passages, Theorem 15.11, and the literal mixed
  exchange, Theorem 15.11).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding controlEmbedding_complete leftColourEmbedding_complete)
open SymPlGH.Record.Direct (unitColumn emptyChart copyProduct)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- The port currents of a palette reduced modulo the orders of a palette whose orders divide them. -/
def reduceCurrent {Q : Presentation q q} {R : ResiduePalette Q} (R' : ResiduePalette P) (hl : R'.leftOrder ∣ R.leftOrder)
    (hr : R'.rightOrder ∣ R.rightOrder) (c : R.PortCurrent) : R'.PortCurrent :=
  (ZMod.castHom hl (ZMod R'.leftOrder) c.1, ZMod.castHom hr (ZMod R'.rightOrder) c.2)

/-- Reducing the zero current gives zero. -/
theorem reduceCurrent_zero {Q : Presentation q q} {R : ResiduePalette Q} (R' : ResiduePalette P)
    (hl : R'.leftOrder ∣ R.leftOrder) (hr : R'.rightOrder ∣ R.rightOrder) :
    reduceCurrent R' hl hr (0 : R.PortCurrent) = 0 := by
  simp [reduceCurrent]

/-- **The fine palette at a support pair, with the exact transfer of its bank**
(Lemmas 15.16 and 15.8, Theorem 15.22): every bank member of the fine palette is a bank member of
the local palette at the same
charts, the port currents reduced modulo the local moduli. -/
theorem exists_fineBank_exact (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport,
      ∃ (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
        (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder),
      ∀ {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
        {p : Fin a → X.palette.PortCurrent} {p' : Fin b → X.palette.PortCurrent}
        {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ}
        {T : Matrix Z Y ℂ}, T ∈ X.palette.currentCodeMapBank u v p p' J K →
        T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v
          (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i))
          (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i)) J K := by
  obtain ⟨X, -, fieldT, hl, hr, opT⟩ := pair.exists_supportFinePalette_actual_of_cyclic C finite conj keep roots
  refine ⟨X, hl, hr, fun {a b Y Z _ _ u v p p' J K T} h => ?_⟩
  obtain ⟨G, s, live, read⟩ := h
  obtain ⟨G₀, s₀, live₀, hG⟩ := opT u v p p' G
  obtain ⟨s', hs'⟩ := fieldT s
  have e₀ : D.presentation.field.complexEmbedding s₀ ≠ 0 := (map_ne_zero _).mpr live₀
  have e : X.presentation.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr live
  have live' : s' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact e hs'
  refine ⟨G₀, s' / s₀, div_ne_zero live' live₀, ?_⟩
  ext y x
  have hr' := congrFun (congrFun read y) x
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hr' ⊢
  rw [hG, map_mul, hs'] at hr'
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff e₀, mul_comm]
  exact hr'

/-! ## The outer codes at their class charts -/

section Codes

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)

/-- **The class chart of the outer code of a shore**: the right code by the right pins and the class inclusion of
the right numbering, the left code by the left pins and the class inclusion of the left numbering. -/
def outerCodeChart : (s : Bool) → Matrix (Fin 1 → Fin q ⊕ Fin q)
    (outerClasses (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) s) ℂ
  | false => physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion
  | true => physicalPinChart (controlEmbedding q q) * charts.right.classInclusion

variable (D period) in
/-- **The word of the outer code of a shore**: one pin of the shore at current zero. -/
abbrev outerCodeWord (s : Bool) : Word (Letter (FramedCyclicPresentation.localPalette D period)) := .letter (s, 0)

/-- Every outer code chart is an isometry. -/
theorem outerCodeChart_iso : ∀ s, (outerCodeChart charts s)ᴴ * outerCodeChart charts s = 1
  | false => by
    change (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion)ᴴ *
      (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (physicalPinChart _),
      physicalPinChart_isometry, Matrix.one_mul, charts.left.classInclusion_isometry]
  | true => by
    change (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)ᴴ *
      (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (physicalPinChart _),
      physicalPinChart_isometry, Matrix.one_mul, charts.right.classInclusion_isometry]

/-- The right pin chart is the physical pin chart of the control embedding. -/
theorem rightPinChart_eq : rightPinChart q = physicalPinChart (controlEmbedding q q) := by
  ext x i
  simp only [rightPinChart, physicalPinChart, Matrix.of_apply, singleHostNumbering]
  rfl

/-- The right pin chart with swapped shores, times `M`, is the left colour pin chart times `M`. -/
theorem leftPinChart_swap {C : Type} [Fintype C] (M : Matrix (Fin q) C ℂ) :
    (rightPinChart q * M).submatrix (fun x => Sum.swap ∘ x) id = physicalPinChart (leftColourEmbedding q q) * M := by
  ext x d
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [rightPinChart, physicalPinChart, Matrix.of_apply, singleHostNumbering, leftColourEmbedding,
    Function.Embedding.coeFn_mk]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    have := congrFun h j
    simp only [Function.comp_apply] at this
    rcases hx : x j with a | a <;> rw [hx] at this <;> simp_all
  · intro h
    funext j
    rw [h]
    rfl

/-- The Hadamard class scale is the inverse balanced copy scale. -/
theorem hadamardClassScale_eq_inv (S : Finset (Fin q)) :
    hadamardClassScale S = (balancedCopyScale S.card)⁻¹ := by
  simp [hadamardClassScale, balancedCopyScale, Complex.ofReal_inv, Fintype.card_coe]

/-- The Hadamard class scale times the size of a nonempty class is the balanced copy scale. -/
theorem hadamardClassScale_mul_card (S : Finset (Fin q)) (hS : 0 < S.card) :
    hadamardClassScale S * S.card = balancedCopyScale S.card := by
  rw [hadamardClassScale_eq_inv]
  have h : (balancedCopyScale S.card) * balancedCopyScale S.card = S.card := by
    simp only [balancedCopyScale]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hne : balancedCopyScale S.card ≠ 0 := by
    simp only [balancedCopyScale, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hS)).ne'
  rw [← h]
  field_simp

/-- The class inclusion of a masked Hadamard form is the phased class chart of its columns. -/
theorem classInclusion_phased {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering H S) :
    C.classInclusion = phasedClassChart (fun i => (C.column i).1) S.card (fun _ => 1) := by
  ext i d
  rw [MaskedHadamardClassNumbering.classInclusion_apply, hadamardClassScale_eq_inv]
  simp [phasedClassChart]

end Codes

/-! ## The memberships at the local palette -/

section Members

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport)
  (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
  (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder)

variable (D period) in
/-- **The exact transfer of the bank of a fine palette to the local palette**, the port currents reduced. -/
def FineToLocal : Prop :=
  ∀ {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → X.palette.PortCurrent} {p' : Fin b → X.palette.PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ}
    {T : Matrix Z Y ℂ}, T ∈ X.palette.currentCodeMapBank u v p p' J K →
    T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v
      (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i))
      (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i)) J K

variable {X hl hr} (xfer : FineToLocal D period X hl hr)

include xfer in
/-- A member at current zero transfers at current zero. -/
theorem fineToLocal_zero {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {T : Matrix Z Y ℂ}
    (h : T ∈ X.palette.currentCodeMapBank u v 0 0 J K) :
    T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v 0 0 J K := by
  have e : ∀ n, (fun i : Fin n => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
      ((0 : Fin n → X.palette.PortCurrent) i)) = 0 := fun n =>
    funext fun _ => reduceCurrent_zero _ hl hr
  have := xfer h
  rwa [e, e] at this

/-- The concatenation of zero currents is zero. -/
theorem append_zero_currents {R : ResiduePalette P} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 :=
  SymPlGH.finAppend_zero_zero a b

/-- The concatenation of zero currents is zero, over a presentation with equal sides. -/
theorem append_zero_currents' {Q : Presentation q q} {R : ResiduePalette Q} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 :=
  SymPlGH.finAppend_zero_zero a b

variable (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)

include xfer in
/-- **The identity of each outer code at its class chart is a member** (for Lemma 15.17). -/
theorem outerCode_wire : ∀ s, (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (outerCodeWord D period s)) (shores (outerCodeWord D period s)) (currents (outerCodeWord D period s))
    (currents (outerCodeWord D period s)) (outerCodeChart charts s) (outerCodeChart charts s)
  | false => by
    have h := fineToLocal_zero xfer (X.classMean_mem_bank charts.right charts.left).2
    rw [leftPinChart_swap] at h
    exact h
  | true => by
    have h := fineToLocal_zero xfer (X.classMean_mem_bank charts.right charts.left).1
    rw [rightPinChart_eq] at h
    exact h

/-- The currents of the outer code word are zero. -/
theorem currents_outerCodeWord (s : Bool) : currents (outerCodeWord D period s) = 0 := rfl

/-- The empty word has no shores. -/
theorem shores_empty_eq : shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) = Fin.elim0 :=
  funext fun i => i.elim0

/-- The empty word has no currents. -/
theorem currents_empty_eq :
    currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) = Fin.elim0 :=
  funext fun i => i.elim0

include xfer in
/-- The right support of the pair is nonempty. -/
theorem card_rightSupport_pos : 0 < pair.rightSupport.card := Finset.card_pos.mpr X.sLive

include xfer in
/-- The left support of the pair is nonempty. -/
theorem card_leftSupport_pos : 0 < pair.leftSupport.card := Finset.card_pos.mpr X.tLive

/-- A subset of `Fin q` has at most `q` elements. -/
alias card_le_q := card_finset_fin_le

variable (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
  D.presentation.field.complexEmbedding root = balancedCopyScale n)

include xfer roots in
/-- **The unit of each outer code at its class chart is a member** (for Lemma 15.17). -/
theorem outerCode_unit : ∀ s, unitColumn _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (outerCodeWord D period s))
    (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (currents (outerCodeWord D period s)) (emptyChart q) (outerCodeChart charts s)
  | false => by
    obtain ⟨root, hroot⟩ := roots _ (card_le_q pair.leftSupport)
    have w := outerCode_wire xfer charts false
    change (1 : Matrix _ _ ℂ) ∈ _ at w
    change _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => false)
      (fun _ : Fin 1 => false) 0 0 (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion)
      (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion) at w
    rw [← leftPinChart_swap] at w
    have u := currentCodeMapBank_leftClassUnit (FramedCyclicPresentation.localPalette D period) charts.left root
      (hroot.trans (hadamardClassScale_mul_card _ (card_leftSupport_pos xfer)).symm) w
    rw [leftPinChart_swap] at u
    rw [shores_empty_eq, currents_empty_eq]
    exact u
  | true => by
    obtain ⟨root, hroot⟩ := roots _ (card_le_q pair.rightSupport)
    have w := outerCode_wire xfer charts true
    change _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => true)
      (fun _ : Fin 1 => true) 0 0 (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)
      (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion) at w
    rw [← rightPinChart_eq] at w
    have u := currentCodeMapBank_rightClassUnit (FramedCyclicPresentation.localPalette D period) charts.right root
      (hroot.trans (hadamardClassScale_mul_card _ (card_rightSupport_pos xfer)).symm) w
    rw [rightPinChart_eq] at u
    exact u

include xfer roots in
/-- **The COPY product of each outer code at its class chart is a member** (for Lemma 15.17). -/
theorem outerCode_mul : ∀ s, copyProduct _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (outerCodeWord D period s)) (shores (outerCodeWord D period s)))
    (shores (outerCodeWord D period s))
    (Fin.append (currents (outerCodeWord D period s)) (currents (outerCodeWord D period s)))
    (currents (outerCodeWord D period s))
    (orderedProductChart (outerCodeChart charts s) (outerCodeChart charts s)) (outerCodeChart charts s)
  | false => by
    obtain ⟨root, hroot⟩ := roots _ (card_le_q pair.leftSupport)
    have w := outerCode_wire xfer charts false
    change _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => false)
      (fun _ : Fin 1 => false) 0 0 (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion)
      (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion) at w
    rw [classInclusion_phased] at w
    have m := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_classProduct
      (leftColourEmbedding q q) leftColourEmbedding_complete (fun i => (charts.left.column i).1) _
      (card_leftSupport_pos xfer) root hroot w
    rw [← classInclusion_phased, ← copyProduct_eq] at m
    exact m
  | true => by
    obtain ⟨root, hroot⟩ := roots _ (card_le_q pair.rightSupport)
    have w := outerCode_wire xfer charts true
    change _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => true)
      (fun _ : Fin 1 => true) 0 0 (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)
      (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion) at w
    rw [classInclusion_phased] at w
    have m := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_classProduct
      (controlEmbedding q q) controlEmbedding_complete (fun i => (charts.right.column i).1) _
      (card_rightSupport_pos xfer) root hroot w
    rw [← classInclusion_phased, ← copyProduct_eq] at m
    exact m

/-- The ordered product chart of two charts with swapped shores is the swapped ordered product
chart. -/
theorem orderedProductChart_swapShores {A B : Type} {m n : ℕ} (M : Matrix (Fin m → Fin q ⊕ Fin q) A ℂ)
    (N : Matrix (Fin n → Fin q ⊕ Fin q) B ℂ) :
    (orderedProductChart M N).submatrix (fun x => Sum.swap ∘ x) id =
      orderedProductChart (M.submatrix (fun x => Sum.swap ∘ x) id) (N.submatrix (fun x => Sum.swap ∘ x) id) := by
  ext x ⟨a, b⟩
  rfl

/-- Negating the shores of two true one-letter shores gives two false shores. -/
theorem not_append_true : (Bool.not ∘ Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)) =
    Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) := by
  funext i
  fin_cases i <;> rfl

include xfer in
/-- **Every crossing of the outer code family is a member** at the class charts: the self-passages (Section 15) and
the literal mixed exchange (Section 15). -/
theorem outerCode_cross (hL : SelfPassageLaws (outerVL charts)) (hR : SelfPassageLaws (outerVR charts)) :
    ∀ s t, (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).cross s t ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shores (outerCodeWord D period t)))
      (Fin.append (shores (outerCodeWord D period t)) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (currents (outerCodeWord D period t)))
      (Fin.append (currents (outerCodeWord D period t)) (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart charts s) (outerCodeChart charts t))
      (orderedProductChart (outerCodeChart charts t) (outerCodeChart charts s)) := by
  have hadamard : (core D.presentation).IsHadamard := X.core ▸ X.hadamard
  have refines := (pair.classRefinement hadamard charts).2.2.1
  obtain ⟨G, g, hg, hG⟩ := X.mixedExchange charts.right charts.rightForm charts.left charts.leftForm refines
  have mixed : coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
      (X := Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))
      (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) 0 0
      (orderedProductChart (outerCodeChart charts true) (outerCodeChart charts false))
      (orderedProductChart (outerCodeChart charts false) (outerCodeChart charts true)) := by
    have h : coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
        (X := Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ∈ X.palette.currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))
        (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true))
        (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0) (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0)
        (orderedProductChart (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)
          (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion))
        (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion)
          (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)) := ⟨G, g, hg, hG⟩
    have e : Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent) = 0 :=
      append_zero_currents' 1 1
    rw [e] at h
    exact h
  have self := X.outerClassSelfPassages charts.right charts.rightForm charts.left charts.leftForm
  intro s t
  rw [currents_outerCodeWord, currents_outerCodeWord, append_zero_currents, append_zero_currents]
  cases s <;> cases t
  · have h := self.2
    rw [not_append_true, orderedProductChart_swapShores, leftPinChart_swap] at h
    have h' : restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
        charts.left.neutralPassage ∈ X.palette.currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))
        (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)) 0 0
        (orderedProductChart (outerCodeChart charts false) (outerCodeChart charts false))
        (orderedProductChart (outerCodeChart charts false) (outerCodeChart charts false)) := by
      convert h using 3 <;> first | rfl | (funext i; fin_cases i <;> rfl)
    exact fineToLocal_zero xfer h'
  · have h := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep mixed
    rw [literal_adjoint] at h
    exact fineToLocal_zero xfer h
  · exact fineToLocal_zero xfer mixed
  · have h := self.1
    rw [rightPinChart_eq] at h
    have h' : restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
        charts.right.neutralPassage ∈ X.palette.currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
        (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)) 0 0
        (orderedProductChart (outerCodeChart charts true) (outerCodeChart charts true))
        (orderedProductChart (outerCodeChart charts true) (outerCodeChart charts true)) := by
      convert h using 3 <;> first | rfl | (funext i; fin_cases i <;> rfl)
    exact fineToLocal_zero xfer h'

/-- **The bank of the local palette is closed under adjoints** (through the mirror of the local palette and the
conjugation of the field). -/
theorem local_adjoint (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {T : Matrix Z Y ℂ}
    (h : T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v p p' J K) :
    Tᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank v u p' p K J := by
  obtain ⟨M⟩ := exists_localComplexMirror C
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_adjoint M.placement M.edge M.left
    M.right conj keep h

/-- The copy matrix is the conjugate transpose of the copy product. -/
theorem copyMatrix_eq_conjTranspose (Y : Type) [Fintype Y] [DecidableEq Y] :
    copyMatrix Y = (copyProduct Y)ᴴ := by
  ext ⟨x, y⟩ z
  simp only [copyMatrix, copyProduct, Matrix.conjTranspose_apply]
  split_ifs <;> simp

include xfer roots in
/-- **The COPY coproduct of each outer code at its class chart is a member** (Section 13), the adjoint of the COPY
product. -/
theorem outerCode_comul (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (s : Bool) : copyMatrix _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (outerCodeWord D period s))
      (Fin.append (shores (outerCodeWord D period s)) (shores (outerCodeWord D period s)))
      (currents (outerCodeWord D period s))
      (Fin.append (currents (outerCodeWord D period s)) (currents (outerCodeWord D period s)))
      (outerCodeChart charts s) (orderedProductChart (outerCodeChart charts s) (outerCodeChart charts s)) := by
  rw [copyMatrix_eq_conjTranspose]
  exact local_adjoint C conj keep (outerCode_mul xfer charts roots s)

include xfer roots charts in
/-- **The identity of the empty word is a member of the local palette**: the counit of a code after its unit is a
nonzero natural multiple of it. -/
theorem local_emptyWire (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    (1 : Matrix Unit Unit ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (emptyChart q) (emptyChart q) := by
  have u : unitColumn (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (fun _ : Fin 1 => true)
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) 0 (emptyChart q)
      (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion) := outerCode_unit xfer charts roots true
  have c := local_adjoint C conj keep u
  have iso : (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)ᴴ *
      (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion) = 1 := outerCodeChart_iso charts true
  have sc := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert iso) u c
  have e : (unitColumn (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))ᴴ *
      unitColumn (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) =
        ((Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) : ℕ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, unitColumn]
  rw [e] at sc
  refine Fine.bank_of_natCast_smul ?_ sc
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  exact Fintype.card_ne_zero

end Members

end SymPlGH.Evaluation.Odd.Record
