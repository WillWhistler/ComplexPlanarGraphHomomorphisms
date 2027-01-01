module

public import SymPlGH.Problem.Paid.PaidBinarySupport
public import SymPlGH.Problem.PhysicalOppositeDiamond
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch

/-!
# Pay the balanced component-cap cycle

The two centre colours are joined by component equality. The four
arms come from the old cross interaction with complementary bundle
sizes. Both exterior colours remain free. The replacement keeps the
complete old typed language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TypedPendant
open scoped Classical BigOperators Matrix

set_option backward.isDefEq.respectTransparency false

abbrev CapEdges (period : ℕ) := OppositeDiamondEdges period PUnit

/-- The sole abstract chord is a selected component-equality label.
Every cross arm is a literal bundle of original occurrences. -/
def capCycleFrame (period : ℕ) : TwoTerminal (Bool ⊕ Empty) (CapEdges period) :=
  expandedOppositeDiamond period TwoTerminal.singleEdge

private theorem capCycleFrame_planar (period : ℕ) : PlanarEdgeGadget (capCycleFrame period) :=
  expandedOppositeDiamond_planarEdgeGadget period TwoTerminal.singleEdge
    StripDrawing.singleEdge_planarEdgeGadget

abbrev PaidBilateralCapCycle.pv := Fintype.equivFin (Bool ⊕ Empty)
open PaidBilateralCapCycle

abbrev PaidBilateralCapCycle.pe (period : ℕ) := Fintype.equivFin (CapEdges period)

def numberedCycle (period : ℕ) :
    TwoTerminal (Fin (Fintype.card (Bool ⊕ Empty))) (Fin (Fintype.card (CapEdges period))) :=
  (capCycleFrame period).reindexInternal pv (pe period)

theorem numberedCycle_planar (period : ℕ) : PlanarEdgeGadget (numberedCycle period) :=
  TwoTerminal.reindexInternal_planar (capCycleFrame period) pv (pe period) (capCycleFrame_planar period)

def capEdgeLabel {period : ℕ} {bt : ℕ} (cross chord : Fin bt) :
    CapEdges period → Fin bt :=
  Sum.elim (fun _ => cross) (fun _ => chord)

def numberedLabel {bt : ℕ} (period : ℕ) (cross chord : Fin bt) :
    Fin (Fintype.card (CapEdges period)) → Fin bt :=
  capEdgeLabel cross chord ∘ (pe period).symm

private theorem capCycleFrame_typed {bt : ℕ} (period : ℕ) (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (cross chord : Fin bt) (inner outer : Fin 2)
    (arm : B cross inner outer) (middle : B chord inner inner)
    (e : CapEdges period) :
    B (capEdgeLabel cross chord e)
      (extend outer outer (fun _ => inner) ((capCycleFrame period).src e))
      (extend outer outer (fun _ => inner) ((capCycleFrame period).dst e)) := by
  rcases e with ⟨e,k⟩ | ⟨⟩
  · have out (b : Bool) : extend outer outer (fun _ : Bool ⊕ Empty => inner) (.inl b) = outer := by
      cases b <;> rfl
    change B cross inner (extend outer outer (fun _ : Bool ⊕ Empty => inner)
      (.inl (decide (2 ≤ e.val))))
    rw [out]
    exact arm
  · exact middle

theorem numberedCycle_typed {bt : ℕ} (period : ℕ) (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (cross chord : Fin bt) (inner outer : Fin 2) (arm : B cross inner outer)
    (middle : B chord inner inner) (e : Fin (Fintype.card (CapEdges period))) :
    B (numberedLabel period cross chord e)
      (extend outer outer (fun _ => inner) ((numberedCycle period).src e))
      (extend outer outer (fun _ => inner) ((numberedCycle period).dst e)) := by
  let move := (Equiv.refl Bool).sumCongr pv
  have read (z : Bool ⊕ (Bool ⊕ Empty)) :
      extend outer outer (fun _ : Fin (Fintype.card (Bool ⊕ Empty)) => inner) (move z) =
      extend outer outer (fun _ => inner) z := by
    rcases z with b | v
    · cases b <;> rfl
    · rfl
  change B (capEdgeLabel cross chord ((pe period).symm e))
    (extend outer outer (fun _ => inner) (move ((capCycleFrame period).src ((pe period).symm e))))
    (extend outer outer (fun _ => inner) (move ((capCycleFrame period).dst ((pe period).symm e))))
  rw [read,read]
  exact capCycleFrame_typed period B cross chord inner outer arm middle _

section Value

variable {C K : Type} [Fintype C] [Field K] {bt dt : ℕ}

omit [Fintype C] in
private theorem capCycle_arm_product (period : ℕ) (A : Matrix C C K)
    (x y a b : C) (assign : Empty → C) :
    (∏ e : (Σ i : Fin 4, Fin (oppositeDiamondCopies period i)),
      A (extend x y (Sum.elim (fun t => cond t b a) assign) ((capCycleFrame period).src (.inl e)))
        (extend x y (Sum.elim (fun t => cond t b a) assign) ((capCycleFrame period).dst (.inl e)))) =
      A a x * A b x^(period-1) * A a y^(period-1) * A b y := by
  rw [Fintype.prod_sigma]
  simp [capCycleFrame, expandedOppositeDiamond, extend, oppositeDiamondCopies, Fin.prod_univ_succ, mul_assoc]

private theorem capCycle_literal (period : ℕ) (M : Fin bt → Matrix C C K)
    (cross chord : Fin bt) (weight : C → K) (x y : C) :
    coloredSignature (capCycleFrame period) (fun e => M (capEdgeLabel cross chord e)) weight x y =
      ∑ a : C, ∑ b : C, weight a * weight b * (M chord a b *
        (M cross a x * M cross b x^(period-1) * M cross a y^(period-1) * M cross b y)) := by
  unfold coloredSignature
  rw [sum_colorings_sum, sum_colorings_bool]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_empty, Sum.elim_inl,
    Bool.cond_false, Bool.cond_true, mul_one, Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let η : Empty → C := Empty.elim
  have value (assign : Empty → C) :
      (weight a * weight b) *
        (∏ e : CapEdges period, M (capEdgeLabel cross chord e)
          (extend x y (Sum.elim (fun t => cond t b a) assign) ((capCycleFrame period).src e))
          (extend x y (Sum.elim (fun t => cond t b a) assign) ((capCycleFrame period).dst e))) =
        weight a * weight b * (M chord a b *
          (M cross a x * M cross b x^(period-1) * M cross a y^(period-1) * M cross b y)) := by
    rw [Fintype.prod_sum_type]
    simp only [capEdgeLabel, Sum.elim_inl, capCycle_arm_product, Fintype.prod_unique]
    change (weight a * weight b) * (_ * M chord a b) = _
    rw [mul_comm _ (M chord a b)]
  let : Unique (Empty → C) := {
    default := η
    uniq _ := funext fun e : Empty => e.elim }
  rw [Fintype.sum_unique]
  simpa only [Fintype.prod_sum_type, mul_comm (weight a) (weight b)] using value default

private theorem sum_indicator (dom : Set C) (f : C → K) :
    (∑ a : C, indicator dom a * f a) = ∑ a : dom, f a.val := by
  have split := Fintype.sum_subtype_add_sum_subtype (fun x : C => x ∈ dom) (fun a => indicator dom a * f a)
  have live : (∑ a : dom, indicator dom a.val * f a.val) = ∑ a : dom, f a.val := by
    apply Finset.sum_congr rfl
    intro a _
    simp [indicator, a.property]
  have dead : (∑ a : {a : C // a ∉ dom}, indicator dom a.val * f a.val) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp [indicator, a.property]
  rw [live, dead, add_zero] at split
  exact split.symm

theorem colouredCapCycle_read (period : ℕ) (M : Fin bt → Matrix C C K)
    (cross chord : Fin bt) (D : Fin dt → Set C) (tag : Fin dt) (x y : C) :
    coloredDomainInteraction (numberedCycle period) (numberedLabel period cross chord) (fun _ => tag)
      M D x y =
      ∑ a : D tag, ∑ b : D tag, M chord a.val b.val *
        (M cross a.val x * M cross b.val x^(period-1) * M cross a.val y^(period-1) * M cross b.val y) := by
  have literal : coloredDomainInteraction (numberedCycle period) (numberedLabel period cross chord)
      (fun _ => tag) M D =
      coloredSignature (numberedCycle period) (fun e => M (numberedLabel period cross chord e))
        (indicator (D tag)) := by
    ext a b
    unfold coloredDomainInteraction coloredSignature
    apply Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
    intro _ _
    rfl
  rw [literal]
  rw [show coloredSignature (numberedCycle period)
      (fun e => M (numberedLabel period cross chord e)) (indicator (D tag)) =
    coloredSignature (capCycleFrame period) (fun e => M (capEdgeLabel cross chord e)) (indicator (D tag))
      from coloredSignature_reindexInternal (capCycleFrame period) pv (pe period)
        (fun e => M (capEdgeLabel cross chord e)) (indicator (R := K) (D tag))]
  rw [capCycle_literal]
  let term (a b : C) := M chord a b *
    (M cross a x * M cross b x^(period-1) * M cross a y^(period-1) * M cross b y)
  change (∑ a : C, ∑ b : C,
    (indicator (D tag) a * indicator (D tag) b) * term a b) =
      ∑ a : D tag, ∑ b : D tag, term a.val b.val
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_indicator]

end Value

namespace TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Reduction.Exact

variable {F : ExactFieldPresentation} {l r c d : ℕ} {D : TwinPhaseCompletionData F l r c d}
variable {tag : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

local notation "Dom" => crossDomains l r

/-- The cap cycle on a given cross table, retaining the physical
outside colours and the one supported centre chord. -/
def placedCapCycleTableFrom (cross : Matrix (Fin (l+r)) (Fin (l+r)) F.K)
    (period : ℕ) (outer : Fin 2) : Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  Matrix.of (fun x y => if x ∈ Dom outer ∧ y ∈ Dom outer then
    ∑ a : Dom tag, ∑ b : Dom tag, binarySupportIndicator (A a.val b.val) *
      (cross a.val x * cross b.val x^(period-1) *
        cross a.val y^(period-1) * cross b.val y)
    else 0)

abbrev PaidNativeSchurBinary.payCapCycle
    (Q : D.PaidNativeSchurBinary tag tag A) (period : ℕ) (outer : Fin 2)
    (crossLabel : Fin Q.count) (typedCross : Q.policy crossLabel tag outer)
    (C table : Matrix (Fin (l+r)) (Fin (l+r)) F.K) (crossRead : Q.tables crossLabel = C)
    (tableRead : ∀ x y : Dom outer, table x.val y.val =
      ∑ a : Dom tag, ∑ b : Dom tag, binarySupportIndicator (A a.val b.val) *
        (C a.val x.val * C b.val x.val ^ (period-1) *
          C a.val y.val ^ (period-1) * C b.val y.val)) :
    D.PaidNativeSchurBinary outer outer table := by
  let Q' := Q.withSupport
  let allow (x y : Fin 2) := x = outer ∧ y = outer
  let edge := Fin.castAdd 1 crossLabel
  have cross : Q'.policy edge tag outer := (Q.withSupport_retains crossLabel).2.symm ▸ typedCross
  let pay := coloredAppendStructuredFiniteQuery_on_domains F.planarHomBasis (numberedCycle period)
    (numberedLabel period edge Q'.selected) (fun _ => tag) (numberedCycle_planar period)
    Q'.tables (Fin.elim0 : Fin 0 → Fin (l+r) → F.K)
    Dom Q'.policy emptyPolicies allow outer
    (by
      intro x y placed e
      change x = outer ∧ y = outer at placed
      rw [placed.1, placed.2]
      exact numberedCycle_typed period Q'.policy edge Q'.selected tag outer cross Q'.placed e)
    table (by
      intro x y placed i hi j hj
      change x = outer ∧ y = outer at placed
      have left : i ∈ Dom outer := placed.1 ▸ hi
      have right : j ∈ Dom outer := placed.2 ▸ hj
      rw [colouredCapCycle_read, (Q.withSupport_retains crossLabel).1, crossRead, Q'.selectedTable]
      exact (tableRead ⟨i,left⟩ ⟨j,right⟩).symm)
  exact {
    count := Q'.count+1
    tables := appendOne Q'.tables table
    policy := appendOne Q'.policy allow
    original := Fin.castAdd 1 Q'.original
    selected := Fin.last Q'.count
    originalTable := (appendOne_old _ _ _).trans Q'.originalTable
    originalPolicy := (appendOne_old _ _ _).trans Q'.originalPolicy
    selectedTable := appendOne_aux _ _
    placed := by rw [appendOne_aux]; exact ⟨rfl,rfl⟩
    access := Q'.access.comp pay }

/-- Use an already paid cross label in exactly the same cap cycle. -/
def PaidNativeSchurBinary.withCapCycleAt
    (Q : D.PaidNativeSchurBinary tag tag A) (period : ℕ)
    (outer : Fin 2) (crossLabel : Fin Q.count) (typedCross : Q.policy crossLabel tag outer) :
    D.PaidNativeSchurBinary outer outer
      (placedCapCycleTableFrom (tag := tag) (A := A) (Q.tables crossLabel) period outer) :=
  Q.payCapCycle period outer crossLabel typedCross _ _ rfl (fun x y => by
    simp only [placedCapCycleTableFrom, Matrix.of_apply, x.property, y.property, and_self, ite_true])

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
