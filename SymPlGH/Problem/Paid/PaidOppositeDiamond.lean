module

public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Problem.PhysicalOppositeDiamond

/-!
# An opposite diamond with a paid chord

The four bundles carry the original cross interaction. The chord
carries a same-shore table from the same paid language. The numbered
outer-cofacial graph supplies the exact opposite-shore field table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal PlanarHom.TypedGadgetAppend
open PlanarHom.PrescribedDomains
open scoped BigOperators Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- The two private centres of the diamond are summed over the
shore of the paid chord. The displayed table retains ambient pins. -/
def paidDiamondTable (A S : Matrix C C K) (domain : Set C) (period : ℕ) : Matrix C C K :=
  oppositeDiamondFieldKernel period (fun j (a : domain) => A a.val j)
    (fun a b : domain => S a.val b.val)

abbrev DiamondPrivate := Bool ⊕ Empty
abbrev DiamondEdges (period : ℕ) := OppositeDiamondEdges period PUnit

abbrev rawDiamond (period : ℕ) : TwoTerminal DiamondPrivate (DiamondEdges period) :=
  expandedOppositeDiamond period TwoTerminal.singleEdge

abbrev PaidOppositeDiamond.vertices := Fintype.equivFin DiamondPrivate
open PaidOppositeDiamond
abbrev PaidOppositeDiamond.edges (period : ℕ) := Fintype.equivFin (DiamondEdges period)

def numberedDiamond (period : ℕ) := (rawDiamond period).reindexInternal vertices (edges period)

def diamondLabels {b : ℕ} (period : ℕ) (cross chord : Fin b)
    (e : Fin (Fintype.card (DiamondEdges period))) : Fin b :=
  Sum.elim (fun _ => cross) (fun _ => chord) ((edges period).symm e)

theorem numberedDiamond_planar (period : ℕ) : PlanarEdgeGadget (numberedDiamond period) :=
  TwoTerminal.reindexInternal_planar _ _ _
    (expandedOppositeDiamond_planarEdgeGadget period TwoTerminal.singleEdge
      StripDrawing.singleEdge.planarEdgeGadget)

private def privatePairEquiv (C : Type) : (DiamondPrivate → C) ≃ C × C where
  toFun η := (η (.inl false), η (.inl true))
  invFun c := Sum.elim (fun b => if b then c.2 else c.1) Empty.elim
  left_inv η := by
    funext v
    rcases v with b | v
    · cases b <;> rfl
    · exact v.elim
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem numberedDiamond_value {bt dt : ℕ}
    (M : Fin bt → Matrix C C K) (D : Fin dt → Set C)
    (cross chord : Fin bt) (tag : Fin dt) (period : ℕ) (x y : C) :
    coloredDomainInteraction (numberedDiamond period) (diamondLabels period cross chord)
      (fun _ => tag) M D x y = paidDiamondTable (M cross) (M chord) (D tag) period x y := by
  let G := rawDiamond period
  let V := vertices
  let E := edges period
  let iso := (V.symm.arrowCongr (Equiv.refl C)).trans (privatePairEquiv C)
  let arms (a b : C) :=
    M cross a x * M cross b x ^ (period - 1) * M cross a y ^ (period - 1) * M cross b y
  unfold coloredDomainInteraction
  calc
    _ = ∑ ab : C × C, indicator (D tag) ab.1 * indicator (D tag) ab.2 *
        (M chord ab.1 ab.2 * arms ab.1 ab.2) := by
      apply Fintype.sum_equiv iso
      intro η
      let τ := (V.symm.arrowCongr (Equiv.refl C)) η
      have read (v : Bool ⊕ DiamondPrivate) :
          extend x y η ((Equiv.refl Bool).sumCongr V v) = extend x y τ v := by
        rcases v with i | v
        · cases i <;> rfl
        · rfl
      have indicators : (∏ v, indicator (R := K) (D tag) (η v)) =
          indicator (D tag) (iso η).1 * indicator (D tag) (iso η).2 := by
        have rename : (∏ v, indicator (R := K) (D tag) (η v)) =
            ∏ v : DiamondPrivate, indicator (R := K) (D tag) (τ v) :=
          Fintype.prod_equiv V.symm _ _ (fun v => congrArg (indicator (R := K) (D tag) ∘ η)
            (V.apply_symm_apply v).symm)
        rw [rename, Fintype.prod_sum_type, Fintype.prod_bool]
        simp [iso, privatePairEquiv, τ, mul_comm]
      rw [indicators]
      congr 1
      have weights :
          (∏ i, M (diamondLabels period cross chord i)
            (extend x y η ((numberedDiamond period).src i))
            (extend x y η ((numberedDiamond period).dst i))) =
            ∏ e : DiamondEdges period, M (Sum.elim (fun _ => cross) (fun _ => chord) e)
              (extend x y τ (G.src e)) (extend x y τ (G.dst e)) := by
        apply Fintype.prod_equiv E.symm
        intro i
        change M (diamondLabels period cross chord i)
          (extend x y η ((Equiv.refl Bool).sumCongr V (G.src (E.symm i))))
          (extend x y η ((Equiv.refl Bool).sumCongr V (G.dst (E.symm i)))) = _
        rw [read, read]
        rfl
      have chordProduct : (∏ e : PUnit, M chord
          (extend x y τ (G.src (.inr e))) (extend x y τ (G.dst (.inr e)))) =
          M chord (τ (.inl false)) (τ (.inl true)) := by
        simp [G, expandedOppositeDiamond, TwoTerminal.singleEdge, oppositeDiamondChordVertex, extend]
      first | rw [weights, Fintype.prod_sum_type] | (rw [weights]; dsimp only; rw [Fintype.prod_sum_type])
      simp only [Sum.elim_inl, Sum.elim_inr, chordProduct, Fintype.prod_sigma]
      simp [G, expandedOppositeDiamond, extend, Fin.prod_univ_succ, oppositeDiamondCopies,
        iso, privatePairEquiv, arms, τ, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by
      unfold paidDiamondTable oppositeDiamondFieldKernel
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum, sum_indicator_domain, arms]

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedBipartiteContext SymPlGH.Reduction.Exact

set_option backward.isDefEq.respectTransparency false in
/-- Pay the literal opposite diamond in a marked typed palette.
The new chord preserves the private domains and every old mark. -/
def paidDiamondAppendStructuredFiniteQuery [Algebra ℚ K] {q b u t dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin t → Set (Fin q)) (B : Fin b → Fin t → Fin t → Prop) (T : Fin u → Fin t → Prop)
    (cross chord : Fin b) (tag other : Fin t) (period : ℕ)
    (crossAt : B cross tag other) (chordAt : B chord tag tag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun s t => s = other ∧ t = other)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (fun s t => s = other ∧ t = other)) T g} =>
        totalEvaluation (appendOne M (paidDiamondTable (M cross) (M chord) (D tag) period))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    (numberedDiamond period) (diamondLabels period cross chord) (fun _ => tag)
    (numberedDiamond_planar period) M U D B T (fun s t => s = other ∧ t = other) other ?_ _ ?_
  · intro x y xy e
    obtain ⟨hx,hy⟩ := xy
    subst x
    subst y
    have read (v : Bool ⊕ DiamondPrivate) : TwoTerminal.extend other other (fun _ => tag)
        ((Equiv.refl Bool).sumCongr vertices v) = TwoTerminal.extend other other (fun _ => tag) v := by
      rcases v with i | v
      · cases i <;> rfl
      · rfl
    change B (diamondLabels period cross chord e)
      (extend other other (fun _ => tag) ((Equiv.refl Bool).sumCongr vertices
        ((rawDiamond period).src ((edges period).symm e))))
      (extend other other (fun _ => tag) ((Equiv.refl Bool).sumCongr vertices
        ((rawDiamond period).dst ((edges period).symm e))))
    rw [read,read]
    unfold diamondLabels
    rcases (edges period).symm e with edge | edge
    · rw [Sum.elim_inl]
      cases order : decide (2 ≤ edge.1.val) <;>
        simpa [expandedOppositeDiamond, extend, order] using crossAt
    · exact chordAt
  · intro _ _ _ i _ j _
    exact numberedDiamond_value _ _ _ _ _ _ i j

namespace TwinPhaseCompletionData.PaidNativeSchurBinary

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation PlanarHom.TypedBipartiteContext

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable {D : TwinPhaseCompletionData F l r c d} {tag other : Fin 2}
variable {S : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

/-- Replace the chord of the actual opposite diamond by the paid
return label. The original block and the new diamond coexist. -/
def oppositeDiamondPayment (Q : D.PaidNativeSchurBinary tag tag S)
    (different : tag ≠ other) (period : ℕ) :
    D.PaidNativeSchurBinary other other (paidDiamondTable D.nativeTable S (crossDomains l r tag) period) := by
  let table := paidDiamondTable (Q.tables Q.original) (Q.tables Q.selected) (crossDomains l r tag) period
  let policy (x y : Fin 2) := x = other ∧ y = other
  refine {
    count := Q.count + 1
    tables := appendOne Q.tables table
    policy := appendOne Q.policy policy
    original := Fin.castAdd 1 Q.original
    selected := Fin.last Q.count
    originalTable := (appendOne_old _ _ _).trans Q.originalTable
    originalPolicy := (appendOne_old _ _ _).trans Q.originalPolicy
    selectedTable := ?_
    placed := ?_
    access := ?_
  }
  · simp only [table, appendOne_aux, Q.originalTable, Q.selectedTable]
  · rw [appendOne_aux]
    exact ⟨rfl, rfl⟩
  · apply Q.access.comp
    exact paidDiamondAppendStructuredFiniteQuery F.planarHomBasis Q.tables
      (fun i : Fin 0 => Fin.elim0 i) (crossDomains l r) Q.policy emptyPolicies
      Q.original Q.selected tag other period (by rw [Q.originalPolicy]; exact different) Q.placed

end TwinPhaseCompletionData.PaidNativeSchurBinary
end SymPlGH.TwoSorted
