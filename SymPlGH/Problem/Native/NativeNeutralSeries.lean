module

public import SymPlGH.Problem.PhysicalOppositeDiamondQuery
public import PlanarHom.TwoTerminalSeriesDegree
public import PlanarHom.TwoTerminalSeriesStrip

/-!
# Neutral marked returns under series gluing

The newly private junction is assigned the unit weight on its shore.
Each original private vertex keeps its mark word. The joined degrees
add, so empty junction words are legal at neutral terminals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical BigOperators

/-- Series composition sums the common colour with one field at the
junction, restricted to the common shore. -/
theorem privateMarkedPhysicalSum_series
    {I J E D L R F : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype D]
    [Fintype L] [Fintype R] [CommSemiring F]
    {G : TwoTerminal I E} {H : TwoTerminal J D} {a b c : Bool}
    (g : ShoreTyped G a b) (h : ShoreTyped H b c) (A : Matrix L R F)
    (first : I → L ⊕ R → F) (second : J → L ⊕ R → F) (junction : L ⊕ R → F)
    (x y : L ⊕ R) :
    (g.series h).privateMarkedPhysicalSum A (Sum.elim (fun _ => junction) (Sum.elim first second)) x y =
      ∑ k : L ⊕ R, g.privateMarkedPhysicalSum A first x k *
        (if sumColourShore k = b then junction k else 0) *
        h.privateMarkedPhysicalSum A second k y := by
  classical
  let _ : DecidableEq ((PUnit : Type) ⊕ (I ⊕ J)) := Classical.decEq _
  let _ : DecidableEq (I ⊕ J) := Classical.decEq _
  let _ : DecidableEq (PUnit : Type) := Classical.decEq _
  unfold privateMarkedPhysicalSum
  let term (γ : (PUnit : Type) ⊕ (I ⊕ J) → L ⊕ R) :=
    (∏ i, if sumColourShore (γ i) = (g.series h).side (.inr i)
      then Sum.elim (fun _ => junction) (Sum.elim first second) i (γ i) else 0) *
    ∏ e, symmetricShoreTable A (extend x y γ ((G.series H).src e))
      (extend x y γ ((G.series H).dst e))
  rw [sum_colorings_sum]
  calc
    _ = ∑ k : L ⊕ R, ∑ τ : I ⊕ J → L ⊕ R, term (Sum.elim (fun _ => k) τ) := by
      apply Finset.sum_equiv (Equiv.funUnique (PUnit : Type) (L ⊕ R))
      · simp
      · intro μ _
        congr 1
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sum_colorings_sum]
      simp only [term, Fintype.prod_sum_type, Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr,
        ShoreTyped.series, seriesSide, TwoTerminal.series, extend_seriesLeft, extend_seriesRight,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ac_rfl


/-- The open endpoint grades are unchanged, and the new junction has
grade zero. The other marked degrees are retained. -/
theorem series_neutral_residues
    {I J E D : Type} {G : TwoTerminal I E} {H : TwoTerminal J D}
    [Fintype E] [Fintype D] {q r : ℕ} {P : Presentation r q} (R : ResiduePalette P)
    {side : Bool} (g : ShoreTyped G side side) (h : ShoreTyped H side side)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (moreLeft : J → List (Fin P.leftFields.length)) (moreRight : J → List (Fin P.rightFields.length))
    (gNeutral : ∀ b, (if side then R.leftOrder else R.rightOrder) ∣ G.degree (.inl b))
    (hNeutral : ∀ b, (if side then R.leftOrder else R.rightOrder) ∣ H.degree (.inl b))
    (gMarks : g.PrivateResidueLaw R left right) (hMarks : h.PrivateResidueLaw R moreLeft moreRight) :
    (∀ b, (if side then R.leftOrder else R.rightOrder) ∣ (G.series H).degree (.inl b)) ∧
      (g.series h).PrivateResidueLaw R
        (Sum.elim (fun _ => []) (Sum.elim left moreLeft))
        (Sum.elim (fun _ => []) (Sum.elim right moreRight)) := by
  refine ⟨?_, ?_⟩
  · intro b
    cases b
    · have hd : (G.series H : TwoTerminal (PUnit ⊕ (I ⊕ J)) (E ⊕ D)).degree
          (.inl false) = G.degree (.inl false) := by
        simpa [seriesLeft] using (degree_seriesLeft G H (.inl false))
      rw [hd]
      exact gNeutral false
    · have hd : (G.series H : TwoTerminal (PUnit ⊕ (I ⊕ J)) (E ⊕ D)).degree
          (.inl true) = H.degree (.inl true) := by
        simpa [seriesRight] using (degree_seriesRight G H (.inl true))
      rw [hd]
      exact hNeutral true
  · rintro (u | i | j)
    · cases u
      have hd : (G.series H : TwoTerminal (PUnit ⊕ (I ⊕ J)) (E ⊕ D)).degree
          (.inr (.inl PUnit.unit)) = G.degree (.inl true) + H.degree (.inl false) := by
        simpa [seriesLeft] using (degree_seriesLeft G H (.inl true))
      have hz := Nat.dvd_add (gNeutral true) (hNeutral false)
      cases side
      · change 0 % R.rightOrder = _
        rw [hd, Nat.zero_mod]
        exact (Nat.mod_eq_zero_of_dvd (show R.rightOrder ∣ _ from hz)).symm
      · change 0 % R.leftOrder = _
        rw [hd, Nat.zero_mod]
        exact (Nat.mod_eq_zero_of_dvd (show R.leftOrder ∣ _ from hz)).symm
    · have hd : (G.series H : TwoTerminal (PUnit ⊕ (I ⊕ J)) (E ⊕ D)).degree
          (.inr (.inr (.inl i))) = G.degree (.inr i) := by
        simpa [seriesLeft] using (degree_seriesLeft G H (.inr i))
      simp only [ShoreTyped.series, seriesSide, Sum.elim_inr, Sum.elim_inl]
      rw [hd]
      exact gMarks i
    · have hd : (G.series H : TwoTerminal (PUnit ⊕ (I ⊕ J)) (E ⊕ D)).degree
          (.inr (.inr (.inr j))) = H.degree (.inr j) := by
        simpa [seriesRight] using (degree_seriesRight G H (.inr j))
      simp only [ShoreTyped.series, seriesSide, Sum.elim_inr]
      rw [hd]
      exact hMarks j

end SymPlGH.TwoSorted.ShoreTyped

namespace SymPlGH.TwoSorted

open PlanarHom (TwoTerminal)
open scoped Classical BigOperators Matrix

/-- A fixed actual return over a degree-residue palette. Its
terminals are both neutral on the given shore. -/
structure NativeNeutralReturn {q r : ℕ} (P : Presentation r q)
    (R : ResiduePalette P) (side : Bool) where
  Private : Type
  Edges : Type
  privateFinite : Fintype Private
  edgeFinite : Fintype Edges
  graph : TwoTerminal Private Edges
  typed : ShoreTyped graph side side
  planar : TwoTerminal.PlanarEdgeGadget graph
  left : Private → List (Fin P.leftFields.length)
  right : Private → List (Fin P.rightFields.length)
  neutral : letI := edgeFinite
    ∀ b, (if side then R.leftOrder else R.rightOrder) ∣ graph.degree (.inl b)
  legal : letI := edgeFinite
    typed.PrivateResidueLaw R left right

namespace NativeNeutralReturn

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P} {side : Bool}

/-- The basis on the declared shore. -/
abbrev Colours (q r : ℕ) (side : Bool) : Type :=
  match side with
  | false => Fin q
  | true => Fin r

/-- The declared shore basis embedded in the sum of both bases. -/
def colour {q r : ℕ} (side : Bool) : Colours q r side → Fin q ⊕ Fin r :=
  match side with
  | false => Sum.inl
  | true => Sum.inr

/-- The actual return table, evaluated in the original field. -/
def table (g : NativeNeutralReturn P R side) :
    Matrix (Colours q r side) (Colours q r side) P.field.K := by
  letI := g.privateFinite
  letI := g.edgeFinite
  exact fun x y => g.typed.privateMarkedPhysicalSum (fun j a => P.block a j)
    (ShoreTyped.privateMarkWeight P g.left g.right) (colour side x) (colour side y)

/-- The joined return has a single unmarked private junction, with the
two original private blocks and their words unchanged. -/
def series (g h : NativeNeutralReturn P R side) : NativeNeutralReturn P R side := by
  letI := g.privateFinite
  letI := g.edgeFinite
  letI := h.privateFinite
  letI := h.edgeFinite
  have residues := ShoreTyped.series_neutral_residues R g.typed h.typed
    g.left g.right h.left h.right g.neutral h.neutral g.legal h.legal
  exact {
    Private := PUnit ⊕ (g.Private ⊕ h.Private)
    Edges := g.Edges ⊕ h.Edges
    privateFinite := inferInstance
    edgeFinite := inferInstance
    graph := g.graph.series h.graph
    typed := g.typed.series h.typed
    planar := g.planar.series h.planar
    left := Sum.elim (fun _ => []) (Sum.elim g.left h.left)
    right := Sum.elim (fun _ => []) (Sum.elim g.right h.right)
    neutral := residues.1
    legal := residues.2
  }

/-- The row-to-row table of a unit-weight series junction is the
matrix product in the supplied exact field. -/
theorem table_series_row (g h : NativeNeutralReturn P R true) :
    (g.series h).table = g.table * h.table := by
  let _ : Fintype g.Private := g.privateFinite
  let _ : Fintype g.Edges := g.edgeFinite
  let _ : Fintype h.Private := h.privateFinite
  let _ : Fintype h.Edges := h.edgeFinite
  funext x y
  have weights :
      ShoreTyped.privateMarkWeight P (Sum.elim (fun _ : PUnit => []) (Sum.elim g.left h.left))
        (Sum.elim (fun _ : PUnit => []) (Sum.elim g.right h.right)) =
      Sum.elim (fun _ _ => 1)
        (Sum.elim (ShoreTyped.privateMarkWeight P g.left g.right)
          (ShoreTyped.privateMarkWeight P h.left h.right)) := by
    funext v a
    rcases v with (v | v | v) <;> rcases a with (a | a) <;> rfl
  change (g.typed.series h.typed).privateMarkedPhysicalSum (fun j a => P.block a j)
    (ShoreTyped.privateMarkWeight P (Sum.elim (fun _ : PUnit => []) (Sum.elim g.left h.left))
        (Sum.elim (fun _ : PUnit => []) (Sum.elim g.right h.right)))
    (.inr x) (.inr y) = _
  rw [weights]
  refine (ShoreTyped.privateMarkedPhysicalSum_series g.typed h.typed (fun j a => P.block a j)
    (ShoreTyped.privateMarkWeight P g.left g.right) (ShoreTyped.privateMarkWeight P h.left h.right)
    (fun _ => 1) (.inr x) (.inr y)).trans ?_
  rw [Fintype.sum_sum_type, Matrix.mul_apply]
  simp only [sumColourShore, Bool.false_eq_true, ite_false, ite_true, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, mul_one]
  rfl

end NativeNeutralReturn
end SymPlGH.TwoSorted

namespace SymPlGH.GHStatement

open SymPlGH.TwoSorted
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Reduction.Exact (StructuredFiniteQuery)
open scoped BigOperators Matrix

end SymPlGH.GHStatement
