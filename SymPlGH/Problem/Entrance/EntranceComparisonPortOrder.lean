module

public import SymPlGH.Problem.Entrance.EntranceSeamIncidences
public import SymPlGH.Problem.CompletedEntrancePlacedComparison

/-!
# Match original fine lane names to the paid comparison's contour

The completed owner reads the two bank input words in reverse and
the old output words in the positive measured order. Each logical
old port still names its original physical transverse lane.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set

def splitBankInputs : Bool × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun p := if p.1 then .inl p.2 else .inr p.2
  invFun := Sum.elim (fun i => (true,i)) (fun i => (false,i))
  left_inv := by rintro ⟨(_|_),i⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem ribbonCapLane_twice {m : ℕ} (back : Bool) (i : Fin m) :
    ribbonCapLane back (ribbonCapLane back i) = i := by
  cases back <;> simp [ribbonCapLane]

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane} (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
  (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e)))
  (width : E × Bool → ℕ)

def splitOldBanks : (Σ s : Bool, Fin (width (e,s))) ≃ Fin (width (e,true)) ⊕ Fin (width (e,false)) where
  toFun
    | ⟨true,i⟩ => .inl (ribbonCapLane (row.reverseCap (comparisonArm G e true)) i)
    | ⟨false,i⟩ => .inr (ribbonCapLane (row.reverseCap (comparisonArm G e false)) i)
  invFun
    | .inl i => ⟨true,ribbonCapLane (row.reverseCap (comparisonArm G e true)) i⟩
    | .inr i => ⟨false,ribbonCapLane (row.reverseCap (comparisonArm G e false)) i⟩
  left_inv := by
    rintro ⟨(_|_),i⟩ <;> simp only [ribbonCapLane_twice]
  right_inv := by
    rintro (i|i) <;> simp only [ribbonCapLane_twice]

/-- The finite local port numbering is read from the original
measured orientation and the actual two whole input intervals. -/
def comparisonPortNumber {n : ℕ} (arity : n = width (e,true) + width (e,false)) :
    EntranceSitePort G width (.inr (.inl e)) ≃ Fin (4+n) :=
  (Equiv.sumCongr (splitBankInputs.trans (finSumFinEquiv.trans Fin.revPerm))
    ((splitOldBanks strip e row width).trans (finSumFinEquiv.trans (finCongr arity.symm)))).trans finSumFinEquiv

/-- The right shared port `i` has comparison port number the reverse of `i` among the first four
    ports. -/
theorem comparisonPortNumber_right {n : ℕ} (arity : n = width (e,true)+width (e,false)) (i : Fin 2) :
    comparisonPortNumber strip e row width arity (.inl (true,i)) = Fin.castAdd n (Fin.castAdd 2 i).rev := rfl

/-- The left shared port `i` has comparison port number the reverse of `2 + i` among the first four
    ports. -/
theorem comparisonPortNumber_left {n : ℕ} (arity : n = width (e,true)+width (e,false)) (i : Fin 2) :
    comparisonPortNumber strip e row width arity (.inl (false,i)) = Fin.castAdd n (Fin.natAdd 2 i).rev := rfl

/-- The old port `i` of the first block has comparison port number `4` plus its ribbon cap lane in
    the first block. -/
theorem comparisonPortNumber_oldFirst {n : ℕ} (arity : n = width (e,true)+width (e,false)) (i : Fin (width (e,true))) :
    comparisonPortNumber strip e row width arity (.inr ⟨true,i⟩) =
      Fin.natAdd 4 (Fin.cast arity.symm (Fin.castAdd _ (ribbonCapLane (row.reverseCap (comparisonArm G e true)) i))) := rfl

/-- The old port `i` of the last block has comparison port number `4` plus the width of the first
    block plus its ribbon cap lane in the last block. -/
theorem comparisonPortNumber_oldLast {n : ℕ} (arity : n = width (e,true)+width (e,false)) (i : Fin (width (e,false))) :
    comparisonPortNumber strip e row width arity (.inr ⟨false,i⟩) =
      Fin.natAdd 4 (Fin.cast arity.symm (Fin.natAdd _ (ribbonCapLane (row.reverseCap (comparisonArm G e false)) i))) := rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)
  {apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip}
  {arity : state.arity = width (e,true)+width (e,false)}
  (placed : PlacedComparisonOnOriginalStrips J strip e row apart width arity)

/-- A wire name at the selected comparison uses both its actual
old lane and the corresponding physical paid graph vertex. -/
theorem comparisonPortNumber_atOriginalLane (s : Bool) (i : Fin (width (e,s))) :
    placed.drawing.point (J.owner.placed.gadget.ports (comparisonPortNumber strip e row width arity (.inr ⟨s,i⟩))) =
      (fineRibbonDrawing strip apart width).point (⟨(e,s),i⟩,s) := by
  cases s
  · rw [comparisonPortNumber_oldLast]
    exact (placed.outputLast (ribbonCapLane (row.reverseCap (comparisonArm G e false)) i)).trans
      (congrArg (fun j => (fineRibbonDrawing strip apart width).point (⟨(e,false),j⟩,false)) (ribbonCapLane_twice _ i))
  · rw [comparisonPortNumber_oldFirst]
    exact (placed.outputFirst (ribbonCapLane (row.reverseCap (comparisonArm G e true)) i)).trans
      (congrArg (fun j => (fineRibbonDrawing strip apart width).point (⟨(e,true),j⟩,true)) (ribbonCapLane_twice _ i))

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
