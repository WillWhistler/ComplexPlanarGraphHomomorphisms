module

public import SymPlGH.Problem.Native.NativeReverseEndCoarse
public import SymPlGH.Problem.NativeFine.NativeFineCoarsePassage
public import SymPlGH.Problem.Native.NativeGradedRightCarryBalancedPassage

/-!
# The actual balanced own passage of a higher carry

The two constructions of the neutral coarse passage agree at
each matched physical colour. Their two action laws and the
same coarse cup commute with the balanced cut. The marked
merge reads the original higher carry at its original grade.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "two" => Fin.append site site
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "U" => H * T.coarseChart
local notation "B" => H * T.neutralChart
local notation "D" => T.neutralCoarseChart
local notation "W" => H * T.carryChart

/-- The marked own passage has its chosen grading, exact
field multiplier, COPY block laws and named fine-class matches. -/
theorem exists_placedHigherOwnCarry
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L)
    (matchL : ∀ y, L *ᵥ Pi.single (y,T.parent (T.fine y)) 1 = Pi.single (T.parent (T.fine y),y) 1)
    (G : MarkedRectangularOperator R two two (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (s : P.field.K) (sLive : s ≠ 0)
    (readG : G.table.map embed = embed s • (orderedProductChart U H * L * (orderedProductChart H U)ᴴ))
    (F : NativeProbeExchange R embed site site H B)
    (matchF : ∀ y, F.exchange *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (wire : MarkedRectangularOperator R site site p[0] p[0])
    (w : P.field.K) (wLive : w ≠ 0)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (copy : MarkedRectangularOperator R site two 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c • (orderedProductChart H H * coordinateCopy (C := I) * Hᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))
    (finiteOne : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays R (operatorContour two two)).Finite) :
    let A := rightCarryPassage T.parent (embed ∘ T.transition) (successiveCarrierPassage L F.exchange)
    ∃ P₁ : MarkedRectangularOperator R two two (Fin.append p[0] p[d]) (Fin.append p[d] p[0]),
      (T.passageScale conj w s F.scale ≠ 0) ∧
      P₁.table.map embed = embed (T.passageScale conj w s F.scale) •
        (orderedProductChart W H * A * (orderedProductChart H W)ᴴ) ∧
      CheckerboardBlockProjections A ∧
      (∀ y, A *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1) ∧
      let Q := T.fusionᴴ * T.fusion
      let body := successiveCarrierPassage L F.exchange
      body * ((1 : Matrix I I ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix I I ℂ)) * body := by
  intro A
  have edgeRead (x y) := (congrArg embed (edge x y)).trans (compatible _)
  have leftRead (m x) := (congrArg embed (left m x)).trans (compatible _)
  have rightRead (m x) := (congrArg embed (right m x)).trans (compatible _)
  obtain ⟨X,_,_,_,rightAction,coarseMatch,cup⟩ := T.exists_reverseEndCoarseExchange
    wire G mirror conj compatible edge left right complete L laws w s wLive sLive readWire readG finiteTwo
  obtain ⟨Y,_,_,fineMatch,leftAction⟩ := T.exists_fineCoarseExchange complete F matchF wire w wLive readWire
    mirror conj compatible edge left right finiteOne
  have xMatch (y : I) := coarseMatch y _ (matchL y)
  let _ : Nonempty C := ‹Nonempty I›.map (T.parent ∘ T.fine)
  have onto (c : C) : ∃ y, T.parent (T.fine y) = c := by
    obtain ⟨tr, ht⟩ := Finset.card_pos.mp ((T.coarseCount c).symm ▸ T.coarsePositive)
    exact ⟨tr,(Finset.mem_filter.mp ht).2⟩
  have equal := (X.eq_of_matchedCoarseRows Y T.physicalNeutralCoarseChart_isometry
    (T.parent ∘ T.fine) onto xMatch fineMatch copy c cLive copyRead mirror conj compatible
    edgeRead leftRead rightRead finiteTwo).1
  rw [equal] at cup
  have blocks : CheckerboardBlockProjections A :=
    T.carryPassage_blocks_of_coarseReads L F.exchange laws (probeExchange_blocks F)
      X Y xMatch fineMatch copy c cLive copyRead mirror conj compatible edgeRead leftRead rightRead
      finiteTwo rightAction leftAction cup
  let last : MarkedRectangularOperator R two two (Fin.append p[0] p[0]) (Fin.append p[0] p[0]) :=
    F.placement.castWordsAndCurrents rfl rfl (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl)
  have lastRead : last.table.map embed = embed F.scale •
      (orderedProductChart B H * F.exchange * (orderedProductChart H B)ᴴ) := by
    rw [show last.table = F.placement.table from table_castWordsAndCurrents _ _ _ _ _]
    exact F.read
  rw [equal] at rightAction
  exact ⟨T.placedPassage wire G last mirror,T.passageScale_ne_zero conj wLive sLive F.scaleLive,
    T.placedPassage_table wire G last mirror conj compatible edgeRead leftRead rightRead
      complete L F.exchange w s F.scale readWire readG lastRead,blocks,
    T.carryPassage_at_matched L F.exchange matchL matchF,
    successiveRightCarry_support_of_coarseActions T.parent (embed ∘ T.transition) T.transitionUnit
      L F.exchange Y.exchange rightAction leftAction cup⟩

end SymPlGH.TwoSorted.NativeCarryChart
