module

public import SymPlGH.Even.Direct.EnclosedSeed
public import SymPlGH.Even.Direct.EnclosedBudget
public import SymPlGH.Even.Direct.Route.RouteShapesClosed
public import SymPlGH.Even.Direct.PositionsFarSizes

/-!
# The enclosed strands, the letters keyed by their own copies and the circle cuts at the design of the route

Lemmas 14.23, 14.34, 14.36 and 14.37 (Lemma 14.34:
every strand has a chosen start, at an end or at a cut of a circle; the program has polynomial size).

At the design of the route at its constants, the cores of tags 0, 1 and 2 add no enclosed strand, the retirement adds
at most six times the bound on the encoded length of the good states, and the seed has polynomially many. So when the
cores of tags 3 and 4 add polynomially many enclosed strands, the enclosed strands of the respelled final states are
polynomially many (`routeEnclosedAt_of_halves`). The respelled final states carry the facts of the terminal segments,
so the letters keyed by their own copies are polynomially many (`routeRepLettersAt_of_halves`), as are the circle cuts
of every rail, the cut list without a rail among them (`routeNoRailCutsAt_of_halves`), each covered by the unary bound
of a budget program of the input (`routeRepLettersBudgetAt_of_halves`, `routeNoRailCutsBudgetAt_of_halves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner
open scoped NumberField BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

local notation "Tb" => routeTable X (routeTyping X)

/-- **The enclosed strands of the respelled final states of the route are polynomially many** (Lemmas 14.23 and 14.34)
when the cores of tags 3 and 4 add polynomially many: the cores of tags 0, 1 and 2 add none, the retirement at most six
times the bound on the encoded length of the good states, and the seed has polynomially many. -/
theorem routeEnclosedAt_of_halves {B₃ B₄ : Input D → ℕ} (hB₃ : PolynomiallyBoundedBy B₃ (InputBits D).size)
    (hB₄ : PolynomiallyBoundedBy B₄ (InputBits D).size)
    (h₃ : RouteEnclosedHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) B₃ 3)
    (h₄ : RouteEnclosedHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) B₄ 4) :
    EnclosedPolynomial (routeDesignAt X d Cp finite) (routeCutListOne X) (routeCutTsrc X) := by
  have halves := route_core_halves_at X d Cp finite
  have h0 : RouteEnclosedHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) (fun x => B₃ x + B₄ x) 0 :=
    routeEnclosedHalf_tag0 X (routeC_bounds X d).2.1
      (fun s step => replayDesign_core0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step) (routeLam_tag1 X (routeΛ_bounds X).1) _
  have h1 : RouteEnclosedHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) (fun x => B₃ x + B₄ x) 1 :=
    routeEnclosedHalf_tag1 X (routeReplayLedger X d).lt (routeDesign_core1 X _ _ _ _ _ _ _ _ _ _ _) _
  have h2 : RouteEnclosedHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) (fun x => B₃ x + B₄ x) 2 :=
    routeEnclosedHalf_tag2 X (routeReplayLedger X d).lt _ (fun s step => tag2CP_run _ _ s step) (halves 2) _
  have hall : ∀ t, RouteEnclosedHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite)
      (fun x => B₃ x + B₄ x) t := by
    intro t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
    · exact h₃.mono X fun x => Nat.le_add_right _ _
    · exact h₄.mono X fun x => Nat.le_add_left _ _
  have hB : PolynomiallyBoundedBy (fun x => B₃ x + B₄ x + 6 * ((routeDesignAt X d Cp finite).coefficient *
      ((InputBits D).size x + 1) ^ (routeDesignAt X d Cp finite).degree)) (InputBits D).size :=
    (hB₃.add hB₄).add ⟨6 * (routeDesignAt X d Cp finite).coefficient, (routeDesignAt X d Cp finite).degree,
      fun x => le_of_eq (Nat.mul_assoc 6 _ _).symm⟩
  refine countPolynomial_of_moves (routeMovesAt X d Cp finite) (enclosedCountOf (routeCutListOne X) (routeCutTsrc X))
    _ hB (routeSeedEnclosed X Cp rfl _ _) ?_
  intro x clock active cut s good den
  obtain ⟨g₁, w₁, -⟩ := halves cut.physicalTag x clock active cut rfl s good den
  have col : (liveMapAt (fun x => dartShore x) x (clock + 1)).Coloured :=
    liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  obtain ⟨good', den', -⟩ := (routeMovesAt X d Cp finite).step x clock active cut s good den
  have fit := (routeMovesAt X d Cp finite).fits x (clock + 1) _ (by omega) good'
  rw [DirectDesign.move_run, routeDesignClosed_retire X d Cp finite _ _ _ col _ _ _ w₁ g₁.nested] at den' fit ⊢
  have hr := enclosedCountOf_retireAll_le X (routeLetters X).K.complexEmbedding (routeLetters X).star_emb
    (routeIslands X) (routeIslandCandidates X) (routeOldWordCubes X) (routeDecoders_apart X) col w₁ den'
  have hc := hall cut.physicalTag x clock active cut rfl s good den
  beta_reduce at hc
  set u := ((routeDesignAt X d Cp finite).core cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩) with hu
  have ho : ((Tb).retireAll (routeExtraction X) (routeIslands X) u.1).objectCount ≤
      (directStateBits macroStateBits (routeReplayLedger X d).G (routeReplayLedger X d).k).size
        (((Tb).retireAll (routeExtraction X) (routeIslands X) u.1, u.2) :
          DirectState MacroState (routeReplayLedger X d).G (routeReplayLedger X d).k) := by
    have := stateMeasure_le_size (((Tb).retireAll (routeExtraction X) (routeIslands X) u.1, u.2) :
      DirectState MacroState (routeReplayLedger X d).G (routeReplayLedger X d).k)
    unfold stateMeasure at this
    exact le_trans (Nat.le_add_right _ _) this
  omega

/-- **The respelled final states of the route carry the facts of the terminal segments** (Lemmas 14.23 and 14.37). -/
theorem routeFinal_segFacts (x : Input D) :
    SegFacts (routeCutListOne X) (routeCutTsrc X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1) := by
  have den := routeFinal_denotes X d Cp finite x
  have good := routeFinal_good X d Cp finite x
  exact route_seg_facts X (terminalState_of_denotes (liveMapAt_final_count (fun x => dartShore x) x) den)
    (probesWithin_of_denotes den) good.typed good.anchored.labels.1

end SymPlGH.Record.Direct
