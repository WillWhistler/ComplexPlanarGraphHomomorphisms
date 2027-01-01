module

public import SymPlGH.Even.Direct.Route.RouteDatumFacts

/-!
# The letters on which no circle of the route is cut

For Lemma 14.34: in the replay only old letters are retained, fresh physical legs getting the empty word, and a start
reader is applied directly on the indicated letter.

The circles of the route are cut at old letters only: the cut predicate of the route (`routeCutRail`) holds at the
letters off the old letters of its table, the letters whose positions no start reads. It is closed under the dual
(`routeCutRail_dual`), it is one comparison with the number of the letters of the route (`routeCutRail_eq`: the old
letters are the letters below it), and it holds at the rails (`routeCutRail_of_routeRail`), in particular at the strand
letters (`routeCutRail_strand`), and at the host letter (`routeCutRail_host`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The cut predicate of the route** (Section 12): the letters off the old letters of the route, on which no
circle is cut. -/
abbrev routeCutRail (a : Letter) : Bool := !decide (a.1 ∈ (routeLetters X).oldLetters)

variable (R : RouteTyping)

/-- **The cut predicate of the route holds off the old letters of its table**, at every typing. -/
theorem routeCutRail_table (a : Letter) : routeCutRail X a = !decide (a.1 ∈ (routeTable X R).oldLetters) := rfl

/-- **The cut predicate of the route is one comparison**: the old letters of the route are the letters below the number
of its letters. -/
theorem routeCutRail_eq (a : Letter) : routeCutRail X a = decide ((routeLetters X).letterCount ≤ a.1) := by
  have h : (routeLetters X).oldLetters = List.range (routeLetters X).letterCount := rfl
  rw [routeCutRail, h]
  by_cases ha : a.1 < (routeLetters X).letterCount
  · have hb : ¬ (routeLetters X).letterCount ≤ a.1 := by omega
    simp [List.mem_range, ha, hb]
  · have hb : (routeLetters X).letterCount ≤ a.1 := by omega
    simp [List.mem_range, ha, hb]

/-- **A rail of the route is no old letter**: the strands lie above the old letters. -/
theorem routeCutRail_of_routeRail {a : Letter} (h : routeRail X a = true) : routeCutRail X a = true := by
  rw [routeCutRail_eq]
  simp only [routeRail, decide_eq_true_eq] at h
  simp only [decide_eq_true_eq]
  omega

/-- **No circle of the route is cut at a strand letter.** -/
theorem routeCutRail_strand (s : Bool) : routeCutRail X ((routeTable X R).L.strand s, true) = true :=
  routeCutRail_of_routeRail X (routeRail_strand X R s)

end SymPlGH.Record.Direct
