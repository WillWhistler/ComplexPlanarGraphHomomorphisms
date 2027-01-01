module

public import SymPlGH.Problem.Numbered.NumberedDiamondGeometry
public import SymPlGH.Problem.Numbered.NumberedDiamondValue
public import SymPlGH.Problem.Numbered.NumberedDiamondSubstitutionProgram
public import SymPlGH.Problem.Paid.PaidOppositeDiamond

/-!
# The numbered double diamond with a placed chord label

Label zero is the original cross interaction. Label one is the
chosen same-shore chord. Every half-step preserves the chord and
writes the positions and shore indicators of the new centres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteContext (crossPolicy)
open SymPlGH.TypedPendant PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

/-- The actual same-shore chord has a separate label even when
its table was added by a costed prior reduction. -/
def PaidDiamondPolicy (shore : Fin 2) : Fin 2 → Fin 2 → Fin 2 → Prop :=
  ![crossPolicy,fun s t => s = shore ∧ t = shore]

/-- The identical numbered annulus compiler, started at one
literal edge with the selected paid chord's label. -/
def paidMarkedDiamondSample (u period : ℕ) (shore : Fin 2) (n : ℕ) : Template :=
  twoPortTemplate (numberedDoubleDiamondIterate period u shore (identityTemplate (1 : Fin 2)).code n)

/-- A template is a placed marked diamond when it has a legal marked typing under the paid diamond
    policy with the given chord side and current. -/
def PaidMarkedDiamondPlaced {u : ℕ} (T : Fin u → Fin 2 → Prop) (chordSide current : Fin 2) (t : Template) : Prop :=
  ∃ (tag : ℕ → Fin 2) (legal : MarkedTemplateTyping (PaidDiamondPolicy chordSide) T t tag)
      (boundary : t.boundary = 2),
    tag 0 = current ∧ tag 1 = current ∧ TwoTerminal.PlanarEdgeGadget (t.edgeGadget boundary legal.valid)

private theorem paid_marked_diamond_half {u : ℕ} (T : Fin u → Fin 2 → Prop) (chordSide current : Fin 2) (period : ℕ) (positive : 0 < period)
    (t : Template) (placed : PaidMarkedDiamondPlaced T chordSide current t) :
    PaidMarkedDiamondPlaced T chordSide (Fin.rev current) (twoPortTemplate (numberedOppositeDiamond period u current t.code)) := by
  obtain ⟨tag,legal,boundary,left,right,plane⟩ := placed
  let next := numberedOppositeDiamond_typing_palette (b := 1) (PaidDiamondPolicy chordSide) T rfl
    period t boundary tag current left right legal
  refine ⟨_,next,rfl,rfl,rfl,?_⟩
  exact numberedOppositeDiamond_planar_palette period u current t positive boundary legal.valid next.valid plane

/-- All depths use the same marked two-label palette and preserve
the edge-gadget drawing at the original ordered terminals. -/
theorem paidMarkedDiamondSample_placed {u : ℕ} (T : Fin u → Fin 2 → Prop)
    (period : ℕ) (positive : 0 < period) (shore : Fin 2) (n : ℕ) :
    PaidMarkedDiamondPlaced T shore shore (paidMarkedDiamondSample u period shore n) := by
  let seed := identityTemplate (1 : Fin 2)
  let sample (k : ℕ) := numberedDoubleDiamondIterate period u shore seed.code k
  have reset (k : ℕ) : 2 ≤ (sample k).vertices :=
    (numberedDoubleDiamondIterate_valid_palette (b := 1) period u shore seed.code (by decide)
      (ofColoredTwoTerminal_valid _ _) k).1
  change PaidMarkedDiamondPlaced T shore shore (twoPortTemplate (sample n))
  induction n with
  | zero =>
    change PaidMarkedDiamondPlaced T shore shore seed
    have allowed : PaidDiamondPolicy shore 1 shore shore := ⟨rfl,rfl⟩
    obtain ⟨tag,typed,left,right⟩ := identityTemplate_typed (ut := u) (PaidDiamondPolicy shore) 1 shore shore allowed
    have legal : MarkedTemplateTyping (PaidDiamondPolicy shore) T seed tag := by
      refine ⟨ofColoredTwoTerminal_valid _ _,?_,typed.edges,?_⟩
      · simp [seed,identityTemplate,ofColoredTwoTerminal,ofColoredFinGraph]
      · simp [seed,identityTemplate,ofColoredTwoTerminal,ofColoredFinGraph]
    exact ⟨tag,legal,rfl,left,right,ofColoredTwoTerminal_planar _ _ singleFinEdge_planar⟩
  | succ n ih =>
    have first := paid_marked_diamond_half T shore shore period positive (twoPortTemplate (sample n)) ih
    rw [twoPortTemplate_code_of_ports _ (reset n)] at first
    let middle := numberedOppositeDiamond period u shore (sample n)
    have rest := paid_marked_diamond_half T shore (Fin.rev shore) period positive (twoPortTemplate middle) first
    rw [twoPortTemplate_code_of_ports middle (by change 2 ≤ (sample n).vertices+2; omega)] at rest
    have step : sample (n+1) = numberedOppositeDiamond period u (Fin.rev shore) middle := by
      unfold sample numberedDoubleDiamondIterate
      rw [Function.iterate_succ_apply']
      rfl
    rw [step]
    simpa only [Fin.rev_rev] using rest

variable {C K : Type} [Fintype C] [Field K]

/-- One numbered layer contracts the existing chord against the
original zero-label arms and the two written shore indicators. -/
theorem numberedMarkedOppositeDiamond_interaction_of_domains {b u : ℕ}
    (period : ℕ) (shore : Fin 2) (t : Template) (boundary : t.boundary = 2) (valid : t.code.Valid (b+1) (u+2))
    (M : Fin (b+1) → Matrix C C K) (U : Fin u → C → K) (D : Fin 2 → Set C) (x y : C) :
    templateInteraction (twoPortTemplate (numberedOppositeDiamond period u shore t.code)) M (extendedUnaries U D) x y =
      paidDiamondTable (M 0) (templateInteraction t M (extendedUnaries U D)) (D shore) period x y := by
  rw [numberedOppositeDiamond_interaction_palette period shore t boundary valid M (extendedUnaries U D)]
  let value := templateInteraction t M (extendedUnaries U D)
  have mark : (extendedUnaries U D) (Fin.natAdd u shore) = indicator (R := K) (D shore) := by
    simp only [extendedUnaries,Fin.addCases_right]
  simp only [mark]
  unfold paidDiamondTable oppositeDiamondFieldKernel
  let f (a b : C) := numberedDiamondArmWeight period (M 0) x y a b * value a b
  calc
    _ = ∑ a, indicator (D shore) a * ∑ b, indicator (D shore) b * f a b := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      simp only [f,value]
      ring
    _ = ∑ a : D shore, ∑ b : D shore, f a.val b.val := by
      simp only [sum_indicator_domain]
    _ = _ := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      simp only [f,numberedDiamondArmWeight,value]
      ring

/-- The packet at each depth reads two successive field kernels
on the same numbered physical colour domains as the seed. -/
theorem paidMarkedDiamondSample_succ_value {u : ℕ}
    (period : ℕ) (shore : Fin 2) (M : Fin 2 → Matrix C C K)
    (U : Fin u → C → K) (D : Fin 2 → Set C) (n : ℕ) :
    templateInteraction (paidMarkedDiamondSample u period shore (n+1)) M (extendedUnaries U D) =
      paidDiamondTable (M 0) (paidDiamondTable (M 0)
        (templateInteraction (paidMarkedDiamondSample u period shore n) M (extendedUnaries U D)) (D shore) period)
        (D shore.rev) period := by
  let seed := (identityTemplate (1 : Fin 2)).code
  let earlier := numberedDoubleDiamondIterate period u shore seed n
  let middle := numberedOppositeDiamond period u shore earlier
  have old := numberedDoubleDiamondIterate_valid_palette (b := 1) period u shore seed (by decide)
    (ofColoredTwoTerminal_valid _ _) n
  have midValid := numberedOppositeDiamond_valid_palette period u shore earlier old.1 old.2
  have oldCode := twoPortTemplate_code_of_ports earlier old.1
  have midCode := twoPortTemplate_code_of_ports middle (by change 2 ≤ earlier.vertices+2; omega)
  have run : numberedDoubleDiamondIterate period u shore seed (n+1) =
      numberedOppositeDiamond period u shore.rev middle := by
    unfold numberedDoubleDiamondIterate
    rw [Function.iterate_succ_apply']
    rfl
  ext x y
  change templateInteraction (twoPortTemplate (numberedDoubleDiamondIterate period u shore seed (n+1))) M (extendedUnaries U D) x y = _
  rw [run,← midCode]
  rw [numberedMarkedOppositeDiamond_interaction_of_domains period shore.rev (twoPortTemplate middle) rfl
    (by rwa [midCode]) M U D]
  congr 2
  ext a b
  change templateInteraction (twoPortTemplate middle) M (extendedUnaries U D) a b = _
  rw [show middle = numberedOppositeDiamond period u shore (twoPortTemplate earlier).code by rw [oldCode]]
  exact numberedMarkedOppositeDiamond_interaction_of_domains period shore (twoPortTemplate earlier) rfl
    (by rw [oldCode]; exact old.2) M U D a b

/-- Depth zero reads exactly the selected chord label. -/
theorem paidMarkedDiamondSample_zero_value {u : ℕ} [Algebra ℚ K]
    (period : ℕ) (shore : Fin 2) (M : Fin 2 → Matrix C C K)
    (U : Fin u → C → K) (D : Fin 2 → Set C) :
    templateInteraction (paidMarkedDiamondSample u period shore 0) M (extendedUnaries U D) = M 1 := by
  change templateInteraction (identityTemplate (1 : Fin 2)) M (extendedUnaries U D) = M 1
  exact identityTemplate_signature _ _ _

/-- The numbered sample in a language without ordinary unary marks. -/
def paidDiamondSample (period : ℕ) (shore : Fin 2) (n : ℕ) : Template :=
  paidMarkedDiamondSample 0 period shore n

local notation "U" D => extendedUnaries (Fin.elim0 : Fin 0 → C → K) D

/-- The interaction of the next diamond sample is obtained from the previous one by two diamond
    steps, on the given shore and then on the opposite shore. -/
theorem paidDiamondSample_succ_value
    (period : ℕ) (shore : Fin 2) (M : Fin 2 → Matrix C C K) (D : Fin 2 → Set C) (n : ℕ) :
    templateInteraction (paidDiamondSample period shore (n+1)) M (U D) =
      paidDiamondTable (M 0) (paidDiamondTable (M 0)
        (templateInteraction (paidDiamondSample period shore n) M (U D)) (D shore) period)
        (D shore.rev) period :=
  paidMarkedDiamondSample_succ_value period shore M Fin.elim0 D n

/-- The interaction of the zeroth diamond sample is the second table. -/
theorem paidDiamondSample_zero_value [Algebra ℚ K]
    (period : ℕ) (shore : Fin 2) (M : Fin 2 → Matrix C C K) (D : Fin 2 → Set C) :
    templateInteraction (paidDiamondSample period shore 0) M (U D) = M 1 :=
  paidMarkedDiamondSample_zero_value period shore M Fin.elim0 D

/-- The ordinary unary tables are unused by the annulus itself. -/
theorem paidMarkedDiamondSample_value_eq {u : ℕ} [Algebra ℚ K]
    (period : ℕ) (shore : Fin 2) (M : Fin 2 → Matrix C C K) (marks : Fin u → C → K)
    (D : Fin 2 → Set C) (n : ℕ) :
    templateInteraction (paidMarkedDiamondSample u period shore n) M (extendedUnaries marks D) =
      templateInteraction (paidDiamondSample period shore n) M (extendedUnaries Fin.elim0 D) := by
  induction n with
  | zero => rw [paidMarkedDiamondSample_zero_value, paidDiamondSample_zero_value]
  | succ n ih => rw [paidMarkedDiamondSample_succ_value, paidDiamondSample_succ_value, ih]

end SymPlGH.TwoSorted
