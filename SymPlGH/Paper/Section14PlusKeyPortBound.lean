module

public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14RecordKitValues

/-!
# A uniform bound on the ports of the discs of `D⁺` (Section 14.10, after Lemma 14.43, 'A port is bounded')

A bounded port is a string of at most four colour wires and at most four displacement wires (`PortWires`). At the
matrix of the datum a colour wire is one letter and the word of a wire type is a padded string, a word of a field or a
vacuum letter, of which there are finitely many, fixed with the datum (`routeWlBound`). So every bounded port has
at most `4 + 4 B` letters for a bound `B` fixed with the datum (`portWires_length_le`, `plusPortBound`), and the ports of
the family of the disc of a node are bounded by it at every input (`plusFamilyPorts_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
  SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

/-! ## Bounded strings of parts -/

/-- **A string of parts of bounded lengths**: when every colour part has one letter and every other part at most `B`
letters, the string has at most as many letters as colour parts plus `B` times the other parts. -/
theorem flatten_length_le_countP {p : List Letter → Prop} [DecidablePred p] {B : ℕ} :
    ∀ parts : List (List Letter), (∀ q ∈ parts, (p q → q.length = 1) ∧ (¬ p q → q.length ≤ B)) →
      parts.flatten.length ≤ parts.countP (fun q => decide (p q)) + B * parts.countP (fun q => !decide (p q))
  | [], _ => by simp
  | q :: rest, h => by
      have ih := flatten_length_le_countP rest fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      obtain ⟨h1, h2⟩ := h q (List.mem_cons_self ..)
      rw [List.flatten_cons, List.length_append, List.countP_cons, List.countP_cons]
      by_cases hq : p q
      · simp only [hq, decide_true, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero]
        rw [h1 hq]
        omega
      · simp only [hq, decide_false, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
        have := h2 hq
        rw [Nat.mul_add, Nat.mul_one]
        omega

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The words of the wire types at the matrix of the datum -/

/-- **Every letter of the catalogue at the matrix of the datum spells a word of at most `routeWlBound` letters.** -/
theorem concreteCat_wl_length_le (a : Letter) : ((concreteCat X).wl a).length ≤ routeWlBound X := by
  change (SymPlGH.Paper.Section14Record.flatLetter (routeWl X) a).length ≤ _
  unfold SymPlGH.Paper.Section14Record.flatLetter
  split_ifs
  · simp only [WordNode.dualWord, List.length_map, List.length_reverse]
    exact routeWl_length_le X a.1
  · exact routeWl_length_le X a.1

/-- **The bound of the ports** of the discs of `D⁺`: four colour wires and four wire types. -/
def plusPortBound : ℕ := 4 + 4 * routeWlBound X

/-- **A bounded port has at most `plusPortBound` letters** (Section 14.10, 'A port is bounded'). -/
theorem portWires_length_le {K : RecordKit} {p : Word} (h : PortWires (concreteCat X) K p) :
    p.length ≤ plusPortBound X := by
  classical
  obtain ⟨parts, rfl, hparts, hc, hw⟩ := h
  have hb := flatten_length_le_countP (p := ColourPart (concreteCat X)) (B := routeWlBound X) parts
    fun q hq => ⟨fun ⟨s, c, e⟩ => by rw [e]; rfl, fun hnc => by
      rcases hparts q hq with hcol | ⟨w, rfl⟩
      · exact absurd hcol hnc
      · exact concreteCat_wl_length_le X _⟩
  have e1 : parts.countP (fun q => decide (ColourPart (concreteCat X) q)) ≤ 4 := by convert hc
  have e2 : parts.countP (fun q => !decide (ColourPart (concreteCat X) q)) ≤ 4 := by convert hw
  unfold plusPortBound
  refine le_trans hb (le_trans (Nat.add_le_add e1 (Nat.mul_le_mul_left (routeWlBound X) e2)) ?_)
  rw [Nat.mul_comm]

/-- **The ports of the family of a disc are bounded uniformly** (Section 14.10, 'A port is bounded'; Lemma 14.43): when
every disc of the family has a bounded port, every port has at most `plusPortBound` letters, a bound fixed with the
datum. -/
theorem plusFamilyPorts_le {K : RecordKit}
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (h : ∀ e ∈ Δ.family, PortWires (concreteCat X) K e.1.port) :
    ∀ e ∈ Δ.family, e.1.port.length ≤ plusPortBound X :=
  fun e he => portWires_length_le X (h e he)

end SymPlGH.Paper.Section14Record
