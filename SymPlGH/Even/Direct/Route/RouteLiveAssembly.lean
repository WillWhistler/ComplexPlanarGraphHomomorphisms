module

public import SymPlGH.Even.Direct.Route.RouteLiveData
public import SymPlGH.Even.Direct.Route.RouteRecipeStarts
public import SymPlGH.Even.Direct.Route.RoutePositionsSizes

/-!
# The starts of the reference slots of the merged oracle of the route

Lemmas 14.36 and 14.37, read at the typed datum (Section 14).

The merged oracle of the route reads, after the compressed program, the compact values of the positions with sharing in
their standalone nodes, and at the keys with a rail the stretches of the pieces of their origins moved through the
address map. The nodes of the pieces of the origins are live nodes of the decorated replay (`RouteLiveNode`: the
wrappers of the ports of the rows and the words of the owners), whose letters carry labels of live letters
(`routeLiveLabel_of_node`), and their images in the compressed program carry the same words. So when the compact value
of every key reads letters with the labels of the letters of the value of the key in the instrumented elimination of
the decorated replay, every reference datum of the merged oracle carries the label of a live letter (`routeLiveData`).
With the letters of the words of the owners off the rails carrying labels of starts (`routeRecipeLetters_started`),
the start of every reference slot off the rails is read at its start variable by the start reader of its label
(`routeStartFacts_merged`), the hypothesis `hstart` of `turnsAtValuesK_route` at the merged oracle of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Pieces moved through the address map -/

section Moved

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A key of a list whose values are mapped has the mapped value. -/
theorem lookup_map_values {β γ : Type} (g : β → γ) :
    ∀ (l : List (ℕ × β)) (a : ℕ), (l.map fun t => (t.1, g t.2)).lookup a = (l.lookup a).map g
  | [], _ => rfl
  | (k, v) :: l, a => by
      by_cases h : a = k
      · subst h
        simp [List.lookup]
      · have hb : (a == k) = false := by simpa using h
        simp only [List.map_cons, List.lookup, hb]
        exact lookup_map_values g l a

/-- **A stretch of a moved piece is the image of a stretch of a piece**, its node moved through the address map. -/
theorem exists_piece_of_moved (tab : List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece R))) (off : ℕ) {w : ℕ}
    {b : Bool} {s e : ℕ} {y : Option ℕ}
    (h : (.inr (w, b, s, e, y) : KeyPiece R) ∈ ((moveOrigins tab origs).lookup off).getD []) :
    ∃ w₀, (.inr (w₀, b, s, e, y) : KeyPiece R) ∈ (origs.lookup off).getD [] ∧ w = KeyRuns.phiOf tab w₀ := by
  rw [moveOrigins, lookup_map_values] at h
  cases ho : origs.lookup off with
  | none =>
      rw [ho] at h
      exact absurd h List.not_mem_nil
  | some ps =>
      rw [ho, Option.map_some, Option.getD_some] at h
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp h
      rcases q with s' | ⟨w₀, b₀, s₀, e₀, y₀⟩
      · simp [movePiece] at hqe
      · simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hqe
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hqe
        exact ⟨w₀, hq, rfl⟩

/-- **A node of a program keeps its decorated words when nodes are placed after it.** -/
theorem decoWordAt_append_of_lt (P Q : DecoProgram) {i : ℕ} (hi : i < P.length) (b : Bool) :
    decoWordAt (P ++ Q) i b = decoWordAt P i b := by
  unfold decoWordAt
  rw [DecoProgram.word_append P Q hi]

/-- **Two nodes with one word have the same decorated words in both orientations.** -/
theorem decoWordAt_congr_word {P Q : DecoProgram} {i j : ℕ} (h : P.word i = Q.word j) (b : Bool) :
    decoWordAt P i b = decoWordAt Q j b := by
  unfold decoWordAt
  rw [h]

end Moved

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The live nodes of the respelled state of the route** (Section 14): the wrappers of
the ports of the rows of the nodes and the words of the owner recipes. -/
def RouteLiveNode (p : MacroState) (w : ℕ) : Prop :=
  (∃ v ∈ (respellState p).1.2.2, ∃ e ∈ v.2, w = (routeDeco X p).addrOf (respellState p) e.1) ∨
  ∃ (vi : ℕ) (r : SymPlGH.Record.Direct.Expr), (CutGraph.vertexAt (respellState p) vi).1 = .inr r ∧
    ∃ t ∈ r.addresses, w = (routeDeco X p).raOf (respellState p) t

/-- **The letters of a live node carry labels of live letters.** -/
theorem routeLiveLabel_of_node {p : MacroState} {w : ℕ} (hw : RouteLiveNode X p w) {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) w b) : RouteLiveLabel X p u.2.1 := by
  refine ⟨u, rfl, ?_⟩
  rcases hw with ⟨v, hv, e, he, rfl⟩ | ⟨vi, r, hr, t, ht, rfl⟩
  · exact Or.inl ⟨v, hv, e, he, b, hu⟩
  · exact Or.inr ⟨vi, r, hr, t, ht, b, hu⟩

end Route

end SymPlGH.Record.Direct
