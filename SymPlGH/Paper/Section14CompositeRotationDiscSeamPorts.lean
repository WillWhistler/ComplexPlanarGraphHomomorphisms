module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamClosed
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRelR
public import SymPlGH.Paper.Section14PlusDiscList
public import SymPlGH.Paper.Section14PlusKeyPortBound

@[expose] public section

/-!
# The ports of the family of the disc with the seams (Section 14.10, Lemma 14.43)

Every disc of the family of a disc with seams inserted has a port at most one letter longer than the port of a disc of
the family of the disc without them (`SeamRel2.port_le`): the discs built alike have equal ports, the first local tensor
of a seam has the port of the wrap below it, and the second local tensor has a port at most one letter longer, the
first local tensor mapping the colour wires of a side to a wire spelled `(M, true)` or back. So at every outcome of the
run the ports of the pruned family of the disc with the seams of the root are bounded uniformly (`discEntryPort_le'`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {Q₂ : Term W A → Term W A → Prop}

mutual
/-- **The ports of the family of a disc with seams inserted** are at most one letter longer than those of the family of
the disc, where the first local tensor of every seam lengthens its port by at most one letter. -/
theorem SeamRel2.port_le (hQ : ∀ l₁ l₂, Q₂ l₁ l₂ → (l₁.tgt K).length ≤ (l₁.src K).length + 1) {d' d : Disc W A} :
    SeamRel2 K Q₂ d' d → ∀ e' ∈ d'.family, ∃ e ∈ d.family, e'.1.port.length ≤ e.1.port.length + 1
  | .local p lam hb, e', he => by
      cases lam <;> simp only [Disc.family, List.mem_cons, List.mem_map] at he
      · rcases he with rfl | he
        · exact ⟨_, Disc.self_mem_family _, by simp [Disc.port]⟩
        · obtain ⟨e, he, hl⟩ := BodyRel2.port_le hQ hb e' he
          exact ⟨e, by simp only [Disc.family, List.mem_cons]; exact Or.inr he, hl⟩
      · rcases he with rfl | ⟨e₀, he₀, rfl⟩
        · exact ⟨_, Disc.self_mem_family _, by simp [Disc.port]⟩
        · obtain ⟨e, he, hl⟩ := BodyRel2.port_le hQ hb e₀ he₀
          exact ⟨(e.1, Step.compR :: e.2), List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), hl⟩
  | .wrap p X chi hd, e', he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · exact ⟨_, Disc.self_mem_family _, by simp [Disc.port]⟩
      · obtain ⟨e, he, hl⟩ := SeamRel2.port_le hQ hd e₀ he₀
        exact ⟨(e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2),
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), hl⟩
  | .bend X, e', he => ⟨e', he, by omega⟩
  | .pairing L Y R pp hd, e', he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · exact ⟨_, Disc.self_mem_family _, by simp only [Disc.port]; rw [SeamRel2.port hd]; omega⟩
      · obtain ⟨e, he, hl⟩ := SeamRel2.port_le hQ hd e₀ he₀
        exact ⟨(e.1, Step.compL :: e.2), List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), hl⟩
  | .bendFront q X hd, e', he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · exact ⟨_, Disc.self_mem_family _, by simp [Disc.port]⟩
      · obtain ⟨e, he, hl⟩ := SeamRel2.port_le hQ hd e₀ he₀
        exact ⟨(e.1, Step.compR :: Step.tens_l :: e.2), List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), hl⟩
  | .seam p p₁ l₁ l₂ (d := d₀) hd hl hw, e', he => by
      obtain ⟨-, -, s1, g1, -, -, -, -, -, -, hp, q⟩ := hl
      have hp' : p = d₀.port := hp.trans (SeamRel2.port hd)
      have h1 := hQ l₁ l₂ q
      rw [s1, g1] at h1
      rcases Disc.mem_family_local_one he with rfl | ⟨e₀, he₀, h₀⟩
      · exact ⟨_, Disc.self_mem_family _, by simp only [Disc.port]; rw [hp']; omega⟩
      rcases Disc.mem_family_local_one he₀ with rfl | ⟨e₁, he₁, h₁⟩
      · exact ⟨_, Disc.self_mem_family _, by rw [h₀]; simp only [Disc.port]; rw [← hp']; omega⟩
      obtain ⟨e, he, hl⟩ := SeamRel2.port_le hQ hd e₁ he₁
      exact ⟨e, he, by rw [h₀, h₁]; exact hl⟩

theorem BodyRel2.port_le (hQ : ∀ l₁ l₂, Q₂ l₁ l₂ → (l₁.tgt K).length ≤ (l₁.src K).length + 1) {b' b : Body W A} :
    BodyRel2 K Q₂ b' b → ∀ e' ∈ b'.family, ∃ e ∈ b.family, e'.1.port.length ≤ e.1.port.length + 1
  | .nil, e', he => by simp [Body.family] at he
  | .disc hd r, e', he => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
      · obtain ⟨e, he, hl⟩ := SeamRel2.port_le hQ hd e₀ he₀
        exact ⟨(e.1, Step.tens_l :: e.2), List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩), hl⟩
      · obtain ⟨e, he, hl⟩ := BodyRel2.port_le hQ r e₀ he₀
        exact ⟨(e.1, Step.tens_r :: e.2), List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩), hl⟩
  | .leg w r, e', he => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      obtain ⟨e, he, hl⟩ := BodyRel2.port_le hQ r e₀ he₀
      exact ⟨(e.1, Step.tens_r :: e.2), List.mem_map.2 ⟨e, he, rfl⟩, hl⟩
end

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
  {rotAt : ℕ → Prop}

/-- **The first local tensor of a seam lengthens its port by at most one letter.** -/
theorem seamPairR_len {l₁ l₂ : Term Letter (Section14Composite.Piece P)} (h : SeamPairR Cat ws leg rotAt l₁ l₂) :
    (l₁.tgt (plusKinds Cat ws)).length ≤ (l₁.src (plusKinds Cat ws)).length + 1 := by
  obtain ⟨w, a₁, a₂, -, ⟨i, kk, s, M, -, -, ⟨j, -, rfl, -, -⟩ | ⟨j, -, rfl, -, -⟩⟩, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    simp [Term.src, Term.tgt, plusKinds, colourPair]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The ports of the pruned family of the disc with the seams of the root are bounded uniformly** at every outcome
of the run, by one letter more than the bound of the ports of the discs. -/
theorem discEntryPort_le' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))) → Bool)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ'}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (plusSeamCands X) (recordKit X Cp.tagPeriod) r root = some Δ')
    (e) (he : e ∈ discPrunedFamily leaf Δ') : e.1.port.length ≤ plusPortBound X + 1 := by
  have hrel := discAt'_relR (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X) (recordKit X Cp.tagPeriod) r (plusSeamWiresExist X r.program) root
  rw [hΔ'] at hrel
  rcases orel_elim hrel with ⟨h1, -⟩ | ⟨a', Δ, h1, hΔ, hr⟩
  · cases h1
  cases h1
  obtain ⟨e₀, he₀, hl⟩ := SeamRel2.port_le (fun _ _ hq => seamPairR_len hq) hr e
    (mem_family_of_mem_discPruned leaf _ e he)
  have hp := (p2_run_facts H h hΔ).2.2.2.1.ports e₀ he₀
  have := portWires_length_le X hp
  omega

end SymPlGH.Paper.Section14Record
