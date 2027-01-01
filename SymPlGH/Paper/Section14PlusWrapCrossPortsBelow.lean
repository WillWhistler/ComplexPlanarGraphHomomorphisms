module

public import SymPlGH.Paper.Section14PlusWrapCrossNilChi
public import SymPlGH.Paper.Section14DiscAtomShapesB

/-!
# The ports of the crossings of the crossing wraps are nodes of the program (Lemma 14.51)

The term of a disc built from blocks with their starts (`TermFacts`) has every disc of its family built so
(`termFacts_family`). The crossings of a crossing wrap are then built from blocks with their starts, and a crossing of a
colour letter with a port is a block only when the port is a node of the program (`StartBlocks.cross`); so the ports of
the crossings of a crossing wrap are nodes of the program (`crossChiPortsBelow_of_startBlocks`).

* `termFacts_family`: **every disc of the family of a disc built from blocks is built from blocks**;
* `lt_n1_of_startBlocks_crossProgram`: a crossing built from blocks crosses a node of the program;
* `crossChiPortsBelow_of_startBlocks`: **the ports of the crossings of a crossing wrap are nodes of the program**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

section Family

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
/-- **Every disc of the family of a disc built from blocks with their starts is built so.** -/
theorem termFacts_family : ∀ (Δ : Disc Letter (Section14Composite.Piece P)),
    TermFacts Cat ws (Disc.term (plusKinds Cat ws) Δ) →
      ∀ e ∈ Δ.family, TermFacts Cat ws (Disc.term (plusKinds Cat ws) e.1)
  | .local p none b, h, e, he => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · exact h
      · exact termFacts_family_body b (by simpa only [Disc.term] using h) e he
  | .local p (some l) b, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · simp only [Disc.term] at h
        exact termFacts_family_body b (termFacts_comp_inv h (flatten_body_ne (Cat := Cat) (ws := ws) b)).2 e' he'
  | .wrap p X chi d, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact termFacts_family d (termFacts_wrap_inv h).2.2.2 e' he'
  | .bend x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact h
  | .pairing d L Y R pp, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact termFacts_family d (termFacts_pairing_inv h).1 e' he'
  | .bendFront q d x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact termFacts_family d (termFacts_bendFront_inv h).2.2 e' he'

/-- **Every disc of the families of a construction (C1) built from blocks is built so.** -/
theorem termFacts_family_body : ∀ (b : Body Letter (Section14Composite.Piece P)),
    TermFacts Cat ws (Body.term (plusKinds Cat ws) b) →
      ∀ e ∈ b.family, TermFacts Cat ws (Disc.term (plusKinds Cat ws) e.1)
  | .nil, _, e, he => by simp [Body.family] at he
  | .disc d r, h, e, he => by
      simp only [Body.term] at h
      obtain ⟨h1, h2⟩ := termFacts_tensor_inv h
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact termFacts_family d h1 e' he'
      · exact termFacts_family_body r h2 e' he'
  | .leg w r, h, e, he => by
      simp only [Body.term] at h
      obtain ⟨-, h2⟩ := termFacts_tensor_inv h
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact termFacts_family_body r h2 e' he'
end

/-- **A crossing of a colour letter with a port built from blocks crosses a node of the program.** -/
theorem lt_n1_of_startBlocks_crossProgram (s c : Bool) (p : ℕ × Bool)
    (h : StartBlocks Cat ws (Cat.crossProgram ws s c p)) : p.1 < Cat.n1 ws := by
  generalize he : Cat.crossProgram ws s c p = e at h
  cases h with
  | cross s' c' p' hp' =>
      simp only [PlusCatalogue.crossProgram, CExpr.table.injEq, Prod.mk.injEq, PlusCatalogue.catAddr, and_true,
        true_and] at he
      have h1 : colourIndex s c < 4 := by cases s <;> cases c <;> simp [colourIndex]
      have h2 : colourIndex s' c' < 4 := by cases s' <;> cases c' <;> simp [colourIndex]
      have h3 : p.2.toNat ≤ 1 := Bool.toNat_le _
      have h4 : p'.2.toNat ≤ 1 := Bool.toNat_le _
      have : p'.1 = p.1 := by omega
      rw [← this]
      exact hp'
  | block lg k u v _ => unfold PlusCatalogue.wrapOcc at he; cases he
  | identity _ => cases he
  | cup _ => cases he
  | cap _ => cases he
  | comp _ _ => cases he
  | tensor _ _ => cases he

/-- The bent crossing of a colour letter built from blocks crosses a node of the program. -/
theorem lt_n1_of_startBlocks_crossPinv (s c : Bool) (p : ℕ × Bool)
    (h : StartBlocks Cat ws (Cat.crossPinv ws s c p)) : p.1 < Cat.n1 ws := by
  unfold PlusCatalogue.crossPinv at h
  obtain ⟨-, h2⟩ := startBlocks_comp_inv Cat ws h (fun _ _ => by simp)
  obtain ⟨h21, -⟩ := startBlocks_comp_inv Cat ws h2 (fun _ _ => by simp)
  obtain ⟨-, h212⟩ := startBlocks_tensor_inv Cat ws h21
  obtain ⟨h2121, -⟩ := startBlocks_tensor_inv Cat ws h212
  exact lt_n1_of_startBlocks_crossProgram Cat ws s c (p.1, !p.2) h2121

/-- The colour passing one port, built from blocks, crosses a node of the program. -/
theorem lt_n1_of_startBlocks_crossRight (s c : Bool) (p : ℕ × Bool)
    (h : StartBlocks Cat ws (Cat.crossRight ws s c [p])) : p.1 < Cat.n1 ws := by
  unfold PlusCatalogue.crossRight at h
  obtain ⟨h1, -⟩ := startBlocks_comp_inv Cat ws h (fun _ _ => by simp)
  obtain ⟨h11, -⟩ := startBlocks_tensor_inv Cat ws h1
  exact lt_n1_of_startBlocks_crossPinv Cat ws s c p h11

/-- The crossings of a side that is not the identity, built from blocks, cross a node of the program. -/
theorem lt_n1_of_startBlocks_sideChi (q : ℕ × Bool) (sp : RotSide P)
    (h : StartBlocks Cat ws (flatten Cat ws (sideChi Cat ws q (some sp)))) : q.1 < Cat.n1 ws := by
  simp only [sideChi, flatten] at h
  obtain ⟨h1, -⟩ := startBlocks_comp_inv Cat ws h (fun _ _ => by simp)
  obtain ⟨-, h12⟩ := startBlocks_tensor_inv Cat ws h1
  exact lt_n1_of_startBlocks_crossRight Cat ws sp.side false q h12

end Family

section Concrete

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option maxHeartbeats 4000000 in
/-- **The ports of the crossings of a crossing wrap built from blocks are nodes of the program.** -/
theorem crossChiPortsBelow_of_startBlocks (wsr : WordProgram)
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (h : StartBlocks (concreteCat X) wsr (flatten (concreteCat X) wsr chi)) :
    CrossChiPortsBelow (X := X) (wsr := wsr) chi := by
  rintro q (⟨s, rfl⟩ | ⟨oR, oL, rfl, ho⟩)
  · simp only [chiTerm, flatten] at h
    obtain ⟨h1, -⟩ := startBlocks_comp_inv _ _ h (fun _ _ => by simp)
    obtain ⟨-, h12⟩ := startBlocks_tensor_inv _ _ h1
    exact lt_n1_of_startBlocks_crossRight _ _ s false q h12
  · simp only [rotChi, flatten] at h
    obtain ⟨h1, h2⟩ := startBlocks_comp_inv _ _ h (fun _ _ => by simp)
    rcases ho with ho | ho
    · obtain ⟨sp, rfl⟩ := Option.ne_none_iff_exists'.mp ho
      exact lt_n1_of_startBlocks_sideChi _ _ q sp (startBlocks_tensor_inv _ _ h2).1
    · obtain ⟨sp, rfl⟩ := Option.ne_none_iff_exists'.mp ho
      exact lt_n1_of_startBlocks_sideChi _ _ q sp (startBlocks_tensor_inv _ _ h1).2

end Concrete

end SymPlGH.Paper.Section14Record
