module

public import SymPlGH.Paper.Section14PlusWrapBandCrossRun

/-!
# The wraps of the list of the disc segment at the root with seams, by their port (Lemma 14.36)

A crossing wrap (`PlusCrossChiShape`) has the port of colour wires of a detached tree (`detPort`, never empty) or the
colour wires of the two sides of a rotation; so a crossing wrap with the empty port is a wrap of a rotation whose two
sides are identities, with the crossings `rotChi none none q` and the string of the port `q`
(`plusCrossChiShape_port_nil`). Every wrap of the family of `D⁺` with the empty port is therefore a band or such a wrap,
and every wrap with a port is a crossing wrap (`plusWrapKind_by_port`), at the disc with seams of the root
(`plusRunList'_getElem_wrapKind_port`): the test of the port separates the wraps read as bands from the crossing wraps
with a port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A crossing wrap with the empty port is a wrap of a rotation with identity sides**: its crossings are
`rotChi none none q` and its string is the string of the port `q`. -/
theorem plusCrossChiShape_port_nil {chi : Term Letter (Piece P)} {Y : Word}
    (h : PlusCrossChiShape Cat ws [] chi Y) :
    ∃ q : ℕ × Bool, chi = rotChi Cat ws none none q ∧ Cat.pws ws [q] = Y := by
  rcases h with ⟨s, q, hp, -, -⟩ | ⟨oR, oL, q, hp, hchi, hY⟩
  · simp [detPort] at hp
  · rcases oR with _ | sR
    · rcases oL with _ | sL
      · exact ⟨q, hchi, hY⟩
      · simp [rotSideColours, colourPair] at hp
    · simp [rotSideColours, colourPair] at hp

/-- **A wrap of the family of `D⁺` by its port**: with the empty port it is a band or a wrap of a rotation with identity
sides; with a port it is a crossing wrap. -/
theorem plusWrapKind_by_port {p Y : Word} {chi : Term Letter (Piece P)} (h : PlusWrapKind Cat ws p Y chi) :
    (p = [] ∧ (chi = .ident Y ∨ ∃ q : ℕ × Bool, chi = rotChi Cat ws none none q ∧ Cat.pws ws [q] = Y)) ∨
      (p ≠ [] ∧ PlusCrossChiShape Cat ws p chi Y) := by
  rcases h with ⟨hp, hchi⟩ | h
  · exact Or.inl ⟨hp, Or.inl hchi⟩
  · by_cases hp : p = []
    · subst hp
      exact Or.inl ⟨rfl, Or.inr (plusCrossChiShape_port_nil Cat ws h)⟩
    · exact Or.inr ⟨hp, h⟩

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

/-- **Every wrap entry of the list, by its index and its port** (as `plusRunList'_getElem_wrapKind`): an entry whose
disc is `.wrap p Y χ d` with the empty port is a band (`χ = 1_Y`) or a wrap of a rotation with identity sides
(`χ = rotChi none none q`, `Y` the string of `q`); with a port it has the shape of a crossing wrap. -/
theorem plusRunList'_getElem_wrapKind_port {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : ℕ) (ht : t < (plusRunList' X S cands x).length)
    {p Y : Word} {chi : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {d : 𝐃𝐱}
    (hw : ((plusRunList' X S cands x)[t]).1 = .wrap p Y chi d) :
    (p = [] ∧ (chi = .ident Y ∨
        ∃ q' : ℕ × Bool, chi = rotChi 𝐂 r.program none none q' ∧ 𝐂.pws r.program [q'] = Y)) ∨
      (p ≠ [] ∧ PlusCrossChiShape 𝐂 r.program p chi Y) :=
  plusWrapKind_by_port 𝐂 r.program (plusRunList'_getElem_wrapKind X S cands h t ht hw)

end SymPlGH.Paper.Section14Record
