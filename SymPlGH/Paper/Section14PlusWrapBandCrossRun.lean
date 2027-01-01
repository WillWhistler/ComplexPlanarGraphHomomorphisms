module

public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14PlusWrapBandCross

/-!
# Every wrap of the list of the disc segment at the root with seams is a band or a crossing wrap (Lemma 14.36)

At an input with an outcome `(r, root)` every entry of the list of the disc segment of the fold at the disc with seams
of the root (`plusRunList'`) is a disc of the family of that disc, so a wrap `.wrap p Y χ d` among them is a band
(`p = []`, `χ = 1_Y`) or has the shape of a crossing wrap (`PlusCrossChiShape`) in the program of `r`
(`Record.discAt'_family_wrapKind`). At an input without an outcome the list has no wrap.

* `plusRunDisc'_wrapKind`: every wrap of the disc with seams of the root is a band or a crossing wrap;
* `plusRunList'_wrapKind`, `plusRunList'_getElem_wrapKind`: **every wrap entry of the list is a band or a crossing
  wrap**;
* `plusRunList'_none_not_wrap`: without an outcome no entry is a wrap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

/-- **Every wrap of the disc with seams of the root is a band or a crossing wrap**, at an input with an outcome
`(r, root)`, in the program of `r`. -/
theorem plusRunDisc'_wrapKind {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusRunDisc' X S cands x).WrapsAll (PlusWrapKind 𝐂 r.program) := by
  rcases hΔ : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root with _ | Δ
  · simp only [plusRunDisc', h, hΔ, Option.getD_none]
    trivial
  · rw [plusRunDisc'_eq X S cands h hΔ]
    exact Record.discAt'_wrapKind 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root hΔ

/-- **Every wrap entry of the list of the disc segment at the root with seams is a band or a crossing wrap**: at an
input with an outcome `(r, root)`, an entry whose disc is `.wrap p Y χ d` has `p = []` and `χ = 1_Y`, or the shape of
a crossing wrap (`PlusCrossChiShape`) in the program of `r`. -/
theorem plusRunList'_wrapKind {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {e : 𝐃𝐱 × List Step × (Equiv.Perm (ClassVariant D DL DR C) ×
      Fin (plusML X (routeTyping X) (concExtra X)).blocks)} (he : e ∈ plusRunList' X S cands x)
    {p Y : Word} {chi : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {d : 𝐃𝐱} (hw : e.1 = .wrap p Y chi d) :
    (p = [] ∧ chi = .ident Y) ∨ PlusCrossChiShape 𝐂 r.program p chi Y := by
  obtain ⟨δ, ps, ω⟩ := e
  have hf := mem_family_of_mem_plusDiscList (Δ := plusRunDisc' X S cands x) he
  exact (plusRunDisc'_wrapKind X S cands h).family_wrap hf hw

/-- **Every wrap entry of the list, by its index, is a band or a crossing wrap** (as `plusRunList'_wrapKind`). -/
theorem plusRunList'_getElem_wrapKind {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : ℕ) (ht : t < (plusRunList' X S cands x).length)
    {p Y : Word} {chi : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {d : 𝐃𝐱} (hw : ((plusRunList' X S cands x)[t]).1 = .wrap p Y chi d) :
    (p = [] ∧ chi = .ident Y) ∨ PlusCrossChiShape 𝐂 r.program p chi Y :=
  plusRunList'_wrapKind X S cands h (List.getElem_mem ht) hw

/-- Without an outcome no entry of the list is a wrap. -/
theorem plusRunList'_none_not_wrap {x : Input D} (h : (S.pieces.run x).outcome = none)
    {e : 𝐃𝐱 × List Step × (Equiv.Perm (ClassVariant D DL DR C) ×
      Fin (plusML X (routeTyping X) (concExtra X)).blocks)} (he : e ∈ plusRunList' X S cands x)
    (p Y : Word) (chi : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)) (d : 𝐃𝐱) : e.1 ≠ .wrap p Y chi d := by
  rw [plusRunList'_none X S cands h] at he
  obtain ⟨ω, -, rfl⟩ := List.mem_map.mp he
  simp

end SymPlGH.Paper.Section14Record
