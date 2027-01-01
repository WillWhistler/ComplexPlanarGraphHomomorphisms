module

public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLive

/-! # Lines of a wrap by one old letter -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

open SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

set_option maxHeartbeats 2000000 in
/-- A numbered front supplies the line hypotheses on both ends and on every selected letter of the wrap. -/
theorem plusWrap1_lines (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hfront : ∀ a ∈ [plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)]),
      (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x))) ∧
    (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x)))) ∧
    (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1) := by
  refine ⟨fun l => plusLifted_isLine_old X R ex l (plusLo X R ex x) (hfront _ (by simp)),
    fun l => plusLifted_isLine_old X R ex l (plusLo X R ex (dualLetter x)) (hfront _ (by simp)), ?_⟩
  intro y hy
  obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
  rw [heq]
  refine plusLifted_isLine_old X R ex l a (hfront a ?_)
  rwa [wrapFront_letters (𝐫𝐝) _ _ i j tX htX] at ha

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- The concrete old front of a disc of the family is numbered on expansion. -/
theorem plusKey_oldFront {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (plusKinds (concreteCat X) r₀.program)))
    (hv : k.1.Valid (plusKinds (concreteCat X) r₀.program))
    (hold : ∀ a ∈ k.1.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (d : PlusDiscAtData X r₀ t) (hdv : d.Valid hidt k) :
    ∀ a ∈ d.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  rw [(plusKey_port_front X hidt h hdk hv d hdv).2]
  exact plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun _ hm => hm) hold


end SymPlGH.Paper.Section14Record
