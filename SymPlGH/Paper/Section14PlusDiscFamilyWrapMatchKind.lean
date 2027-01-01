module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14PlusWrapColourFree
public import SymPlGH.Paper.Section14PlusDiscFrontVarsCaps
public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusWrapGateNames

/-!
# The typed reader on the right leg of a wrap cup (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

open PlanarCounting.Statement (ExactFieldPresentation)

/-- The right reader lies five slots inside the pair of readers. -/
private theorem wrapMatch_read_kind {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ}
    {H : Type} [Group H] (TL : LiftedLetters RD n H) {S : CouponSignature n} (ρ : H)
    {a b : Fin n} {v : List (Fin n)} (f : Expr S [] [a,b]) (g : Expr S [a,b] v)
    (hf : Expr.arity f = 7) :
    let e := Expr.comp (Expr.tensor (Expr.id []) (Expr.comp f (readsOn [a,b]))) g
    16 < Expr.arity e ∧ TL.kindAt ρ e 16 = .reader (TL.lo (leftLift TL.σ [b] ρ) b) := by
  intro e
  have h1 := kindShift_comp_left (TL := TL) ρ (Expr.tensor (Expr.id []) (Expr.comp f (readsOn [a,b]))) g
  have h2 := kindShift_tensor_right (TL := TL) ρ (Expr.id []) (Expr.comp f (readsOn [a,b]))
  have h3 := kindShift_comp_right (TL := TL) ρ f (readsOn [a,b])
  have h : KindShift TL ρ e 11 ρ (readsOn [a,b]) := by
    have h := (h1.trans h2).trans h3
    rw [hf] at h
    exact h
  refine ⟨?_, (h.2 5 (by change 5 < 7; decide)).trans ?_⟩
  · exact lt_of_lt_of_le (by change 16 < 11 + 7; decide) h.1
  · change (LabShape.reader (TL.lo (leftLift TL.σ [b] (leftLift TL.σ [] ρ)) b)) = _
    rw [leftLift_nil]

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
set_option maxHeartbeats 3000000

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐚" => (𝐥) (dualLetter x)
local notation "𝐞" => plusWrap1E X (routeTyping X) (concExtra X) x ed

/-- The lifted reader of the dual leg in the wrap expression. -/
theorem plusWrapMatch_kind16 (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd) :
    16 < Expr.arity (𝐞) ∧ (𝐓𝐋𝐔).kindAt ρ (𝐞) 16 =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [(𝐚)] ρ) (𝐚)) := by
  let f := wordCup (𝐥) (letterCupOf (𝐥) ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x]
  let g := Expr.comp (Expr.tensor (Expr.id [(𝐥) x]) (Expr.id [(𝐚)]))
    (Expr.tensor (Expr.id [(𝐥) x]) (Expr.tensor ed (Expr.id [(𝐚)])))
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  exact wrapMatch_read_kind (𝐓𝐋𝐔) ρ (a := (𝐥) x) (b := (𝐚)) f g hf

/-- In the root, the dual leg reader of the cup is at the path offset plus sixteen. -/
theorem plusWrapMatch_kind16_key {r : Record} {t : PlusClosedText X Cp r} {k : PlusDiscKey X}
    {hid : PlusTextTuple X r t → ℕ → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))}
    {x : Letter} {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    (d : PlusDiscAtData X r t) (hd : d.Valid hid k)
    (he : (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) = ⟨[], _, (𝐞)⟩) :
    (𝐓𝐋𝐔).kindAt 1 t.E (offAt t.E k.2.1 + 16) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [(𝐚)] (leftLift (𝐓𝐋𝐔).σ d.W 1)) (𝐚)) := by
  have ho : offAt t.E k.2.1 = d.o := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hd.2.offAt_append []).1
  have h := plusWrapMatch_kind16 X (leftLift (𝐓𝐋𝐔).σ d.W 1) x ed
  have ha : Expr.arity d.e = Expr.arity (𝐞) :=
    congrArg (fun y : Σ u v, Expr (𝐔).signature u v => Expr.arity y.2.2) he
  rw [ho, Nat.add_comm d.o 16, DiscAt.kindAt (𝐓𝐋𝐔) hd.2 16 (lt_of_lt_of_eq h.1 ha.symm)]
  exact (congrArg (fun y : Σ u v, Expr (𝐔).signature u v =>
    (𝐓𝐋𝐔).kindAt (leftLift (𝐓𝐋𝐔).σ d.W 1) y.2.2 16) he).trans h.2


end SymPlGH.Paper.Section14Record
