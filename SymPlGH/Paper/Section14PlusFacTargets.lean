module

public import SymPlGH.Paper.Section14PlusWrapCrossFacSlots

/-! # Three components of the factorisation slot data -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record



open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)




local notation "𝐂" => plusKeyGD X
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐮" => fun x => wordPerm_eq_of_untwisted (plusRC X (routeTyping X) (concExtra X) x)
  (untwisted_plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐛" => cups (plusKeyGD X) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮
local notation "𝐘𝐋" xs:arg => bandLeftW (𝐥𝐨) xs
local notation "𝐘𝐑" xs:arg => bandRightW (fun x => 𝐥𝐨 (dualLetter x)) xs
local notation "𝐐" r₀:arg o:arg => fun i => (𝐜𝐪 r₀) (i + o)


set_option maxHeartbeats 16000000 in
def FacGateCups (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (x : Letter) (Xs : List Letter) (z : t.Tuple) : Prop :=
  ∀ (wP Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP)
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP ++ 𝐘𝐋 (x :: Xs)) (𝐘𝐋 (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP ++ 𝐘𝐋 (x :: Xs)) ++ 𝐘𝐑 (x :: Xs) = wP ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) =
        some (⟨_, _, cupE⟩, []) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      (∀ (hg : WrapGateOne (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))
          (hc : wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ Cw),
        eval 𝐂 (cbPartC X (𝐐 r₀ o) eP cupE) (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.1.2.2
            hg.1.2.2 hc = 𝐛 (x :: Xs) (crossRightNums X frZ r₀ t k z x Xs vd.length) ∧
          CupSlots 𝐂 𝐫𝐜 (x :: Xs) (crossRightNums X frZ r₀ t k z x Xs vd.length))

set_option maxHeartbeats 16000000 in
def FacGateChi (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (x : Letter) (Xs : List Letter) (z : t.Tuple) : Prop :=
  ∀ (wP Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP)
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP ++ 𝐘𝐋 (x :: Xs)) (𝐘𝐋 (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP ++ 𝐘𝐋 (x :: Xs)) ++ 𝐘𝐑 (x :: Xs) = wP ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) =
        some (⟨_, _, cupE⟩, []) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      CrossLayerReads (x :: Xs).length (crossRightNums X frZ r₀ t k z x Xs vd.length) _
        (castSourceLabInv h₁ _ (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.2).2.1.2.1

set_option maxHeartbeats 16000000 in
def FacGateTops (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (x : Letter) (Xs : List Letter) (z : t.Tuple) {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP) : Prop :=
  ∀ (wP Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP)
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP ++ 𝐘𝐋 (x :: Xs)) (𝐘𝐋 (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP ++ 𝐘𝐋 (x :: Xs)) ++ 𝐘𝐑 (x :: Xs) = wP ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) =
        some (⟨_, _, cupE⟩, []) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      tops g = Expr.top (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
        (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))


end SymPlGH.Paper.Section14Record
