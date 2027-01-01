module

public import SymPlGH.Paper.Section14PlusWrapCrossGateFac
public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn

/-!
# The value of the key of a crossing wrap by a string, letter by letter (proof of Lemma 14.36, Rule 2)

At a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` by a string of old letters, the value of the key at
the labels a tuple names is the station row of the expansion of the wrap (`plusKeyDiscSumOn_cross_val`). When the
facts of its gate hold (`CrossFacSlotsOn`: the port the identity, the cups and the crossings of the string at the
numbers of its right letters, those numbers, the left numbers moved from them, the chained stations and the value of
the key of the wrapped disc), this value is the composite of the maps of the letters read off the numbers of the right
letters at the value of the key of the wrapped disc, with the scalar `1` (`plusKeyDiscSumOn_crossBand_fac`).

* `crossTL`, `crossTR`, `crossTX`: the numbers of the left letters, the right letters and the wrapped disc;
* `CrossFacSlotsOn`: the facts of the gate at the data of a key;
* `plusKeyDiscSumOn_crossBand_fac`: **the value of the key of a crossing wrap by a string, letter by letter**.
-/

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

/-- The numbers of the left letters of a crossing wrap by `Y` round a disc of front `vd`, read off a tuple. -/
abbrev crossTL (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (Y : List Letter) (z : t.Tuple) : TSel (𝐫𝐝) :=
  frontOfNums (𝐘𝐋 Y) (frZ r₀ t k z)

/-- The numbers of the right letters of a crossing wrap by `Y` round a disc of front `vd`, read off a tuple, from the
outside in. -/
abbrev crossTR (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (Y : List Letter) (vd : List (Fin (𝐔).letters)) (z : t.Tuple) : TSel (𝐫𝐝) :=
  frontOfNums (Y.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z (Y.length + vd.length + (Y.length - 1 - m)))

/-- The numbers of the front of the wrapped disc of a crossing wrap by `Y`, read off a tuple. -/
abbrev crossTX (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (Y : List Letter) (vd : List (Fin (𝐔).letters)) (z : t.Tuple) : TSel (𝐫𝐝) :=
  frontOfNums vd (fun m => frZ r₀ t k z (m + Y.length))

set_option maxHeartbeats 16000000 in
/-- **The facts of the gate of a crossing wrap by a string for the factorisation of its value** at the data of a key
(Lemma 14.51, Lemma 14.s.crossing): at every expansion of the key, numbers `ns` of the right letters for which the
identity of the port has the value of the identity, the cups have the value `cups` at `ns`, the crossings the value
`plusCrossChiW` at `ns`, the numbers of the right letters are `ns`, the numbers of the left letters those of the right
letters moved by the top label of the wrapped disc (`GateSlotDiag`), the matchings of the right letters are defined along
the way, the top code `g` names the top label of the wrapped disc, and the value of the key `Ki` is the station row of
the wrapped disc at the lift past the right letters and the station reached through their matchings. -/
def CrossFacSlotsOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (x : Letter) (Xs : List Letter) (z : t.Tuple) {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (Ki : (𝐌).PRow) : Prop :=
  ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ 𝐘𝐋 (x :: Xs)) (𝐘𝐋 (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ 𝐘𝐋 (x :: Xs)) ++ 𝐘𝐑 (x :: Xs) = wP' ++ Cw)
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
      PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (ns : ℕ → ℕ) (hg : WrapGateOne (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))
        (hp : wordPerm (𝐓𝐋𝐔).σ wP = wordPerm (𝐓𝐋𝐔).σ wP') (hc : wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ Cw)
        (hx : wordPerm (𝐓𝐋𝐔).σ (wP' ++ 𝐘𝐋 (x :: Xs)) = wordPerm (𝐓𝐋𝐔).σ (𝐘𝐋 (x :: Xs) ++ up)),
        eval 𝐂 (cbPartP X (𝐐 r₀ o) eP) (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.1.2.1 hg.1.2.1 hp =
            ids 𝐂 (plusCrossPort X (plusCrossShpOf X p)) ∧
        (eval 𝐂 (cbPartC X (𝐐 r₀ o) eP cupE) (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.1.2.2
            hg.1.2.2 hc = 𝐛 (x :: Xs) ns ∧ CupSlots 𝐂 𝐫𝐜 (x :: Xs) ns) ∧
        plusCrossChiW X (plusCrossShpOf X p) (x :: Xs) ns =
          some (eval 𝐂 (cbPartX X (𝐐 r₀ o) eP cupE chiE)
            (castSourceLabInv h₁ _ (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.2).2.1.2.1 hg.2.2.1 hx) ∧
        PlusGateNums X (crossTR X frZ r₀ t k (x :: Xs) vd z) ns ∧
        GateSlotDiag 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (Expr.top (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
            (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))) vd
          (crossTL X frZ r₀ t k (x :: Xs) z) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 ∧
        BandChain 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 k.2.2.2 ∧
        tops g = Expr.top (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
            (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z))) ∧
        Ki = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1)
          (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
          (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))
          (crossTX X frZ r₀ t k (x :: Xs) vd z) (frontOfNums_letters _ _)
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 k.2.2.2)

set_option maxHeartbeats 16000000 in
/-- **The facts of the gate of a crossing wrap by a string for the factorisation against the key of the wrapped disc of its value** at the data of a key
(Lemma 14.51, Lemma 14.s.crossing): at every expansion of the key, numbers `ns` of the right letters for which the
identity of the port has the value of the identity, the cups have the value `cups` at `ns`, the crossings the value
`plusCrossChiW` at `ns`, the numbers of the right letters are `ns`, the numbers of the left letters those of the right
letters moved by the top label of the wrapped disc (`GateSlotDiag`), the matchings of the right letters are defined along
the way, the top code `g` names the top label of the wrapped disc, the right lift and the station past the right letters are
`ς'` and `c'`, and the numbers of the front of the key of the wrapped disc are those of the key between the left and
the right letters. -/
def CrossFacInSlotsOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (x : Letter) (Xs : List Letter) (z : t.Tuple) {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks) : Prop :=
  ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ 𝐘𝐋 (x :: Xs)) (𝐘𝐋 (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ 𝐘𝐋 (x :: Xs)) ++ 𝐘𝐑 (x :: Xs) = wP' ++ Cw)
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
      PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (𝐘𝐋 (x :: Xs))) (idsE (𝐘𝐑 (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (ns : ℕ → ℕ) (hg : WrapGateOne (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))
        (hp : wordPerm (𝐓𝐋𝐔).σ wP = wordPerm (𝐓𝐋𝐔).σ wP') (hc : wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ Cw)
        (hx : wordPerm (𝐓𝐋𝐔).σ (wP' ++ 𝐘𝐋 (x :: Xs)) = wordPerm (𝐓𝐋𝐔).σ (𝐘𝐋 (x :: Xs) ++ up)),
        eval 𝐂 (cbPartP X (𝐐 r₀ o) eP) (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.1.2.1 hg.1.2.1 hp =
            ids 𝐂 (plusCrossPort X (plusCrossShpOf X p)) ∧
        (eval 𝐂 (cbPartC X (𝐐 r₀ o) eP cupE) (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.1.2.2
            hg.1.2.2 hc = 𝐛 (x :: Xs) ns ∧ CupSlots 𝐂 𝐫𝐜 (x :: Xs) ns) ∧
        plusCrossChiW X (plusCrossShpOf X p) (x :: Xs) ns =
          some (eval 𝐂 (cbPartX X (𝐐 r₀ o) eP cupE chiE)
            (castSourceLabInv h₁ _ (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.2).2.1.2.1 hg.2.2.1 hx) ∧
        PlusGateNums X (crossTR X frZ r₀ t k (x :: Xs) vd z) ns ∧
        GateSlotDiag 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (Expr.top (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
            (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))) vd
          (crossTL X frZ r₀ t k (x :: Xs) z) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 ∧
        BandChain 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 k.2.2.2 ∧
        tops g = Expr.top (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
            (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z))) ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (crossTR X frZ r₀ t k (x :: Xs) vd z) k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) = crossTX X frZ r₀ t k (x :: Xs) vd z

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a crossing wrap by a string is the composite of the maps of its letters at the value of
the wrapped disc** (Lemma 14.51 along the string, Lemma 14.s.crossing, Rule 2 of the proof of Lemma 14.36): at a key of
the list of the fold of `Δ` whose disc is the crossing wrap `.wrap p (x :: Xs) χ da` by a string of listed old letters,
at a tuple of `Inv` naming the labels `ℓ`, when the facts of the gate hold at the data of the key (`CrossFacSlotsOn`),
the value of the key is, with the scalar `1`, the composite of the maps `plusCrossLetterMapTR` of the data of its
letters read off the numbers of the right letters and the lift of the front `vd` of the wrapped disc, along the moves
`plusWrapLetterNextR` from the right lift and the station of the key, at the value `Ki`. -/
theorem plusKeyDiscSumOn_crossBand_fac {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hW : CrossFacSlotsOn X hid frZ r₀ t k p chi da x Xs z tops g (Ki.val ℓ)) :
    ∃ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd)) ∧
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
          (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
        linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g)
            (plusCrossLabels X vd (x :: Xs) (crossTR X frZ r₀ t k (x :: Xs) vd z)) (k.2.2.1, k.2.2.2))
          (Ki.val ℓ) := by
  unfold CrossFacSlotsOn at hW
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk hY hz
  obtain ⟨ns, hg, hp, hc, hx, hP', hC', hχ', hn, hdg, hch, htop, hinner⟩ :=
    hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent (hE := t.hE) (hid r₀ t) (words := words) hinv hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) vd (frZ r₀ t k z)
  have hlet : ∀ a ∈ (bandFront (crossTL X frZ r₀ t k (x :: Xs) z) (crossTX X frZ r₀ t k (x :: Xs) vd z)
      (crossTR X frZ r₀ t k (x :: Xs) vd z)).letters,
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    rw [← hword, frontOfNums_letters] at ha
    exact hofront a ha
  have hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront (crossTL X frZ r₀ t k (x :: Xs) z)
      (crossTX X frZ r₀ t k (x :: Xs) vd z) (crossTR X frZ r₀ t k (x :: Xs) vd z))
      (leftLift (𝐓𝐋𝐔).σ (𝐘𝐋 (x :: Xs) ++ (vd ++ 𝐘𝐑 (x :: Xs))) k.2.2.1), (𝐌).isLine y.1 := by
    intro y hy
    obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [heq]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (hlet a ha)
  have hold : ∀ a ∈ x :: Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    rw [hk] at hfold
    exact hfold a (List.mem_append_left _ ha)
  refine ⟨vd, ⟨up, ed, pd, hD⟩, ?_⟩
  rw [hval, hinner]
  rw [plus_stationRow_tw X _ _ hword _ (by rw [← hword]; exact frontOfNums_letters _ _) _ _]
  exact plusCrossGate_row X tops (plusCrossShpOf X p) g (plusCrossPasses_all X) (x :: Xs) ns k.2.2.1
    (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)) hc1 hg hp hc hx hP' hC' hχ' hold
    (crossTL X frZ r₀ t k (x :: Xs) z) (crossTR X frZ r₀ t k (x :: Xs) vd z) (crossTX X frZ r₀ t k (x :: Xs) vd z)
    (frontOfNums_letters _ _) (by simp [TSel.letters, frontOfNums_letters]) (frontOfNums_letters _ _) hn htop hdg
    k.2.2.2 hl hch _

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a crossing wrap by a string is the composite of the maps of its letters at the value of
the wrapped disc** (Lemma 14.51 along the string, Lemma 14.s.crossing, Rule 2 of the proof of Lemma 14.36): at a key of
the list of the fold of `Δ` whose disc is the crossing wrap `.wrap p (x :: Xs) χ da` by a string of listed old letters,
at a tuple naming the labels `ℓ` whose codes lie in the route domain, when the facts of the gate hold at the data of the key (`CrossFacSlotsOn`),
the value of the key is, with the scalar `1`, the composite of the maps `plusCrossLetterMapTR` of the data of its
letters read off the numbers of the right letters and the lift of the front `vd` of the wrapped disc, along the moves
`plusWrapLetterNextR` from the right lift and the station of the key, at the value `Ki`. -/
theorem plusKeyDiscSumOn_crossBand_fac_rd {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hW : CrossFacSlotsOn X hid frZ r₀ t k p chi da x Xs z tops g (Ki.val ℓ)) :
    ∃ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd)) ∧
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
          (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
        linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g)
            (plusCrossLabels X vd (x :: Xs) (crossTR X frZ r₀ t k (x :: Xs) vd z)) (k.2.2.1, k.2.2.2))
          (Ki.val ℓ) := by
  unfold CrossFacSlotsOn at hW
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk hY hz
  obtain ⟨ns, hg, hp, hc, hx, hP', hC', hχ', hn, hdg, hch, htop, hinner⟩ :=
    hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) vd (frZ r₀ t k z)
  have hlet : ∀ a ∈ (bandFront (crossTL X frZ r₀ t k (x :: Xs) z) (crossTX X frZ r₀ t k (x :: Xs) vd z)
      (crossTR X frZ r₀ t k (x :: Xs) vd z)).letters,
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    rw [← hword, frontOfNums_letters] at ha
    exact hofront a ha
  have hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront (crossTL X frZ r₀ t k (x :: Xs) z)
      (crossTX X frZ r₀ t k (x :: Xs) vd z) (crossTR X frZ r₀ t k (x :: Xs) vd z))
      (leftLift (𝐓𝐋𝐔).σ (𝐘𝐋 (x :: Xs) ++ (vd ++ 𝐘𝐑 (x :: Xs))) k.2.2.1), (𝐌).isLine y.1 := by
    intro y hy
    obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [heq]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (hlet a ha)
  have hold : ∀ a ∈ x :: Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    rw [hk] at hfold
    exact hfold a (List.mem_append_left _ ha)
  refine ⟨vd, ⟨up, ed, pd, hD⟩, ?_⟩
  rw [hval, hinner]
  rw [plus_stationRow_tw X _ _ hword _ (by rw [← hword]; exact frontOfNums_letters _ _) _ _]
  exact plusCrossGate_row X tops (plusCrossShpOf X p) g (plusCrossPasses_all X) (x :: Xs) ns k.2.2.1
    (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)) hc1 hg hp hc hx hP' hC' hχ' hold
    (crossTL X frZ r₀ t k (x :: Xs) z) (crossTR X frZ r₀ t k (x :: Xs) vd z) (crossTX X frZ r₀ t k (x :: Xs) vd z)
    (frontOfNums_letters _ _) (by simp [TSel.letters, frontOfNums_letters]) (frontOfNums_letters _ _) hn htop hdg
    k.2.2.2 hl hch _

set_option maxHeartbeats 32000000 in
/-- **The value of the key of a crossing wrap by a string against the key of the wrapped disc** (Lemma 14.51 along the
string, Lemma 14.s.crossing, Rule 2 of the proof of Lemma 14.36): under the hypotheses of
`plusKeyDiscSumOn_crossBand_fac_rd`, the right lift and the station past the right letters being `ς'` and `c'` and the
numbers of the front of the key of `da` those of the key between the left and the right letters
(`CrossFacInSlotsOn`), the value of the key is, with the scalar `1`, the composite of the maps of its letters at the
value of the key of `da` at the position followed by `wrapSteps`, `ς'` and `c'`. -/
theorem plusKeyDiscSumOn_crossBand_inner_fac_rd {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks)
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hW : CrossFacInSlotsOn X hid frZ r₀ t k p chi da x Xs z tops g ς' c') :
    ∃ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd)) ∧
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
          (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
        linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g)
            (plusCrossLabels X vd (x :: Xs) (crossTR X frZ r₀ t k (x :: Xs) vd z)) (k.2.2.1, k.2.2.2))
          ((plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
            (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ) :=
  plusKeyDiscSumOn_crossBand_fac_rd X hid frZ dfl hws h hv hd hR hmem hfold hex hk hshape hY hdom hz _ tops g
    (fun wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc => by
      unfold CrossFacInSlotsOn at hW
      obtain ⟨ns, hg, hp, hc, hx, hP', hC', hχ', hn, hdg, hch, htop, hς, hc'', hf⟩ :=
        hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
      refine ⟨ns, hg, hp, hc, hx, hP', hC', hχ', hn, hdg, hch, htop, ?_⟩
      subst hς hc''
      exact plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc _ _ hz _ _ hf)

end SymPlGH.Paper.Section14Record
