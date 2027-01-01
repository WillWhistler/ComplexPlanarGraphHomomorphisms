module

public import SymPlGH.Paper.Section14PlusWrapCrossBandGateFacts
public import SymPlGH.Paper.Section14PlusKeyGateSlotLift
public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf

/-!
# The left numbers and the chain of the right letters of a crossing wrap by a string (Lemma 14.36, Lemma 14.51)

At a crossing wrap `.wrap p (x :: Xs) χ da`, the facts of the gate (`CrossBandGateFacts`) beyond the reads and the laws
of the crossings: the outer left number moved back by the inner top is the outer right number, the inner left numbers
moved back (`bandLeftMoved`) are the inner right numbers, the matchings of the right letters are defined along the way
(`BandChain`, the right letters being old, so lines), and the lift and the station past the right letters are `ς'` and
`c'`. The numbers moved back are read off the diagonal of the gate at the letters, along the actual wires through the
crossings (Lemma 14.s.crossing: the labels do not notice the crossing), `plusCross_gate_slotDiag_rd`.

* `gateSlotDiag_head_tail`: the diagonal of the gate gives the outer and the inner left numbers moved back;
* `CrossBandLeftFacts`, `CrossBandReadFacts`: the two halves of `CrossBandGateFacts`;
* `crossBandLeftFacts_of`: **the left numbers and the chain of the right letters of a crossing wrap by a string**;
* `crossBandGateFacts_of_parts`: the facts of the gate from the two halves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hr : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {ι : Type} (fa fb : ι → Fin n)

private theorem getElem?_frontOfNums_aux {readers : Fin n → ℕ} :
    ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) (m : ℕ),
    (frontOfNums ls f)[m]? = ls[m]?.map (fun a => (⟨a, f m a⟩ : Σ a : Fin n, Fin (readers a)))
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: w, f, m + 1 => by
      simp only [frontOfNums, List.getElem?_cons_succ]
      exact getElem?_frontOfNums_aux w (fun k => f (k + 1)) m

/-- **The outer and the inner left numbers moved back from the diagonal of the gate**: where the two ends of every
letter of `x :: xs` stand at the successive right lifts (`GateSlotDiag`), the outer left number moved back by `φ` is
the outer right number, and the inner left numbers moved back (`bandLeftMoved`) are the inner right numbers. -/
theorem gateSlotDiag_head_tail (φ : R.Perms) (w : List (Fin n)) (x : ι) (xs : List ι)
    (fL fR : ℕ → ∀ a, Fin (readers a)) (ρ : H)
    (hG : GateSlotDiag T readers hr φ w (frontOfNums ((x :: xs).map fa) fL) (frontOfNums ((x :: xs).map fb) fR) ρ) :
    (fR 0 (fb x)).val = (T.moveSel readers hr φ⁻¹
        (leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa xs ++ (w ++ bandRightW fb xs)) ++ [fb x]) ρ))
        [⟨fa x, fL 0 (fa x)⟩]).pos 0 ∧
      ∀ k (hk : k < xs.length), (fR (k + 1) (fb xs[k])).val =
        (bandLeftMoved T readers hr fa fb φ w xs (frontOfNums (bandLeftW fa xs) (fun m => fL (m + 1)))
          (frontOfNums (xs.map fb) (fun m => fR (m + 1))) (leftLift T.σ [fb x] ρ)).pos k := by
  rw [List.map_cons, List.map_cons, frontOfNums, frontOfNums, GateSlotDiag] at hG
  dsimp only at hG
  have hv : TSel.letters (frontOfNums (xs.map fb) (fun k => fR (k + 1))).reverse = bandRightW fb xs := by
    rw [bandRightW_eq_reverse, TSel.letters, List.map_reverse, ← TSel.letters, frontOfNums_letters]
  rw [hv, frontOfNums_letters] at hG
  obtain ⟨h0, hrest⟩ := hG
  refine ⟨h0.symm, fun k hk => ?_⟩
  have hm := (gateSlotDiag_iff_moved T readers hr fa fb φ w xs _ _ (leftLift T.σ [fb x] ρ)
    (frontOfNums_letters _ _) (frontOfNums_letters _ _)).mp hrest k hk
  refine Eq.trans ?_ hm.symm
  unfold TSel.pos
  rw [getElem?_frontOfNums_aux, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

end SymPlGH.Paper.StepsDiscs


namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


section Band


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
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
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)
local notation "𝐃𝐢" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

set_option maxHeartbeats 16000000 in
/-- **The left numbers and the chain of the right letters of a crossing wrap by a string at the expansions of a key**
(Lemma 14.51): at every expansion of the key, the outer left number moved back and the inner left numbers moved back
are the right numbers, and the matchings of the right letters are defined along the way with the lift `ς'` and the
station `c'` past them. -/
def CrossBandLeftFacts {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (da : 𝐃𝐢)
    (x : Letter) (Xs : List Letter) (z : t.Tuple) (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks) : Prop :=
  ∀ (wP Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP)
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE),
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
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      crossRightNums X frZ r₀ t k z x Xs vd.length 0 = (((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫)
        (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))
          (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))))⁻¹
        (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x] (leftLift (𝐓𝐋𝐔).σ ((bandLeftW (𝐥𝐨) Xs ++
          (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) ++ [𝐥𝐨 (dualLetter x)]) k.2.2.1))
        [⟨𝐥𝐨 x, frZ r₀ t k z 0 (𝐥𝐨 x)⟩]).pos 0) ∧
      (∀ k' < Xs.length, crossRightNums X frZ r₀ t k z x Xs vd.length (k' + 1) =
        (bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x))
          (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))
            (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
            (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z
            ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k') ∧
      BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 k.2.2.2 ∧
      bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
      bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 k.2.2.2 = c'

set_option maxHeartbeats 16000000 in
/-- **The reads and the laws of the gate of a crossing wrap by a string at the expansions of a key** (Lemma 14.51):
at every expansion of the key, the readers of the nested read cups read the numbers of the right letters
(`BandCupsReads`) and the typed crossings have the laws of `PlusGateChi` at them. -/
def CrossBandReadFacts {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (da : 𝐃𝐢)
    (x : Letter) (Xs : List Letter) (z : t.Tuple) : Prop :=
  ∀ (wP Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP)
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE),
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
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      (∀ μP : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
          (bandCastOut (cbBand_hQ X x Xs up) (wrapYGate (dropReads (fun i => (𝐜𝐪 r₀) (i + 2 + o)) eP)
            (dropReads (fun i => (𝐜𝐪 r₀) (i + (2 + Expr.arity eP) + o)) cupE)
            (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)))
            (dropReads (fun i => (𝐜𝐪 r₀) (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE) h₁)),
        HEq (Expr.labelsMap (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) (𝐔).embedIdx
          (𝐔).input_embedIdx (𝐔).output_embedIdx _ μP)
          (wrapYLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 x Xs _ _ _ _ h₁ (cbBand_hQ X x Xs up)
            (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))).2.1 →
        (∀ ν' : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
            (bandCupE (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) (x :: Xs)),
          HEq ν' (bandCastOutLabInv (𝐫𝐝) (cbBand_hQ X x Xs up)
            (wrapYGate (dropReads (fun i => (𝐜𝐪 r₀) (i + 2 + o)) eP)
              (dropReads (fun i => (𝐜𝐪 r₀) (i + (2 + Expr.arity eP) + o)) cupE)
              (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)))
              (dropReads (fun i => (𝐜𝐪 r₀) (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE) h₁) μP).2.1.2.2 →
          BandCupsReads (plusRC X (routeTyping X) (concExtra X)) (x :: Xs)
            (crossRightNums X frZ r₀ t k z x Xs vd.length) ν') ∧
        PlusGateChi X (routeTyping X) (concExtra X) k.2.2.1 x Xs (dropReads (fun i => (𝐜𝐪 r₀) (i + 2 + o)) eP)
          (dropReads (fun i => (𝐜𝐪 r₀) (i + (2 + Expr.arity eP) + o)) cupE)
          (dropReads (fun i => (𝐜𝐪 r₀) (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE) h₁
          (cbBand_hQ X x Xs up) (untwisted_dropReads _ _ chiE hchi)
          (fun m => some (crossRightNums X frZ r₀ t k z x Xs vd.length m))
          (fun m => some (crossRightNums X frZ r₀ t k z x Xs vd.length m)) μP)

set_option maxHeartbeats 64000000 in
/-- **The left numbers and the chain of the right letters of a crossing wrap by a string** (Lemma 14.51, in the proof
of Lemma 14.36): at a closed text `t` of the flattened term of a valid disc `Δ` with empty front, whose parts denote
values and whose pairings are closings or rotations, with one label per run (`PlusOneStart`) and every turn letter off
the colour wires linked to a variable (`hlink`), at a key of the list of the fold of `Δ` with a front of old letters
whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` (`PlusCrossChiShape`, its ports nodes of the program), with the
front numbers `frZ` of the key at its front variables (`hfr`), at a tuple whose codes lie in the route domain: the two
ends of every letter stand at the successive right lifts along the actual wires through the crossings
(`plusCross_gate_slotDiag_rd`), so the outer and the inner left numbers moved back are the right numbers; the right
letters are old, so lines, and their matchings are defined along the way (`BandChain`); and where the lift and the
station past the right letters, at the length of the front of the wrapped disc, are `ς'` and `c'` (`hls`), the facts `CrossBandLeftFacts` hold. -/
theorem crossBandLeftFacts_of {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝐃𝐢} {leaf : 𝐃𝐢 → Bool} {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hs : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hq : GateChiBound (concreteCat X) r₀.program chi)
    (hfr : ∀ z, frZ r₀ t k z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z) {ς' : Equiv.Perm 𝐕} {c' : Fin (𝐌).blocks}
    (hls :
      bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + (da.front (𝐊 r₀)).length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
      bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + (da.front (𝐊 r₀)).length + ((x :: Xs).length - 1 - m)))) k.2.2.1 k.2.2.2 = c') :
    CrossBandLeftFacts X frZ (r₀ := r₀) t k p chi da x Xs z ς' c' := by
  intro wP Cw up vd eP cupE chiE ed pd h₁ lab W o hchi hD hχ hP hC hdisc
  -- the old letters of the string
  have hold : ∀ a ∈ x :: Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    rw [hk] at hfold
    exact hfold a (List.mem_append_left _ ha)
  -- the diagonal of the gate along the wires through the crossings
  have hG : GateSlotDiag (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))
        (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
        (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd
      (frontOfNums ((x :: Xs).map (𝐥𝐨)) (frZ r₀ t k z))
      (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 := by
    have hfrz := hfr z
    subst hws hc
    have hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps) := t.hE
    obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X rfl (plusHidOn X r₀ t) h hv hd hR hmem hfold hdisc
    have hD' := hρ ▸ hdisc
    have hfk := plusFrontKinds_keys_on X r₀ h leaf hv hfront hd hpair hR hmem
    have hF := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hd hpair rfl (mem_plusDiscList.mp hmem).1
    obtain ⟨δ, pa, ω⟩ := k
    dsimp only at hk hfrz hD' hρ hfold hmem hfk hF ⊢
    subst hk
    have hfam := mem_family_of_mem_plusDiscList hmem
    obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
    have hp : compressedSub (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) pa =
        some (plusKeyFlat X r₀ (Disc.wrap p (x :: Xs) chi da, pa, ω)) := compressedSub_flatten hsub
    -- the front of the wrapped disc
    have hs' : (Δ.term (𝐊 r₀)).sub (pa ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
      rw [sub_path hsub]; simp [Disc.term, Term.sub, wrapSteps]
    obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h (partsDen_at_sub hd hs') hvk.1
    have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) :=
      congrArg (fun y => y.1.2.1) (Option.some.inj (hD.symm.trans h₀))
    have hw : ((Disc.wrap p (x :: Xs) chi da).front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf =
        bandLeftW (𝐥𝐨) (x :: Xs) ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) := by
      rw [hvd, bandRightW_eq_reverse]
      simp [Disc.front, dualStr_eq, WordNode.dualWord, bandLeftW, List.map_reverse]
      constructor <;> rfl
    have hfk' : FrontKinds (𝐓𝐋𝐔) t.E 1 ω.1
        (bandLeftW (𝐥𝐨) (x :: Xs) ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)))
        (plusKeyFrontVars X r₀ t.E leaf Δ pa) := hw ▸ hfk
    have hl : (concreteCat X).Listed (x :: Xs) := fun a ha =>
      mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    exact plusCross_gate_slotDiag_rd X (hE := t.hE) hone hdom rfl hp hl hs hq hD' hχ hF hfk' hlink hold _
      (frZ r₀ t (Disc.wrap p (x :: Xs) chi da, pa, ω) z)
      (fun m => frZ r₀ t (Disc.wrap p (x :: Xs) chi da, pa, ω) z
        ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))
      (fun i y _ => by rw [hfrz]; rfl) (fun i y _ => by rw [hfrz]; rfl)
  -- the length of the front of the wrapped disc
  have hvdl : (da.front (𝐊 r₀)).length = vd.length := by
    subst hws hc
    obtain ⟨δ, pa, ω⟩ := k
    dsimp only at hk hmem
    subst hk
    obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
    have hs' : (Δ.term (𝐊 r₀)).sub (pa ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
      rw [sub_path hsub]; simp [Disc.term, Term.sub, wrapSteps]
    obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h (partsDen_at_sub hd hs') hvk.1
    have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) :=
      congrArg (fun y => y.1.2.1) (Option.some.inj (hD.symm.trans h₀))
    rw [hvd, List.length_map]
  have H := gateSlotDiag_head_tail (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) _ vd x Xs _ _ k.2.2.1 hG
  -- the right letters are old, so lines
  have hlines : ∀ y ∈ x :: Xs, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter y))) := by
    subst hws hc
    obtain ⟨-, hofront⟩ := plusKey_discAt_lift_front_on X rfl (plusHidOn X r₀ t) h hv hd t.hE hmem hfold hdisc
    intro y hy l
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
      (hofront _ (List.mem_append_right _ (List.mem_append_right _ (by
        rw [bandRightW_eq_reverse, List.mem_reverse]
        exact List.mem_map_of_mem (f := fun x => 𝐥𝐨 (dualLetter x)) hy))))
  refine ⟨H.1, fun k' hk' => ?_,
    plusBandChain_of_lines X (routeTyping X) (concExtra X) (x :: Xs) _ _ _ hlines, hvdl ▸ hls.1, hvdl ▸ hls.2⟩
  rw [crossRightNums, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  exact H.2 k' hk'

set_option maxHeartbeats 16000000 in
/-- **The facts of the gate of a crossing wrap by a string from its reads and its left numbers**: the reads and the
laws at the expansions of the key (`CrossBandReadFacts`) and the left numbers and the chain (`CrossBandLeftFacts`)
make up `CrossBandGateFacts`. -/
theorem crossBandGateFacts_of_parts {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X} {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} {x : Letter} {Xs : List Letter} {z : t.Tuple} {ς' : Equiv.Perm 𝐕} {c' : Fin (𝐌).blocks}
    (hA : CrossBandReadFacts X frZ (r₀ := r₀) t k p chi da x Xs z) (hB : CrossBandLeftFacts X frZ (r₀ := r₀) t k p chi da x Xs z ς' c') :
    CrossBandGateFacts X frZ (r₀ := r₀) t k p chi da x Xs z ς' c' :=
  fun wP Cw up vd eP cupE chiE ed pd h₁ lab W o hchi hD hχ hP hC hdisc =>
    ⟨hA wP Cw up vd eP cupE chiE ed pd h₁ lab W o hchi hD hχ hP hC hdisc,
      hB wP Cw up vd eP cupE chiE ed pd h₁ lab W o hchi hD hχ hP hC hdisc⟩

end Band

end SymPlGH.Paper.Section14Record
