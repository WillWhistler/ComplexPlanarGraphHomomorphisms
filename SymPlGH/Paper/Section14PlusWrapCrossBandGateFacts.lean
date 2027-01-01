module

public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyRd
public import SymPlGH.Paper.Section14PlusWrapCrossGateCup
public import SymPlGH.Paper.Section14PlusWrapCrossKindDrops

/-!
# The facts of the gate of a crossing wrap by a string at the expansions of a key (Lemma 14.51)

At a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da`, the slots `CrossBandSlotsOn` follow from facts of the
gate at every expansion of the key (`CrossBandGateFacts`): the readers of the nested read cups read the numbers of the
right letters (`crossRightNums`), the typed crossings have the laws of `PlusGateChi`, the left numbers moved back are
the right numbers, and the matchings of the right letters are defined with the lift and the station of the wrapped
disc. The colour turns at the cups of a crossing wrap are its readers of colour letters (`plusCross_cup_kindDrops`).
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

attribute [local instance] Classical.propDecidable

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


set_option maxHeartbeats 4000000 in
/-- **The colour turns at the cups of a crossing wrap are its readers of colour letters** (Lemma 14.36, the colour
summands at Rule 2): as `plusCross_chi_kindDrops`, at the nested cups `cupE` of the string. -/
theorem plusCross_cup_kindDrops {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝐃𝐢} (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) {k : PlusDiscKey X}
    (hsub : (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)))
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} (hk : k.1 = .wrap p Y chi da)
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up))
    (ed : Expr (𝐔).signature up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) {pC : List ℕ}
    (hC : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Y)) =
        some (⟨_, _, cupE⟩, pC))
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)}
    {labE : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) t.E} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)}
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) lab ρ t.E labE k.2.1 W o ρ') :
    KindDrops (fun i => (𝐜𝐪 r₀) (i + (2 + Expr.arity eP) + o)) (colF (concreteCat X)) cupE := by
  intro j a hj
  have hjs := mem_readSlots_of_kindIdx cupE j a hj
  have hjl := lt_arity_of_kindIdx_succ cupE hj
  have hps := vars_nil_of_varKinds _ _ hC (varKinds_cupPorts (concreteCat X) r₀.program _)
  subst hps
  have hw : j ∈ wordCoords ws (plusX X (routeTyping X) (concExtra X))
      (plusWp X (routeTyping X) (concExtra X) ws)
      ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Y)) := by
    rcases plus_readSlots_sub X (routeTyping X) (concExtra X) ws _ hC j hjs with h | h
    · exact h
    · exact absurd h List.not_mem_nil
  subst hws hc
  have hsub' : (Δ.term (𝐊 r₀)).sub (k.2.1 ++ [Step.compL, Step.tens_r]) =
      some (.atom ((plusKinds (concreteCat X) r₀.program).cup Y)) := by
    rw [sub_path hsub, hk]
    simp [Disc.term, Term.sub]
  have hcs := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub'
  have hroot := wordCoords_shift_sub (plusX X (routeTyping X) (concExtra X)) _ _ hcs t.hE j hw
  have hoff : offAt t.E (k.2.1 ++ [Step.compL, Step.tens_r]) = o + (2 + Expr.arity eP) := by
    rw [(hdisc.offAt_append _).1]
    simp only [offAt, offAt_nil, Expr.arity]
    omega
  rw [hoff] at hroot
  have hlt : j + (2 + Expr.arity eP) < Expr.arity (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) := by
    simp only [Expr.arity, arity_castSource']
    omega
  have hk1 := (DiscAt.kindIdx_getD hdisc).2 _ hlt
  have hk2 : (Expr.kindIdx (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)).getD
      (j + (2 + Expr.arity eP)) 0 = (Expr.kindIdx cupE).getD j 0 := by
    rw [show j + (2 + Expr.arity eP) = (j + (1 + Expr.arity eP)) + 1 by omega]
    rw [kindIdx_comp_left _ _ (by simp only [Expr.arity]; omega), kindIdx_tensor_right]
  exact plusColourCoords_eq_colF (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
    (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (j := j + (2 + Expr.arity eP) + o) (a := a)
    (by rw [show j + (2 + Expr.arity eP) + o = o + (2 + Expr.arity eP) + j by omega]; exact hroot)
    (hk1.trans (hk2.trans hj))

variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

/-- **The numbers of the right letters of a crossing wrap by `x :: Xs`**, from the outside in: the number of the dual
of the letter `m` at its place `|x :: Xs| + n + (|x :: Xs| - 1 - m)` of the front of the key, `n` the length of the
front of the wrapped disc. -/
def crossRightNums (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (z : t.Tuple) (x : Letter) (Xs : List Letter) (n : ℕ) (m : ℕ) : ℕ :=
  (frZ r₀ t k z ((x :: Xs).length + n + ((x :: Xs).length - 1 - m)) (𝐥𝐨 (dualLetter ((x :: Xs).getD m x)))).val

set_option maxHeartbeats 16000000 in
/-- **The facts of the gate of a crossing wrap by a string at the expansions of a key** (Lemma 14.51): at every
expansion of the key, with the identity `eP` of the port (an expression of identities, so between equal words), at the
labels of the expansion with the readers at the colour turns replaced, with the numbers `ns` of the right letters:
the readers of the nested read cups read `ns` (`BandCupsReads`), the typed crossings have the laws of `PlusGateChi` at
`ns`, the outer left number moved back and the inner left numbers moved back are the right numbers, and the matchings of
the right letters are defined along the way with the lift `ς'` and the station `c'` past them. -/
def CrossBandGateFacts {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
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
          (fun m => some (crossRightNums X frZ r₀ t k z x Xs vd.length m)) μP) ∧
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


end Band

end SymPlGH.Paper.Section14Record
