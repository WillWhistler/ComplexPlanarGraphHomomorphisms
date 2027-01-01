module

public import SymPlGH.Paper.Section14PlusWrapCrossKeyFac
public import SymPlGH.Paper.Section14PlusWrapCrossFacParts
public import SymPlGH.Paper.Section14PlusWrapCrossBandLeftNums
public import SymPlGH.Paper.Section14PlusKeyFOneAll
public import SymPlGH.Paper.Section14WrapCrossMirrorDrop
public import SymPlGH.Paper.Section14PlusWrapRotNilVal
public import SymPlGH.Paper.Section14PlusKeyShp

/-!
# The facts of the gate of a crossing wrap by a string for the factorisation of its value (Lemma 14.51)

At a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` with a nonempty port, the facts `CrossFacInSlotsOn` of
the gate hold (`crossFacInSlotsOn_of`) when, at every expansion of the key, the cups have the value `cups` at the
numbers of the right letters, the readers of the crossings read those numbers and the top code names the top label of
the wrapped disc (`CrossFacGateVals`): the identity of the port has the value of the identity of its word
(`plusCross_port_words`), the crossings the value `plusCrossChiW` (`plusCrossChiW_eval_of_shape`), the numbers of the
right letters are `crossRightNums`, the left numbers are those moved from them (`GateSlotDiag`), the matchings of the
right letters are defined with the lift and the station `ς'`, `c'`, and the numbers of the front of the wrapped disc
are those of the key between the left and the right letters.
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


/-- **The word of the port of a crossing wrap** is the word of its shape. -/
theorem plusCross_port_words {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {wsr : WordProgram}
    (hsh : PlusCrossChiShape (concreteCat X) wsr p chi Y) (hne : p ≠ []) :
    p.map (𝐥𝐨) = plusCrossPort X (plusCrossShpOf X p) := by
  rcases hsh with ⟨s, q, rfl, -, -⟩ | ⟨oR, oL, q, rfl, -, -⟩
  · rw [plusCrossShpOf_det]
    rfl
  · rcases oR with _ | sR <;> rcases oL with _ | sL
    · exact absurd rfl hne
    · simp only [rotSideColours, List.nil_append]
      rw [plusCrossShpOf_one]
      rfl
    · simp only [rotSideColours, List.append_nil]
      rw [plusCrossShpOf_one]
      rfl
    · simp only [rotSideColours]
      rw [plusCrossShpOf_two]
      rfl

set_option maxHeartbeats 16000000 in
/-- **The values of the cups, the readers of the crossings and the top code at the expansions of a crossing wrap**
(the facts of `CrossFacInSlotsOn` read off the labels of the gate): at every expansion of the key, with the identity
`eP` of the port between equal words, the cups have the value `cups` at the numbers `crossRightNums` of the right
letters with their slots, the readers of the crossings read those numbers, and the top code `g` names the top label of
the wrapped disc. -/
def CrossFacGateVals (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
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
      (∀ (hg : WrapGateOne (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))
          (hc : wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ Cw),
        eval 𝐂 (cbPartC X (𝐐 r₀ o) eP cupE) (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.1.2.2
            hg.1.2.2 hc = 𝐛 (x :: Xs) (crossRightNums X frZ r₀ t k z x Xs vd.length) ∧
          CupSlots 𝐂 𝐫𝐜 (x :: Xs) (crossRightNums X frZ r₀ t k z x Xs vd.length)) ∧
      CrossLayerReads (x :: Xs).length (crossRightNums X frZ r₀ t k z x Xs vd.length) _
        (castSourceLabInv h₁ _ (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)).2.2).2.1.2.1 ∧
      tops g = Expr.top (cbPartD X (Rd := 𝐘𝐑 (x :: Xs)) (𝐐 r₀ o) eP cupE chiE ed)
        (wrapYInner (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)))

set_option maxHeartbeats 16000000 in
/-- **The facts of the gate of a crossing wrap by a string for the factorisation of its value** (Lemma 14.51, the
hypothesis of `plusKeyDiscSumOn_crossBand_inner_fac_rd`): at a key of the list of the fold of `Δ` whose disc is a
crossing wrap `.wrap p (x :: Xs) χ da` with a nonempty port and a front of old letters, at a tuple whose codes lie in
the route domain, with the front numbers at the front variables of the keys, where the lift and the station past the
right letters are `ς'` and `c'` and the values of the cups, the readers of the crossings and the top code are as in
`CrossFacGateVals`, the facts `CrossFacInSlotsOn` hold. -/
theorem crossFacInSlotsOn_of {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hs : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs)) (hne : p ≠ [])
    (hq : GateChiBound (concreteCat X) r₀.program chi)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z) {ς' : Equiv.Perm 𝐕} {c' : Fin (𝐌).blocks}
    (hls :
      bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + (da.front (𝐊 r₀)).length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
      bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + (da.front (𝐊 r₀)).length + ((x :: Xs).length - 1 - m)))) k.2.2.1 k.2.2.2 = c')
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hV : CrossFacGateVals X frZ r₀ t k p chi da x Xs z tops g) :
    CrossFacInSlotsOn X (plusHidOn X) frZ r₀ t k p chi da x Xs z tops g ς' c' := by
  intro wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
  have hR := (congrArg (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws) hc.symm).trans t.hE
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  have hP' := hP
  rw [hws] at hP'
  have hPid : Expr.IdOnly eP := plusIdOnly_of_expand_idPorts (concreteCat X) r₀.program _ _ hP'
  obtain rfl := Expr.IdOnly.eq eP hPid
  obtain ⟨pχ, hχ'⟩ := hχ
  have hχ'' := hχ'
  rw [hws] at hχ''
  have hC' := hC
  rw [hws] at hC'
  have hun : Expr.Untwisted (𝐓𝐋𝐔).σ chiE := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) _ _
    (forced_flatten_of_shape (concreteCat X) r₀.program hsh) hχ''
  have hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) _ _
    (forced_cupPorts (concreteCat X) r₀.program _) hC'
  have hold : ∀ a ∈ x :: Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    rw [hk] at hfold
    exact hfold a (List.mem_append_left _ ha)
  -- the word of the port
  have hpl : ∀ a ∈ p, a ∈ (concreteCat X).letters := by
    rcases hs with ⟨s, q, rfl, -, -⟩ | ⟨oR, oL, q, rfl, -, -⟩
    · intro a ha
      simp only [detPort, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact colourLetter_mem_letters _ _ _
    · intro a ha
      rcases oR with _ | sR <;> rcases oL with _ | sL <;>
        simp only [rotSideColours, colourPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.nil_append, List.append_nil] at ha <;>
        rcases ha with (rfl | rfl) | (rfl | rfl) <;> exact colourLetter_mem_letters _ _ _
  have hwP : wP = p.map (𝐥𝐨) := by
    have e := Option.some.inj (hP'.symm.trans
      (plus_idPorts_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program p hpl))
    exact congrArg (fun y => y.1.1) e
  -- the facts of the gate from the left numbers
  have hL := crossBandLeftFacts_of X frZ t hws h hv hfront hd hpair hc hmem hfold hone hlink hk hs hq
    (fun z' => hfr k z') hdom hls
  obtain ⟨-, -, hchain, hlift, hst⟩ := hL wP Cw up vd eP cupE chiE ed pd h₁ lab W o hun hD ⟨pχ, hχ'⟩ hP hC hdisc
  obtain ⟨hcups, hrd, htop⟩ := hV wP Cw up vd eP cupE chiE ed pd h₁ lab W o hD ⟨pχ, hχ'⟩ hP hC hdisc
  have hg := crossFac_wrapGateOne X t hws hc hsub hk hsh eP cupE chiE ed h₁ hdisc (𝐐 r₀ o) z
  have hK := plusCross_chi_kindDrops X t hws hc hsub hk hsh eP cupE chiE ed h₁ hχ' hdisc
  have hG' : GateSlotDiag (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))
        (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
        (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd
      (frontOfNums ((x :: Xs).map (𝐥𝐨)) (frZ r₀ t k z))
      (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 := by
    have hfrz := hfr k z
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
    exact plusCross_gate_slotDiag_rd X (hE := t.hE) hone hdom rfl hp hl hs hq hD' ⟨pχ, hχ'⟩ hF hfk' hlink hold _
      (frZ r₀ t (Disc.wrap p (x :: Xs) chi da, pa, ω) z)
      (fun m => frZ r₀ t (Disc.wrap p (x :: Xs) chi da, pa, ω) z
        ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))
      (fun i y _ => by rw [hfrz]; rfl) (fun i y _ => by rw [hfrz]; rfl)

  refine ⟨crossRightNums X frZ r₀ t k z x Xs vd.length, hg, rfl, wordPerm_eq_of_untwisted cupE hcu,
    wordPerm_eq_of_untwisted chiE hun, ?_, hcups hg _, ?_, crossRightNums_gateNums X frZ t k z x Xs vd,
    hG', hchain, htop, hlift, hst, crossFac_front X frZ r₀ t hws h hv hd hmem hk hfr hD ς' c' z⟩
  · refine (eval_of_idOnly (𝐂) _ (idOnly_mapSig _ _ _ _ (idOnly_dropReads _ _ hPid)) _ _ _).trans ?_
    rw [hwP]
    exact congrArg (ids 𝐂) (plusCross_port_words X hs hne)
  · rw [hws] at hχ'
    exact plusCrossChiW_eval_of_shape X hs hne hq hold hχ' _ hK _ _ hg.2.2.1 hrd _

end SymPlGH.Paper.Section14Record
