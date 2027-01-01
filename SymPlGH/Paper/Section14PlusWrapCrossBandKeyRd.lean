module

public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn
public import SymPlGH.Paper.Section14PlusWrapHwRouteDom

/-!
# (14.wrap) at the keys of crossing wraps, at a closed text, on the route domain (proof of Lemma 14.36, Rule 2)

The comparisons (14.wrap) at the key of a crossing wrap by a string (`plusKeyDiscSumOn_crossBand_ne_zero_iff`) and by
the empty string (`plusKeyDiscSumOn_crossNil_ne_zero_iff`) use of the set `Inv` of the closed text only the consistency
of the labels of the disc of the key, which holds at every tuple whose codes lie in the route domain
(`plusDiscAt_drop_consistent_routeDom`). So they hold at every tuple naming the labels with its codes in the route
domain.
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



set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by a string, at a closed text** (Lemma 14.51 along the string and the
identity (14.wrap) of the proof of Lemma 14.36): at a key of the list of the fold of `Δ` whose disc is the crossing wrap
`.wrap p (x :: Xs) χ da` by a string of listed letters with listed duals, at a tuple naming the labels `ℓ` whose codes lie in the route domain,
when at the data of the key (`hW`) the gate of the expansion covers the readers of its output reading the outer letter
at its number moved back, the inner letters at their numbers (`CrossMidQ` at the positions `oL`, `oR`) and the dual
letter at its number, the matchings of the right letters are defined along the way, and the value of the key `Ki` is the
station row of the wrapped disc at the lift past the right letters and the station reached through their matchings,
the value of the key does not vanish exactly when that of `Ki` does not. -/
theorem plusKeyDiscSumOn_crossBand_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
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
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (mid Lt Ut : List (Fin (𝐓𝐃).letters)) (oL oR : ℕ → Option ℕ),
        mid.length = Xs.length + (up.length + Xs.length) ∧ Lt.length = Xs.length ∧ Ut.length = up.length ∧
        WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1 x Xs
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          h₁ (cbBand_hQ X x Xs up) (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
          (frZ r₀ t k z 0 (𝐥𝐨 x))
          (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - 0)) (𝐥𝐨 (dualLetter x)))
          (CrossMidQ mid ((𝐓𝐃).appendPosO Lt oL ((𝐓𝐃).appendPosO Ut (fun _ => none) oR))) ∧
        (∀ k' < Xs.length, oL k' = none ∨ oL k' = some ((bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨)
          (fun x => 𝐥𝐨 (dualLetter x)) (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k')) ∧
        (∀ k' < Xs.length, oR k' = none ∨ oR k' = some (TSel.pos
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1))).reverse k')) ∧
        BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1
          k.2.2.2 ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1)
          (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))
          (frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length))) (frontOfNums_letters _ _)
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))
            k.2.2.1 k.2.2.2)) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk hY hz
  obtain ⟨mid, Lt, Ut, oL, oR, hmid, hLt, hUt, hgate, hoL, hoR, hch, hinner⟩ :=
    hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) vd (frZ r₀ t k z)
  have hlet : ∀ a ∈ (bandFront (frontOfNums (bandLeftW (𝐥𝐨) (x :: Xs)) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length)))
      (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))).letters,
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    rw [← hword, frontOfNums_letters] at ha
    exact hofront a ha
  have hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront (frontOfNums (bandLeftW (𝐥𝐨) (x :: Xs)) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length)))
      (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))))
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) (x :: Xs) ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)))
        k.2.2.1), (𝐌).isLine y.1 := by
    intro y hy
    obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [heq]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (hlet a ha)
  rw [hval, hinner]
  refine Iff.trans (Eq.to_iff (congrArg (· ≠ 0)
    (plus_stationRow_tw X _ _ hword _ (by rw [← hword]; exact frontOfNums_letters _ _) _ _))) ?_
  exact stationRow_wrapYE_ne_zero_iff_pos (ML := 𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X))
    (plusTD_twistsReaders X (routeTyping X) (concExtra X) (routePerm X) (𝐫𝐝) (𝐡𝐫))
    (plusML_row X (routeTyping X) (concExtra X)) k.2.2.1 x Xs _ _ _ _ h₁ (cbBand_hQ X x Xs up) _ hc1
    _ _ _ _ (frontOfNums_letters _ _) (frontOfNums_letters _ _) _ (frontOfNums_letters _ _) k.2.2.2 hl hch
    mid Lt Ut hmid hLt hUt oL oR hoL hoR hgate _

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by a string against the key of the wrapped disc, at a closed text**
(Lemma 14.51 along the string and the identity (14.wrap) of the proof of Lemma 14.36): under the hypotheses of
`plusKeyDiscSumOn_crossBand_ne_zero_iff`, the right lift and the station past the right letters being `ς'` and `c'`
and the numbers of the front of the key of `da` those of the key between the left and the right letters, the value of
the key does not vanish exactly when the value of the key of `da` at the position followed by `wrapSteps`, `ς'` and
`c'` does not. -/
theorem plusKeyDiscSumOn_crossBand_inner_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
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
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (mid Lt Ut : List (Fin (𝐓𝐃).letters)) (oL oR : ℕ → Option ℕ),
        mid.length = Xs.length + (up.length + Xs.length) ∧ Lt.length = Xs.length ∧ Ut.length = up.length ∧
        WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1 x Xs
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          h₁ (cbBand_hQ X x Xs up) (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
          (frZ r₀ t k z 0 (𝐥𝐨 x))
          (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - 0)) (𝐥𝐨 (dualLetter x)))
          (CrossMidQ mid ((𝐓𝐃).appendPosO Lt oL ((𝐓𝐃).appendPosO Ut (fun _ => none) oR))) ∧
        (∀ k' < Xs.length, oL k' = none ∨ oL k' = some ((bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨)
          (fun x => 𝐥𝐨 (dualLetter x)) (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k')) ∧
        (∀ k' < Xs.length, oR k' = none ∨ oR k' = some (TSel.pos
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1))).reverse k')) ∧
        BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1
          k.2.2.2 ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))
          k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ ≠ 0 :=
  plusKeyDiscSumOn_crossBand_ne_zero_iff_rd X hid frZ dfl hws h hv hd hR hmem hfold hex hk hshape hY hdom hz _
    (fun wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc => by
      obtain ⟨mid, Lt, Ut, oL, oR, hmid, hLt, hUt, hgate, hoL, hoR, hch, hς, hc, hf⟩ :=
        hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
      refine ⟨mid, Lt, Ut, oL, oR, hmid, hLt, hUt, hgate, hoL, hoR, hch, ?_⟩
      subst hς hc
      exact plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc _ _ hz _ _ hf)

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by the empty string, at a closed text** (Lemma 14.51 with no letter and
the identity (14.wrap) of the proof of Lemma 14.36): at a key of the list of the fold of `Δ` whose disc is the crossing
wrap `.wrap p [] χ da` by the empty string (the port of the empty string of a rotation), at a tuple of `Inv` naming the
labels `ℓ`, when at the data of the key (`hW`) the gate of the expansion covers every row (`WrapYGateRange0`) and the
value of the key `Ki` is the station row of the wrapped disc at the same lift and station, the value of the key does
not vanish exactly when that of `Ki` does not. -/
theorem plusKeyDiscSumOn_crossNil_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    (hk : k.1 = .wrap p [] chi da) (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi [])
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) []) (bandLeftW (𝐥𝐨) [] ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) []) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [] = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program [])) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi [] →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      WrapYGateRange0 (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) h₁ (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)) ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))
          (frontOfNums vd (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk (by simp) hz
  obtain ⟨hgate, hinner⟩ := hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hf : frontOfNums (bandLeftW (𝐥𝐨) [] ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []))
      (frZ r₀ t k z) = frontOfNums vd (frZ r₀ t k z) := by
    simp [bandLeftW, bandRightW]
  rw [hval, hinner]
  refine Iff.trans ?_ (Iff.of_eq (congrArg (· ≠ 0) (plus_stationRow_tw X _ _ hf
    (by rw [hf]; exact frontOfNums_letters _ _) (frontOfNums_letters _ _) _ _)))
  exact stationRow_wrapYE_nil_ne_zero_iff (ML := 𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 _ _ _ _ h₁ _ hc1 hgate _ _
    (by rw [frontOfNums_letters]; simp [bandLeftW, bandRightW]) k.2.2.2

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by the empty string against the key of the wrapped disc, at a closed
text, on the route domain**: under the hypotheses of `plusKeyDiscSumOn_crossNil_ne_zero_iff_rd`, the numbers of the
front of the key of `da` at the same lift and station being those of the key, the value of the key does not vanish
exactly when the value of the key of `da` at the position followed by `wrapSteps` does not. -/
theorem plusKeyDiscSumOn_crossNil_inner_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    (hk : k.1 = .wrap p [] chi da) (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi [])
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) []) (bandLeftW (𝐥𝐨) [] ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) []) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [] = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program [])) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi [] →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      WrapYGateRange0 (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) h₁ (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)) ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) z) = frontOfNums vd (frZ r₀ t k z)) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2)
        (words := words)).val ℓ ≠ 0 :=
  plusKeyDiscSumOn_crossNil_ne_zero_iff_rd X hid frZ dfl hws h hv hd hR hmem hfold hex hk hshape hdom hz _
    (fun wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc => by
      obtain ⟨hgate, hf⟩ := hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
      exact ⟨hgate, plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc _ _ hz _ _ hf⟩)

set_option maxHeartbeats 16000000 in
/-- **The slots of a crossing wrap by a string** `x :: Xs` at the data of a key (the hypothesis `hW` of
`plusKeyDiscSumOn_crossBand_inner_ne_zero_iff_rd`): at every expansion of the key, the gate covers the rows it must,
the inner letters stand at their numbers, the matchings of the right letters are defined along the way, the lift and the
station past the right letters are `ς'` and `c'`, and the numbers of the front of the key of the wrapped disc are those
of the key between the left and the right letters. -/
def CrossBandSlotsOn {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (p : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (x : Letter) (Xs : List Letter) (z : t.Tuple) (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks) : Prop :=
  ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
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
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (mid Lt Ut : List (Fin (𝐓𝐃).letters)) (oL oR : ℕ → Option ℕ),
        mid.length = Xs.length + (up.length + Xs.length) ∧ Lt.length = Xs.length ∧ Ut.length = up.length ∧
        WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1 x Xs
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          h₁ (cbBand_hQ X x Xs up) (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
          (frZ r₀ t k z 0 (𝐥𝐨 x))
          (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - 0)) (𝐥𝐨 (dualLetter x)))
          (CrossMidQ mid ((𝐓𝐃).appendPosO Lt oL ((𝐓𝐃).appendPosO Ut (fun _ => none) oR))) ∧
        (∀ k' < Xs.length, oL k' = none ∨ oL k' = some ((bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨)
          (fun x => 𝐥𝐨 (dualLetter x)) (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k')) ∧
        (∀ k' < Xs.length, oR k' = none ∨ oR k' = some (TSel.pos
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1))).reverse k')) ∧
        BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1
          k.2.2.2 ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))
          k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length))

set_option maxHeartbeats 16000000 in
/-- **The slots of a crossing wrap by the empty string** at the data of a key (the hypothesis `hW` of
`plusKeyDiscSumOn_crossNil_inner_ne_zero_iff_rd`): at every expansion of the key, the gate covers every row and the
numbers of the front of the key of the wrapped disc are those of the key. -/
def CrossNilSlotsOn {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (p : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (z : t.Tuple) : Prop :=
  ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) []) (bandLeftW (𝐥𝐨) [] ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) []) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [] = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program [])) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi [] →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      WrapYGateRange0 (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) h₁ (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)) ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) z) = frontOfNums vd (frZ r₀ t k z)

end SymPlGH.Paper.Section14Record
