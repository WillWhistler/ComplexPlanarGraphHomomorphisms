module

public import SymPlGH.Paper.Section14PlusWrapCrossKeyFac
public import SymPlGH.Paper.Section14PlusKeyCrossClose

/-!
# The directions met along a crossing wrap by a string, at the key (proof of Lemma 14.36, Rule 2)

At a key of the list of the fold of `Δ` whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` by a string of listed old
letters, at a tuple naming the labels `ℓ` whose codes lie in the route domain, when the facts of the gate hold at the
data of the key (`CrossFacInSlotsOn`), the composites of the maps `plusCrossLetterMapTR` of the letters after the first
`j` letters, read off the numbers of the right letters and the front of the wrapped disc, at the value of the key of
the wrapped disc, have their directions among the padded canonical directions extended by the zero row (Lemma 14.51
along the rest of the string, Lemma 14.s.crossing, Lemma 14.56): `plusKeyDiscSumOn_crossBand_inner_close_rd`.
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

set_option maxHeartbeats 32000000 in
/-- **The directions met along a crossing wrap by a string lie among the canonical directions, at the key** (Lemma
14.51 along the rest of the string, Lemma 14.s.crossing, Lemma 14.56): under the hypotheses of
`plusKeyDiscSumOn_crossBand_inner_fac_rd`, at the top code `g` of the facts of the gate, the composites of the maps
`plusCrossLetterMapTR` of the data of the letters after the first `j` letters, along the moves `plusWrapLetterNextR`
from the right lift and the station of the key, at the value of the key of `da` at the position followed by
`wrapSteps`, `ς'` and `c'`, have their directions among the padded canonical directions extended by the zero row. -/
theorem plusKeyDiscSumOn_crossBand_inner_close_rd {r₀ : Record} {ws : WordProgram}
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
    (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (hW : CrossFacInSlotsOn X hid frZ r₀ t k p chi da x Xs z tops g ς' c') :
    ∃ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd)) ∧
      ∀ j < (plusCrossLabels X vd (x :: Xs) (crossTR X frZ r₀ t k (x :: Xs) vd z)).length,
        lineDir (routeLetters X).K.K (linComp ((threadMaps (plusWrapLetterNextR X)
            (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g)
            (plusCrossLabels X vd (x :: Xs) (crossTR X frZ r₀ t k (x :: Xs) vd z)) (k.2.2.1, k.2.2.2)).drop j)
          ((plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
            (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ))
          ∈ Set.range (plusDirsSucc (plusDirCanonP X Cf finite (plusPortBound X + 1))) := by
  unfold CrossFacInSlotsOn at hW
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, -⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk hY hz
  obtain ⟨ns, hg, hp, hc, hx, hP', hC', hχ', hn, hdg, hch, htop, hς, hc'', hf⟩ :=
    hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  subst hς hc''
  have hinner := plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc _ _ hz _ (frontOfNums_letters _ _) hf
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
  rw [hinner]
  exact plusCrossGateFac_hclose X tops (plusCrossShpOf X p) Cf finite (x :: Xs) ns k.2.2.1
    (plusCrossLabM X (𝐐 r₀ o) eP cupE chiE ed h₁ (lab z)) hc1 hg hx hC'.2 hχ' hold
    (crossTL X frZ r₀ t k (x :: Xs) z) (crossTR X frZ r₀ t k (x :: Xs) vd z) (crossTX X frZ r₀ t k (x :: Xs) vd z)
    (frontOfNums_letters _ _) (by simp [TSel.letters, frontOfNums_letters]) (frontOfNums_letters _ _) hn hdg
    k.2.2.2 hl hch ⟨dropReads (fun i => (𝐐 r₀ o) (i + cbOffD X (Rd := 𝐘𝐑 (x :: Xs)) eP cupE chiE)) ed, rfl⟩
    _ rfl g htop

end SymPlGH.Paper.Section14Record
