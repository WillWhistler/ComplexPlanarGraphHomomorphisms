module

public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn
public import SymPlGH.Paper.Section14PlusWrapHwRouteDom
public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyRd
public import SymPlGH.Paper.Section14PlusWrapFoldCrossNil

/-!
# The value at the key of a crossing wrap by the empty string (proof of Lemma 14.36, Rule 2)

At the key of a crossing wrap `.wrap p [] χ da` by the empty string, at a tuple naming the labels whose codes lie in the
route domain, the value is the map of the gate (`wrapCrossNilMap`) at the value of the wrapped disc at the same lift and
station (Lemma 14.51 with no letter). When the gate fixes that value up to a nonzero scalar, the value of the key is that
multiple of the value of the key of the wrapped disc (`plusKeyDiscSumOn_crossNil_val_rd`,
`plusKeyDiscSumOn_crossNil_inner_val_rd`).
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



set_option maxHeartbeats 16000000 in
/-- **The slots of a crossing wrap by the empty string with the gate fixing the wrapped disc** at the data of a key:
at every expansion of the key, the map of the gate (`wrapCrossNilMap`) sends the value of the wrapped disc at the lift
and the station of the key to a nonzero multiple of it, and the numbers of the front of the key of the wrapped disc are
those of the key. -/
def CrossNilFixSlotsOn {r₀ : Record} {ws : WordProgram}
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
      (∃ a : (routeLetters X).K.K, a ≠ 0 ∧
        wrapCrossNilMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) k.2.2.1
            (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
            (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE)
            (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) h₁
            (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
            (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
              (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
              (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))
              (frontOfNums vd (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2) =
          a • stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
              (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
              (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))
              (frontOfNums vd (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2) ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) z) = frontOfNums vd (frZ r₀ t k z)

set_option maxHeartbeats 32000000 in
/-- **The value at the key of a crossing wrap by the empty string, at a closed text, on the route domain** (Lemma 14.51
with no letter): at a key of the list of the fold of `Δ` whose disc is the crossing wrap `.wrap p [] χ da`, at a tuple
naming the labels `ℓ` whose codes lie in the route domain, when at the data of the key the gate fixes the value of the
wrapped disc up to a nonzero scalar and the numbers of its front are those of the key (`CrossNilFixSlotsOn`), the value
of the key is a nonzero multiple of the value of the key of `da` at the position followed by `wrapSteps`, at the same
lift and station. -/
theorem plusKeyDiscSumOn_crossNil_val_rd {r₀ : Record} {ws : WordProgram}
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
    (hW : CrossNilFixSlotsOn X hid frZ (r₀ := r₀) t k p chi da z) :
    ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
          (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
        a • (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
          (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2)
          (words := words)).val ℓ := by
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk (by simp) hz
  obtain ⟨⟨a, ha, hfix⟩, hf⟩ := hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hfr : frontOfNums (bandLeftW (𝐥𝐨) [] ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []))
      (frZ r₀ t k z) = frontOfNums vd (frZ r₀ t k z) := by
    simp [bandLeftW, bandRightW]
  have hinner := plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc k.2.2.1 k.2.2.2 hz _
    (frontOfNums_letters _ _) hf
  refine ⟨a, ha, ?_⟩
  rw [hval, hinner, ← hfix]
  rw [plus_stationRow_tw X _ _ hfr (frontOfNums_letters _ _) (by
    rw [frontOfNums_letters]; simp [bandLeftW, bandRightW]) _ _]
  exact stationRow_wrapCrossNil (ML := 𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 _ _ _ _ h₁ _ hc1 _ _
    (frontOfNums_letters _ _) k.2.2.2

end SymPlGH.Paper.Section14Record
