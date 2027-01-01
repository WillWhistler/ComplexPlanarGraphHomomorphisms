module

public import SymPlGH.Paper.Section14PlusWrapBandHwOn
public import SymPlGH.Paper.Section14PlusC3RootRouteDom

/-!
# (14.wrap) at wraps by one letter and by bands, at a closed text, on the route domain

The comparisons (14.wrap) of the proof of Lemma 14.36 (Rule 2) at the key of a wrap by one letter or by a band of old
letters against the key of the wrapped disc use of the set `Inv` of the closed text only the consistency of the labels
of the disc of the key, and that consistency holds at every tuple whose codes lie in the route domain
(`plusDiscAt_drop_consistent_routeDom`). So the comparisons hold at every tuple naming the labels with its codes in the
route domain: `plusWrap1Labs_ne_zero_iff_rd`, `plusKeyDiscSumOn_wrap1_ne_zero_iff_rd`,
`plusKeyDiscSumOn_wrap1_inner_ne_zero_iff_rd`, `plusKeyDiscSumOn_band_ne_zero_iff_rd`,
`plusKeyDiscSumOn_band_inner_ne_zero_iff_rd`. A tuple of `Inv` has its codes in the route domain
(`plusRouteDomAt_of_inv`), so these extend the comparisons on `Inv`.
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
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝐖𝐌" => plusWrap1EM X (routeTyping X) (concExtra X)
local notation "𝐂𝐨𝐧𝐬" => (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰))
  (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝)

/-! ## The wrap by one letter at a labelled disc, on the route domain -/

private theorem wrap_cons_heq_rd {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') (ρ : Equiv.Perm 𝐕)
    (hc : (𝐂𝐨𝐧𝐬) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e l)) :
    (𝐂𝐨𝐧𝐬) ρ ((𝐔).toMirrors e') ((𝐔).labelsToMirrors e' l') := by
  subst h
  cases hl
  exact hc


section Wrap1

variable {r₀ : Record} {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {t : ClosedTextOn X ws c}
  (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
  (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed))
  {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm 𝐕}
  (hD : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) lab 1 t.E (plusRootLab ws t.hE hid) p W o ρ)
  {z : t.Tuple} (hz : PlusRouteDomAt ws t.hE z)
  (Q : ℕ → Bool)
  (hQ : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)),
    Q (i + 1) = false)

local notation "𝐐𝐢" => fun i => Q (i + wrap1Off X x)
local notation "𝐞𝐢" => dropReads (𝐐𝐢) ed
local notation "𝐥𝐢" => (lab z).2.2.2.2.2.2.2.1
local notation "𝐥𝐰𝐫" => (𝐔).labelsToMirrors _ (plusWrap1Labs X x ed (𝐐𝐢) (lab z))

include hD hz hQ

set_option maxHeartbeats 3000000 in
/-- The labels of the gate and the inner disc with colour readers replaced are consistent at the lift, at a tuple
whose codes lie in the route domain. -/
theorem plusWrap1Labs_consistent_rd : (𝐂𝐨𝐧𝐬) ρ (𝐖𝐌 x (𝐞𝐢)) (𝐥𝐰𝐫) := by
  obtain ⟨he, hl⟩ := dropLab_plusWrap1E_heq X x ed Q hQ (lab z)
  exact wrap_cons_heq_rd X he _ _ hl ρ (plusDiscAt_drop_consistent_routeDom (hE := t.hE) hid hz hD Q)

set_option maxHeartbeats 6000000 in
/-- **The one-letter wrap on an old front preserves nonvanishing** when the gate numbers match, at a tuple whose codes
lie in the route domain. -/
theorem plusWrap1Labs_ne_zero_iff_rd
    (i : Fin ((𝐫𝐝) (𝐥𝐨 x))) (j : Fin ((𝐫𝐝) (𝐥𝐨 (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hfront : ∀ a ∈ [𝐥𝐨 x] ++ (vd ++ [𝐥𝐨 (dualLetter x)]),
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (c c₂ : Fin (𝐌).blocks)
    (hc₂ : (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ) (𝐥𝐨 (dualLetter x)) j] c = some c₂)
    (hdiag : ((𝐓𝐃).readerAct (Expr.top ed (𝐥𝐢))⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x]
      (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) ρ)) (𝐥𝐨 x))
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) ρ)) (𝐥𝐨 x)).symm i)).val = j.val)
    (h13 : (plusPresNum ws t.hE hid z (offAt t.E p + 13) (𝐥𝐨 x)).val = j.val)
    (h16 : (plusPresNum ws t.hE hid z (offAt t.E p + 16) (𝐥𝐨 (dualLetter x))).val = j.val) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ (𝐖𝐌 x (𝐞𝐢)) (𝐥𝐰𝐫)
        ([⟨𝐥𝐨 x, i⟩] ++ (tX ++ [⟨𝐥𝐨 (dualLetter x), j⟩])) (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c ≠ 0 ↔
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ)
        ((𝐔).toMirrors (𝐞𝐢)) ((𝐔).labelsToMirrors _ (dropLab (𝐐𝐢) ed (𝐥𝐢))) tX htX c₂ ≠ 0 := by
  have hc := plusWrap1Labs_consistent_rd X hid x ed lab hD hz Q hQ
  obtain ⟨hx, hx', hl⟩ := plusWrap1_lines X (routeTyping X) (concExtra X) x ρ i j tX htX hfront
  obtain ⟨h₁, h₂⟩ := plusWrap1_vals_of_gate (hE := t.hE) hid x ed hD z (𝐞𝐢) (𝐥𝐰𝐫) rfl
  refine plusWrap1_ne_zero_iff_of_slots X (routeTyping X) (concExtra X) x (𝐞𝐢) ρ (𝐥𝐰𝐫) hc i j tX htX
    hx hx' hl c c₂ hc₂ ?_ (h₁.trans h13) (h₂.trans h16)
  have htop : Expr.top ((𝐔).toMirrors (𝐞𝐢)) (𝐥𝐰𝐫).2.2.2.2.2.2.2.1 = Expr.top ed (𝐥𝐢) :=
    (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      (𝐞𝐢) (dropLab (𝐐𝐢) ed (𝐥𝐢))).trans (top_dropLab _ _ _)
  erw [htop]
  exact hdiag

end Wrap1

/-! ## (14.wrap) at the keys, on the route domain -/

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

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by one letter, at a closed text, on the route domain** (Lemma 14.51 and the
identity (14.wrap) of the proof of Lemma 14.36): as `plusKeyDiscSumOn_wrap1_ne_zero_iff`, at a tuple naming the labels
`ℓ` whose codes lie in the route domain. -/
theorem plusKeyDiscSumOn_wrap1_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (c₂ : Fin (𝐌).blocks) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X hid frZ r₀ t k x z c₂ ed lab ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)
          ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) ed))
          ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + o)) ed
            (lab z).2.2.2.2.2.2.2.1))
          (frontOfNums vd (fun m => frZ r₀ t k z (m + 1))) (frontOfNums_letters _ _) c₂) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨vd, ed, pd, lab, W, o, hD, hdisc, hfree, hval⟩ :=
    plusKeyDiscSumOn_wrap1_val X hid frZ dfl (words := words) hws hex hk hold hx hx' hz
  obtain ⟨⟨hc₂, hdiag, h13, h16⟩, hinner⟩ := hW vd ed pd lab W o hD hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hdisc' := hdisc
  rw [hρ] at hdisc'
  rw [hval, hinner]
  exact plusWrap1Labs_ne_zero_iff_rd X (hid r₀ t) x ed lab hdisc' hdom (fun i => (𝐜𝐪 r₀) (i + o)) hfree _ _ _
    (frontOfNums_letters _ _) hofront k.2.2.2 c₂ hc₂ hdiag h13 h16

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by one letter against the key of the wrapped disc, at a closed text, on the route
domain** (Lemma 14.51 and the identity (14.wrap) of the proof of Lemma 14.36): as
`plusKeyDiscSumOn_wrap1_inner_ne_zero_iff`, at a tuple naming the labels `ℓ` whose codes lie in the route domain. -/
theorem plusKeyDiscSumOn_wrap1_inner_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (c₂ : Fin (𝐌).blocks)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) x ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) x ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X hid frZ r₀ t k x z c₂ ed lab ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1, c₂) z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + 1))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t
        (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1, c₂) (words := words)).val ℓ ≠ 0 :=
  plusKeyDiscSumOn_wrap1_ne_zero_iff_rd X hid frZ dfl hws h hv hd hR hmem hfold hex hk hold hx hx' hdom hz c₂ _
    (fun vd ed pd lab W o hD hdisc => ⟨(hW vd ed pd lab W o hD hdisc).1,
      plusKeyDiscSum_c2_inner_at_on X hid frZ dfl _ r₀ t k.2.1 x da ed hD lab hdisc k.2.2.1 c₂ hz _
        (frontOfNums_letters _ _) (hW vd ed pd lab W o hD hdisc).2⟩)

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band, at a closed text, on the route domain** (Lemma 14.51 along a band and
the identity (14.wrap) of the proof of Lemma 14.36): as `plusKeyDiscSumOn_band_ne_zero_iff`, at a tuple naming the
labels `ℓ` whose codes lie in the route domain. -/
theorem plusKeyDiscSumOn_band_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Xs : List Letter}
    (hne : Xs ≠ []) (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
          Xs k.2.2.1 (frZ r₀ t k z) (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) ((𝐔).labelsToMirrors _
            (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (plusBandQ X r₀ (ws := ws) (c := c) Xs o)
              (lab z)))) ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
            (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1)
          ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
          (bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x))
            (fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)) Xs
            ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
            (plusBandLab Xs (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) ((𝐔).labelsToMirrors _
              (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (plusBandQ X r₀ (ws := ws) (c := c) Xs o)
                (lab z)))))
          (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))) (frontOfNums_letters _ _)
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
            (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2)) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨vd, ed, pd, lab, W, o, hD, hdisc, hfree, hval⟩ :=
    plusKeyDiscSumOn_band_val X hid frZ dfl (words := words) hws hex hne hk hXs hold hz
  obtain ⟨hslots, hinner⟩ := hW vd ed pd lab W o hD hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_heq X (dropReads_bandX (plusRC X (routeTyping X) (concExtra X)) Xs ed _ hfree) _ _
    (dropLab_bandX_heq (plusRC X (routeTyping X) (concExtra X)) Xs ed _ hfree (lab z)) _ hc0
  have hc2 := consistent_labEq k.2.2.1 (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs
    (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed)) _ hc1
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Xs vd (frZ r₀ t k z)
  have hlet : ∀ a ∈ (bandFront (frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length)))
      (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))))).letters,
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    rw [← hword, frontOfNums_letters] at ha
    exact hofront a ha
  have hlin : ∀ x ∈ Xs, (∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x))) ∧
      ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))) :=
    fun x hx => ⟨fun l => plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
        (hofront _ (List.mem_append_left _ (List.mem_map_of_mem hx))),
      fun l => plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
        (hofront _ (List.mem_append_right _ (List.mem_append_right _ (by
          rw [bandRightW_eq_reverse, List.mem_reverse]
          exact List.mem_map_of_mem (f := fun x => 𝐥𝐨 (dualLetter x)) hx))))⟩
  have hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront (frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length)))
      (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))))
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) k.2.2.1),
      (𝐌).isLine y.1 := by
    intro y hy
    obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [heq]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (hlet a ha)
  rw [hval, hinner]
  refine Iff.trans (Eq.to_iff (congrArg (· ≠ 0) ((plus_stationRow_bandMirror X Xs
    (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) _ _ _ _ _).trans
    (plus_stationRow_tw X _ _ hword _ (by rw [← hword]; exact frontOfNums_letters _ _) _ _)))) ?_
  exact plusBand_ne_zero_iff X (routeTyping X) (concExtra X) _ _ (frontOfNums_letters _ _) Xs k.2.2.1 _ _ k.2.2.2 _
    hne hc2 hlin hl hslots _

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band against the key of the wrapped disc, at a closed text, on the route
domain** (Lemma 14.51 along a band and the identity (14.wrap) of the proof of Lemma 14.36): as
`plusKeyDiscSumOn_band_inner_ne_zero_iff`, at a tuple naming the labels `ℓ` whose codes lie in the route domain. -/
theorem plusKeyDiscSumOn_band_inner_ne_zero_iff_rd {r₀ : Record} {ws : WordProgram}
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
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Xs : List Letter}
    (hne : Xs ≠ []) (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks)
    (hW :
      ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
          Xs k.2.2.1 (frZ r₀ t k z) (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) ((𝐔).labelsToMirrors _
            (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (plusBandQ X r₀ (ws := ws) (c := c) Xs o)
              (lab z)))) ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ ≠ 0 :=
  plusKeyDiscSumOn_band_ne_zero_iff_rd X hid frZ dfl hws h hv hd hR hmem hfold hex hne hk hXs hold hdom hz _
    (fun vd ed pd lab W o hD hdisc => by
      obtain ⟨hs, hς, hc, hf⟩ := hW vd ed pd lab W o hD hdisc
      refine ⟨hs, ?_⟩
      subst hς hc
      exact plusKeyDiscSumOn_band_inner_val X hid frZ dfl (words := words) hD hdisc hz hf)

end SymPlGH.Paper.Section14Record
