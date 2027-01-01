module

public import SymPlGH.Paper.Section14PlusRotFacDefs
public import SymPlGH.Paper.Section14PlusRotFacVal
public import SymPlGH.Paper.Section14PlusRotCupsTop
public import SymPlGH.Paper.Section14PlusFacTops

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
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

open SymPlGH.Complexity.TM2ThreadedListFold
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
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

local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := 𝐥𝐰)
  (mat := 𝐦𝐌) (A := 𝐀) (𝐓𝐋𝐔) (𝐚𝐜𝐭) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)
local notation "𝐊𝐬" k₀ => plusKeyDiscSumOn X hid frZ dfl
  (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c)
  r₀ t k₀ (words := words)
local notation "𝐋𝐰" Y => bandLeftW (𝐥𝐨) Y
local notation "𝐑𝐝" Y => bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y
local notation "𝐘𝐍" Y => wrapYE (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y) (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))
local notation "𝐄" => dropReads (fun i => (𝐜𝐪 r₀)
  (i + cbOffD X (Rd := 𝐑𝐝 Xs) (Expr.id []) (bandCupE (𝐫𝐜) Xs) chiE + o)) ed
local notation "𝐭𝐋" => frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z)
local notation "𝐭𝐗" => frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))
local notation "𝐭𝐑" => frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
  (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))

local notation "𝐊𝐢" => 𝐊𝐬 (da, k.2.1 ++ wrapSteps, ς', c')

set_option maxHeartbeats 20000000 in
/-- Factorization and closure for every rotation with identity sides, including empty strings. -/
theorem plusKeyDiscSumOn_rotNil_fac_rd_all {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hflat : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Xs : List Letter}
    {q' : ℕ × Bool} (hk : k.1 = .wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da)
    (hYp : (concreteCat X).pws r₀.program [q'] = Xs)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks)
    (hW : PlusRotNilSlotsOn X hid frZ r₀ t k da Xs q' z ς' c')
    {nR nP : ℕ} (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
    (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDir X Cf finite N) ⊆ Set.range dirs) (bs : List (PlusWrapRawR X))
    (hraw : PlusRotNilRawOn X hid frZ r₀ t k da Xs q' z bs) :
    (∀ g, tops g = (𝐊𝐢).top ℓ → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      (𝐊𝐬 k).val ℓ = a • linComp (threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) bs k.2.2) ((𝐊𝐢).val ℓ)) ∧
    ∀ g, tops g = (𝐊𝐢).top ℓ → ∀ j < bs.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) bs k.2.2).drop j) ((𝐊𝐢).val ℓ)) ∈ Set.range dirs := by
  have hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps) :=
    (congrArg (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws) hflat.symm).trans t.hE
  have hs := (Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)).1
  change (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)) at hs
  rw [hk] at hs
  have hp : compressedSub c k.2.1 =
      some (flatten (concreteCat X) r₀.program ((Disc.wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da).term (𝐊 r₀))) := by
    rw [hflat]
    exact compressedSub_flatten hs
  have hlift : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1 := by
    intro d hdv
    exact (plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdv.2).1.symm
  obtain ⟨vd, ed, pd, chiE, h₁, lab, W, o, hD, hχ, hχE, hdisc, -, hval⟩ :=
    plusKeyDiscSumOn_rotNil_val_cups X hid frZ dfl (words := words) hws hex hlift hk hYp hXs hold
  obtain ⟨μ, hval, hc1, hinner, hcups⟩ := hval z ℓ hz hdom
  have ht : BandCupsTop (plusBandRC X (routeTyping X) (concExtra X)) Xs (plusBandLab Xs (𝐄) μ).2.1.2.2 :=
    (bandCupsTop_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜) Xs
      (lab z).2.1.2.2 _ hcups).mpr (plusRotNil_cupsTop X z hp hdisc)
  obtain ⟨hslots, hς, hc, hf⟩ := hW vd ed pd chiE h₁ lab W o hD hχ hχE hdisc μ hc1 hinner hcups ht
  have hr := hraw vd ed pd chiE h₁ lab W o hD hχ hχE hdisc μ hc1 hinner hcups ht
  obtain ⟨-, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Xs vd (frZ r₀ t k z)
  have hvi : (𝐊𝐢).val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐑) k.2.2.1) ((𝐔).toMirrors (𝐄))
      (plusBandInner Xs (𝐄) μ) (𝐭𝐗) (frontOfNums_letters _ _)
      (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐑) k.2.2.1 k.2.2.2) := by
    rw [← hς, ← hc] at hf ⊢
    exact plusKeyDiscSumOn_rotNil_inner_val X hid frZ dfl (words := words) (k := k)
      hD hdisc _ _ hz _ (frontOfNums_letters _ _) hf μ hinner
  have hw := (congrArg TSel.letters hword.symm).trans (frontOfNums_letters _ _)
  by_cases hne : Xs ≠ []
  swap
  · have hem := not_not.mp hne
    subst hem
    have hb : bs = [] := List.eq_nil_of_length_eq_zero hr.length_eq
    subst bs
    refine ⟨?_, fun _ _ j hj => (Nat.not_lt_zero j hj).elim⟩
    intro g _
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    let Xs : List Letter := []
    refine hval.trans ((plus_stationRow_bandMirror X Xs (𝐄) _ _ _ _ _).trans
      ((plus_stationRow_tw X _ _ hword _ hw _ _).trans ?_))
    have heq : bandFront (𝐭𝐋) (𝐭𝐗) (𝐭𝐑) = (𝐭𝐗) := by
      simp [Xs, bandFront, bandLeftW, frontOfNums]
    rw [stationRow_tw_congr (ML := 𝐌𝐋) (n := (𝐔).letters)
      (S := (𝐔).withMirrors.signature) (T := 𝐓𝐋𝐔) (mat := 𝐦𝐌) (A := 𝐀)
      (hreaders := 𝐡𝐫) k.2.2.1 _ _ heq hw (by rw [← heq]; exact hw)]
    exact (stationRow_bandX_nil (ML := 𝐌𝐋) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
      (plusBandRC X (routeTyping X) (concExtra X)) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
      (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 ((𝐔).toMirrors (𝐄))
      (plusBandLab Xs (𝐄) μ) (consistent_labEq _ _ _ hc1) (𝐭𝐗) _ (frontOfNums_letters _ _) k.2.2.2).trans
      hvi.symm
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
  have hch := plusBandChain_of_lines X (routeTyping X) (concExtra X) Xs k.2.2.1
    (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2 (fun x hx => (hlin x hx).2)
  have hleft := bandLeftOK_of_plusBandSlots X (routeTyping X) (concExtra X) _ _ _ _ _ _ _ hslots
  have htop : ∀ p ∈ (𝐒𝐃) Xs (𝐄) k.2.2.1 (𝐭𝐑) μ, p.2.2 = (𝐊𝐢).top ℓ := by
    intro p hp'
    refine (bandStageData_top (laws := 𝐥𝐰) (T := 𝐓𝐋𝐔) (mat := 𝐦𝐌) (𝐑𝐂)
      (plusTwist_lawsAct X (routeTyping X) (concExtra X)) ((𝐔).toMirrors (𝐄)) Xs k.2.2.1 (𝐭𝐑)
      (plusBandLab Xs (𝐄) μ) ht p hp').trans ?_
    change Expr.top ((𝐔).toMirrors (𝐄)) (plusBandInner Xs (𝐄) μ) = _
    rw [hinner]
    exact (plusCross_fac_inner_top X hid frZ dfl
      (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c)
      (words := words) (k := k) (da := da) (t := t) hD hdisc hz ς' c' (fun i => (𝐜𝐪 r₀) (i + o))).symm
  obtain ⟨hfac, hclose⟩ := plusBand_factor_close X dirs tops Cf finite N hdir bs k.2.2 Xs hne (𝐄) μ
    (𝐭𝐋) (𝐭𝐗) (𝐭𝐑) (frontOfNums_letters _ _) (frontOfNums_letters _ _) (frontOfNums_letters _ _)
    hc1 hl hch _ hvi _ hr htop hleft hw
  refine ⟨?_, hclose⟩
  intro g hg
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  exact hval.trans ((plus_stationRow_bandMirror X Xs (𝐄) _ _ _ _ _).trans
    ((plus_stationRow_tw X _ _ hword _ hw _ _).trans (hfac g hg)))


end SymPlGH.Paper.Section14Record
