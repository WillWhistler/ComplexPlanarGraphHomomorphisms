module

public import SymPlGH.Paper.Section14PlusBandFacKey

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
/-- The offset of the wrapped disc of a band. -/
local notation "𝐨𝐟𝐟" Xs => bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs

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
local notation "𝐐" => plusBandQ X r₀ (ws := ws) (c := c) Xs o
local notation "𝐄" => dropReads (𝐐) ed
local notation "𝐋" => (𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed (𝐐) (lab z))
local notation "𝐭𝐋" => frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z)
local notation "𝐭𝐗" => frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))
local notation "𝐭𝐑" => frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
  (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))

local notation "𝐊𝐢" => 𝐊𝐬 (da, k.2.1 ++ wrapSteps, ς', c')

set_option maxHeartbeats 20000000 in
/-- Factorization and closure along the suffixes of a band, including the empty one, at a key read on the route domain. -/
theorem plusKeyDiscSumOn_band_fac_rd_all {r₀ : Record} {ws : WordProgram}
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
    (hk : k.1 = .wrap [] Xs (.ident Xs) da)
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
          frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length)))
    {nR nP : ℕ} (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
    (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDir X Cf finite N) ⊆ Set.range dirs) (bs : List (PlusWrapRawR X))
    (hraw :
      ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      List.Forall₂ (PlusWrapRawR.Matches X) bs
        (bandLetterData vd Xs (𝐭𝐋) (𝐭𝐑) ((𝐒𝐃) Xs (𝐄) k.2.2.1 (𝐭𝐑) (𝐋)))) :
    (∀ g, tops g = (𝐊𝐢).top ℓ → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      (𝐊𝐬 k).val ℓ = a • linComp (threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) bs k.2.2) ((𝐊𝐢).val ℓ)) ∧
    ∀ g, tops g = (𝐊𝐢).top ℓ → ∀ j < bs.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) bs k.2.2).drop j) ((𝐊𝐢).val ℓ)) ∈ Set.range dirs := by
  by_cases hne : Xs ≠ []
  · exact plusKeyDiscSumOn_band_fac_rd X hid frZ dfl hws h hv hd hflat hmem hfold hex hk hne hXs hold hdom
      hz ς' c' hW dirs tops Cf finite N hdir bs hraw
  have hem := not_not.mp hne
  subst hem
  have hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps) :=
    (congrArg (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws) hflat.symm).trans t.hE
  obtain ⟨vd, ed, pd, lab, W, o, hD, hdisc, hfree, hval⟩ :=
    plusKeyDiscSumOn_band_val_all X hid frZ dfl (words := words) hws hex hk hXs hold hz
  obtain ⟨hslots, hς, hc, hf⟩ := hW vd ed pd lab W o hD hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_heq X (dropReads_bandX (plusRC X (routeTyping X) (concExtra X)) ([] : List Letter) ed _ hfree) _ _
    (dropLab_bandX_heq (plusRC X (routeTyping X) (concExtra X)) ([] : List Letter) ed _ hfree (lab z)) _ hc0
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) ([] : List Letter) vd (frZ r₀ t k z)
  have hb : bs = [] := List.eq_nil_of_length_eq_zero (hraw vd ed pd lab W o hD hdisc).length_eq
  subst bs
  refine ⟨?_, fun _ _ j hj => (Nat.not_lt_zero j hj).elim⟩
  intro g _
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  let Xs : List Letter := []
  have hvi : (𝐊𝐢).val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐑) k.2.2.1) ((𝐔).toMirrors (𝐄))
      (plusBandInner Xs (𝐄) (𝐋)) (𝐭𝐗) (frontOfNums_letters _ _)
      (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐑) k.2.2.1 k.2.2.2) := by
    rw [← hς, ← hc] at hf ⊢
    exact plusKeyDiscSumOn_band_inner_val X hid frZ dfl (words := words) hD hdisc hz hf
  have hw := (congrArg TSel.letters hword.symm).trans (frontOfNums_letters _ _)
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
    (plusBandLab Xs (𝐄) (𝐋)) (consistent_labEq _ _ _ hc1) (𝐭𝐗) _ (frontOfNums_letters _ _) k.2.2.2).trans
    hvi.symm


end SymPlGH.Paper.Section14Record
