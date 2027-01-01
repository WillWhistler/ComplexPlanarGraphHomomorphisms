module

public import SymPlGH.Paper.Section14PlusWrapRawEffect
public import SymPlGH.Paper.Section14PlusWrapRawStageRoot
public import SymPlGH.Paper.Section14PlusWrapBandHwSeam
public import SymPlGH.Paper.Section14PlusWrapOldNames

/-!
# Lemma 14.36 at the table of `D⁺`: the data of the letters of a band at the disc of the root

At a key of the list of the fold of a closed disc whose disc is a wrap by a band of old letters, at every disc
standing at the position of the key, the slots `PlusBandSlots` of the band hold and the labels of its cups and
identities have all lists `1`; so the labels of the gates of the letters are `plusGateOf` at the numbers of the right
ends (`plusWrapRaw_gates_of_disc`). At the key of the list at the root with seams, with the front numbers
`plusSeamFrZ`, the data read off a selected word equal to `plusWrapSel` of the band and the numbers of the right ends,
from the lift `wordPerm σ vd` of the front of the wrapped disc, match the data of the letters of the band
(`plusWrapRaw_matches_seam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

/-- The discrete data of the letters of a band read with mirrors (`bandStageData`). -/
local notation "𝐒𝐃" => fun Xs Y ρ tRr μ => bandStageData (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x))
  (laws := plusTD_laws X (routeTyping X) (concExtra X)) (mat := 𝐦) (A := plusTwist X (routeTyping X) (concExtra X))
  (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐑𝐂) Y Xs ρ tRr μ

set_option maxHeartbeats 16000000 in
/-- **The labels of the cups and the identities of a band at a key of a closed disc have all lists `1`**: at a closed
text `t` of the flattened term of a valid disc `Δ`, at a key of its list whose disc is `.wrap [] Xs (.ident Xs) da` by
a band of listed letters, at every disc standing at the position of the key, read with mirrors and read down at any
`Q`. -/
theorem plusWrapRaw_stageOne_of_disc {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝔻} {leaf : 𝔻 → Bool} (hv : Δ.Valid (𝐊 r₀))
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : 𝔻} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da) (hne : Xs ≠ [])
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters) (z : t.Tuple) (Q : ℕ → Bool)
    (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
    (W : List (Fin (𝐔).letters)) (o : ℕ)
    (hD : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
      (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1)) :
    BandStageOne (plusBandRC X (routeTyping X) (concExtra X)) Xs ((𝐔).toMirrors (dropReads Q ed))
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _
        (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed Q (lab z)))) := by
  subst hc
  obtain ⟨δ, p, ω⟩ := k
  dsimp only at hk hD hmem
  subst hk
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  have hp : compressedSub (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) p =
      some (flatten (concreteCat X) r₀.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊 r₀))) :=
    compressedSub_flatten hsub
  exact plusBand_stageOne_mirror X hws z hne hXs hp hD Q

/-! ## The numbers of a front -/

theorem frontOfNums_map_forall₂ {n : ℕ} {readers : Fin n → ℕ} {ι : Type} (g : ι → Fin n) :
    ∀ (Xs : List ι) (f : ℕ → ∀ a, Fin (readers a)),
      List.Forall₂ (fun x (t : Σ a : Fin n, Fin (readers a)) => t.1 = g x) Xs (frontOfNums (Xs.map g) f)
  | [], _ => List.Forall₂.nil
  | _ :: Xs, f => List.Forall₂.cons rfl (frontOfNums_map_forall₂ g Xs _)

variable [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

set_option maxHeartbeats 16000000 in
/-- **The labels of the cups and the identities of a band at the data of the root have all lists `1`**, read with
mirrors and read down at any `Q`: at a key of the list of the disc of a root text that is a wrap by a band of listed
letters, at every disc standing at the position of the key. -/
theorem plusWrapRaw_stageOne_at_rd {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {tT : PlusClosedText X Cp r} (ρ : PlusRootRead X r tT)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (hρ : ρ = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))))
    {da : 𝔻} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da) (hne : Xs ≠ [])
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames) (zD : ρ.tD.Tuple) (Q : ℕ → Bool)
    (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd)
    (lab : ρ.tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
    (W : List (Fin (𝐔).letters)) (o : ℕ)
    (hD : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 ρ.tD.E
      (plusRootLab (runWs X Cp r) ρ.tD.hE (plusHidOn X r ρ.tD)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1)) :
    BandStageOne (plusBandRC X (routeTyping X) (concExtra X)) Xs ((𝐔).toMirrors (dropReads Q ed))
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _
        (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed Q (lab zD)))) := by
  subst hρ
  obtain ⟨dimE, hP, hv, -, -, -, -, -⟩ := plusDiscText_root_facts X H h tD hroot
  exact plusWrapRaw_stageOne_of_disc X (t := tD.toOn) rfl hv rfl hkl hk hne
    (fun a ha => (plus_old_letter_mem X (hold a ha)).1) zD Q vd ed lab W o hD

set_option maxHeartbeats 16000000 in
/-- **The data read off the selected word of a band match the data of its letters** (Lemma 14.51 along a band, the
fact `hspec` of the table of the wraps, proof of Lemma 14.36): at an input with the closed text `tT`, at the key at the
position `t` of the list at the root with seams whose disc is a wrap by a band `Xs`, with the front numbers
`plusSeamFrZ`, at a tuple `zD` of the data of the root with its codes in the route domain, at every disc standing at
the position of the key, when the selected word `bs` is that of the letters of the band with the numbers of their right
ends (`plusWrapSel`), the data read off `bs` from the lift `wordPerm σ vd` of the front of the wrapped disc match the
data of the letters of the band (`bandLetterData`) at the labels of the band read with mirrors, read down at `Q`. -/
theorem plusWrapRaw_matches_seam {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter}
    {da : 𝔻} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da) (hne : Xs ≠ [])
    {zD : (rd x r tT).tD.Tuple} (hdom : PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD)
    (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
    (lab : (rd x r tT).tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
    (W : List (Fin (𝐔).letters)) (o : ℕ)
    (he : CExpr.expandVars (𝐗) (runWs X Cp r) (flatten (concreteCat X) r.program (da.term (𝐊 r))) =
      some (⟨[], vd, ed⟩, pd))
    (hD : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 (rd x r tT).tD.E
      (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD)) ((𝐋' x)[t]).2.1 W o
      (leftLift (𝐓𝐋𝐔).σ W 1))
    (bs : List (Fin (𝐔).letters × ℕ))
    (hbs : bs = plusWrapSel X Xs (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
      (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))) :
    List.Forall₂ (PlusWrapRawR.Matches X)
      (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (wordPerm (𝐓𝐋𝐔).σ vd))
      (bandLetterData (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) vd Xs
        (frontOfNums (bandLeftW 𝐥𝐨 Xs) (plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD))
        (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))
        (𝐒𝐃 Xs ((𝐔).toMirrors (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) ed))
          ((𝐋' x)[t]).2.2.1
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
            (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))
          (plusBandLab Xs (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) ed)
            ((𝐔).labelsToMirrors _ (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed
              (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) (lab zD)))))) := by
  subst hbs
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hT
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  have hfold := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.2.2
  have hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames := plusWrapEntry_string_old X H h ht hk
  have hfrA : ∀ (k' : PlusDiscKey X) z', plusSeamFrZ X (Cp := Cp) r tD.toOn k' z' =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  have hslots := plusBandSlots_at_rd X H (plusSeamFrZ X (Cp := Cp)) s₁ h (rd x r tT) tD hroot hrd
    (hmem _ (List.getElem_mem ht)) hfold hk hold (hfrA _) hdom vd ed pd lab W o he hD
  have hstage := plusWrapRaw_stageOne_at_rd X H s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk hne
    hold zD (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) vd ed lab W o hD
  have hgates := plusBandSlots_gates X (routeTyping X) (concExtra X) _ Xs _ _ _ _ _ hslots hstage
  refine plusWrapLabels_matches X vd Xs _ _ _ hold ?_ (frontOfNums_map_forall₂ _ Xs _) hgates
  rw [frontOfNums_length, bandLeftW, List.length_map]

end SymPlGH.Paper.Section14Record
