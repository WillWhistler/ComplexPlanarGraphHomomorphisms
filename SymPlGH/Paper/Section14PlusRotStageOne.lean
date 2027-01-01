module

public import SymPlGH.Paper.Section14PlusWrapBandCupsTop
public import SymPlGH.Paper.Section14PlusRotStageCup

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000


local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

local notation "𝐋𝐰" => bandLeftW (𝐥𝐨) Xs
local notation "𝐑𝐝" => bandRightW (𝐝) Xs
local notation "𝐘𝐍" => wrapYE (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Xs)
  (idsE (𝐋𝐰)) (idsE (𝐑𝐝)) chiE ed h₁


local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐑𝐂" => plusBandRC X (routeTyping X) (concExtra X)

/-- Unit labels of the mirrored cup and identity layers at an empty-port rotation. -/
theorem plusRotNil_stageOne {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hp : compressedSub c p =
      some (flatten (𝐂) r.program ((Disc.wrap [] Xs chi da).term (𝐊))))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {chiE : OExpr (𝐔).signature ([] ++ (𝐋𝐰)) ((𝐋𝐰) ++ [])}
    {h₁ : ([] ++ (𝐋𝐰)) ++ (𝐑𝐝) = [] ++ bandCupW (𝐥𝐨) (𝐝) Xs}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐘𝐍)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐘𝐍) lab 1 E (plusRootLab ws hE hid) p W o ρ)
    {ed' : OExpr (𝐔).signature [] vd} {ρ' : 𝐇}
    (μ : Expr.Labels (𝐃).Perms (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed')))
    (hμ : (𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰))
      (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ' ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed')) μ)
    (hcup : HEq (plusBandLab Xs ed' μ).2.1.2.2 ((𝐔).labelsToMirrors (bandCupE (𝐫𝐜) Xs) (lab z).2.1.2.2)) :
    BandStageOne (𝐑𝐂) Xs ((𝐔).toMirrors ed') (plusBandLab Xs ed' μ) := by
  have hsub : compressedSub c (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Xs)) := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) _ hp).trans ?_
    rw [Disc.term]
    simp only [flatten, compressedSub]
    rfl
  have hq : DiscAt (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs) (fun z => (lab z).2.1.2.2) ρ
      (𝐘𝐍) lab [Step.compL, Step.tens_r] _ _ _ := DiscAt.compL (DiscAt.tensR (DiscAt.here _))
  have hG : ∀ E' ps', CExpr.expandVars (𝐗) ws
      ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Xs)) = some (E', ps') → ps' = [] :=
    fun _ _ he => vars_nil_of_varKinds _ _ he (varKinds_cupPorts _ _ _)
  have hraw := fill_labOne_of_noVars (𝐓𝐋𝐔).σ (textLabelCode (𝐃)) (plusRD_readerCount_pos X (routeTyping X) (concExtra X))
    (𝐚𝐜𝐭) (𝐗) ws (plusAct_unit X (routeTyping X) (concExtra X)) z _ 0 (plusRootPres _ hE hid z) hE hsub rfl
    (plusRootLab_topData hid z) hG (DiscAt.trans hq ha).subAt_eq
  have hm := consistent_labEq ρ' (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs ed') μ hμ
  refine bandStageOne_of_cups (T := 𝐓𝐋𝐔) (𝐑𝐂) Xs _ (plusAct_unit X (routeTyping X) (concExtra X)) _ hm ?_
  exact labOne_of_heq (mapSig_bandCupE (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜) Xs)
    hcup.symm (labOne_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _ hraw)


/-- At a key from the disc family the compressed path is supplied by membership. -/
theorem plusRotNil_stageOne_of_disc {r : Record} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    {Δ : 𝔻} {leaf : 𝔻 → Bool} (hv : Δ.Valid (𝐊))
    (hc : c = flatten (𝐂) r.program (Δ.term (𝐊)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ.term (𝐊)))))
    {Xs : Word} {da : 𝔻}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : k.1 = .wrap [] Xs chi da)
    {hid : t.Tuple → ℕ → Fin (textLabelCount (𝐃))} (z : t.Tuple)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {chiE : OExpr (𝐔).signature ([] ++ (𝐋𝐰)) ((𝐋𝐰) ++ [])}
    {h₁ : ([] ++ (𝐋𝐰)) ++ (𝐑𝐝) = [] ++ bandCupW (𝐥𝐨) (𝐝) Xs}
    {lab : t.Tuple → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐘𝐍)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐘𝐍) lab 1 t.E (plusRootLab ws t.hE hid) k.2.1 W o ρ)
    {ed' : OExpr (𝐔).signature [] vd} {ρ' : 𝐇}
    (μ : Expr.Labels (𝐃).Perms (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed')))
    (hμ : (𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰))
      (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ' ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed')) μ)
    (hcup : HEq (plusBandLab Xs ed' μ).2.1.2.2 ((𝐔).labelsToMirrors (bandCupE (𝐫𝐜) Xs) (lab z).2.1.2.2)) :
    BandStageOne (𝐑𝐂) Xs ((𝐔).toMirrors ed') (plusBandLab Xs ed' μ) := by
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
  rw [hk] at hsub
  have hp : compressedSub c k.2.1 = some (flatten (𝐂) r.program ((Disc.wrap [] Xs chi da).term (𝐊))) := by
    rw [hc]; exact compressedSub_flatten hsub
  exact plusRotNil_stageOne X z hp ha μ hμ hcup


end SymPlGH.Paper.Section14Record
