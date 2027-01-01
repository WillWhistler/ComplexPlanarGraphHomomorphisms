module

public import SymPlGH.Paper.Section14PlusDirCanon
public import SymPlGH.Paper.Section14PlusKeyGateFull
public import SymPlGH.Paper.Section14PlusWrapBandPartial

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐟𝐛" => fun x => 𝐥𝐨 (dualLetter x)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)

variable {nP : ℕ} (tops : Fin nP → 𝐏) (shp : PlusCrossShp) (k : Fin nP)
local notation "𝐩" => plusCrossPort X shp
local notation "𝐮" => fun x => wordPerm_eq_of_untwisted (plusRC X (routeTyping X) (concExtra X) x)
  (untwisted_plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐛" => cups 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮

local notation "𝐏₀" => ids 𝐂 𝐩
local notation "𝐛₁" x:arg j:arg => readAt 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜 x) (𝐮 x) j
local notation "𝐘" => PlusWrapRawR X
local notation "𝐍" => plusWrapLetterNextR X
local notation "𝐎𝐦" => fun a st => plusCrossLetterMapTR X tops shp a st k

local notation "𝐥" xs:arg => bandLeftW 𝐥𝐨 xs
local notation "𝐫" xs:arg => bandRightW 𝐟𝐛 xs


variable {nR : ℕ} (dirs : Fin nR → (𝐌).PRow)
  (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)

/- The gate has a witness in the signature before mirrors. Choose that witness
before applying the row formula, so the full sandwich has such a witness too. -/
set_option maxHeartbeats 4000000 in
theorem plusCross_peels_dir
    (hdir : Set.range (plusDirCanonP X Cf finite N) ⊆ Set.range dirs)
    (hN : (𝐩).length ≤ N)
    {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature (𝐩) vd)
    (ξ : Expr.Labels 𝐏 𝐫𝐝 ((𝐔).toMirrors ed))
    (t : TSel 𝐫𝐝) (ht : t.letters = vd)
    (bs : List (PlusWrapRawR X)) (tL tR : TSel 𝐫𝐝) (ρ : 𝐇) (c : Fin (𝐌).blocks)
    {A : GateValue 𝐂} (hb : ∃ f : Expr (𝐔).signature (𝐩) (tL.letters ++ ((𝐩) ++ TSel.letters tR.reverse)),
      ∃ (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors f))
        (h : LabOne _ μ) (hp : wordPerm (𝐓𝐋𝐔).σ (𝐩) = wordPerm (𝐓𝐋𝐔).σ (tL.letters ++ ((𝐩) ++ TSel.letters tR.reverse))),
        eval 𝐂 ((𝐔).toMirrors f) μ h hp = A)
    (h : PeelsAt 𝐌𝐋 𝐍 (𝐎𝐦) (𝐩) vd (Expr.top ((𝐔).toMirrors ed) ξ) ρ (𝐩) tL tR A bs)
    (hX : GateValue.Good 𝐂 (leftLift (𝐓𝐋𝐔).σ (TSel.letters tR.reverse) ρ) ((𝐔).toMirrors ed) ξ)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord 𝐫𝐝 𝐡𝐫 (bandFront tL t tR)
        (leftLift (𝐓𝐋𝐔).σ (tL.letters ++ (vd ++ TSel.letters tR.reverse)) ρ), (𝐌).isLine y.1)
    (hch : BandChain 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c) :
    lineDir 𝐊𝐤 (linComp (threadMaps 𝐍 (𝐎𝐦) bs (ρ,c))
      (stationRow 𝐌𝐋 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝐡𝐫 (bandInLift 𝐓𝐋𝐔 𝐫𝐝 tR ρ)
          ((𝐔).toMirrors ed) ξ t ht (bandInStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c))) ∈ Set.range dirs := by
  obtain ⟨f, μ, hμ, hp, hf⟩ := hb
  let F : Rep 𝐂 (𝐩) (tL.letters ++ ((𝐩) ++ TSel.letters tR.reverse)) :=
    ⟨(𝐔).toMirrors f, μ, hμ, hp⟩
  have hr := PeelsAt.row (C := 𝐂) (ML := 𝐌𝐋) ((𝐔).toMirrors ed) ξ t ht h F hf c hX hl hch
  let e := outside tL.letters (TSel.letters tR.reverse) f ed
  let ℓ : Expr.Labels 𝐏 𝐫𝐝 ((𝐔).toMirrors e) :=
    outLab 𝐂 ρ tL.letters (TSel.letters tR.reverse) F.expr ((𝐔).toMirrors ed) F.lab ξ
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, (𝐔).labelsToMirrors e ℓ₀ = ℓ :=
    Expr.labelsMap_surjective (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx e ℓ
  have hmem := plusDirCanonP_spec X Cf finite N ρ e ℓ₀ hN (bandFront tL t tR)
    (letters_front (C := 𝐂) tL tR t ht) hl c
  rw [hℓ₀] at hmem
  exact Set.mem_of_eq_of_mem (congrArg (lineDir 𝐊𝐤) hr.symm) (hdir hmem)

end SymPlGH.Paper.Section14Record
