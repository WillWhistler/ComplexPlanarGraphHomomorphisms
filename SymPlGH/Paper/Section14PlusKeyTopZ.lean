module

public import SymPlGH.Paper.Section14PlusKeyTop
public import SymPlGH.Paper.Section14PlusKeyDiscZ

/-!
# The top labels of the key discs with front numbers at the tuples (proof of Lemma 14.36, Rule 1)

The disc of a key with its front numbers at the tuples (`plusKeyDiscZ`) has, at the labels of the text named by a tuple,
the top label of the restriction of the root at its position (`plusKeyDiscZ_topK`): the readers at the numbers carry `1`
at their root whatever the numbers. So on `Inv` the top label of a key of Rule 1 is computed from the top labels of the
keys of the discs of its body and the top label of its local tensor (`plusKeyZ_rule1_top`, the top
`g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section KeysZ

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin ((𝐫𝐝) a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key at the labels of the text named by a tuple is the top label of the restriction
of the root at its position** (Lemma 14.55): it depends neither on the station nor on the front numbers. -/
theorem plusKeyDiscZ_topK (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t}
    (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    plusKeyTopZ X (plusKeyDiscZ X hid frZ dfl (words := words)) (some ⟨r₀, t⟩) k ℓ =
      optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) k.2.1) z := by
  change Expr.top ((𝐔).toMirrors (plusKeyDiscZ X hid frZ dfl r₀ t k (words := words)).expr)
    ((𝐔).labelsToMirrors _ ((plusKeyDiscZ X hid frZ dfl r₀ t k (words := words)).labK ℓ)) = _
  rw [plusKeyDiscZ_eq X hid frZ dfl hex, DiscAt.subAt_eq hex.choose_spec.2]
  refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (frontReadE hex.choose.e) _).trans ?_
  change Expr.top (readsOn hex.choose.v) (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 hex.choose.v
      (plusFrontK X frZ r₀ t k ℓ)) *
    (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ hex.choose.v hex.choose.v k.2.2.1)
      (Expr.top hex.choose.e (plusDiscLabK X hex.choose ℓ)) = _
  rw [top_readsLabN_plus, nodeTwist_self, plusAct_one, one_mul]
  unfold plusDiscLabK
  rw [ofPlusLab_spec (runWs X Cp r₀) t.hE hex.choose.lab _ hz]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The top label of a key of Rule 1 from the top labels of the keys of the discs of its body** (Lemma 14.55, in the
proof of Lemma 14.36; the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`): let the disc of the key be `.local p (some l) b`, its lift
the right lift of the disc standing at its position, and let the key and the keys of the discs of its body (at any
stations) have the data of discs at their positions. At labels `ℓ` of the text named by a tuple of `Inv`, the top label
of the key is `bodyTopF`, at its lift, of the top labels of the keys of the discs of its body, times the top label at
the position of its local tensor moved by the twist of the composite. -/
theorem plusKeyZ_rule1_top {r₀ : Record} {t : PlusClosedText X Cp r₀} (pt : Word)
    (l : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ω : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (ωs : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) × List Step →
      Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω))
    (hexs : ∀ x ∈ bodyDiscPaths b, ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (x.1, p ++ Step.compR :: x.2, ωs x))
    (hlift : ∀ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω) →
      ω.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : (Disc.local pt (some l) b).Valid (𝐊 r₀))
    (hdd : PartsDen (concreteCat X) r₀.program ((Disc.local pt (some l) b).term (𝐊 r₀)))
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words (dfl r₀ t) (hid r₀ t)) {z : PlusTextTuple X r₀ t}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z)
    {ℓ : PlusTextLab X r₀ t} (hzℓ : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    plusKeyTopZ X (plusKeyDiscZ X hid frZ dfl (words := words)) (some ⟨r₀, t⟩) (Disc.local pt (some l) b, p, ω) ℓ =
      bodyTopF (𝐊 r₀) (𝐓𝐋𝐔).σ (𝐚𝐜𝐭) (plusX X (routeTyping X) (concExtra X)).letterOf ω.1 b
          ((bodyDiscPaths b).map fun x =>
            plusKeyTopZ X (plusKeyDiscZ X hid frZ dfl (words := words)) (some ⟨r₀, t⟩)
              (x.1, p ++ Step.compR :: x.2, ωs x) ℓ) *
        (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ (b.src.map (plusX X (routeTyping X) (concExtra X)).letterOf)
          ((b.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) ω.1)
          (optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) (p ++ [Step.compL])) z) := by
  rw [plusKeyDiscZ_topK X hid frZ dfl r₀ t _ hex hzℓ,
    plusKey_rule1_top X hid dfl pt l b p ω hex hlift h hv hdd hh z hz]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  exact (plusKeyDiscZ_topK X hid frZ dfl r₀ t _ (hexs x hx) hzℓ).symm

end KeysZ

end SymPlGH.Paper.Section14Record
