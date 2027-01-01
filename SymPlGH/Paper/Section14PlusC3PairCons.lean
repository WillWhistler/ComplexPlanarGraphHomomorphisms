module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveCons
public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusFoldDomain

/-!
# The labels of a key of the fold are consistent at its station (proof of Lemma 14.36, with Lemma 14.43)

On `Inv` the labelling of the root is consistent, and so is its restriction to any disc at the right lift of the disc,
also after the colour readers are replaced by identities (`plusDiscAt_drop_consistent`). The lift of a key of the list
of the fold is the right lift of every disc standing at its position (`plusKey_lift_eq`). So the labels of the disc of
a key, with any readers replaced, are consistent at the lift of the station of the key (`plusKey_drop_consistent`):
this is the consistency that Rule 3 (Lemma 14.52) uses at the key of a pairing.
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
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The consistency of labels at a lift. -/
local notation "𝐂𝐨𝐧𝐬" => (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰))
  (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The discs of the family. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 4000000 in
/-- **The labels of a disc at the position of a key, with any readers replaced, are consistent at a lift equal to its
right lift** on `Inv`. -/
theorem plusDiscAtData_drop_consistent {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (d : PlusDiscAtData X r₀ t) (hdv : d.Valid hidt k)
    {words : List GroupWordNode} {z : PlusTextTuple X r₀ t} (hz : plusTextDom X words (some ⟨r₀, t⟩) z)
    {ρ : Equiv.Perm 𝐕} (hρ : ρ = leftLift (𝐓𝐋𝐔).σ d.W 1) (Q : ℕ → Bool) :
    (𝐂𝐨𝐧𝐬) ρ ((𝐔).toMirrors (dropReads Q d.e)) ((𝐔).labelsToMirrors _ (dropLab Q d.e (d.lab z))) := by
  subst hρ
  exact plusDiscAt_drop_consistent (hE := t.hE) hidt (words := words) (z := z) hz hdv.2 Q

set_option maxHeartbeats 4000000 in
/-- **The labels of the disc of a key of the list of the fold, with any readers replaced, are consistent at the lift
of the station of the key** (Lemma 14.43, Lemma 14.52) on `Inv`: when the closed expression of the text is the
expansion of the term of a valid disc `Δ` whose parts denote values, and the key is a member of the list of the fold of
`Δ`, the labels `d.lab z` of every disc `d` standing at the position of the key, with the readers at `Q` replaced by
identities, are consistent at the lift `k.2.2.1`. -/
theorem plusKey_drop_consistent {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝐃} {leaf : 𝐃 → Bool} {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (d : PlusDiscAtData X r₀ t) (hdv : d.Valid hidt k)
    {words : List GroupWordNode} {z : PlusTextTuple X r₀ t} (hz : plusTextDom X words (some ⟨r₀, t⟩) z)
    (Q : ℕ → Bool) :
    (𝐂𝐨𝐧𝐬) k.2.2.1 ((𝐔).toMirrors (dropReads Q d.e)) ((𝐔).labelsToMirrors _ (dropLab Q d.e (d.lab z))) := by
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
  have hρ := plusKey_lift_eq X hidt h hR hd (Disc.term_typed (𝐊 r₀) Δ hv).1 hsub
    (plusKey_reached_offset X _ hmem).2 d hdv
  exact plusDiscAtData_drop_consistent X hidt d hdv hz hρ Q

set_option maxHeartbeats 4000000 in
/-- **The consistency of the key of a pairing** (the hypothesis of Rule 3 at the key, Lemma 14.52): at a key of the
list of the fold with a disc at its position, the labels of the chosen disc at the position, with the colour readers
replaced by identities from its coordinate `o`, are consistent at the lift of the station of the key, on `Inv`. -/
theorem plusKey_colour_drop_consistent {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝐃} {leaf : 𝐃 → Bool} {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid hidt k)
    {words : List GroupWordNode} {z : PlusTextTuple X r₀ t} (hz : plusTextDom X words (some ⟨r₀, t⟩) z)
    (cq : ℕ → Bool) :
    (𝐂𝐨𝐧𝐬) k.2.2.1 ((𝐔).toMirrors (dropReads (fun i => cq (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => cq (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))) :=
  plusKey_drop_consistent X hidt h hv hd hR hmem hex.choose hex.choose_spec hz _

end SymPlGH.Paper.Section14Record
