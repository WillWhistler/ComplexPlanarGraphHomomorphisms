module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerAt
public import SymPlGH.Paper.Section14PlusWrapVisible

/-!
# The value of the key of the disc inside a wrap by one letter (Lemma 14.51, proof of Lemma 14.36)

The value of the disc of a key at a position (`plusKeyDiscSum_val_at`, `plusWrapValS_val_at`), and at the inner disc
of a wrap (`plusKeyDiscSum_c2_inner_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝐃𝐰" => plusWrap1EM X (routeTyping X) (concExtra X)

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
  (cq : (r₀ : Record) → PlusClosedText X Cp r₀ → ℕ → Bool)

set_option maxHeartbeats 4000000 in
theorem plusKeyDiscSum_val_at {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (d : PlusDiscAtData X r₀ t) (hd : d.Valid (hid r₀ t) k) {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t}
    (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
        ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + d.o)) d.e))
        ((𝐔).labelsToMirrors _ (dropLab (fun i => cq r₀ t (i + d.o)) d.e (d.lab z)))
        (frontOfNums d.v (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2 := by
  have hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k := ⟨d, hd⟩
  rw [plusKeyDiscSum_val_of X hid frZ dfl cq hex hz, plusDiscAt_valid_unique X hex.choose_spec hd]

set_option maxHeartbeats 4000000 in
theorem plusWrapValS_val_at {r₀ : Record} {t : PlusClosedText X Cp r₀} (da : 𝐃) (p : List Step)
    (ς : Equiv.Perm 𝐕) (c : Fin (𝐌).blocks) {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t}
    (hdom : plusTextDom X words (some ⟨r₀, t⟩) z) (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    plusWrapValS X hid frZ dfl cq (some ⟨r₀, t⟩) da p ς z (ς, c) =
      (plusKeyDiscSum X hid frZ dfl cq r₀ t (da, p, ς, c) (words := words)).val ℓ := by
  have hz' : plusTextNames X (some ⟨r₀, t⟩) z = some ℓ := hz
  unfold plusWrapValS plusWrapVal
  rw [if_pos rfl, if_pos hdom, hz']
  rfl

set_option maxHeartbeats 4000000 in
theorem plusKeyDiscSum_c2_inner_at (r₀ : Record) (t : PlusClosedText X Cp r₀) (p : List Step)
    (x : Letter) (da : 𝐃) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (labP : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed))
    {WP : List (Fin (𝐔).letters)} {oP : ℕ} {rP : Equiv.Perm 𝐕}
    (hp : DiscAt (𝐓𝐋𝐔).σ (𝐖 x ed) labP 1 t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) p WP oP rP)
    (ρ : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks)
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (tX : TSel (𝐫𝐝)) (htX : tX.letters = vd)
    (hfront : frontOfNums vd (frZ r₀ t (da, p ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ, c₂) z) =
      tX) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t
      (da, p ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ, c₂) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ)
        ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + wrap1Off X x + oP)) ed))
        ((𝐔).labelsToMirrors _ (dropLab (fun i => cq r₀ t (i + wrap1Off X x + oP)) ed
          (labP z).2.2.2.2.2.2.2.1))
        tX htX c₂ := by
  let ς := leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ
  let d : PlusDiscAtData X r₀ t :=
    ⟨[], vd, ed, pd, [𝐥𝐨 (dualLetter x)] ++ WP, wrap1Off X x + oP, fun z => (labP z).2.2.2.2.2.2.2.1⟩
  have hd : d.Valid (hid r₀ t) (da, p ++ wrapSteps, ς, c₂) := by
    refine ⟨he, ?_⟩
    have h := (plusWrap1_inner_at X x ed labP rP).trans hp
    rw [h.lift] at h
    exact h
  rw [plusKeyDiscSum_val_at X hid frZ dfl cq d hd hz]
  have hc : (fun i => cq r₀ t (i + wrap1Off X x + oP)) = fun i => cq r₀ t (i + d.o) := by
    funext i
    rw [Nat.add_assoc]
  rw [hc]
  exact stationRow_front_congr X _ _ hfront _ _ c₂


end SymPlGH.Paper.Section14Record
