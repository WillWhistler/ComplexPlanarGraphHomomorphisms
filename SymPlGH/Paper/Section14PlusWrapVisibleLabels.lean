module

public import SymPlGH.Paper.Section14PlusWrapVisibleOn

/-!
# The values of the discs of the keys vanish on all of a visible class or on none, at every labelling

The value of the disc of a key at the labels of a text lies in the selected part of its front at every labelling read
off the data at its position (Lemma 14.55: `frontRead_selectedInG` needs no tuple), so the value at a station does not
vanish exactly when its restriction to the station does not, at every labelling of the text
(`plusKeyDiscZ_stationRow_ne_zero_iff_sel`, `plusKeyDiscZOfOn_selectedK`). Hence the values of the discs of the keys
of one disc and one position at the stations of one lift vanish on all of a visible class or on none of it, at every
labelling, with no tuple of `Inv` (`plusKeyDiscSum_val_ne_zero_congr_labels`; Section 14.10, 'Visible classes', the
proof of Lemma 14.36, Rule 2).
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
local notation "𝐒𝐌" => routeSignatureM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The visible classes of the expansion. -/
local notation "𝐇" => plusVisibleClasses X (routeTyping X) (concExtra X)
/-- The mirrors of the coupon types of the expansion. -/
local notation "𝐌𝐫" => routeMirrors (plusTD X (routeTyping X) (concExtra X)) 𝐟 𝐜 (routePerm X)
  (plusCore X (routeTyping X) (concExtra X)) (plusRD_laws X (routeTyping X) (concExtra X))
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


variable {words : List GroupWordNode}


set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key at a station does not vanish exactly when its restriction to the station does
not**, at a labelling at which the value lies in the selected part of the front of line letters (Section 14.10, after
Lemma 14.55). -/
theorem plusKeyDiscZ_stationRow_ne_zero_iff_sel {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c}
    (K : PlusKeyDiscZOn X r₀ t words)
    (hlines : ∀ tw : TSel (𝐫𝐝), tw.letters = K.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ K.v K.lift), (𝐌).isLine y.1)
    (ℓ : PlusTextLabOn t)
    (hsel : SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ K.u K.lift) K.lift
        ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (K.frontK ℓ) (leftLift (𝐓𝐋𝐔).σ K.v K.lift))) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) K.lift ((𝐔).toMirrors K.expr)
        ((𝐔).labelsToMirrors K.expr (K.labK ℓ)) (K.frontK ℓ) (K.frontK_letters ℓ) c ≠ 0 ↔
      discValAt (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) K.lift c ((𝐔).toMirrors K.expr)
        ((𝐔).labelsToMirrors K.expr (K.labK ℓ)) ≠ 0 := by
  have hlink := stationRow_valOpLink (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌𝐋) (plusDI_hA X (routeTyping X) (concExtra X))
    K.lift c ((𝐔).toMirrors K.expr) (K.frontK ℓ) (K.frontK_letters ℓ) (na := 0) (da := 0) (fun _ => True)
    (fun _ => (𝐔).labelsToMirrors K.expr (K.labK ℓ))
    (Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))) (fun _ _ => rfl)
    (hlines _ (K.frontK_letters ℓ)) (fun _ _ => hsel)
  rw [hlink.ne (fun i => i.elim0) trivial]
  exact not_congr (discP_eq_zero_iff _ _ _ _ _)

variable (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)


set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with its front numbers lies in the selected part of its front at every label of
the text** (Lemma 14.55): the reading of the front at the numbers named at the label is in the selected part, at any
labelling of the expansion. -/
theorem plusKeyDiscZOfOn_selectedK (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (d : PlusDiscAtDataOn X r₀ t) (ℓ : PlusTextLabOn t) :
    SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).u
          (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).lift)
        (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).lift
        ((𝐔).toMirrors (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).expr)
        ((𝐔).labelsToMirrors (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).expr
          ((plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).labK ℓ)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).frontK ℓ)
        (leftLift (𝐓𝐋𝐔).σ (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).v
          (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).lift)) := by
  have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
    (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v (plusFrontKOn X frZ r₀ t k ℓ)
  change SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ d.u k.2.2.1) k.2.2.1
      ((𝐔).toMirrors (frontReadE d.e)) ((𝐔).labelsToMirrors (frontReadE d.e)
        (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabKOn X d ℓ) (plusFrontKOn X frZ r₀ t k ℓ))) 1 1)
    ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (plusFrontKOn X frZ r₀ t k ℓ)) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1))
  rw [plusKeyDisc_labelsToMirrors X (fun _ => plusFrontKOn X frZ r₀ t k ℓ) k d.e]
  exact frontRead_selectedInG (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ k.2.2.1 _ _ _ _ _ hg _
    (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
/-- **The values of the discs of the keys of one disc and one position vanish on all of a visible class of stations
or on none of it, at every label of the text** (Section 14.10, 'Visible classes'; the proof of Lemma 14.36, Rule 2):
as `plusKeyDiscSum_val_ne_zero_congr_on`, with no tuple of `Inv`, when the numbers of the fronts do not depend on the
station, the disc at one station has data at its position and its front letters are lines. -/
theorem plusKeyDiscSum_val_ne_zero_congr_labels (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) (hfr : ∀ c, frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀)))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c₀)))
    (hlines : ∀ tw : TSel (𝐫𝐝), tw.letters = (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).v
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).lift), (𝐌).isLine y.1)
    (ℓ : PlusTextLabOn t) {c₁ c₂ : Fin (𝐌).blocks} (hcl : (𝐇).classOf ρ c₁ = (𝐇).classOf ρ c₂) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₁)) (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₂)) (words := words)).val ℓ ≠ 0 := by
  have hsel : SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).u
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).lift)
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).lift
      ((𝐔).toMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).expr)
      ((𝐔).labelsToMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).expr
        ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).labK ℓ)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).frontK ℓ)
        (leftLift (𝐓𝐋𝐔).σ (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).v
          (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).lift)) := by
    rw [plusKeyDiscSumOn_eq X hid frZ dfl cq hex]
    exact plusKeyDiscZOfOn_selectedK X frZ dfl r₀ t _ _ ℓ
  rw [plusKeyDiscSum_val_station_on X hid frZ dfl cq r₀ t δ p ρ c₁ c₀ (hfr c₁),
    plusKeyDiscSum_val_station_on X hid frZ dfl cq r₀ t δ p ρ c₂ c₀ (hfr c₂),
    plusKeyDiscZ_stationRow_ne_zero_iff_sel X _ hlines ℓ hsel,
    plusKeyDiscZ_stationRow_ne_zero_iff_sel X _ hlines ℓ hsel]
  have hl := plusKeyDiscSum_lift_on X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)
  rw [hl]
  exact plusDiscValAt_ne_zero_congr X hcl _ _

end SymPlGH.Paper.Section14Record
