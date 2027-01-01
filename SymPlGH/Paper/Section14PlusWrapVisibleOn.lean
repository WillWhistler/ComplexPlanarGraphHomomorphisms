module

public import SymPlGH.Paper.Section14PlusWrapVisible
public import SymPlGH.Paper.Section14PlusColourKeyDiscOn

/-!
# The values of the discs of the keys at the stations of one lift, and the value of the wrapped disc, at a closed text

As `Section14PlusWrapVisible`, at a closed text `t : ClosedTextOn X ws c` (Section 14.10, 'Visible classes'; proof of
Lemma 14.36, Rule 2): `plusKeyDiscZ_stationRow_ne_zero_iff_on`, `plusKeyDiscSum_lift_on`, `plusKeyDiscSum_station_on`,
`plusKeyDiscSum_val_station_on`, `plusKeyDiscSum_val_ne_zero_congr_on`; the value of the wrapped disc on the points of
`Inv` of the text, `plusWrapValOn`, `plusWrapVal_ne_zero_iff_on`, `plusWrap_hvis_on`, and on the pairs of a lift and a
block, `plusWrapValSOn`, `plusWrapValS_ne_zero_iff_on`, `plusWrap_hvisS_on`.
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

/-! ## The restriction of a disc to a station and the visible classes -/

/-! ## The value of the disc of a key at a station and its restriction -/

variable {words : List GroupWordNode}

set_option maxHeartbeats 4000000 in
/-- **At a tuple of `Inv`, the value of the disc of a key at a station does not vanish exactly when its restriction
to the station does not** (Section 14.10, after Lemma 14.55): the value at the labels named by the tuple lies in the
selected part of the front of line letters, at any block. -/
theorem plusKeyDiscZ_stationRow_ne_zero_iff_on {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c}
        (K : PlusKeyDiscZOn X r₀ t words)
    {N : ℕ} (hF : K.Facts N) {z : t.Tuple}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hℓ : plusLab ws t.hE z = some ℓ) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) K.lift ((𝐔).toMirrors K.expr)
        ((𝐔).labelsToMirrors K.expr (K.labK ℓ)) (K.frontK ℓ) (K.frontK_letters ℓ) c ≠ 0 ↔
      discValAt (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) K.lift c ((𝐔).toMirrors K.expr)
        ((𝐔).labelsToMirrors K.expr (K.labK ℓ)) ≠ 0 := by
  obtain ⟨hlab, hfront⟩ := hF.names z ℓ hℓ
  have hsel := hF.selected z hz
  rw [hlab, hfront] at hsel
  have hlink := stationRow_valOpLink (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌𝐋) (plusDI_hA X (routeTyping X) (concExtra X))
    K.lift c ((𝐔).toMirrors K.expr) (K.frontK ℓ) (K.frontK_letters ℓ) (na := 0) (da := 0) (fun _ => True)
    (fun _ => (𝐔).labelsToMirrors K.expr (K.labK ℓ))
    (Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))) (fun _ _ => rfl)
    (hF.lines _ (K.frontK_letters ℓ)) (fun _ _ => hsel)
  rw [hlink.ne (fun i => i.elim0) trivial]
  exact not_congr (discP_eq_zero_iff _ _ _ _ _)

/-! ## The discs of the keys at the stations of one lift -/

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
/-- The lift of the disc of a key with the colour summands summed is the lift of the key. -/
theorem plusKeyDiscSum_lift_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).lift = k.2.2.1 := by
  unfold plusKeyDiscSumOn plusKeyDiscZOn
  split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
/-- **The discs of the keys of one disc and one position at two stations of one lift differ only by the station**,
when the numbers of their fronts agree. -/
theorem plusKeyDiscSum_station_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c c₀ : Fin (𝐌).blocks) (hfr : frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀))) :
    plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c)) (words := words) =
      { plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words) with station := c } := by
  unfold plusKeyDiscSumOn plusKeyDiscZOn
  by_cases h : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c₀))
  · have h' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c)) := h
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    unfold plusKeyDiscZOfOn plusFrontKOn
    simp only [hfr]
    rfl
  · have h' : ¬ ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c)) := h
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false
        (eq_false h'),
      dite_eq_right_of_eq_false (eq_false h)]

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key at a station of the lift of another key of the same disc and position**: the
station row of the other disc at the station. -/
theorem plusKeyDiscSum_val_station_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c c₀ : Fin (𝐌).blocks) (hfr : frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀)))
    (ℓ : PlusTextLabOn t) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c)) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).lift
        ((𝐔).toMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).expr)
        ((𝐔).labelsToMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).expr
          ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).labK ℓ))
        ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).frontK ℓ)
        ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).frontK_letters ℓ) c := by
  rw [plusKeyDiscSum_station_on X hid frZ dfl cq r₀ t δ p ρ c c₀ hfr]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The values of the discs of the keys of one disc and one position vanish on all of a visible class of stations
or on none of it** (Section 14.10, 'Visible classes'; the proof of Lemma 14.36, Rule 2), at a tuple of `Inv`, when the
numbers of the fronts do not depend on the station and the disc at one station has the facts of Lemma 14.36. -/
theorem plusKeyDiscSum_val_ne_zero_congr_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) (hfr : ∀ c, frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀)))
    {N : ℕ} (hF : (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).Facts N)
    {z : t.Tuple}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hℓ : plusLab ws t.hE z = some ℓ) {c₁ c₂ : Fin (𝐌).blocks}
    (hcl : (𝐇).classOf ρ c₁ = (𝐇).classOf ρ c₂) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₁)) (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₂)) (words := words)).val ℓ ≠ 0 := by
  rw [plusKeyDiscSum_val_station_on X hid frZ dfl cq r₀ t δ p ρ c₁ c₀ (hfr c₁),
    plusKeyDiscSum_val_station_on X hid frZ dfl cq r₀ t δ p ρ c₂ c₀ (hfr c₂),
    plusKeyDiscZ_stationRow_ne_zero_iff_on X _ hF hz hℓ, plusKeyDiscZ_stationRow_ne_zero_iff_on X _ hF hz hℓ]
  have hl := plusKeyDiscSum_lift_on X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)
  rw [hl]
  exact plusDiscValAt_ne_zero_congr X hcl _ _

/-- The discs of the keys with the colour summands summed. -/
local notation "𝐊𝐝" => plusKeyDiscSumOn X hid frZ dfl cq (words := words)

/-! ## The value of the wrapped disc on the points of `Inv` of the text (the hypothesis `hvis` of Rule 2) -/

/-- **The value of the wrapped disc at the stations of its lift, on the points of `Inv` of a closed text** (Section
14.10, proof of Lemma 14.36, Rule 2): at a tuple of `Inv` naming labels, the value of the disc `δ` at the position `p`
and the station `(ς, b)`; `0` elsewhere. -/
def plusWrapValOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : t.Tuple) (b : Fin (𝐌).blocks) : (𝐌).PRow :=
  if plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z then
    (plusLab ws t.hE z).elim 0 fun ℓ => ((𝐊𝐝) r₀ t (δ, p, (ς, b))).val ℓ
  else 0

/-- **The value of the wrapped disc does not vanish exactly on its set `R`**: at a tuple of `Inv` naming labels at
which the value of the disc of the key does not vanish. -/
theorem plusWrapVal_ne_zero_iff_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : t.Tuple) (b : Fin (𝐌).blocks) :
    plusWrapValOn X hid frZ dfl cq r₀ t δ p ς z b ≠ 0 ↔
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ ((𝐊𝐝) r₀ t (δ, p, (ς, b))).val ℓ ≠ 0 := by
  unfold plusWrapValOn
  by_cases hd : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z
  · simp only [hd, ↓reduceIte]
    rcases plusLab ws t.hE z with _ | ℓ
    · simp
    · simp
  · simp only [hd, ↓reduceIte]
    simp

set_option maxHeartbeats 4000000 in
/-- **The vanishing of the wrapped disc depends on the visible class of the station only** (Section 14.10, 'Visible
classes'; the hypothesis `hvis` of `rule2Pieces_union` in the proof of Lemma 14.36, Rule 2): for classes `cls` of the
blocks finer than the visible classes at the lift `ς`, when the numbers of the fronts of the keys of `δ` and `p` at `ς`
do not depend on the block and the disc at one block has the facts of Lemma 14.36. -/
theorem plusWrap_hvis_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) {N : ℕ}
    (hfr : ∀ b, frZ r₀ t (δ, p, (ς, b)) = frZ r₀ t (δ, p, (ς, c₀))) (hF : ((𝐊𝐝) r₀ t (δ, p, (ς, c₀))).Facts N)
    {Cls : Type} (cls : Fin (𝐌).blocks → Cls) (hcls : ∀ c₁ c₂, cls c₁ = cls c₂ → (𝐇).classOf ς c₁ = (𝐇).classOf ς c₂) :
    ∀ z c₁ c₂, cls c₁ = cls c₂ →
      (plusWrapValOn X hid frZ dfl cq r₀ t δ p ς z c₁ ≠ 0 ↔ plusWrapValOn X hid frZ dfl cq r₀ t δ p ς z c₂ ≠ 0) := by
  intro z c₁ c₂ hc
  rw [plusWrapVal_ne_zero_iff_on, plusWrapVal_ne_zero_iff_on]
  refine and_congr_right fun hz => exists_congr fun ℓ => and_congr_right fun hℓ => ?_
  exact plusKeyDiscSum_val_ne_zero_congr_on X hid frZ dfl cq r₀ t δ p ς c₀ hfr hF hz hℓ (hcls c₁ c₂ hc)

/-- **The value of the wrapped disc at the pairs of a lift and a block, on the points of `Inv`**: `plusWrapValOn` at
the pairs of the lift `ς` of the disc, `0` at the other lifts. -/
def plusWrapValSOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : t.Tuple) (ω : Equiv.Perm 𝐕 × Fin (𝐌).blocks) : (𝐌).PRow :=
  if ω.1 = ς then plusWrapValOn X hid frZ dfl cq r₀ t δ p ς z ω.2 else 0

/-- **The value of the wrapped disc at a pair does not vanish exactly on its set `R`**, at the pairs of the lift of the
disc. -/
theorem plusWrapValS_ne_zero_iff_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : t.Tuple) (ω : Equiv.Perm 𝐕 × Fin (𝐌).blocks) :
    plusWrapValSOn X hid frZ dfl cq r₀ t δ p ς z ω ≠ 0 ↔
      ω.1 = ς ∧ plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ ((𝐊𝐝) r₀ t (δ, p, ω)).val ℓ ≠ 0 := by
  unfold plusWrapValSOn
  obtain ⟨ω₁, ω₂⟩ := ω
  by_cases h : ω₁ = ς
  · subst h
    simp only [↓reduceIte, true_and]
    exact plusWrapVal_ne_zero_iff_on X hid frZ dfl cq r₀ t δ p ω₁ z ω₂
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_and]

set_option maxHeartbeats 4000000 in
/-- **The vanishing of the wrapped disc at the pairs depends on the visible class of the pair only** (the hypothesis
`hvis` of `rule2Pieces_union` on the pairs of a lift and a block): for classes `cls` of the pairs finer than the visible
classes, two pairs of one visible class having one lift. -/
theorem plusWrap_hvisS_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) {N : ℕ}
    (hfr : ∀ b, frZ r₀ t (δ, p, (ς, b)) = frZ r₀ t (δ, p, (ς, c₀))) (hF : ((𝐊𝐝) r₀ t (δ, p, (ς, c₀))).Facts N)
    {Cls : Type} (cls : Equiv.Perm 𝐕 × Fin (𝐌).blocks → Cls)
    (hcls : ∀ ω₁ ω₂, cls ω₁ = cls ω₂ → (𝐇).classOf ω₁.1 ω₁.2 = (𝐇).classOf ω₂.1 ω₂.2) :
    ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ →
      (plusWrapValSOn X hid frZ dfl cq r₀ t δ p ς z ω₁ ≠ 0 ↔ plusWrapValSOn X hid frZ dfl cq r₀ t δ p ς z ω₂ ≠ 0) := by
  intro z ω₁ ω₂ hc
  have hcl := hcls ω₁ ω₂ hc
  have hlift : ω₁.1 = ω₂.1 := ((plusClassOf_eq_iff X (routeTyping X) (concExtra X) _ _ _ _).mp hcl).2.1
  obtain ⟨ρ₁, b₁⟩ := ω₁
  obtain ⟨ρ₂, b₂⟩ := ω₂
  simp only at hlift hcl
  subst hlift
  unfold plusWrapValSOn
  by_cases h : ρ₁ = ς
  · subst h
    simp only [↓reduceIte]
    exact plusWrap_hvis_on X hid frZ dfl cq r₀ t δ p ρ₁ c₀ hfr hF (fun b => (𝐇).classOf ρ₁ b) (fun _ _ h => h) z b₁ b₂
      hcl
  · simp only [h, ↓reduceIte]

end SymPlGH.Paper.Section14Record
