module

public import SymPlGH.Paper.Section14PlusColourKeyVal
public import SymPlGH.Paper.Section14PlusDiscRuleShapesRing
public import SymPlGH.Paper.Section14PlusWordClassPreserved
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14PlusDiscLinkDisc
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSet
public import SymPlGH.Paper.Section14PlusFoldDomain
public import SymPlGH.Paper.Section14PlusDatumInputs
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRoute

/-!
# The vanishing of the inner disc of a wrap depends on the visible class of the station (proof of Lemma 14.36)

In Rule 2 the set `R_{Δ,ω}` of a wrap is the union over the values `a` of `a_o` and the visible classes `𝓗` of the
intersections of `{a_o = a}`, of `R_{Δ',rep 𝓗}` and of the set where the image of the station lies in `𝓗` (Section
14.10, proof of Lemma 14.36, Rule 2). This uses that the nonvanishing of the value of the wrapped disc `Δ'` at a station
depends on the visible class of the station only: the value at a station does not vanish exactly when its restriction
to the summand does not (the value being in the selected part of its front, Lemma 14.55), that is, when the reading of
the closed ring of the disc at the station does not (`discValAt_ne_zero_iff_ringRead`); and a closed test with the list
`1` at its root is nonzero on all of a visible class or on none of it (`plusTest_ne_zero_congr`).

* `plusDiscValAt_ne_zero_congr`: **the restriction of a disc of the expansion to a station vanishes on all of a visible
  class or on none of it**;
* `plusKeyDiscZ_stationRow_ne_zero_iff`: at a tuple of `Inv`, the value of the disc of a key at a station does not
  vanish exactly when its restriction to the station does not;
* `plusKeyDiscSum_station`, `plusKeyDiscSum_val_ne_zero_congr`: the discs of the keys of one disc and one position at
  the stations of one lift differ only by the station, and their values vanish on all of a visible class or on none
  of it;
* `plusWrapVal`, `plusWrapVal_ne_zero_iff`, `plusWrap_hvis`: **the value of the wrapped disc at the stations of its
  lift, on the domain, with its vanishing depending on the visible class of the station only** (the hypothesis `hvis`
  of `rule2Pieces_union`);
* `plusWrapValS`, `plusWrapValS_ne_zero_iff`, `plusWrap_hvisS`: the same on the pairs of a lift and a block, the value
  taken at the lift of the disc.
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

set_option maxHeartbeats 4000000 in
/-- **The restriction of a disc of the expansion to a station vanishes on all of a visible class or on none of it**
(Section 14.10, 'Visible classes'; Lemma 14.55): it does not vanish exactly when the reading of its closed ring at the
station does not, a closed test with the list `1` at its root. -/
theorem plusDiscValAt_ne_zero_congr {ρ : Equiv.Perm 𝐕} {c₁ c₂ : Fin (𝐌).blocks}
    (h : (𝐇).classOf ρ c₁ = (𝐇).classOf ρ c₂) {u v : List (Fin (𝐔).letters)} (Dd : Expr (𝐒𝐌) u v)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) Dd) :
    discValAt (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) ρ c₁ Dd μ ≠ 0 ↔
      discValAt (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) ρ c₂ Dd μ ≠ 0 := by
  have hg := routeMirrors_good (plusTD X (routeTyping X) (concExtra X)) 𝐟 𝐜 (routePerm X)
    (plusCore X (routeTyping X) (concExtra X)) (plusRD_laws X (routeTyping X) (concExtra X)) Dd
  rw [discValAt_ne_zero_iff_ringRead (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐌𝐫)
      (plusDI_hA X (routeTyping X) (concExtra X)) (plusDI_hT X (routeTyping X) (concExtra X)) (𝐌) ρ Dd hg μ c₁,
    discValAt_ne_zero_iff_ringRead (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐌𝐫)
      (plusDI_hA X (routeTyping X) (concExtra X)) (plusDI_hT X (routeTyping X) (concExtra X)) (𝐌) ρ Dd hg μ c₂]
  exact plusTest_ne_zero_congr X (routeTyping X) (concExtra X) h _ _
    (top_ringClosed (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐌𝐫) ρ Dd hg μ μ)

/-! ## The value of the disc of a key at a station and its restriction -/

variable {words : List GroupWordNode}

set_option maxHeartbeats 4000000 in
/-- **At a tuple of `Inv`, the value of the disc of a key at a station does not vanish exactly when its restriction
to the station does not** (Section 14.10, after Lemma 14.55): the value at the labels named by the tuple lies in the
selected part of the front of line letters, at any block. -/
theorem plusKeyDiscZ_stationRow_ne_zero_iff {r₀ : Record} {t : PlusClosedText X Cp r₀} (K : PlusKeyDiscZ X r₀ t words)
    {N : ℕ} (hF : K.Facts N) {z : PlusTextTuple X r₀ t}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z)
    {ℓ : PlusTextLab X r₀ t} (hℓ : plusLab (runWs X Cp r₀) t.hE z = some ℓ) (c : Fin (𝐌).blocks) :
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

variable (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
  (cq : (r₀ : Record) → PlusClosedText X Cp r₀ → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- The lift of the disc of a key with the colour summands summed is the lift of the key. -/
theorem plusKeyDiscSum_lift (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).lift = k.2.2.1 := by
  unfold plusKeyDiscSum plusKeyDiscZ
  split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
/-- **The discs of the keys of one disc and one position at two stations of one lift differ only by the station**,
when the numbers of their fronts agree. -/
theorem plusKeyDiscSum_station (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c c₀ : Fin (𝐌).blocks) (hfr : frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀))) :
    plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c)) (words := words) =
      { plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words) with station := c } := by
  unfold plusKeyDiscSum plusKeyDiscZ
  by_cases h : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c₀))
  · have h' : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c)) := h
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    unfold plusKeyDiscZOf plusFrontK
    simp only [hfr]
    rfl
  · have h' : ¬ ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c)) := h
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
      dite_eq_right_of_eq_false (eq_false h)]

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key at a station of the lift of another key of the same disc and position**: the
station row of the other disc at the station. -/
theorem plusKeyDiscSum_val_station (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c c₀ : Fin (𝐌).blocks) (hfr : frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀)))
    (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c)) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).lift
        ((𝐔).toMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).expr)
        ((𝐔).labelsToMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).expr
          ((plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).labK ℓ))
        ((plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).frontK ℓ)
        ((plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).frontK_letters ℓ) c := by
  rw [plusKeyDiscSum_station X hid frZ dfl cq r₀ t δ p ρ c c₀ hfr]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The values of the discs of the keys of one disc and one position vanish on all of a visible class of stations
or on none of it** (Section 14.10, 'Visible classes'; the proof of Lemma 14.36, Rule 2), at a tuple of `Inv`, when the
numbers of the fronts do not depend on the station and the disc at one station has the facts of Lemma 14.36. -/
theorem plusKeyDiscSum_val_ne_zero_congr (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ρ : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) (hfr : ∀ c, frZ r₀ t (δ, p, (ρ, c)) = frZ r₀ t (δ, p, (ρ, c₀)))
    {N : ℕ} (hF : (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)).Facts N)
    {z : PlusTextTuple X r₀ t}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z)
    {ℓ : PlusTextLab X r₀ t} (hℓ : plusLab (runWs X Cp r₀) t.hE z = some ℓ) {c₁ c₂ : Fin (𝐌).blocks}
    (hcl : (𝐇).classOf ρ c₁ = (𝐇).classOf ρ c₂) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₁)) (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSum X hid frZ dfl cq r₀ t (δ, p, (ρ, c₂)) (words := words)).val ℓ ≠ 0 := by
  rw [plusKeyDiscSum_val_station X hid frZ dfl cq r₀ t δ p ρ c₁ c₀ (hfr c₁),
    plusKeyDiscSum_val_station X hid frZ dfl cq r₀ t δ p ρ c₂ c₀ (hfr c₂),
    plusKeyDiscZ_stationRow_ne_zero_iff X _ hF hz hℓ, plusKeyDiscZ_stationRow_ne_zero_iff X _ hF hz hℓ]
  have hl := plusKeyDiscSum_lift X hid frZ dfl cq r₀ t (δ, p, (ρ, c₀)) (words := words)
  rw [hl]
  exact plusDiscValAt_ne_zero_congr X hcl _ _

/-! ## The value of the wrapped disc on the domain (the hypothesis `hvis` of Rule 2) -/

/-- The discs of the keys with the colour summands summed. -/
local notation "𝐊𝐝" => plusKeyDiscSum X hid frZ dfl cq (words := words)

/-- **The value of the wrapped disc at the stations of its lift, on the domain** (Section 14.10, proof of Lemma 14.36,
Rule 2): at a tuple of the domain naming labels, the value of the disc `δ` at the position `p` and the station
`(ς, c)`; `0` elsewhere. -/
def plusWrapVal (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : Fin (plusTextArity X o) → Fin 𝐝) (c : Fin (𝐌).blocks) : (𝐌).PRow :=
  if plusTextDom X words o z then (plusTextNames X o z).elim 0 fun ℓ => plusKeyValZ X (𝐊𝐝) o (δ, p, (ς, c)) ℓ else 0

/-- **The value of the wrapped disc does not vanish exactly on its set `R`**: on the domain, at a tuple naming labels
at which the value of the disc of the key does not vanish. -/
theorem plusWrapVal_ne_zero_iff (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : Fin (plusTextArity X o) → Fin 𝐝) (c : Fin (𝐌).blocks) :
    plusWrapVal X hid frZ dfl cq o δ p ς z c ≠ 0 ↔
      plusTextDom X words o z ∧ ∃ ℓ, plusTextNames X o z = some ℓ ∧ plusKeyValZ X (𝐊𝐝) o (δ, p, (ς, c)) ℓ ≠ 0 := by
  unfold plusWrapVal
  by_cases hd : plusTextDom X words o z
  · simp only [hd, ↓reduceIte]
    rcases plusTextNames X o z with _ | ℓ
    · simp
    · simp
  · simp only [hd, ↓reduceIte]
    simp

set_option maxHeartbeats 4000000 in
/-- **The vanishing of the wrapped disc depends on the visible class of the station only** (Section 14.10, 'Visible
classes'; the hypothesis `hvis` of `rule2Pieces_union` in the proof of Lemma 14.36, Rule 2): for classes `cls` of the
blocks finer than the visible classes at the lift `ς`, at a closed text where the numbers of the fronts of the keys of
`δ` and `p` at `ς` do not depend on the block and the disc at one block has the facts of Lemma 14.36. -/
theorem plusWrap_hvis (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) {N : ℕ}
    (hkey : ∀ r₀ t, o = some ⟨r₀, t⟩ → (∀ c, frZ r₀ t (δ, p, (ς, c)) = frZ r₀ t (δ, p, (ς, c₀))) ∧
      ((𝐊𝐝) r₀ t (δ, p, (ς, c₀))).Facts N)
    {Cls : Type} (cls : Fin (𝐌).blocks → Cls) (hcls : ∀ c₁ c₂, cls c₁ = cls c₂ → (𝐇).classOf ς c₁ = (𝐇).classOf ς c₂) :
    ∀ z c₁ c₂, cls c₁ = cls c₂ →
      (plusWrapVal X hid frZ dfl cq o δ p ς z c₁ ≠ 0 ↔ plusWrapVal X hid frZ dfl cq o δ p ς z c₂ ≠ 0) := by
  intro z c₁ c₂ hc
  rw [plusWrapVal_ne_zero_iff, plusWrapVal_ne_zero_iff]
  rcases o with _ | ⟨r₀, t⟩
  · simp [plusKeyValZ]
  · obtain ⟨hfr, hF⟩ := hkey r₀ t rfl
    refine and_congr_right fun hz => exists_congr fun ℓ => and_congr_right fun hℓ => ?_
    exact plusKeyDiscSum_val_ne_zero_congr X hid frZ dfl cq r₀ t δ p ς c₀ hfr hF hz hℓ (hcls c₁ c₂ hc)

/-- **The value of the wrapped disc at the pairs of a lift and a block, on the domain**: `plusWrapVal` at the pairs
of the lift `ς` of the disc, `0` at the other lifts. -/
def plusWrapValS (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : Fin (plusTextArity X o) → Fin 𝐝) (ω : Equiv.Perm 𝐕 × Fin (𝐌).blocks) : (𝐌).PRow :=
  if ω.1 = ς then plusWrapVal X hid frZ dfl cq o δ p ς z ω.2 else 0

/-- **The value of the wrapped disc at a pair does not vanish exactly on its set `R`**, at the pairs of the lift of the
disc. -/
theorem plusWrapValS_ne_zero_iff (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (z : Fin (plusTextArity X o) → Fin 𝐝) (ω : Equiv.Perm 𝐕 × Fin (𝐌).blocks) :
    plusWrapValS X hid frZ dfl cq o δ p ς z ω ≠ 0 ↔
      ω.1 = ς ∧ plusTextDom X words o z ∧ ∃ ℓ, plusTextNames X o z = some ℓ ∧ plusKeyValZ X (𝐊𝐝) o (δ, p, ω) ℓ ≠ 0 := by
  unfold plusWrapValS
  obtain ⟨ω₁, ω₂⟩ := ω
  by_cases h : ω₁ = ς
  · subst h
    simp only [↓reduceIte, true_and]
    exact plusWrapVal_ne_zero_iff X hid frZ dfl cq o δ p ω₁ z ω₂
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_and]

set_option maxHeartbeats 4000000 in
/-- **The vanishing of the wrapped disc at the pairs depends on the visible class of the pair only** (the hypothesis
`hvis` of `rule2Pieces_union` on the pairs of a lift and a block): for classes `cls` of the pairs finer than the visible
classes, two pairs of one visible class having one lift. -/
theorem plusWrap_hvisS (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step)
    (ς : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) {N : ℕ}
    (hkey : ∀ r₀ t, o = some ⟨r₀, t⟩ → (∀ c, frZ r₀ t (δ, p, (ς, c)) = frZ r₀ t (δ, p, (ς, c₀))) ∧
      ((𝐊𝐝) r₀ t (δ, p, (ς, c₀))).Facts N)
    {Cls : Type} (cls : Equiv.Perm 𝐕 × Fin (𝐌).blocks → Cls)
    (hcls : ∀ ω₁ ω₂, cls ω₁ = cls ω₂ → (𝐇).classOf ω₁.1 ω₁.2 = (𝐇).classOf ω₂.1 ω₂.2) :
    ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ →
      (plusWrapValS X hid frZ dfl cq o δ p ς z ω₁ ≠ 0 ↔ plusWrapValS X hid frZ dfl cq o δ p ς z ω₂ ≠ 0) := by
  intro z ω₁ ω₂ hc
  have hcl := hcls ω₁ ω₂ hc
  have hlift : ω₁.1 = ω₂.1 := ((plusClassOf_eq_iff X (routeTyping X) (concExtra X) _ _ _ _).mp hcl).2.1
  obtain ⟨ρ₁, b₁⟩ := ω₁
  obtain ⟨ρ₂, b₂⟩ := ω₂
  simp only at hlift hcl
  subst hlift
  unfold plusWrapValS
  by_cases h : ρ₁ = ς
  · subst h
    simp only [↓reduceIte]
    exact plusWrap_hvis X hid frZ dfl cq o δ p ρ₁ c₀ hkey (fun b => (𝐇).classOf ρ₁ b) (fun _ _ h => h) z b₁ b₂ hcl
  · simp only [h, ↓reduceIte]

end SymPlGH.Paper.Section14Record
