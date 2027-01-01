module

public import SymPlGH.Paper.Section14PlusRootDrop

/-!
# The support of the table of `D⁺` at the root disc with the colour summands summed (proof of Lemma 14.36)

At a closed text whose colour turns `cq` avoid the variables, the entry of the table at a tuple naming labels is the
marginal of the record, regrouped by the readers at the colour turns (`plusMarginal_dropReads`): the sum, over the
labellings of the closed expression with the readers at the colour turns replaced by identities that agree with the
labels, of its record. When that sum vanishes exactly where the record of the root labelling does (the collapse to the
root labelling), the entry vanishes unless the list of the root is the identity (NR3) and the value of the root disc
at the base point does not vanish (`plusLiftedTable_ne_zero_iff_root`). At the disc of the root key with the colour
summands summed (`plusKeyDiscSum` at the position `[]`, the station `(1, c₀)`), this is the support of the table
(`plusTextTable_ne_zero_iff_rootSum`, `plusFoldTable_ne_zero_iff_rootSum`), with the top label of the root read on the
domain (`plusRootTopOk`).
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
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## A disc at the position `[]` is the whole expression -/

section Nil

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type} {readers : Fin n → ℕ}
  {Z : Type}

/-- **A disc at the empty position is the expression itself**, with its labelling, no exterior word, the coordinate
`0` and the same lift. -/
theorem DiscAt.nil_eq {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {W : List (Fin n)} {o : ℕ} {r' : H}
    (h : DiscAt σ e' lab' r e lab [] W o r') :
    ∃ (_ : u' = u) (_ : v' = v), HEq e' e ∧ HEq lab' lab ∧ W = [] ∧ o = 0 ∧ r' = r := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl⟩

end Nil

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
local notation "𝐦" => routeMat (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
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
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The readers are at most the labels. -/
local notation "𝐡𝐥𝐞" => plusReaders_le X (routeTyping X) (concExtra X)
/-- The record of a closed expression in the labelled frame. -/
local notation "𝐭𝐰" => twRecord (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫))

/-! ## The marginal regrouped by the colour readers -/

/-- **The marginal of the record of the expansion at a tuple of labels, regrouped by the readers at `Q`** (Lemma 15.17;
Section 14.10, 'The value at a station'): when no coordinate of the variables lies in `Q`, it is the sum, over the
labellings of the expression with the readers at `Q` replaced by identities that agree with the tuple, of the record of
that expression in the labelled frame. -/
theorem plusMarginal_dropReads (E : Expr (𝐔).signature [] []) (Q : ℕ → Bool) {ps : List ℕ}
    (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin (textLabelCount 𝐓𝐃))) :
    ∑ μ : Expr.Labels 𝐏 (𝐫𝐝) E, (if Agrees (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) E μ ps y then
        plusRecord X (routeTyping X) (concExtra X) E μ else 0) =
      ∑ μ' : Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q E), (if DropAgrees (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) Q E ps y μ' then
        (𝐭𝐰) (dropReads Q E) μ' else 0) :=
  sum_agrees_readRoot_dropReads ((𝐓𝐃).regAlgebra (𝐥𝐰)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦)
    (twistedResolution (𝐓𝐃) (𝐀)) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞)
    ((𝐓𝐋𝐔).liftedReader_sum (𝐥𝐰) (𝐫𝐝) (𝐡𝐫)) (𝐓𝐃).comul (𝐓𝐃).root (𝐓𝐃).reading Q 1 E hQ y

/-! ## The root key with the colour summands summed -/

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
  (cq : (r₀ : Record) → PlusClosedText X Cp r₀ → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The value and the top label of the root key with the colour summands summed** (Section 14.10, 'The value at a
station'): at a key at the position `[]` standing in the closed expression, at a tuple naming labels, the value of its
disc is the station row of the closed expression with the readers at the colour turns replaced, read with mirrors at
the root labelling read down, at the empty front; its top label is the top label of that labelling. -/
theorem plusKeyDiscSum_root (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) (hk : k.2.1 = [])
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (cq r₀ t) t.E))
          ((𝐔).labelsToMirrors (dropReads (cq r₀ t) t.E)
            (dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E))) [] rfl k.2.2.2 ∧
      Expr.top ((𝐔).toMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr)
          ((𝐔).labelsToMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr
            ((plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).labK ℓ)) =
        Expr.top (dropReads (cq r₀ t) t.E)
          (dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E)) := by
  rw [plusKeyDiscSum_eq X hid frZ dfl cq hex, plusKeyDiscZOf_val X frZ dfl r₀ t k]
  generalize hex.choose = d, hex.choose_spec = hd
  obtain ⟨u, v, e, ps', W, o, lab⟩ := d
  obtain ⟨-, hd2⟩ := hd
  change DiscAt (𝐓𝐋𝐔).σ e lab 1 t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) k.2.1 W o
    (leftLift (𝐓𝐋𝐔).σ W 1) at hd2
  rw [hk] at hd2
  obtain ⟨hu, hv, he, hl, hW, ho, -⟩ := DiscAt.nil_eq hd2
  subst hu hv hW ho
  have he' := eq_of_heq he
  subst he'
  have hl' := eq_of_heq hl
  subst hl'
  have hlab : plusDiscLabK X (plusDropData (cq r₀ t) ⟨[], [], t.E, ps', [], 0,
      plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)⟩) ℓ =
      dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E) := by
    unfold plusDiscLabK
    rw [ofPlusLab_spec (runWs X Cp r₀) t.hE _ _ hz]
    rfl
  refine ⟨?_, ?_⟩
  · change stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (cq r₀ t) t.E))
      ((𝐔).labelsToMirrors (dropReads (cq r₀ t) t.E) (plusDiscLabK X (plusDropData (cq r₀ t) ⟨[], [], t.E, ps', [], 0,
        plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)⟩) ℓ)) [] rfl k.2.2.2 = _
    rw [hlab]
  · change Expr.top ((𝐔).toMirrors (frontReadE (dropReads (cq r₀ t) t.E)))
      ((𝐔).labelsToMirrors (frontReadE (dropReads (cq r₀ t) t.E))
        (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 (dropReads (cq r₀ t) t.E)
          (plusDiscLabK X (plusDropData (cq r₀ t) ⟨[], [], t.E, ps', [], 0,
            plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)⟩) ℓ) (plusFrontK X frZ r₀ t k ℓ))) = _
    rw [hlab]
    unfold RecordDatum.toMirrors RecordDatum.labelsToMirrors
    refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      _ _).trans ?_
    change (1 : 𝐏) * (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ [] [] k.2.2.1) _ = _
    rw [nodeTwist_self, plusAct_one, one_mul]

/-! ## The support of the table at the root -/

/-- The sum over the labellings of the closed expression with the readers at the colour turns replaced that agree with
the labels named by a tuple, of the record of that expression. -/
local notation "𝚺" r₀:max t:max ℓ:max => ∑ μ' : Expr.Labels 𝐏 (𝐫𝐝) (dropReads (cq r₀ t) (PlusClosedText.E t)),
  (if DropAgrees (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) (cq r₀ t) (PlusClosedText.E t) (PlusClosedText.ps t) (List.ofFn ℓ) μ' then
    (𝐭𝐰) (dropReads (cq r₀ t) (PlusClosedText.E t)) μ' else 0)

/-- The record of the closed expression with the readers at the colour turns replaced, at the root labelling read
down. -/
local notation "𝐫𝐨𝐨𝐭" r₀:max t:max z:max => (𝐭𝐰) (dropReads (cq r₀ t) (PlusClosedText.E t))
  (dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) (PlusClosedText.E t)
    (plusRootLab (runWs X Cp r₀) (PlusClosedText.hE t) (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) (PlusClosedText.E t)))

set_option maxHeartbeats 4000000 in
/-- **The entry of the table at a tuple naming labels does not vanish exactly when the list of the root is the
identity and the value of the root disc at the base point does not vanish** (Lemma 14.36; Section 14.10, 'The table'
and 'The value at a station'; NR3): at a root key standing at the position `[]` at the station `(1, c₀)`, the colour
turns avoiding the variables, when the sum over the labellings with the colour readers replaced vanishes exactly where
the record at the root labelling does. -/
theorem plusLiftedTable_ne_zero_iff_root (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) (hk : k.2.1 = [])
    (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock)) (hQ : ∀ p ∈ t.ps, cq r₀ t p = false)
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (hcol : (𝚺 r₀ t ℓ) ≠ 0 ↔ (𝐫𝐨𝐨𝐭 r₀ t z) ≠ 0) :
    plusLiftedTable (runWs X Cp r₀) t.hE z ≠ 0 ↔
      Expr.top ((𝐔).toMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr)
          ((𝐔).labelsToMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr
            ((plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).labK ℓ)) = 1 ∧
        (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).val ℓ ≠ 0 := by
  have h1 := (plusLiftedTable_of_lab (runWs X Cp r₀) t.hE hz).trans
    (marginal_selectOf_eq_sum (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) t.hE (plusRecord X (routeTyping X) (concExtra X) t.E) ℓ)
  rw [h1, plusMarginal_dropReads X t.E (cq r₀ t) hQ (List.ofFn ℓ), hcol]
  refine (plusTwRecord_ne_zero_iff_stationRow X (routeTyping X) (concExtra X) _ _).trans ?_
  obtain ⟨hv, ht⟩ := plusKeyDiscSum_root X hid frZ dfl cq (words := words) r₀ t k hex hk hz
  rw [hv, ht, hω]
  exact Iff.rfl

/-- **The top label of the root is `1` on the domain**: the labels are named by a tuple of the domain and the top
label of the disc of the key there is `1` (the list of the root, NR3). -/
def plusRootTopOk {DiscKey : Type} (Kd : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → DiscKey → PlusKeyDiscZ X r₀ t words)
    (k : DiscKey) (o : Option (Σ r : Record, PlusClosedText X Cp r)) (ℓ : PlusTextLabels X o) : Prop :=
  (∃ z, plusTextDom X words o z ∧ plusTextNames X o z = some ℓ) ∧ plusKeyTopZ X Kd o k ℓ = 1

/-- **On the domain the top label of the root is `1` exactly when the top label of its disc is.** -/
theorem plusRootTopOk_iff {DiscKey : Type}
    (Kd : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → DiscKey → PlusKeyDiscZ X r₀ t words) (k : DiscKey)
    {o : Option (Σ r : Record, PlusClosedText X Cp r)} {z : Fin (plusTextArity X o) → Fin 𝐝} {ℓ : PlusTextLabels X o}
    (hd : plusTextDom X words o z) (hz : plusTextNames X o z = some ℓ) :
    plusRootTopOk X Kd k o ℓ ↔ plusKeyTopZ X Kd o k ℓ = 1 :=
  ⟨fun h => h.2, fun h => ⟨⟨z, hd, hz⟩, h⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The support of the table of a closed text is the set where the top label of the root is `1` on the domain and
the value of the root disc with the colour summands summed does not vanish** (Lemma 14.36, the set of the root; NR3),
at every tuple naming labels. -/
theorem plusTextTable_ne_zero_iff_rootSum (k : PlusDiscKey X) (hk : k.2.1 = [])
    (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock))
    (hQ : ∀ (r₀ : Record) (t : PlusClosedText X Cp r₀), ∀ p ∈ t.ps, cq r₀ t p = false)
    (hcol : ∀ (r₀ : Record) (t : PlusClosedText X Cp r₀) (z : PlusTextTuple X r₀ t),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z →
      ∀ ℓ : PlusTextLab X r₀ t, plusLab (runWs X Cp r₀) t.hE z = some ℓ → ((𝚺 r₀ t ℓ) ≠ 0 ↔ (𝐫𝐨𝐨𝐭 r₀ t z) ≠ 0)) :
    ∀ o : Option (Σ r : Record, PlusClosedText X Cp r),
      (∀ r₀ t, o = some ⟨r₀, t⟩ → ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) →
      ∀ (z : Fin (plusTextArity X o) → Fin 𝐝) (ℓ : PlusTextLabels X o), plusTextNames X o z = some ℓ →
        (plusTextTable X o z ≠ 0 ↔ plusRootTopOk X (plusKeyDiscSum X hid frZ dfl cq (words := words)) k o ℓ ∧
          plusKeyValZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) o k ℓ ≠ 0)
  | none, _, _, _, h => absurd h (by simp [plusTextNames])
  | some ⟨r₀, t⟩, hex, z, ℓ, hz => by
      change plusLab (runWs X Cp r₀) t.hE z = some ℓ at hz
      change plusLiftedTable (runWs X Cp r₀) t.hE z ≠ 0 ↔
        ((∃ z', plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z' ∧
            plusLab (runWs X Cp r₀) t.hE z' = some ℓ) ∧
          Expr.top ((𝐔).toMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr)
            ((𝐔).labelsToMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr
              ((plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).labK ℓ)) = 1) ∧
          (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).val ℓ ≠ 0
      by_cases hd : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z
      · rw [plusLiftedTable_ne_zero_iff_root X hid frZ dfl cq r₀ t k (hex r₀ t rfl) hk hω (hQ r₀ t) hz
          (hcol r₀ t z hd ℓ hz)]
        exact ⟨fun h => ⟨⟨⟨z, hd, hz⟩, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      · refine ⟨fun h => absurd (plusLiftedTable_support_inv (runWs X Cp r₀) t.hE
          words z h) hd, ?_⟩
        rintro ⟨⟨⟨z', hz'd, hz'⟩, -⟩, -⟩
        rw [plusLab_injective (runWs X Cp r₀) t.hE hz' hz] at hz'd
        exact absurd hz'd hd

variable (S : Section14Concrete X Cp)

/-- **The support of the table of an input is the set where the top label of the root is `1` on the domain and the
value of the root disc at the base point with the colour summands summed does not vanish** (Lemma 14.36, the set of the
root in the form of the root gate; NR3), at every tuple naming labels: the field `hrootv` of the fold with the root
gate, at the discs `plusKeyDiscSum`, the root key `(Δ x, [], ω₀)` at the base point `ω₀ = (1, c₀)`. -/
theorem plusFoldTable_ne_zero_iff_rootSum
    (Δ : Input D → Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (ω₀ : Equiv.Perm 𝐕 × Fin (𝐌).blocks) (hω₀ : ω₀ = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock))
    (hQ : ∀ (r₀ : Record) (t : PlusClosedText X Cp r₀), ∀ p ∈ t.ps, cq r₀ t p = false)
    (hcol : ∀ (r₀ : Record) (t : PlusClosedText X Cp r₀) (z : PlusTextTuple X r₀ t),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z →
      ∀ ℓ : PlusTextLab X r₀ t, plusLab (runWs X Cp r₀) t.hE z = some ℓ → ((𝚺 r₀ t ℓ) ≠ 0 ↔ (𝐫𝐨𝐨𝐭 r₀ t z) ≠ 0))
    (hex : ∀ x r₀ t, plusFoldText X S x = some ⟨r₀, t⟩ →
      ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Δ x, [], ω₀))
    (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝) (ℓ : PlusTextLabels X (plusFoldText X S x))
    (hz : plusFoldNames X S x z = some ℓ) :
    plusFoldTable X S x z ≠ 0 ↔
      plusRootTopOk X (plusKeyDiscSum X hid frZ dfl cq (words := words)) (Δ x, [], ω₀) (plusFoldText X S x) ℓ ∧
        plusDiscValZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) S x (Δ x, [], ω₀) ℓ ≠ 0 :=
  plusTextTable_ne_zero_iff_rootSum X hid frZ dfl cq (Δ x, [], ω₀) rfl hω₀ hQ hcol (plusFoldText X S x) (hex x) z ℓ hz

end SymPlGH.Paper.Section14Record
