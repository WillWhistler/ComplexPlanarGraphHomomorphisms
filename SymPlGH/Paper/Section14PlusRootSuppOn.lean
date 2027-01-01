module

public import SymPlGH.Paper.Section14PlusRootSupp
public import SymPlGH.Paper.Section14PlusKeyDiscOn
public import SymPlGH.Paper.Section14PlusColourKeyDiscOn

/-!
# The support of the table of a closed text read at its root (proof of Lemma 14.36), at any closed text

As `plusLiftedTable_ne_zero_iff_root`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression (the
closed text of the disc of the root with seams included): at a tuple naming labels, when the colour turns avoid the
variables and the sum over the labellings with the colour readers replaced vanishes exactly where the record at the
root labelling does, the entry of the table does not vanish exactly when the top label of the root is `1` and the
value of the root at the base point does not vanish.

* `plusLiftedTable_ne_zero_iff_rootOn`: the entry, with the value and the top label of the root written out;
* `plusLiftedTable_ne_zero_iff_rootOn_of`: the same, for any value `val` and top label `top` given by these formulas;
* `plusKeyDiscSumOn_root`, `plusLiftedTable_ne_zero_iff_rootKeyOn`: the value and the top label of the disc of the root
  key with the colour summands summed, and the entry read at the root key.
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

variable {ws : WordProgram} {c : CExpr (𝐔).signature}

set_option maxHeartbeats 4000000 in
/-- **The entry of the table of a closed text at a tuple naming labels does not vanish exactly when the top label of
the root labelling read down is `1` and the station row of the root at the base point does not vanish**, when the
colour turns `cq` avoid the variables and the collapse to the root labelling holds. -/
theorem plusLiftedTable_ne_zero_iff_rootOn (t : ClosedTextOn X ws c) (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (cq : ℕ → Bool) (hQ : ∀ p ∈ t.ps, cq p = false) {z : t.Tuple} {ℓ : PlusTextLabOn t}
    (hz : plusLab ws t.hE z = some ℓ)
    (hcol : (∑ μ' : Expr.Labels 𝐏 (𝐫𝐝) (dropReads cq t.E),
        (if DropAgrees (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) cq t.E t.ps (List.ofFn ℓ) μ' then (𝐭𝐰) (dropReads cq t.E) μ' else 0)) ≠ 0 ↔
      (𝐭𝐰) (dropReads cq t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) cq t.E
        (plusRootLab ws t.hE hid z : Expr.Labels 𝐏 (𝐫𝐝) t.E)) ≠ 0) :
    plusLiftedTable ws t.hE z ≠ 0 ↔
      Expr.top (dropReads cq t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) cq t.E
          (plusRootLab ws t.hE hid z : Expr.Labels 𝐏 (𝐫𝐝) t.E)) = 1 ∧
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) 1 ((𝐔).toMirrors (dropReads cq t.E))
          ((𝐔).labelsToMirrors (dropReads cq t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) cq t.E
            (plusRootLab ws t.hE hid z : Expr.Labels 𝐏 (𝐫𝐝) t.E))) [] rfl (𝐌).readingBlock ≠ 0 := by
  have h1 := (plusLiftedTable_of_lab ws t.hE hz).trans
    (marginal_selectOf_eq_sum (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) t.hE (plusRecord X (routeTyping X) (concExtra X) t.E) ℓ)
  rw [h1, plusMarginal_dropReads X t.E cq hQ (List.ofFn ℓ), hcol]
  exact plusTwRecord_ne_zero_iff_stationRow X (routeTyping X) (concExtra X) _ _

set_option maxHeartbeats 4000000 in
/-- **The entry of the table of a closed text read at the root, for a given value and top label of the root**: when
`val` and `top` are the station row and the top label of the root labelling read down (as the disc of the root key with
the colour summands summed gives them), the entry does not vanish exactly when `top = 1` and `val ≠ 0`. -/
theorem plusLiftedTable_ne_zero_iff_rootOn_of (t : ClosedTextOn X ws c)
    (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) (cq : ℕ → Bool) (hQ : ∀ p ∈ t.ps, cq p = false) {z : t.Tuple}
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (hcol : (∑ μ' : Expr.Labels 𝐏 (𝐫𝐝) (dropReads cq t.E),
        (if DropAgrees (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) cq t.E t.ps (List.ofFn ℓ) μ' then (𝐭𝐰) (dropReads cq t.E) μ' else 0)) ≠ 0 ↔
      (𝐭𝐰) (dropReads cq t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) cq t.E
        (plusRootLab ws t.hE hid z : Expr.Labels 𝐏 (𝐫𝐝) t.E)) ≠ 0)
    (val : (𝐌).PRow) (top : 𝐏)
    (hv : val = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) 1 ((𝐔).toMirrors (dropReads cq t.E))
      ((𝐔).labelsToMirrors (dropReads cq t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) cq t.E
        (plusRootLab ws t.hE hid z : Expr.Labels 𝐏 (𝐫𝐝) t.E))) [] rfl (𝐌).readingBlock)
    (ht : top = Expr.top (dropReads cq t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) cq t.E
      (plusRootLab ws t.hE hid z : Expr.Labels 𝐏 (𝐫𝐝) t.E))) :
    plusLiftedTable ws t.hE z ≠ 0 ↔ top = 1 ∧ val ≠ 0 := by
  rw [hv, ht]
  exact plusLiftedTable_ne_zero_iff_rootOn X t hid cq hQ hz hcol

/-! ## The root key with the colour summands summed -/

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → t.Tuple → ℕ →
    Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The value and the top label of the root key with the colour summands summed** (Section 14.10, 'The value at a
station'): at a key at the position `[]` standing in the closed expression, at a tuple naming labels, the value of its
disc is the station row of the closed expression with the readers at the colour turns replaced, read with mirrors at
the root labelling read down, at the empty front; its top label is the top label of that labelling. -/
theorem plusKeyDiscSumOn_root (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) (hk : k.2.1 = [])
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (cq r₀ t) t.E))
          ((𝐔).labelsToMirrors (dropReads (cq r₀ t) t.E)
            (dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E (plusRootLab ws t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E))) [] rfl k.2.2.2 ∧
      Expr.top ((𝐔).toMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).expr)
          ((𝐔).labelsToMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).expr
            ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).labK ℓ)) =
        Expr.top (dropReads (cq r₀ t) t.E)
          (dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E (plusRootLab ws t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E)) := by
  rw [plusKeyDiscSumOn_eq X hid frZ dfl cq hex, plusKeyDiscZOfOn_val X frZ dfl r₀ t k]
  generalize hex.choose = d, hex.choose_spec = hd
  obtain ⟨u, v, e, ps', W, o, lab⟩ := d
  obtain ⟨-, hd2⟩ := hd
  change DiscAt (𝐓𝐋𝐔).σ e lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o
    (leftLift (𝐓𝐋𝐔).σ W 1) at hd2
  rw [hk] at hd2
  obtain ⟨hu, hv, he, hl, hW, ho, -⟩ := DiscAt.nil_eq hd2
  subst hu hv hW ho
  have he' := eq_of_heq he
  subst he'
  have hl' := eq_of_heq hl
  subst hl'
  have hlab : plusDiscLabKOn X (plusDropDataOn (cq r₀ t) (⟨[], [], t.E, ps', [], 0,
      plusRootLab ws t.hE (hid r₀ t)⟩ : PlusDiscAtDataOn X r₀ t)) ℓ =
      dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E (plusRootLab ws t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E) := by
    unfold plusDiscLabKOn
    rw [ofPlusLab_spec ws t.hE _ _ hz]
    rfl
  refine ⟨?_, ?_⟩
  · change stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (cq r₀ t) t.E))
      ((𝐔).labelsToMirrors (dropReads (cq r₀ t) t.E) (plusDiscLabKOn X (plusDropDataOn (cq r₀ t) (⟨[], [], t.E, ps', [], 0,
        plusRootLab ws t.hE (hid r₀ t)⟩ : PlusDiscAtDataOn X r₀ t)) ℓ)) [] rfl k.2.2.2 = _
    rw [hlab]
  · change Expr.top ((𝐔).toMirrors (frontReadE (dropReads (cq r₀ t) t.E)))
      ((𝐔).labelsToMirrors (frontReadE (dropReads (cq r₀ t) t.E))
        (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 (dropReads (cq r₀ t) t.E)
          (plusDiscLabKOn X (plusDropDataOn (cq r₀ t) (⟨[], [], t.E, ps', [], 0,
            plusRootLab ws t.hE (hid r₀ t)⟩ : PlusDiscAtDataOn X r₀ t)) ℓ) (plusFrontKOn X frZ r₀ t k ℓ))) = _
    rw [hlab]
    unfold RecordDatum.toMirrors RecordDatum.labelsToMirrors
    refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      _ _).trans ?_
    change (1 : 𝐏) * (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ [] [] k.2.2.1) _ = _
    rw [nodeTwist_self, plusAct_one, one_mul]

/-! ## The support of the table at the root -/


set_option maxHeartbeats 4000000 in
/-- **The entry of the table of a closed text at a tuple naming labels, read at the root key** (Lemma 14.36; NR3): at a
key at the position `[]` at the station `(1, c₀)` standing in the closed expression, the colour turns avoiding the
variables and the collapse to the root labelling holding, the entry does not vanish exactly when the top label of the
disc of the key with the colour summands summed is `1` and its value does not vanish. -/
theorem plusLiftedTable_ne_zero_iff_rootKeyOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    (hk : k.2.1 = []) (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock)) (hQ : ∀ p ∈ t.ps, cq r₀ t p = false)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (hcol : (∑ μ' : Expr.Labels 𝐏 (𝐫𝐝) (dropReads (cq r₀ t) t.E),
        (if DropAgrees (𝐜𝐨𝐝𝐞) (𝐡𝐥𝐞) (cq r₀ t) t.E t.ps (List.ofFn ℓ) μ' then
          (𝐭𝐰) (dropReads (cq r₀ t) t.E) μ' else 0)) ≠ 0 ↔
      (𝐭𝐰) (dropReads (cq r₀ t) t.E) (dropLab (G := 𝐏) (readers := 𝐫𝐝) (cq r₀ t) t.E
        (plusRootLab ws t.hE (hid r₀ t) z : Expr.Labels 𝐏 (𝐫𝐝) t.E)) ≠ 0) :
    plusLiftedTable ws t.hE z ≠ 0 ↔
      Expr.top ((𝐔).toMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).expr)
          ((𝐔).labelsToMirrors (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).expr
            ((plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).labK ℓ)) = 1 ∧
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).val ℓ ≠ 0 := by
  rw [plusLiftedTable_ne_zero_iff_rootOn X t (hid r₀ t) (cq r₀ t) hQ hz hcol]
  obtain ⟨hv, ht⟩ := plusKeyDiscSumOn_root X hid frZ dfl cq (words := words) r₀ t k hex hk hz
  rw [hv, ht, hω]
  exact Iff.rfl

end SymPlGH.Paper.Section14Record
