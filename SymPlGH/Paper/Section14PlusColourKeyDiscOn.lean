module

public import SymPlGH.Paper.Section14PlusColourKey
public import SymPlGH.Paper.Section14PlusKeyDiscZOn

/-!
# The discs of the keys with the colour summands summed, at a closed text (proof of Lemma 14.36)

As `Section14PlusColourKeyDisc`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:

* `plusDropDataOn`: the data of a disc with the readers at the colour turns replaced by identities;
* `plusKeyDiscZOfOn_facts_dec`: the facts of the disc of a key from data whose labelling is decorated;
* `plusKeyDiscSumOn`, `plusKeyDiscSumOn_eq`, `plusKeyDiscSumOn_facts`: the disc of a key with the colour summands summed
  and its facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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


/-! ## The data of a disc with the colour readers replaced -/

variable {words : List GroupWordNode}

variable {X} in
/-- **The data of a disc with the readers at the colour turns replaced by identities**: the coordinates `cq` of the
closed expression, shifted by the coordinate of the disc. -/
def plusDropDataOn {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} (cq : ℕ → Bool) (d : PlusDiscAtDataOn X r₀ t) :
    PlusDiscAtDataOn X r₀ t where
  u := d.u
  v := d.v
  e := dropReads (fun i => cq (i + d.o)) d.e
  ps := d.ps
  W := d.W
  o := d.o
  lab z := dropLab (fun i => cq (i + d.o)) d.e (d.lab z)

variable (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of a key from data whose labelling is decorated at the right lift of the disc** (Lemma
14.36, with Lemma 14.55): as `plusKeyDiscZOfOn_facts`, with the decoration given. -/
theorem plusKeyDiscZOfOn_facts_dec (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (d : PlusDiscAtDataOn X r₀ t)
    (N : ℕ)
    (hdecd : PlusDecorated ws t.hE words (dfl r₀ t) (leftLift (𝐓𝐋𝐔).σ d.W 1) d.e d.lab)
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2) (hlift : k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hport : d.u.length ≤ N)
    (hlines : ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1)
    (hnum : PlusReadsNamedOn t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k)) :
    (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).Facts N := by
  refine ⟨hreach, hport, hlines, ?_, ?_, ?_⟩
  · intro z ℓ hz
    refine ⟨?_, ?_⟩
    · change frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (frZ r₀ t k z) =
        frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabKOn X d ℓ) (plusFrontKOn X frZ r₀ t k ℓ)
      unfold plusDiscLabKOn plusFrontKOn
      rw [ofPlusLab_spec ws t.hE d.lab _ hz, ofPlusLab_spec ws t.hE (frZ r₀ t k) _ hz]
    · change frontOfNums d.v (frZ r₀ t k z) = frontOfNums d.v (plusFrontKOn X frZ r₀ t k ℓ)
      unfold plusFrontKOn
      rw [ofPlusLab_spec ws t.hE (frZ r₀ t k) _ hz]
  · have hdec := plusDecorated_toMirrors _ d.e d.lab hdecd
    have hreads : PlusDecorated ws t.hE words (dfl r₀ t) k.2.2.1
        (Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (readsOn d.v))
        (fun z => Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
          (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z))) := by
      have e : (fun z => (⟨Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (readsOn d.v),
          Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
            (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z))⟩ :
            Σ e : Expr (𝐔).withMirrors.signature d.v d.v, Expr.Labels 𝐏 (𝐫𝐝) e)) =
          fun z => ⟨readsOn d.v, readsLabN (𝐓𝐋𝐔) (𝐔).withMirrors.signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z)⟩ :=
        funext fun z => mapSig_readsLabN_sigma (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (𝐔).embedIdx (𝐔).input_embedIdx
          (𝐔).output_embedIdx k.2.2.1 d.v (frZ r₀ t k z)
      have key : ∀ (G : Expr (𝐔).withMirrors.signature d.v d.v)
          (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) G),
          (fun z => (⟨G, lab z⟩ : Σ e : Expr (𝐔).withMirrors.signature d.v d.v, Expr.Labels 𝐏 (𝐫𝐝) e)) =
            (fun z => ⟨readsOn d.v, readsLabN (𝐓𝐋𝐔) (𝐔).withMirrors.signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z)⟩) →
          PlusDecorated ws t.hE words (dfl r₀ t) k.2.2.1 G lab := by
        intro G lab hG
        have hG1 : G = readsOn d.v := by
          have := congrFun hG (plusZeroTupleOn X r₀ t)
          exact congrArg Sigma.fst this
        subst hG1
        have hlab : lab = fun z => readsLabN (𝐓𝐋𝐔) (𝐔).withMirrors.signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z) := by
          funext z
          have := congrFun hG z
          exact eq_of_heq (Sigma.mk.inj this).2
        rw [hlab]
        exact plusDecorated_readsLabNZOn X r₀ t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k) hnum
      exact key _ _ e
    refine ⟨?_, hreads, fun z _ => ?_⟩
    · show PlusDecorated ws t.hE words (dfl r₀ t) k.2.2.1 ((𝐔).toMirrors d.e)
        (fun z => (𝐔).labelsToMirrors d.e (d.lab z))
      rw [hlift]
      exact hdec
    · exact congrArg Prod.fst (plusKeyDisc_labelsToMirrors X (fun _ => frZ r₀ t k z) k d.e (d.lab z))
  · intro z _
    have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
      (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
      (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v (frZ r₀ t k z)
    change SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ d.u k.2.2.1) k.2.2.1
        ((𝐔).toMirrors (frontReadE d.e)) ((𝐔).labelsToMirrors (frontReadE d.e)
          (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (frZ r₀ t k z))) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (frZ r₀ t k z)) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1))
    rw [plusKeyDisc_labelsToMirrors X (fun _ => frZ r₀ t k z) k d.e]
    exact frontRead_selectedInG (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ k.2.2.1 _ _ _ _ _ hg _
      (fun _ _ => rfl)

variable (cq : (r₀ : Record) → {ws : WordProgram} →
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} → ClosedTextOn X ws c → ℕ → Bool)

/-- **The disc of a key with the colour summands summed** (Lemma 14.36, the list of the discs; Section 14.10): the disc
of the key at the data of its disc with the readers at the colour turns replaced by identities, the empty disc
without data. -/
def plusKeyDiscSumOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) : PlusKeyDiscZOn X r₀ t words :=
  if h : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k then
    plusKeyDiscZOfOn X frZ dfl r₀ t k (plusDropDataOn (cq r₀ t) h.choose)
  else plusKeyDiscZOn X hid frZ dfl r₀ t k

theorem plusKeyDiscSumOn_eq {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (h : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) :
    plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words) =
      plusKeyDiscZOfOn X frZ dfl r₀ t k (plusDropDataOn (cq r₀ t) h.choose) := by
  simp only [plusKeyDiscSumOn, h, ↓reduceDIte]

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of a key with the colour summands summed** (Lemma 14.36, with Lemma 14.55), under the
hypotheses of `plusKeyDiscZOfOn_facts` at the data of the disc. -/
theorem plusKeyDiscSumOn_facts (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) (N : ℕ)
    (hh : PlusHiddenNamed ws t.hE words (dfl r₀ t) (hid r₀ t))
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2)
    (hlift : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hport : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k → d.u.length ≤ N)
    (hlines : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k → ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1)
    (hnum : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k →
      PlusReadsNamedOn t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k)) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).Facts N := by
  rw [plusKeyDiscSumOn_eq X hid frZ dfl cq hex]
  have hd := hex.choose_spec
  have hdec := plusDecorated_dropReads (fun i => cq r₀ t (i + hex.choose.o)) _ hex.choose.e hex.choose.lab
    (plusDecorated_discAt hd.2 (plusRootLab_decorated (hid r₀ t) hh))
  exact plusKeyDiscZOfOn_facts_dec X frZ dfl r₀ t k (plusDropDataOn (cq r₀ t) hex.choose) N hdec hreach
    (hlift hex.choose hd) (hport hex.choose hd) (hlines hex.choose hd) (hnum hex.choose hd)


end SymPlGH.Paper.Section14Record
