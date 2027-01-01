module

public import SymPlGH.Paper.Section14PlusKeyDiscZ
public import SymPlGH.Paper.Section14PlusKeyDiscZCongOn
public import SymPlGH.Paper.Section14PlusKeyFactsOn

/-!
# The disc of a key with the numbers of its front at the tuples, at a closed text (proof of Lemma 14.36)

As `Section14PlusKeyDiscZ`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:

* `PlusReadsNamedOn`, `plusDecorated_readsLabNZOn`: the numbers of a layer of readers are numbers of runs, and the
  layer is then decorated;
* `plusFrontKOn`, `plusKeyDiscZOfOn`, `plusKeyDiscZOn`, `plusKeyDiscZOn_eq`: the disc of a key with its front numbers at
  the tuples;
* `plusKeyDiscZOfOn_facts`, `plusKeyDiscZOfOn_val`: its facts and its value;
* `plusKeyDiscZOn_facts_of_list`: the facts of the disc of every key of the list of the fold, for any valid disc whose
  listed discs have fronts of old letters (`plusKeyDiscZOn_facts_of_list_partsAt`: for the disc of a node).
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


/-! ## The readers at the numbers of the runs are decorated -/

variable {words : List GroupWordNode}

variable {X} in
/-- **The numbers of a layer of readers are the numbers of runs** (Lemma 14.47, Step 9): at every reader the global
slot of its number at the tuple is, on `Inv`, a free label of a fixed word of the lists of the leaves at a fixed start
or slot. -/
def PlusReadsNamedOn {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s))) :
    Equiv.Perm 𝐕 → (ls : List (Fin (𝐔).letters)) → (t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a)) → Prop
  | _, [], _ => True
  | ρ, a :: w, f =>
      (∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws
          t.hE words).starts ⊕ ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).Slot),
        ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z →
          (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a),
            (𝐓𝐃).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a)
              (Fin.cast ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a).symm (f z 0 a))⟩ =
            (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).freeLabel W s
              dflt z) ∧
      PlusReadsNamedOn t dflt ρ w (fun z k => f z (k + 1))

set_option maxHeartbeats 1000000 in
/-- **A layer of readers at the numbers of runs is decorated** (Lemma 14.55): every reader carries the list `1` and a
number whose global slot is the name of a run. -/
theorem plusDecorated_readsLabNZOn {S : CouponSignature (𝐔).letters} (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s))) :
    ∀ (ρ : Equiv.Perm 𝐕) (ls : List (Fin (𝐔).letters)) (f : t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a)),
      PlusReadsNamedOn t dflt ρ ls f →
      PlusDecorated ws t.hE words dflt ρ (readsOn (S := S) ls)
        (fun z => readsLabN (𝐓𝐋𝐔) S (𝐚𝐜𝐭) ρ ls (f z))
  | _, [], _, _ => fun _ _ => rfl
  | ρ, _ :: w, _, h => ⟨⟨fun _ _ => rfl, h.1⟩, plusDecorated_readsLabNZOn r₀ t dflt ρ w _ h.2, fun _ _ => rfl⟩

/-! ## The disc of a key with its front numbers at the tuples -/

variable (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

/-- **The front numbers of a key at the labels of the text**: those at the tuple naming them. -/
def plusFrontKOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (ℓ : PlusTextLabOn t) :
    ℕ → ∀ a, Fin (𝐫𝐝 a) :=
  ofPlusLab ws t.hE (frZ r₀ t k) (frZ r₀ t k (plusZeroTupleOn X r₀ t)) ℓ

/-- **The disc of a key with its front numbers at the tuples, from the data of the disc at its position**: the
expansion read into the numbers `frZ k z` of its front at the tuple `z`. -/
def plusKeyDiscZOfOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (d : PlusDiscAtDataOn X r₀ t) :
    PlusKeyDiscZOn X r₀ t words where
  lift := k.2.2.1
  station := k.2.2.2
  u := d.u
  v := d.v
  expr := frontReadE d.e
  frontK ℓ := frontOfNums d.v (plusFrontKOn X frZ r₀ t k ℓ)
  frontK_letters _ := frontOfNums_letters _ _
  frontZ z := frontOfNums d.v (frZ r₀ t k z)
  frontZ_letters _ := frontOfNums_letters _ _
  labK ℓ := frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabKOn X d ℓ) (plusFrontKOn X frZ r₀ t k ℓ)
  labZ z := frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (frZ r₀ t k z)
  dflt := dfl r₀ t

/-- **The disc of a key at a closed text with its front numbers at the tuples** (Lemma 14.36, the list of the discs):
the disc of the data at the position of the key when the term of its disc stands in the closed expression there, the
empty disc otherwise. -/
def plusKeyDiscZOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) : PlusKeyDiscZOn X r₀ t words :=
  if h : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k then plusKeyDiscZOfOn X frZ dfl r₀ t k h.choose
  else
    { lift := k.2.2.1
      station := k.2.2.2
      u := []
      v := []
      expr := Expr.id []
      frontK := fun _ => []
      frontK_letters := fun _ => rfl
      frontZ := fun _ => []
      frontZ_letters := fun _ => rfl
      labK := fun _ => (1 : 𝐏)
      labZ := fun _ => (1 : 𝐏)
      dflt := dfl r₀ t }

theorem plusKeyDiscZOn_eq {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (h : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) :
    plusKeyDiscZOn X hid frZ dfl r₀ t k = plusKeyDiscZOfOn X frZ dfl r₀ t k h.choose := by
  simp only [plusKeyDiscZOn, h, ↓reduceDIte]

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of a key with its front numbers at the tuples, from the data at its position** (Lemma
14.36, with Lemma 14.55): as `plusKeyDiscOfOn_facts`, the front numbers at every tuple being the numbers of runs. -/
theorem plusKeyDiscZOfOn_facts (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (d : PlusDiscAtDataOn X r₀ t)
    (hd : d.Valid (hid r₀ t) k) (N : ℕ)
    (hh : PlusHiddenNamed ws t.hE words (dfl r₀ t) (hid r₀ t))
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
  · have hdec := plusDecorated_toMirrors _ d.e d.lab
      (plusDecorated_discAt hd.2 (plusRootLab_decorated (hid r₀ t) hh))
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

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with its front numbers at the tuples**, at the labels of the text: the station
row of the expansion of the term of the disc, read with mirrors, at the labels and at the front numbers named at the
labels of the text. -/
theorem plusKeyDiscZOfOn_val (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (d : PlusDiscAtDataOn X r₀ t)
    (ℓ : PlusTextLabOn t) :
    (plusKeyDiscZOfOn X frZ dfl r₀ t k d (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors d.e)
        ((𝐔).labelsToMirrors d.e (plusDiscLabKOn X d ℓ)) (frontOfNums d.v (plusFrontKOn X frZ r₀ t k ℓ))
        (frontOfNums_letters _ _) k.2.2.2 := by
  have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
    (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v (plusFrontKOn X frZ r₀ t k ℓ)
  change stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (frontReadE d.e))
      ((𝐔).labelsToMirrors (frontReadE d.e)
        (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabKOn X d ℓ) (plusFrontKOn X frZ r₀ t k ℓ)))
      (frontOfNums d.v (plusFrontKOn X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 = _
  rw [plusKeyDisc_labelsToMirrors X (fun _ => plusFrontKOn X frZ r₀ t k ℓ) k d.e]
  exact stationRow_frontReadG (𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X)) k.2.2.1 _ _ _ _ _ hg _ _
    (fun _ _ => rfl) _

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text, with its front numbers at the
tuples** (Lemma 14.36, with Lemmas 13.17, 14.43, 14.50, 14.55): as `plusKeyDiscOn_facts_of_list`, the front numbers of
the key being at every tuple numbers of runs. -/
theorem plusKeyDiscZOn_facts_of_list
    (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hold : ∀ e ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
        (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))),
      ∀ a ∈ e.1.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hnum : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k →
      PlusReadsNamedOn t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k)) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscZOn X (plusRouteHidOn X) frZ dfl r₀ t k (words := words)).Facts N := by
  have holdk := hold k hk
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (plusKinds (concreteCat X) r₀.program) Δ hv _ hfam
  obtain ⟨hreach, hoff⟩ := plusKey_reached_offset X _ hk
  have hdδ := partsDen_at_sub hdΔ hsub
  have hex := plusDiscAtDataOn_exists X r₀ t (δ, p, ω) (plusRouteHidOn X r₀ t)
    (Δ.term (plusKinds (concreteCat X) r₀.program)) hR hsub hws
  refine ⟨hex, ?_⟩
  rw [plusKeyDiscZOn_eq X (plusRouteHidOn X) frZ dfl hex]
  have hd := hex.choose_spec
  refine plusKeyDiscZOfOn_facts X (plusRouteHidOn X) frZ dfl r₀ t (δ, p, ω) _ hd N
    (plusRouteHidOn_named X r₀ t (dfl r₀ t)) hreach
    (plusKey_lift_eq_on X hws (plusRouteHidOn X r₀ t) h hR hdΔ
      (Disc.term_typed (plusKinds (concreteCat X) r₀.program) Δ hv).1 hsub hoff _ hd)
    (plusKey_port_le_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ (hN _ hfam) _ hd) ?_ (hnum _ hd)
  intro tw htw y hy
  obtain ⟨l', a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
  rw [htw, (plusKey_port_front_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ _ hd).2] at ha
  rw [hya]
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l' a
    (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) holdk a ha)

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text, with its front numbers at the
tuples, for the disc of a node** (Lemma 14.36): `plusKeyDiscZOn_facts_of_list` when `Δ` is the disc of a node `i` of
the record with a front of old letters. -/
theorem plusKeyDiscZOn_facts_of_list_partsAt
    (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hf : ∀ a ∈ Δ.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hnum : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k →
      PlusReadsNamedOn t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k)) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscZOn X (plusRouteHidOn X) frZ dfl r₀ t k (words := words)).Facts N :=
  plusKeyDiscZOn_facts_of_list X frZ dfl r₀ t hws h hv
    (fun _ he => (partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hv hf he).1) hdΔ hR hN hk hnum

end SymPlGH.Paper.Section14Record
