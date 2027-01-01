module

public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusKeyDiscZCong

/-!
# The disc of a key with the numbers of its front at the tuples (proof of Lemma 14.36)

The value of a disc is read at the numbers that the runs carry at its front (Section 14.10, 'The value of a disc').
Here the front numbers of a key are given at every tuple (`frZ`); the expression of the key is the expansion of its disc
followed by the readers at these numbers, with the labels of the restriction of the labelling of the root and the
readers at the numbers (`plusKeyDiscZ`). When the numbers are those of runs (`PlusReadsNamed`: their global slots are
names of runs), the readers are decorated (`plusDecorated_readsLabNZ`), and the disc of the key has the facts of
`PlusKeyDiscZ` (`plusKeyDiscZOf_facts`); its value at the labels of the text is the station row of the expansion at the
front numbers named there (`plusKeyDiscZOf_val`).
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
def PlusReadsNamed (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s))) :
    Equiv.Perm 𝐕 → (ls : List (Fin (𝐔).letters)) → (PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a)) → Prop
  | _, [], _ => True
  | ρ, a :: w, f =>
      (∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
          t.hE words).starts ⊕ ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).Slot),
        ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z →
          (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a),
            (𝐓𝐃).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a)
              (Fin.cast ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a).symm (f z 0 a))⟩ =
            (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).freeLabel W s
              dflt z) ∧
      PlusReadsNamed r₀ t dflt ρ w (fun z k => f z (k + 1))

set_option maxHeartbeats 1000000 in
/-- **A layer of readers at the numbers of runs is decorated** (Lemma 14.55): every reader carries the list `1` and a
number whose global slot is the name of a run. -/
theorem plusDecorated_readsLabNZ {S : CouponSignature (𝐔).letters} (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s))) :
    ∀ (ρ : Equiv.Perm 𝐕) (ls : List (Fin (𝐔).letters)) (f : PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a)),
      PlusReadsNamed r₀ t dflt ρ ls f →
      PlusDecorated (runWs X Cp r₀) t.hE words dflt ρ (readsOn (S := S) ls)
        (fun z => readsLabN (𝐓𝐋𝐔) S (𝐚𝐜𝐭) ρ ls (f z))
  | _, [], _, _ => fun _ _ => rfl
  | ρ, _ :: w, f, h => ⟨⟨fun _ _ => rfl, h.1⟩, plusDecorated_readsLabNZ r₀ t dflt ρ w _ h.2, fun _ _ => rfl⟩

/-! ## The disc of a key with its front numbers at the tuples -/

variable (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

/-- **The front numbers of a key at the labels of the text**: those at the tuple naming them. -/
def plusFrontK (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (ℓ : PlusTextLab X r₀ t) :
    ℕ → ∀ a, Fin (𝐫𝐝 a) :=
  ofPlusLab (runWs X Cp r₀) t.hE (frZ r₀ t k) (frZ r₀ t k (plusZeroTuple X r₀ t)) ℓ

/-- **The disc of a key with its front numbers at the tuples, from the data of the disc at its position**: the
expansion read into the numbers `frZ k z` of its front at the tuple `z`. -/
def plusKeyDiscZOf (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d : PlusDiscAtData X r₀ t) :
    PlusKeyDiscZ X r₀ t words where
  lift := k.2.2.1
  station := k.2.2.2
  u := d.u
  v := d.v
  expr := frontReadE d.e
  frontK ℓ := frontOfNums d.v (plusFrontK X frZ r₀ t k ℓ)
  frontK_letters _ := frontOfNums_letters _ _
  frontZ z := frontOfNums d.v (frZ r₀ t k z)
  frontZ_letters _ := frontOfNums_letters _ _
  labK ℓ := frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabK X d ℓ) (plusFrontK X frZ r₀ t k ℓ)
  labZ z := frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (frZ r₀ t k z)
  dflt := dfl r₀ t

/-- **The disc of a key at a closed text with its front numbers at the tuples** (Lemma 14.36, the list of the discs):
the disc of the data at the position of the key when the term of its disc stands in the closed expression there, the
empty disc otherwise. -/
def plusKeyDiscZ (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) : PlusKeyDiscZ X r₀ t words :=
  if h : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k then plusKeyDiscZOf X frZ dfl r₀ t k h.choose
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

theorem plusKeyDiscZ_eq {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (h : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) :
    plusKeyDiscZ X hid frZ dfl r₀ t k = plusKeyDiscZOf X frZ dfl r₀ t k h.choose := by
  simp only [plusKeyDiscZ, h, ↓reduceDIte]

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of a key with its front numbers at the tuples, from the data at its position** (Lemma
14.36, with Lemma 14.55): as `plusKeyDiscOf_facts`, the front numbers at every tuple being the numbers of runs. -/
theorem plusKeyDiscZOf_facts (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d : PlusDiscAtData X r₀ t)
    (hd : d.Valid (hid r₀ t) k) (N : ℕ)
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words (dfl r₀ t) (hid r₀ t))
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2) (hlift : k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hport : d.u.length ≤ N)
    (hlines : ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1)
    (hnum : PlusReadsNamed r₀ t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k)) :
    (plusKeyDiscZOf X frZ dfl r₀ t k d (words := words)).Facts N := by
  refine ⟨hreach, hport, hlines, ?_, ?_, ?_⟩
  · intro z ℓ hz
    refine ⟨?_, ?_⟩
    · change frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (frZ r₀ t k z) =
        frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabK X d ℓ) (plusFrontK X frZ r₀ t k ℓ)
      unfold plusDiscLabK plusFrontK
      rw [ofPlusLab_spec (runWs X Cp r₀) t.hE d.lab _ hz, ofPlusLab_spec (runWs X Cp r₀) t.hE (frZ r₀ t k) _ hz]
    · change frontOfNums d.v (frZ r₀ t k z) = frontOfNums d.v (plusFrontK X frZ r₀ t k ℓ)
      unfold plusFrontK
      rw [ofPlusLab_spec (runWs X Cp r₀) t.hE (frZ r₀ t k) _ hz]
  · have hdec := plusDecorated_toMirrors _ d.e d.lab
      (plusDecorated_discAt hd.2 (plusRootLab_decorated (hid r₀ t) hh))
    have hreads : PlusDecorated (runWs X Cp r₀) t.hE words (dfl r₀ t) k.2.2.1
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
          (lab : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) G),
          (fun z => (⟨G, lab z⟩ : Σ e : Expr (𝐔).withMirrors.signature d.v d.v, Expr.Labels 𝐏 (𝐫𝐝) e)) =
            (fun z => ⟨readsOn d.v, readsLabN (𝐓𝐋𝐔) (𝐔).withMirrors.signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z)⟩) →
          PlusDecorated (runWs X Cp r₀) t.hE words (dfl r₀ t) k.2.2.1 G lab := by
        intro G lab hG
        have hG1 : G = readsOn d.v := by
          have := congrFun hG (plusZeroTuple X r₀ t)
          exact congrArg Sigma.fst this
        subst hG1
        have hlab : lab = fun z => readsLabN (𝐓𝐋𝐔) (𝐔).withMirrors.signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r₀ t k z) := by
          funext z
          have := congrFun hG z
          exact eq_of_heq (Sigma.mk.inj this).2
        rw [hlab]
        exact plusDecorated_readsLabNZ X r₀ t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k) hnum
      exact key _ _ e
    refine ⟨?_, hreads, fun z _ => ?_⟩
    · show PlusDecorated (runWs X Cp r₀) t.hE words (dfl r₀ t) k.2.2.1 ((𝐔).toMirrors d.e)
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
theorem plusKeyDiscZOf_val (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d : PlusDiscAtData X r₀ t)
    (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscZOf X frZ dfl r₀ t k d (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors d.e)
        ((𝐔).labelsToMirrors d.e (plusDiscLabK X d ℓ)) (frontOfNums d.v (plusFrontK X frZ r₀ t k ℓ))
        (frontOfNums_letters _ _) k.2.2.2 := by
  have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
    (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v (plusFrontK X frZ r₀ t k ℓ)
  change stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (frontReadE d.e))
      ((𝐔).labelsToMirrors (frontReadE d.e)
        (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabK X d ℓ) (plusFrontK X frZ r₀ t k ℓ)))
      (frontOfNums d.v (plusFrontK X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 = _
  rw [plusKeyDisc_labelsToMirrors X (fun _ => plusFrontK X frZ r₀ t k ℓ) k d.e]
  exact stationRow_frontReadG (𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X)) k.2.2.1 _ _ _ _ _ hg _ _
    (fun _ _ => rfl) _

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold, with its front numbers at the tuples** (Lemma 14.36,
with Lemmas 13.17, 14.43, 14.50, 14.55): as `plusKeyDisc_facts_of_list`, the front numbers of the key being at every
tuple numbers of runs. -/
theorem plusKeyDiscZ_facts_of_list
    (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hf : ∀ a ∈ Δ.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hnum : ∀ d : PlusDiscAtData X r₀ t, d.Valid (plusRouteHid X r₀ t) k →
      PlusReadsNamed r₀ t (dfl r₀ t) k.2.2.1 d.v (frZ r₀ t k)) :
    (∃ d : PlusDiscAtData X r₀ t, d.Valid (plusRouteHid X r₀ t) k) ∧
      (plusKeyDiscZ X (plusRouteHid X) frZ dfl r₀ t k (words := words)).Facts N := by
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (plusKinds (concreteCat X) r₀.program) Δ hv _ hfam
  obtain ⟨hold, -, -⟩ := partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hv hf hk
  obtain ⟨hreach, hoff⟩ := plusKey_reached_offset X _ hk
  have hdδ := partsDen_at_sub hdΔ hsub
  have hex := plusDiscAtData_exists X r₀ t (δ, p, ω) (plusRouteHid X r₀ t) (Δ.term (plusKinds (concreteCat X) r₀.program))
    hR hsub
  refine ⟨hex, ?_⟩
  rw [plusKeyDiscZ_eq X (plusRouteHid X) frZ dfl hex]
  have hd := hex.choose_spec
  refine plusKeyDiscZOf_facts X (plusRouteHid X) frZ dfl r₀ t (δ, p, ω) _ hd N
    (plusRouteHid_named X r₀ t (dfl r₀ t)) hreach
    (plusKey_lift_eq X (plusRouteHid X r₀ t) h hR hdΔ (Disc.term_typed (plusKinds (concreteCat X) r₀.program) Δ hv).1
      hsub hoff _ hd)
    (plusKey_port_le X (plusRouteHid X r₀ t) h hdδ hvδ (hN _ hfam) _ hd) ?_ (hnum _ hd)
  intro tw htw y hy
  obtain ⟨l', a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
  rw [htw, (plusKey_port_front X (plusRouteHid X r₀ t) h hdδ hvδ _ hd).2] at ha
  rw [hya]
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l' a
    (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) hold a ha)

end SymPlGH.Paper.Section14Record
