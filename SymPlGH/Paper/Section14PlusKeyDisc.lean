module

public import SymPlGH.Paper.Section14PlusKeyDiscWrap
public import SymPlGH.Paper.Section14PlusDirectionsPlusCong
public import SymPlGH.Paper.Section14PlusLabTuple
public import SymPlGH.Paper.Section14DiscRoot

/-!
# The disc of a key at a closed text (proof of Lemma 14.36)

A key of the list of the discs of `D⁺` is a disc `δ` of the family, its position `p` and a station `(ρ, c)`. At a closed
text of a record, the term of `δ` expands to an expression `e'` that stands in the closed expression `E` at `p`
(Lemma 14.43, `DiscAt`), with the restriction of the labelling of the root at a tuple (`plusRootLab`, at names `hid` of
the runs at the hidden readers). We read `e'` into the numbers of its front, fixed for the key (`fr`): the expression of
the key is `e'` followed by a layer of readers at these numbers (`frontReadE`). Its labels at a tuple are those of the
restriction and the readers at the numbers (`frontReadLab`); at the labels of the text they are those of the tuple naming
them (`ofPlusLab`, the labels named by a tuple determine the tuple). This is `plusKeyDisc`.

The facts of the disc of a key (`plusKeyDisc_facts`): the names agree by construction; the labelling of the restriction
is decorated at the right lift of the disc (Lemma 14.55, `plusRootLab_decorated`, `plusDecorated_discAt`), and the
readers at fixed numbers are decorated by fixed slots; the image of the expression is in the selected part of the front
(`frontRead_selectedInG`). The value of the key at the labels of the text is the station row of `e'` at the numbers of the
front (`plusKeyDisc_val`).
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

/-! ## The keys and the discs at their positions -/

/-- **A key of the list of the discs of `D⁺`**: a disc of the family, its position, and a station (a right lift and a
block). -/
abbrev PlusDiscKey : Type :=
  Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) × List Step × (Equiv.Perm 𝐕 × Fin (𝐌).blocks)

set_option maxHeartbeats 4000000 in
/-- The term of the disc of a key, flattened over the program of the expansion of a record. -/
abbrev plusKeyFlat (r₀ : Record) (k : PlusDiscKey X) : CExpr (𝐔).signature :=
  flatten (concreteCat X) r₀.program (k.1.term (plusKinds (concreteCat X) r₀.program))

set_option maxHeartbeats 4000000 in
/-- **A disc standing in the closed expression of a text**: the expansion `e : u → v` of its term, its coordinates, the
exterior word `W` and the coordinate `o` of its position, and the restriction `lab` of the labelling of the root. -/
structure PlusDiscAtData (r₀ : Record) (t : PlusClosedText X Cp r₀) where
  u : List (Fin (𝐔).letters)
  v : List (Fin (𝐔).letters)
  e : Expr (𝐔).signature u v
  ps : List ℕ
  W : List (Fin (𝐔).letters)
  o : ℕ
  lab : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) e

variable {X} in
/-- **The data of a disc at the position of a key**: the term of the disc expands to `e`, and `e` with the labelling
`lab` stands in the closed expression at the position of the key with the restriction of the labelling of the root at
the names `hid` (Lemma 14.43). -/
def PlusDiscAtData.Valid {r₀ : Record} {t : PlusClosedText X Cp r₀} (d : PlusDiscAtData X r₀ t)
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (k : PlusDiscKey X) : Prop :=
  CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) (plusKeyFlat X r₀ k) =
      some (⟨d.u, d.v, d.e⟩, d.ps) ∧
    DiscAt (𝐓𝐋𝐔).σ d.e d.lab 1 t.E (plusRootLab (runWs X Cp r₀) t.hE hid) k.2.1 d.W d.o (leftLift (𝐓𝐋𝐔).σ d.W 1)

/-! ## The disc of a key -/

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (fr : PlusDiscKey X → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

/-- The tuple of zeros. -/
def plusZeroTuple (r₀ : Record) (t : PlusClosedText X Cp r₀) : PlusTextTuple X r₀ t :=
  fun _ => ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩

/-- **The labels of a disc at the labels of the text**: those at the tuple naming them. -/
def plusDiscLabK {r₀ : Record} {t : PlusClosedText X Cp r₀} (d : PlusDiscAtData X r₀ t) (ℓ : PlusTextLab X r₀ t) :
    Expr.Labels 𝐏 (𝐫𝐝) d.e :=
  ofPlusLab (runWs X Cp r₀) t.hE d.lab (d.lab (plusZeroTuple X r₀ t)) ℓ

/-- **The disc of a key from the data of the disc at its position**: the expansion read into the numbers `fr k` of its
front, at the lift and the block of the station. -/
def plusKeyDiscOf (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d : PlusDiscAtData X r₀ t) :
    PlusKeyDisc X r₀ t words where
  lift := k.2.2.1
  station := k.2.2.2
  u := d.u
  v := d.v
  expr := frontReadE d.e
  front := frontOfNums d.v (fr k)
  front_letters := frontOfNums_letters _ _
  labK ℓ := frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabK X d ℓ) (fr k)
  labZ z := frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (fr k)
  dflt := dfl r₀ t

/-- **The disc of a key at a closed text** (Lemma 14.36, the list of the discs): the disc of the data at the position
of the key when the term of its disc stands in the closed expression there, the empty disc otherwise. -/
def plusKeyDisc (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) : PlusKeyDisc X r₀ t words :=
  if h : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k then plusKeyDiscOf X fr dfl r₀ t k h.choose
  else
    { lift := k.2.2.1
      station := k.2.2.2
      u := []
      v := []
      expr := Expr.id []
      front := []
      front_letters := rfl
      labK := fun _ => (1 : 𝐏)
      labZ := fun _ => (1 : 𝐏)
      dflt := dfl r₀ t }

theorem plusKeyDisc_eq {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (h : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) :
    plusKeyDisc X hid fr dfl r₀ t k = plusKeyDiscOf X fr dfl r₀ t k h.choose := by
  simp only [plusKeyDisc, h, ↓reduceDIte]

/-! ## The readers at fixed numbers are decorated -/

set_option maxHeartbeats 1000000 in
/-- **A layer of readers at fixed numbers is decorated** (Lemma 14.55): every reader carries the list `1` and the
global slot of its number, a fixed slot. -/
theorem plusDecorated_readsLabN {S : CouponSignature (𝐔).letters} (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s))) :
    ∀ (ρ : Equiv.Perm 𝐕) (ls : List (Fin (𝐔).letters)) (f : ℕ → ∀ a, Fin (𝐫𝐝 a)),
      PlusDecorated (runWs X Cp r₀) t.hE words dflt ρ (readsOn (S := S) ls)
        (fun _ => readsLabN (𝐓𝐋𝐔) S (𝐚𝐜𝐭) ρ ls f)
  | _, [], _ => fun _ _ => rfl
  | ρ, a :: w, f => by
      refine ⟨⟨fun _ _ => rfl, 1, Sum.inr (((𝐓𝐃).sortFrameSlotEquiv (le_refl _) Finset.univ).symm
        ⟨⟨(𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a),
          (𝐓𝐃).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a)
            (Fin.cast ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] (leftLift (𝐓𝐋𝐔).σ w ρ)) a).symm (f 0 a))⟩,
          Finset.mem_univ _⟩), fun z _ => ?_⟩, plusDecorated_readsLabN r₀ t dflt ρ w _, fun _ _ => rfl⟩
      unfold TwistLayout.freeLabel
      rw [map_one, Sum.elim_inr, Equiv.Perm.coe_one, id, id, RecordDatum.sortFrame_label,
        RecordDatum.sortFrameSlot_symm]
      rfl

/-! ## The facts of the disc of a key -/

set_option maxHeartbeats 4000000 in
/-- The labels of the disc of a key read with mirrors are those of the expansion read with mirrors, followed by the
readers at the numbers read with mirrors. -/
theorem plusKeyDisc_labelsToMirrors (k : PlusDiscKey X) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) e) :
    (𝐔).labelsToMirrors (frontReadE e) (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 e μ (fr k)) =
      frontReadLabG (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ)
        (Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (readsOn v))
        (Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
          (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 v (fr k))) := by
  refine Prod.ext ?_ rfl
  have h1 := Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (readsOn v) (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 v (fr k))
  have h2 := Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx e μ
  exact (congrArg₂ (fun a b => a * (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ v v k.2.2.1) b) h1 h2).symm

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of a key from the data at its position** (Lemma 14.36, with Lemma 14.55): when the station is
reached at its lift, the lift is the right lift of the disc, the port of the expansion has at most `N` letters and its
front letters are lines at the lift, and the names `hid` of the runs at the hidden readers are names of runs. -/
theorem plusKeyDiscOf_facts (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d : PlusDiscAtData X r₀ t)
    (hd : d.Valid (hid r₀ t) k) (N : ℕ)
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words (dfl r₀ t) (hid r₀ t))
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2) (hlift : k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hport : d.u.length ≤ N)
    (hlines : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (fr k)) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1),
      (𝐌).isLine y.1) :
    (plusKeyDiscOf X fr dfl r₀ t k d (words := words)).Facts N := by
  have hsig := mapSig_readsLabN_sigma (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    k.2.2.1 d.v (fr k)
  have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
    (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v (fr k)
  have hlab := plusKeyDisc_labelsToMirrors X fr k d.e
  refine ⟨hreach, hport, hlines, ?_, ?_, ?_⟩
  · intro z ℓ hz
    change frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (fr k) =
      frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabK X d ℓ) (fr k)
    unfold plusDiscLabK
    rw [ofPlusLab_spec (runWs X Cp r₀) t.hE d.lab _ hz]
  · have hdec := plusDecorated_toMirrors _ d.e d.lab
      (plusDecorated_discAt hd.2 (plusRootLab_decorated (hid r₀ t) hh))
    have hreads : PlusDecorated (runWs X Cp r₀) t.hE words (dfl r₀ t) k.2.2.1
        (Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (readsOn d.v))
        (fun _ => Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
          (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 d.v (fr k))) := by
      have e := congrArg (fun x : Σ e : Expr (𝐔).withMirrors.signature d.v d.v, Expr.Labels 𝐏 (𝐫𝐝) e =>
        PlusDecorated (runWs X Cp r₀) t.hE words (dfl r₀ t) k.2.2.1 x.1 (fun _ => x.2)) hsig
      exact (cast e.symm) (plusDecorated_readsLabN X r₀ t (dfl r₀ t) k.2.2.1 d.v (fr k))
    refine ⟨?_, hreads, fun z _ => ?_⟩
    · show PlusDecorated (runWs X Cp r₀) t.hE words (dfl r₀ t) k.2.2.1 ((𝐔).toMirrors d.e)
        (fun z => (𝐔).labelsToMirrors d.e (d.lab z))
      rw [hlift]
      exact hdec
    · have := congrArg Prod.fst (hlab (d.lab z))
      exact this
  · intro z _
    change SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ d.u k.2.2.1) k.2.2.1
        ((𝐔).toMirrors (frontReadE d.e)) ((𝐔).labelsToMirrors (frontReadE d.e)
          (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab z) (fr k))) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (fr k)) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1))
    rw [hlab]
    exact frontRead_selectedInG (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ k.2.2.1 _ _ _ _ _ hg _
      (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key from the data at its position** at the labels of the text: the station row of the
expansion of the term of the disc, read with mirrors, at the labels named at the labels of the text and at the numbers
of the front. -/
theorem plusKeyDiscOf_val (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (d : PlusDiscAtData X r₀ t)
    (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscOf X fr dfl r₀ t k d (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors d.e)
        ((𝐔).labelsToMirrors d.e (plusDiscLabK X d ℓ)) (frontOfNums d.v (fr k)) (frontOfNums_letters _ _) k.2.2.2 := by
  have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
    (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v (fr k)
  change stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (frontReadE d.e))
      ((𝐔).labelsToMirrors (frontReadE d.e) (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabK X d ℓ) (fr k)))
      (frontOfNums d.v (fr k)) (frontOfNums_letters _ _) k.2.2.2 = _
  rw [plusKeyDisc_labelsToMirrors X fr k d.e]
  exact stationRow_frontReadG (𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X)) k.2.2.1 _ _ _ _ _ hg _ _
    (fun _ _ => rfl) _

set_option maxHeartbeats 4000000 in
/-- **A disc of the family of the root stands in the closed expression at its position** (Lemma 14.43): when a term of
the root expands over the program of the record to the closed expression of the text, and the term of the disc of the
key is its part at the position of the key, the key has the data of a disc at its position. -/
theorem plusDiscAtData_exists (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
    (tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program tR) = some (⟨[], [], t.E⟩, t.ps))
    (hsub : tR.sub k.2.1 = some (k.1.term (plusKinds (concreteCat X) r₀.program))) :
    ∃ d : PlusDiscAtData X r₀ t, d.Valid hidt k := by
  obtain ⟨u, v, e, ps', W, o, lab, h1, h2⟩ := exists_discAt (concreteCat X) r₀.program (𝐓𝐋𝐔).σ k.2.1 tR _ hsub 1
    t.E t.ps (plusRootLab (runWs X Cp r₀) t.hE hidt) hR
  exact ⟨⟨u, v, e, ps', W, o, lab⟩, h1, h2⟩

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of a key at a closed text** (Lemma 14.36, with Lemma 14.55): when the key has the data of
a disc at its position, its station is reached, its lift is the right lift of the disc and the port and the front of the
expansion are bounded by `N` and made of lines, and the names `hid` of the runs are names of runs. -/
theorem plusKeyDisc_facts (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) (N : ℕ)
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words (dfl r₀ t) (hid r₀ t))
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2)
    (hlift : ∀ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hport : ∀ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k → d.u.length ≤ N)
    (hlines : ∀ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (fr k)) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1) :
    (plusKeyDisc X hid fr dfl r₀ t k (words := words)).Facts N := by
  rw [plusKeyDisc_eq X hid fr dfl hex]
  exact plusKeyDiscOf_facts X hid fr dfl r₀ t k _ hex.choose_spec N hh hreach (hlift _ hex.choose_spec)
    (hport _ hex.choose_spec) (hlines _ hex.choose_spec)

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key at a closed text** at the labels of the text, when the key has the data of a disc
at its position: the station row of the expansion of the term of its disc at the labels named at the labels of the text
and at the numbers of the front. -/
theorem plusKeyDisc_val (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDisc X hid fr dfl r₀ t k (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors hex.choose.e)
        ((𝐔).labelsToMirrors hex.choose.e (plusDiscLabK X hex.choose ℓ)) (frontOfNums hex.choose.v (fr k))
        (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDisc_eq X hid fr dfl hex]
  exact plusKeyDiscOf_val X fr dfl r₀ t k _ ℓ

end SymPlGH.Paper.Section14Record
