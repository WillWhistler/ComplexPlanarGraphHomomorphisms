module

public import SymPlGH.Paper.Section14PlusFoldRootRead

/-!
# Reading the expressions of the keys on the tuples of the text

The positions of the keys are positions in the disc expression. Restriction at a position commutes
with changing the set of tuples. The decoration and the front names below are on the layout of the
original text. No invariance of the changed tuple in the disc layout is required.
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

/-- Restriction to a subexpression commutes with changing the parameter of a labelling. -/
theorem DiscAt.precomp {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H}
    {G : Type} {readers : Fin n → ℕ} {Z Z' : Type}
    {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r r' : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step}
    {W : List (Fin n)} {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') (f : Z' → Z) :
    DiscAt σ e' (fun z => lab' (f z)) r e (fun z => lab (f z)) p W o r' := by
  induction h with
  | here r => exact .here r
  | compL _ ih => exact .compL ih
  | compR _ ih => exact .compR ih
  | tensL _ ih => exact .tensL ih
  | tensR _ ih => exact .tensR ih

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
variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable {r : Record} {t : PlusClosedText X Cp r}

local notation "𝐰" => runWs X Cp r
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words

set_option maxHeartbeats 1600000 in
/-- Decoration only depends on the labels at points of the invariant. -/
theorem plusDecorated_of_invEq {S : CouponSignature (𝐔).letters} :
    ∀ (l : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr S u v)
      (lab lab' : t.toOn.Tuple → Expr.Labels 𝐏 (𝐫𝐝) e),
      PlusDecorated 𝐰 t.hE words (dfl r t.toOn) l e lab →
      (∀ z, 𝐈 z → lab z = lab' z) →
      PlusDecorated 𝐰 t.hE words (dfl r t.toOn) l e lab'
  | _, _, _, .coupon _, _, _, h, he => by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, fun z hz => by rw [← he z hz]; exact hp z hz⟩
  | _, _, _, .id _, _, _, h, he => fun z hz => (he z hz).symm.trans (h z hz)
  | _, _, _, .read _, _, _, h, he => by
      obtain ⟨h, W, s, hs⟩ := h
      exact ⟨fun z hz => by rw [← he z hz]; exact h z hz, W, s, fun z hz => by rw [← he z hz]; exact hs z hz⟩
  | l, _, _, .comp f g, lab, lab', h, he =>
      ⟨plusDecorated_of_invEq l f (fun z => (lab z).2.1) (fun z => (lab' z).2.1) h.1
        (fun z hz => by rw [he z hz]),
       plusDecorated_of_invEq l g (fun z => (lab z).2.2) (fun z => (lab' z).2.2) h.2.1
        (fun z hz => by rw [he z hz]),
       fun z hz => by rw [← he z hz]; exact h.2.2 z hz⟩
  | l, _, _, .tensor f g, lab, lab', h, he =>
      ⟨plusDecorated_of_invEq _ f (fun z => (lab z).2.1) (fun z => (lab' z).2.1) h.1
        (fun z hz => by rw [he z hz]),
       plusDecorated_of_invEq l g (fun z => (lab z).2.2) (fun z => (lab' z).2.2) h.2.1
        (fun z hz => by rw [he z hz]),
       fun z hz => by rw [← he z hz]; exact h.2.2 z hz⟩

/-- Read an expression, its labels and its front numbers on the original text. -/
def plusKeyOnT (ρ : PlusRootRead X r t) (K : PlusKeyDiscZOn X r ρ.tD words) :
    PlusKeyDiscZOn X r t.toOn words where
  lift := K.lift
  station := K.station
  u := K.u
  v := K.v
  expr := K.expr
  frontK ℓ := K.frontK (ρ.relabel ℓ)
  frontK_letters ℓ := K.frontK_letters (ρ.relabel ℓ)
  frontZ z := K.frontK (ρ.relabel (plusCodes 𝐰 t.hE z))
  frontZ_letters z := K.frontK_letters (ρ.relabel (plusCodes 𝐰 t.hE z))
  labK ℓ := K.labK (ρ.relabel ℓ)
  labZ z := K.labK (ρ.relabel (plusCodes 𝐰 t.hE z))
  dflt := dfl r t.toOn

/-- The actual disc with colour readers summed, read on the original text. -/
abbrev plusKeySumOnT (ρ : PlusRootRead X r t) (k : PlusDiscKey X) : PlusKeyDiscZOn X r t.toOn words :=
  plusKeyOnT X dfl ρ (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r ρ.tD k)

theorem plusKeySumOnT_val (ρ : PlusRootRead X r t) (k : PlusDiscKey X) (ℓ : PlusTextLabOn t.toOn) :
    (plusKeySumOnT X frZ dfl ρ k).val ℓ = plusRootValOn X frZ dfl r ρ.tD k (ρ.relabel ℓ) :=
  rfl

theorem plusKeySumOnT_top (ρ : PlusRootRead X r t) (k : PlusDiscKey X) (ℓ : PlusTextLabOn t.toOn) :
    let K := plusKeySumOnT X frZ dfl ρ k
    Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ)) =
      plusRootTopOn X frZ dfl r ρ.tD k (ρ.relabel ℓ) :=
  rfl


set_option maxHeartbeats 2600000 in
/-- At a disc whose labels and front numbers are named on the original layout, the facts are
also on that layout. The label link is used only where the tuple belongs to the invariant. -/
theorem plusKeyOnT_facts (ρ : PlusRootRead X r t) (k : PlusDiscKey X) (d : PlusDiscAtDataOn X r ρ.tD)
    (N : ℕ)
    (hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ))
    (hdec : PlusDecorated 𝐰 t.hE words (dfl r t.toOn) k.2.2.1 d.e (fun z => d.lab (ρ.B.tuple z)))
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2)
    (hport : d.u.length ≤ N)
    (hlines : ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1)
    (hnum : PlusReadsNamedOn t.toOn (dfl r t.toOn) k.2.2.1 d.v (fun z => frZ r ρ.tD k (ρ.B.tuple z))) :
    (plusKeyOnT X dfl ρ (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d)).Facts N := by
  have hcodes : ∀ z, 𝐈 z → plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel (plusCodes 𝐰 t.hE z)) :=
    fun z hz => hrel z _ hz ((plusLab_eq_some_iff 𝐰 t.hE z _).mpr (plusCodes_names hz))
  refine ⟨hreach, hport, hlines, ?_, ?_, ?_⟩
  · intro z ℓ hz
    have hc : plusCodes 𝐰 t.toOn.hE z = ℓ := by unfold plusCodes; rw [hz]; rfl
    exact ⟨congrArg (fun y => (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d).labK (ρ.relabel y)) hc,
      congrArg (fun y => (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d).frontK (ρ.relabel y)) hc⟩
  · apply plusDecorated_toMirrors
    refine plusDecorated_of_invEq X dfl (t := t) k.2.2.1 (frontReadE d.e)
      (fun z => frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (d.lab (ρ.B.tuple z)) (frZ r ρ.tD k (ρ.B.tuple z)))
      _ ⟨hdec, plusDecorated_readsLabNZOn X r t.toOn (dfl r t.toOn) k.2.2.1 d.v _ hnum, fun _ _ => rfl⟩ ?_
    intro z hz
    change _ = frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e
      (plusDiscLabKOn X d (ρ.relabel (plusCodes 𝐰 t.hE z)))
      (plusFrontKOn X frZ r ρ.tD k (ρ.relabel (plusCodes 𝐰 t.hE z)))
    unfold plusDiscLabKOn plusFrontKOn
    rw [ofPlusLab_spec 𝐰 ρ.tD.hE d.lab _ (hcodes z hz),
      ofPlusLab_spec 𝐰 ρ.tD.hE (frZ r ρ.tD k) _ (hcodes z hz)]
  · intro z _
    let ℓ := ρ.relabel (plusCodes 𝐰 t.hE z)
    let f := plusFrontKOn X frZ r ρ.tD k ℓ
    have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
      (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
      (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v f
    change SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ d.u k.2.2.1) k.2.2.1
        ((𝐔).toMirrors (frontReadE d.e)) ((𝐔).labelsToMirrors (frontReadE d.e)
          (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabKOn X d ℓ) f)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v f) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1))
    rw [plusKeyDisc_labelsToMirrors X (fun _ => f) k d.e]
    exact frontRead_selectedInG (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ k.2.2.1 _ _ _ _ _ hg _
      (fun _ _ => rfl)


set_option maxHeartbeats 2600000 in
/-- The facts of the colour-summed key on the original text follow from decoration of the
whole expression and names for the front on that layout. -/
theorem plusKeySumOnT_facts (ρ : PlusRootRead X r t) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k)
    (N : ℕ)
    (hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ))
    (hdec : PlusDecorated 𝐰 t.hE words (dfl r t.toOn) 1 ρ.tD.E
      (fun z => plusRootLab 𝐰 ρ.tD.hE (plusHidOn X r ρ.tD) (ρ.B.tuple z)))
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2)
    (hlift : ∀ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k →
      k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hport : ∀ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k → d.u.length ≤ N)
    (hlines : ∀ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k →
      ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1)
    (hnum : ∀ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k →
      PlusReadsNamedOn t.toOn (dfl r t.toOn) k.2.2.1 d.v (fun z => frZ r ρ.tD k (ρ.B.tuple z))) :
    (plusKeySumOnT X frZ dfl ρ k).Facts N := by
  unfold plusKeySumOnT
  rw [plusKeyDiscSumOn_eq X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex]
  have hd := hex.choose_spec
  refine plusKeyOnT_facts X frZ dfl ρ k _ N hrel ?_ hreach (hport hex.choose hd)
    (hlines hex.choose hd) (hnum hex.choose hd)
  have hres := plusDecorated_discAt (hd.2.precomp ρ.B.tuple) hdec
  rw [hlift _ hd]
  exact plusDecorated_dropReads (fun i => plusColourCoordsOn X r ρ.tD (i + hex.choose.o))
    _ hex.choose.e (fun z => hex.choose.lab (ρ.B.tuple z)) hres


end SymPlGH.Paper.Section14Record
