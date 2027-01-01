module

public import SymPlGH.Paper.Section14PlusKeyOnT
public import SymPlGH.Paper.Section14PlusKeyComm
public import SymPlGH.Paper.Section14PlusKeyGraphComm
public import SymPlGH.Paper.Section14PlusKeyGraphRestrict

/-!
# From the labels of the expression to the block identity for a key

Restrict the operation laws to the position of the key, erase the colour readers
and read the front. On the original invariant the resulting labels are precisely
those named by the original text.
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
open SymPlGH.Paper.StepsRing

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Generic

variable {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth}

set_option maxHeartbeats 1600000 in
/-- Replacing any of the readers by identities preserves the operation laws. -/
theorem plusDecOp_dropReads {S : CouponSignature (plusRD X R ex).letters} :
    ∀ (P : ℕ → Bool) (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
      (e : Expr S u v) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
      PlusDecOp ws hE words op r e lab →
        PlusDecOp ws hE words op r (dropReads P e) (fun z => dropLab P e (lab z))
  | _, _, _, _, .coupon _, _, h => h
  | _, _, _, _, .id _, _, h => h
  | P, r, _, _, .read a, lab, h => by
      change PlusDecOp ws hE words op r (readOrId (S := S) (P 1) a) (fun z => readOrIdLab (P 1) a (lab z))
      generalize P 1 = b
      cases b with
      | true => exact fun z hz => h.1 z hz
      | false => exact h
  | P, r, _, _, .comp f g, lab, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨plusDecOp_dropReads _ r f _ hf, plusDecOp_dropReads _ r g _ hg, fun z hz => ?_⟩
      change (lab z).1 = Expr.top (dropReads _ g) (dropLab _ g (lab z).2.2) *
        plusAct X R ex _ (Expr.top (dropReads _ f) (dropLab _ f (lab z).2.1))
      rw [top_dropLab, top_dropLab]
      exact htop z hz
  | P, r, _, _, .tensor f g, lab, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨plusDecOp_dropReads _ _ f _ hf, plusDecOp_dropReads _ r g _ hg, fun z hz => ?_⟩
      change (lab z).1 = Expr.top (dropReads _ f) (dropLab _ f (lab z).2.1) *
        plusAct X R ex _ (Expr.top (dropReads _ g) (dropLab _ g (lab z).2.2))
      rw [top_dropLab, top_dropLab]
      exact htop z hz

end Generic

private theorem comm3_congr_on {A B : Type} {rel : Option B → Option B → Option B → Option B → Prop}
    {G G' : A → List B} {comb : A → A → A → A} {Z : A → Prop}
    (h : Comm3 rel G comb Z) (hc : ∀ a b c, Z a → Z b → Z c → Z (comb a b c))
    (he : ∀ z, Z z → G z = G' z) : Comm3 rel G' comb Z := by
  intro a b c ha hb hc' j
  rw [← he _ (hc a b c ha hb hc'), ← he a ha, ← he b hb, ← he c hc']
  exact h a b c ha hb hc' j

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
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

variable {r : Record} {t : PlusClosedText X Cp r} {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}

local notation "𝐰" => runWs X Cp r
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words
local notation "𝐃𝐞𝐜" => PlusDecOp 𝐰 t.hE words φ

set_option maxHeartbeats 2800000 in
/-- The block identity for a disc with its layer of front readers. -/
theorem plusKeyOnT_comm_of_pull (ρ : PlusRootRead X r t) (k : PlusDiscKey X)
    (d : PlusDiscAtDataOn X r ρ.tD)
    (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ))
    (hdec : 𝐃𝐞𝐜 k.2.2.1 d.e (fun z => d.lab (ρ.B.tuple z)))
    (hreads : 𝐃𝐞𝐜 k.2.2.1 (readsOn (S := (𝐔).signature) d.v)
      (fun z => readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r ρ.tD k (ρ.B.tuple z)))) :
    PlusKeyComm φ (plusKeyOnT X dfl ρ (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d)) := by
  have hcodes : ∀ z, 𝐈 z → plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel (plusCodes 𝐰 t.hE z)) :=
    fun z hz => hrel z _ hz ((plusLab_eq_some_iff 𝐰 t.hE z _).mpr (plusCodes_names hz))
  let lab := fun z : t.toOn.Tuple => frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e
    (d.lab (ρ.B.tuple z)) (frZ r ρ.tD k (ρ.B.tuple z))
  have hd : 𝐃𝐞𝐜 k.2.2.1 (frontReadE d.e) lab := ⟨hdec, hreads, fun _ _ => rfl⟩
  have hd' := plusDecOp_toMirrors k.2.2.1 (frontReadE d.e) lab hd
  have hc := (plusDecOp_comm3 hmal hfam k.2.2.1 _ _ hd').2
  unfold PlusKeyComm
  refine comm3_congr_on hc (plusInv_preserved (le_refl _) _ _ t.hE hmal hfam words) ?_
  intro z hz
  have eq : lab z = frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e
      (plusDiscLabKOn X d (ρ.relabel (plusCodes 𝐰 t.hE z)))
      (plusFrontKOn X frZ r ρ.tD k (ρ.relabel (plusCodes 𝐰 t.hE z))) := by
    unfold plusDiscLabKOn plusFrontKOn
    rw [ofPlusLab_spec 𝐰 ρ.tD.hE d.lab _ (hcodes z hz),
      ofPlusLab_spec 𝐰 ρ.tD.hE (frZ r ρ.tD k) _ (hcodes z hz)]
  rw [eq]
  rfl

set_option maxHeartbeats 2800000 in
/-- The block identity on the text follows from the operation laws at the whole
expression and on the front layer at the position of the key. -/
theorem plusKeySumOnT_comm_of_pull (ρ : PlusRootRead X r t) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k)
    (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ))
    (hdec : 𝐃𝐞𝐜 1 ρ.tD.E (fun z => plusRootLab 𝐰 ρ.tD.hE (plusHidOn X r ρ.tD) (ρ.B.tuple z)))
    (hlift : ∀ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k →
      k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    (hreads : ∀ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k →
      𝐃𝐞𝐜 k.2.2.1 (readsOn (S := (𝐔).signature) d.v)
        (fun z => readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 d.v (frZ r ρ.tD k (ρ.B.tuple z)))) :
    PlusKeyComm φ (plusKeySumOnT X frZ dfl ρ k) := by
  unfold plusKeySumOnT
  rw [plusKeyDiscSumOn_eq X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex]
  refine plusKeyOnT_comm_of_pull X frZ dfl ρ k _ hmal hfam hrel ?_ (hreads hex.choose hex.choose_spec)
  have hres := plusDecOp_discAt (hex.choose_spec.2.precomp ρ.B.tuple) hdec
  rw [hlift hex.choose hex.choose_spec]
  exact plusDecOp_dropReads (fun i => plusColourCoordsOn X r ρ.tD (i + hex.choose.o))
    _ hex.choose.e (fun z => hex.choose.lab (ρ.B.tuple z)) hres


end SymPlGH.Paper.Section14Record
