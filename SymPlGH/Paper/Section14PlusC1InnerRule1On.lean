module

public import SymPlGH.Paper.Section14PlusC1KeyValRule1On
public import SymPlGH.Paper.Section14PlusDiscC1MuExplicit

/-!
# The values and top labels of the keys of the discs of a key of Rule 1 at a closed text, at the labels of the key
(Lemma 14.50, in the proof of Lemma 14.36)

At a key of a closed text whose disc (C1) `.local p (some l) b` stands in the closed text with the expansion
`comp eΛ₀ eb₀`, at the labels `c1PlusMu Q` of the composite carried from the labels of the disc (the data of
`plusKeyDiscSumOn_val_rule1`), read at the tuples `zD z` of the points `z` of a domain that name labels: the values of
the keys of the discs of the body are the station rows of the discs of the filling and their top labels are the lists
of the holes of the reduced items (`plusC1_inner_tops_rule1`, the facts `C1InnerValsHyp` and `C1InnerTopsHyp` of
`SafeC1Facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The pieces of the discs of the keys. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐀𝐏" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))


/-! ## Carrying a disc along an equality of expressions -/

theorem discAt_cast_inner {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type}
    {readers : Fin n → ℕ} {Z : Type} {u' v' : List (Fin n)} {e₁ e₂ : Expr S u' v'} (h : e₁ = e₂)
    {lab' : Z → Expr.Labels G readers e₁} {r : H} {u v : List (Fin n)} {E : Expr S u v}
    {labE : Z → Expr.Labels G readers E} {p : List Step} {W : List (Fin n)} {o : ℕ} {r' : H}
    (hd : DiscAt σ e₁ lab' r E labE p W o r') :
    DiscAt σ e₂ (fun z => cast (congrArg (Expr.Labels G readers) h) (lab' z)) r E labE p W o r' := by
  subst h
  exact hd

/-- **The labels of the body of a key of Rule 1**: the labels `c1PlusMu Q` of the composite on its body are the labels of
the body read with mirrors with the readers replaced. -/
theorem c1PlusMu_body (Q : ℕ → Bool) {u w v : List (Fin (𝐔).letters)} (eΛ₀ : Expr (𝐔).signature u w)
    (eb₀ : Expr (𝐔).signature w v) (ℓ : Expr.Labels 𝐏 (𝐫𝐝) (Expr.comp eΛ₀ eb₀)) :
    (dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀) (dropLab Q (Expr.comp eΛ₀ eb₀) ℓ)).2.2 =
      dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ₀)))) ((𝐔).toMirrors eb₀)
        ((𝐔).labelsToMirrors eb₀ ℓ.2.2) := by
  have h := dropLab_toMirrors_eq_cast (𝐔) Q (Expr.comp eΛ₀ eb₀) ℓ
  unfold dropMirrorLab
  rw [← h]
  rfl

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} →
      {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} → ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 16000000 in
/-- **The facts `C1InnerValsHyp` and `C1InnerTopsHyp` of a key of Rule 1 at a closed text** (Lemma 14.50): at a key
whose disc `.local p (some l) b` stands in the closed text (data `hex.choose`) with the expansion `comp eΛ₀ eb₀`, the
factors of `eb₀` having the fronts of the items of the body, the front numbers of the keys read at the coordinates
`fvp` of their positions (those of the discs of the body given by the construction), with `Q` the colour coordinates
shifted to the disc and the code `(arrBodyItems b, [[]])`, and at every disc of the body and station data of its key,
at the points `z` of a domain whose tuples `zD z` name labels, with the labels `c1PlusMu Q` of the composite carried
from the labels of the disc at `zD z` and the front numbers of the key at `zD z`: the values of the keys of the discs of
the body (`plusC1InnerVOn`) are the station rows of the discs of the filling, and their top labels at the station `c₀`
(`plusC1InnerTopOn`) are the lists of the holes of the reduced items. -/
theorem plusC1_inner_tops_rule1 {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {b : Body Letter 𝐀𝐏}
    {w : List (Fin (𝐔).letters)}
    (eΛ₀ : Expr (𝐔).signature hex.choose.u w) (eb₀ : Expr (𝐔).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (hfit : BodyFits List.length b eb₀)
    (Q : ℕ → Bool) (hQ : ∀ i, Q i = cq r₀ t (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ₀)))) ((𝐔).toMirrors eb₀)) =
      some (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]]))
    (leaf : Disc Letter 𝐀𝐏 → Bool) (capV : List Step → Disc Letter 𝐀𝐏 → List ℕ)
    (N : t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a)) (fvp : List Step → List ℕ)
    (hfr : ∀ (k' : PlusDiscKey X) z, frZ r₀ t k' z = numsAt (N z) (fvp k'.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (k.2.1 ++ [Step.compR]) (fvp k.2.1) b, fvp y.1 = y.2)
    (c₀ : Fin (𝐌).blocks)
    (hexj : ∀ j c', ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t)
      (plusC1InnerKey X b k.2.1 k.2.2.1 (a := (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]])) j c'))
    {Z : Type} (dom : Z → Prop) (zD : Z → t.Tuple)
    (hdom : ∀ z, dom z → ∃ ℓ, plusLab ((concreteCat X).plusProgram r₀.program) t.hE (zD z) = some ℓ)
    (μ : Z → Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors (Expr.comp eΛ₀ eb₀))))
    (hμ : ∀ z, μ z = dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀)
      (dropLab Q (Expr.comp eΛ₀ eb₀) (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab (zD z)))))
    (tw : Z → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = hex.choose.v)
    (htw' : ∀ z, tw z = frontOfNums hex.choose.v (frZ r₀ t k (zD z))) :
    C1InnerValsHyp (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) dom k.2.2.1 (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]
        (fun z => c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z) (tw z) (htw z))
        (fun z => c1KeyFill 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z))
        (fun j c' z => plusC1InnerVOn X hid frZ dfl cq (words := words) r₀ t b k.2.1 k.2.2.1
          (a := (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]])) j c' (zD z)) ∧
      C1InnerTopsHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) dom k.2.2.1 (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]
        (fun z => c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z) (tw z) (htw z))
        (fun j z => plusC1InnerTopOn X hid frZ dfl cq (words := words) r₀ t b k.2.1 k.2.2.1 c₀
          (a := (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]])) j (zD z)) := by
  have hd := discAt_cast_inner he₀ hex.choose_spec.2
  have H := plusC1_inner_hyps_on X hid frZ dfl cq (words := words) r₀ t b k.2.1 eΛ₀ eb₀
    (fun z => cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab z)) hd Q hQ hfit leaf capV N fvp hfr hlook
    k.2.2.1 𝐡𝐰 𝐥𝐰 harr
    (fun z' => dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀)
      (dropLab Q (Expr.comp eΛ₀ eb₀) (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab z'))))
    (fun z' => c1PlusMu_body X Q eΛ₀ eb₀ _)
    (fun z' => frontOfNums hex.choose.v (frZ r₀ t k z')) (fun _ => frontOfNums_letters _ _)
    (fun z' => by rw [hfr k z'])
    (fun z' => ∃ ℓ, plusLab ((concreteCat X).plusProgram r₀.program) t.hE z' = some ℓ) (fun _ h => h) c₀ hexj
  have hμ' : μ = fun z => dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀)
      (dropLab Q (Expr.comp eΛ₀ eb₀) (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab (zD z)))) :=
    funext hμ
  have htw'' : tw = fun z => frontOfNums hex.choose.v (frZ r₀ t k (zD z)) := funext htw'
  subst hμ' htw''
  exact ⟨fun z hz => H.1 (zD z) (hdom z hz), fun z hz => H.2 (zD z) (hdom z hz)⟩

end SymPlGH.Paper.Section14Record
