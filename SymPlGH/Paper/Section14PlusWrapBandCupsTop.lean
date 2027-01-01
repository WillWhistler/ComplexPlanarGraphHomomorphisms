module

public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf
public import SymPlGH.Paper.Section14PlusDiscFamilyBandWire
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBand

/-!
# The top labels of the nested cups of a band are `1` (proof of Lemma 14.36, Rule 2)

At a wrap by a band standing in the closed expression of a text, the nested read cups of the band stand at the
position of the wrap followed by `compL`, `tens_r`, and the cups of each rest of the band inside the read cup of its
outer letter, followed by `compR`, `tens_r`, `tens_l`; in the compressed expression the nested cups are the cups of the
ports of the band (`cupPorts`), which are free of occurrences. The labels of a disc standing in the closed expression
have the top label of its compressed subexpression (`plusRootLab_topCL`), and an expression free of occurrences has
top label `1` (`topCL_occFree`): so the top labels of the nested cups of all the rests of the band are `1`
(`plusBand_cupsTop`). Reading the readers of the wrapped disc down and adjoining mirrors keeps the labels of the cups
(`bandCupsTop_labelsMap`, `bandCupLetterVals_labelsMap`, `cups_labEq_heq`), so the same holds at the labels of the
band read with mirrors (`plusBand_cupsTop_mirror`), as `plusBandSlots_of_letters` asks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record

section Transport

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- Labels of the read cup of the outer letter of two equal nested cups, equal up to the cast, have equal arms. -/
theorem cupArms_heq {a b : Fin n} {m : List (Fin n)} (A : Expr S [] [a, b]) {E₁ E₂ : Expr S [] m} (h : E₁ = E₂)
    (ν₁ : Expr.Labels G readers (Expr.comp A (Expr.tensor (Expr.id [a]) (Expr.tensor E₁ (Expr.id [b])))))
    (ν₂ : Expr.Labels G readers (Expr.comp A (Expr.tensor (Expr.id [a]) (Expr.tensor E₂ (Expr.id [b])))))
    (hν : HEq ν₁ ν₂) : ν₁.2.1 = ν₂.2.1 ∧ HEq ν₁.2.2.2.2.2.1 ν₂.2.2.2.2.2.1 := by
  subst h
  cases hν
  exact ⟨rfl, HEq.rfl⟩

/-- Labels of equal expressions, equal up to the cast, have equal top labels. -/
theorem top_heq {u v : List (Fin n)} {E₁ E₂ : Expr S u v} (h : E₁ = E₂) (ℓ₁ : Expr.Labels G readers E₁)
    (ℓ₂ : Expr.Labels G readers E₂) (hℓ : HEq ℓ₁ ℓ₂) : Expr.top E₁ ℓ₁ = Expr.top E₂ ℓ₂ := by
  subst h
  cases hℓ
  rfl

variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k) {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The tops of the nested cups read along a map of coupon types** are those of the nested cups. -/
theorem bandCupsTop_labelsMap [One G] : ∀ (Xs : List ι) (ν : Expr.Labels G readers (bandCupE rc Xs))
    (ν' : Expr.Labels G readers (bandCupE (fun x => Expr.mapSig f hin hout (rc x)) Xs)),
    HEq ν' (Expr.labelsMap G readers f hin hout (bandCupE rc Xs) ν) →
    (BandCupsTop (fun x => Expr.mapSig f hin hout (rc x)) Xs ν' ↔ BandCupsTop rc Xs ν)
  | [], _, _, _ => Iff.rfl
  | [_], _, _, _ => Iff.rfl
  | x :: x' :: X, ν, ν', h => by
      have hc := cupArms_heq (Expr.mapSig f hin hout (rc x)) (mapSig_bandCupE f hin hout rc (x' :: X)).symm ν'
        (Expr.labelsMap G readers f hin hout (bandCupE rc (x :: x' :: X)) ν) h
      have ht : Expr.top (bandCupE (fun x => Expr.mapSig f hin hout (rc x)) (x' :: X)) ν'.2.2.2.2.2.1 =
          Expr.top (bandCupE rc (x' :: X)) ν.2.2.2.2.2.1 :=
        (top_heq (mapSig_bandCupE f hin hout rc (x' :: X)).symm _ _ hc.2).trans
          (Expr.top_labelsMap f hin hout (bandCupE rc (x' :: X)) ν.2.2.2.2.2.1)
      change (_ = 1 ∧ _) ↔ (_ = 1 ∧ _)
      rw [ht, bandCupsTop_labelsMap (x' :: X) ν.2.2.2.2.2.1 ν'.2.2.2.2.2.1 hc.2]

/-- **The values of the labels of the read cups read along a map of coupon types** are those of the read cups. -/
theorem bandCupLetterVals_labelsMap : ∀ (Xs : List ι) (ν : Expr.Labels G readers (bandCupE rc Xs))
    (ν' : Expr.Labels G readers (bandCupE (fun x => Expr.mapSig f hin hout (rc x)) Xs)),
    HEq ν' (Expr.labelsMap G readers f hin hout (bandCupE rc Xs) ν) → ∀ i : ℕ,
    bandCupLetterVals (fun x => Expr.mapSig f hin hout (rc x)) Xs ν' i = bandCupLetterVals rc Xs ν i
  | [], _, _, _, _ => rfl
  | [x], ν, ν', h, _ => by
      cases h
      exact labelVals_labelsMap f hin hout (rc x) ν
  | x :: x' :: X, ν, ν', h, i => by
      have hc := cupArms_heq (Expr.mapSig f hin hout (rc x)) (mapSig_bandCupE f hin hout rc (x' :: X)).symm ν'
        (Expr.labelsMap G readers f hin hout (bandCupE rc (x :: x' :: X)) ν) h
      rcases i with _ | i
      · change labelVals _ ν'.2.1 = labelVals (rc x) ν.2.1
        rw [hc.1]
        exact labelVals_labelsMap f hin hout (rc x) ν.2.1
      · exact bandCupLetterVals_labelsMap (x' :: X) ν.2.2.2.2.2.1 ν'.2.2.2.2.2.1 hc.2 i

end Transport

section Cast

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {readers : Fin n → ℕ}

/-- The labels of the cups beside the empty identity, carried along an equality of expressions of that shape, are
the labels of the cups up to the cast. -/
theorem cups_labEq_heq {m v : List (Fin n)} {C₁ : Expr S [] m} {B₁ : Expr S ([] ++ m) v} (C₂ : Expr S [] m)
    (B₂ : Expr S ([] ++ m) v)
    (h : Expr.comp (Expr.tensor (Expr.id []) C₁) B₁ = Expr.comp (Expr.tensor (Expr.id []) C₂) B₂)
    (μ : Expr.Labels R.Perms readers (Expr.comp (Expr.tensor (Expr.id []) C₁) B₁)) :
    HEq (labEq h μ).2.1.2.2 μ.2.1.2.2 := by
  cases h
  rfl

end Cast

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000

local notation "𝐰𝐄" => plusBandX X (routeTyping X) (concExtra X) Xs ed

local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊))

/-- **The top labels of the nested cups of the rests of a band are `1`, at nested cups standing in the closed
expression** at the position of the cups of the ports of the band in the compressed expression. -/
theorem plusBand_cupsTop_at {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵) :
    ∀ (Ys : List Letter) {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {l : 𝐇}
      (νf : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Ys)),
      compressedSub c p = some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Ys)) →
      DiscAt (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Ys) νf 1 E (plusRootLab ws hE hid) p W o l →
      BandCupsTop (𝐫𝐜) Ys (νf z)
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | x :: x' :: X', p, W, o, l, νf, hp, hd => by
      have hsub : compressedSub c (p ++ [Step.compR, Step.tens_r, Step.tens_l]) =
          some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program (x' :: X'))) := by
        refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) _ hp).trans ?_
        simp only [Section14Composite.leafPorts, List.map_cons]
        rw [PlusCatalogue.cupPorts]
        case x_1 => simp
        simp only [compressedSub]
      have hq : DiscAt (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) (x' :: X')) (fun z => (νf z).2.2.2.2.2.1) l
          (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) (x :: x' :: X')) νf [Step.compR, Step.tens_r, Step.tens_l] _ _ _ :=
        DiscAt.compR (DiscAt.tensR (DiscAt.tensL (DiscAt.here _)))
      have hd' := DiscAt.trans hq hd
      have ht := (plusRootLab_topCL hsub hd' z).2
      refine ⟨?_, plusBand_cupsTop_at z (x' :: X') (fun z => (νf z).2.2.2.2.2.1) hsub hd'⟩
      rw [← ht]
      exact topCL_occFree _ _ _ _ (plusAct_unit X (routeTyping X) (concExtra X)) _ (bandCup_free (𝐂) r.program _) _ _

/-- **The top labels of the nested cups of the rests of a band are `1`** (proof of Lemma 14.36, Rule 2): at the
expansion of a wrap by a band standing with labels `lab` at the position `p` of the closed expression, where the
compressed expression is the flattened wrap. -/
theorem plusBand_cupsTop {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻} (hp : compressedSub c p = some (𝐖𝐜))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    BandCupsTop (𝐫𝐜) Xs (lab z).2.1.2.2 := by
  let K := concreteCat X
  let R := r.program
  let I := fun ys => K.idPorts R (Section14Composite.leafPorts K R ys)
  let b := flatten K R (da.term (plusKinds K R))
  let G := CExpr.tensor (CExpr.identity (S := (𝐔).signature) (K.emptyAddr R,false))
    (K.cupPorts R (Section14Composite.leafPorts K R Xs))
  rw [Disc.term, dualStr_eq] at hp
  change compressedSub c p = some (.comp G (.comp (.tensor (I Xs) (I (WordNode.dualWord Xs)))
    (.tensor (I Xs) (.tensor b (I (WordNode.dualWord Xs)))))) at hp
  have hsub : compressedSub c (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Xs)) := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) _ hp).trans ?_
    simp only [compressedSub, G]
    rfl
  have hq : DiscAt (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs) (fun z => (lab z).2.1.2.2) ρ
      (𝐰𝐄) lab [Step.compL, Step.tens_r] _ _ _ := DiscAt.compL (DiscAt.tensR (DiscAt.here _))
  exact plusBand_cupsTop_at X z Xs (fun z => (lab z).2.1.2.2) hsub (DiscAt.trans hq ha)

/-- **The top labels of the nested cups of the rests of a band are `1` at the labels of the band read with mirrors**,
its wrapped disc read down at `Q` (the labels `plusBandSlots_of_letters` asks for). -/
theorem plusBand_cupsTop_mirror {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻} (hp : compressedSub c p = some (𝐖𝐜))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE hid) p W o ρ) (Q : ℕ → Bool) :
    BandCupsTop (plusBandRC X (routeTyping X) (concExtra X)) Xs
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _
        (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))).2.1.2.2 :=
  (bandCupsTop_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜) Xs (lab z).2.1.2.2 _
    (cups_labEq_heq _ _ _ _)).mpr (plusBand_cupsTop X z hp ha)

/-- **The values of the labels of the read cups at the labels of the band read with mirrors** are those at the labels
of the band. -/
theorem plusBand_cupLetterVals_mirror {Xs : Word} {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    (μ : Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)) (Q : ℕ → Bool) (i : ℕ) :
    bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _
        (bandDropLab (𝐫𝐜) Xs ed Q μ))).2.1.2.2 i = bandCupLetterVals (𝐫𝐜) Xs μ.2.1.2.2 i :=
  bandCupLetterVals_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜) Xs μ.2.1.2.2 _
    (cups_labEq_heq _ _ _ _) i

end SymPlGH.Paper.Section14Record
