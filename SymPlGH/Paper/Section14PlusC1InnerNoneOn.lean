module

public import SymPlGH.Paper.Section14PlusC1InnerRule1On
public import SymPlGH.Paper.Section14PlusC1DecodeNone

/-!
# The values and top labels of the keys of the discs of a key of Rule 1 without a local tensor, at a closed text
(Lemma 14.50, in the proof of Lemma 14.36)

The value and the top label of the key of a disc of the body of a key of Rule 1 hold with the body at any position `q₀`
of the disc (`plusKeyDiscSumOn_c1_inner_at`). Without a local tensor the body is the whole disc (`q₀ = []`): at the
labels of the expansion carried from the labels of the disc, at the tuples `zD z` of the points of a domain that name
labels, the values of the keys of the discs of the body (`plusKeyValOnNone`) are the station rows of the discs of the
filling of the decoded arrangement and their top labels (`plusKeyTopOnNone`) the lists of the holes of its reduced items
(`plusC1_inner_tops_none`, the facts `C1InnerValsHyp` and `C1InnerTopsHyp` of `SafeC1Facts`).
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

/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 8000000 in
/-- **The value and the top label of the key of the disc `j` of the body of a key of Rule 1, the body standing at a
position `q₀` of the disc** (Lemma 14.50, in the proof of Lemma 14.36): as `plusKeyDiscSumOn_c1_inner`, with the
expansion `eb₀` of the body standing in the expansion `eP` of the disc at the position `q₀` (`[Step.compR]` with a local
tensor, `[]` without one), the key of the disc `j` of the body at its position `p ++ q₀ ++ path_j`. -/
theorem plusKeyDiscSumOn_c1_inner_at (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) {uP vP : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature uP vP}
    {labP : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) eP} {WP : List (Fin (𝐔).letters)} {oP : ℕ} {rP : Equiv.Perm 𝐕}
    (hd : DiscAt (𝐓𝐋𝐔).σ eP labP 1 t.E (plusRootLab ws t.hE (hid r₀ t)) p WP oP rP)
    {w v : List (Fin (𝐔).letters)} (eb₀ : Expr (𝐔).signature w v)
    (lb₀ : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) eb₀) {Wb : List (Fin (𝐔).letters)} {ob : ℕ}
    {rb : Equiv.Perm 𝐕}
    {q₀ : List Step} (hb : DiscAt (𝐓𝐋𝐔).σ eb₀ lb₀ rP eP labP q₀ Wb ob rb)
    (Pb : ℕ → Bool) (hPb : ∀ i, Pb i = cq r₀ t (i + (ob + oP))) (hfit : BodyFits List.length b eb₀)
    (leaf : 𝐃 → Bool) (capV : List Step → 𝐃 → List ℕ) (N : t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (fvp : List Step → List ℕ) (hfr : ∀ (k : PlusDiscKey X) z, frZ r₀ t k z = numsAt (N z) (fvp k.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (p ++ q₀) (fvp p) b, fvp y.1 = y.2)
    (ρ : Equiv.Perm 𝐕) (j : Fin (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))).holes) (x : 𝐃 × List Step)
    (hx : (bodyDiscPaths b)[j.1]? = some x) (c : Fin (𝐌).blocks)
    (hexj : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t)
      (x.1, p ++ (q₀ ++ x.2), (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))) j, c)))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t
        (x.1, p ++ (q₀ ++ x.2), (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))) j, c))
        (words := words)).val ℓ =
      c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀)))
        (c1LocalOf b ((𝐔).toMirrors (dropReads Pb eb₀)) ((𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z)))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _))
        (c1FillingOf b ((𝐔).toMirrors (dropReads Pb eb₀)) ((𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z)))) j c ∧
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (x.1, p ++ (q₀ ++ x.2), (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))) j, c)) (words := words)).top ℓ =
      c1FrontTops (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀)))
        (c1LocalOf b ((𝐔).toMirrors (dropReads Pb eb₀)) ((𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z)))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _)) j := by
  have hj := hexj.choose_spec.2
  -- the data of the key of the disc `j` stand in the expansion of the body at the position of the disc
  have hpath : p ++ (q₀ ++ x.2) = (p ++ q₀) ++ x.2 := (List.append_assoc _ _ _).symm
  have hd' : subAt t.E (plusRootLab ws t.hE (hid r₀ t)) p =
      some ⟨uP, vP, eP, labP⟩ := hd.subAt_eq
  have h0 : subAt t.E (plusRootLab ws t.hE (hid r₀ t)) (p ++ (q₀ ++ x.2)) =
      some ⟨hexj.choose.u, hexj.choose.v, hexj.choose.e, hexj.choose.lab⟩ := hj.subAt_eq
  have h2 : subAt t.E (plusRootLab ws t.hE (hid r₀ t)) ((p ++ q₀) ++ x.2) =
      subAt eb₀ lb₀ x.2 := by
    rw [subAt_append, subAt_append, hd', Option.bind_some, hb.subAt_eq, Option.bind_some]
  have hsub : subAt eb₀ lb₀ x.2 = some ⟨hexj.choose.u, hexj.choose.v, hexj.choose.e, hexj.choose.lab⟩ :=
    h2.symm.trans ((congrArg (fun r => subAt t.E (plusRootLab ws t.hE (hid r₀ t)) r) hpath).symm.trans h0)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ x.2 eb₀ lb₀ rb _ _ hsub
  have hcomp := DiscAt.trans (DiscAt.trans hin hb) hd
  have hw1 : pathWO t.E (p ++ (q₀ ++ x.2)) =
      ((pathWO eb₀ x.2).1 ++ Wb ++ WP, (pathWO eb₀ x.2).2 + ob + oP) := by
    rw [hpath, List.append_assoc]
    exact hcomp.pathWO_eq
  have hw2 : pathWO t.E (p ++ (q₀ ++ x.2)) = (hexj.choose.W, hexj.choose.o) := hj.pathWO_eq
  have ho : hexj.choose.o = (pathWO eb₀ x.2).2 + ob + oP :=
    (congrArg Prod.snd (hw2.symm.trans hw1))
  -- the disc `j` of the arrangement
  have hfitM : BodyFits List.length b ((𝐔).toMirrors (dropReads Pb eb₀)) :=
    bodyFits_mapSig List.length _ _ _ b _ (bodyFits_dropReads List.length b eb₀ Pb hfit)
  obtain ⟨u', v', e', lab', W', o', fr', hdM, hl, hm, hz'⟩ := c1Front_hole (𝐓𝐋𝐔).σ List.length leaf capV ρ b
    ((𝐔).toMirrors (dropReads Pb eb₀)) (fun z => (𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z))) N (fvp p)
    (p ++ q₀) hfitM j x hx
  have hsM := hdM.subAt_eq
  have hsD := hin.subAt_dropReads Pb (fun i => cq r₀ t (i + hexj.choose.o)) (fun i => by
    rw [hPb, ho]
    congr 1
    omega)
  have hsM' := subAt_mapSig (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (dropReads Pb eb₀) (fun z => dropLab Pb eb₀ (lb₀ z)) x.2
  rw [hsD, Option.map_some] at hsM'
  have hsig := Option.some.inj (hsM.symm.trans hsM')
  have hlk := hlook _ hm
  obtain ⟨hf, hn, ht⟩ := hz' z
  clear hsM hsM' hsD
  cases hsig
  refine ⟨?_, ?_⟩
  · rw [plusKeyDiscSumOn_val_of X hid frZ dfl cq hexj hz]
    refine Eq.trans ?_ (c1FrontRows_of (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ _ _ _ j _ _ _ (frontOfNums_letters _ _) hf hn c).symm
    refine stationRow_front_congr X _ _ ?_ _ _ c
    rw [hfr]
    change frontOfNums _ (numsAt (N z) (fvp (p ++ (q₀ ++ x.2)))) = _
    have e4 : fvp (p ++ (q₀ ++ x.2)) = fr'.take (dFrontLen List.length x.1) := by
      rw [hpath]
      exact hlk
    rw [e4]
    exact frontOfNums_numsAt_take _ _ _ (le_of_eq hl)
  · rw [plusKeyDiscSumOn_top_of X hid frZ dfl cq hexj hz]
    refine Eq.trans ?_ ht.symm
    exact ((Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
      _).trans (top_dropLab _ _ _)).symm


/-- **The key of the disc `j` of the body of a key of Rule 1 without a local tensor** at the position `p`, at the station
`c`: the disc `j` of the body at its position in the juxtaposition, at the lift of the disc `j` of the arrangement of
the code `a` at the right lift `ρ`. -/
def plusC1InnerKeyNone (b : Body Letter 𝐀𝐏) (p : List Step) (ρ : Equiv.Perm 𝐕) {a : ArrCode (𝐔).withMirrors.letters}
    (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks) : PlusDiscKey X :=
  ((plusHolePath X b j.1).1, p ++ (plusHolePath X b j.1).2,
    (c1FrontLifts (𝐓𝐋𝐔).σ ρ (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2 j, c))

/-- **The values of the keys of the discs of the body without a local tensor** at the labels a tuple names, `0` where
it names none. -/
def plusC1InnerVOnNone (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (b : Body Letter 𝐀𝐏) (p : List Step) (ρ : Equiv.Perm 𝐕)
    {a : ArrCode (𝐔).withMirrors.letters} (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes)
    (c' : Fin (𝐌).blocks) (z : t.Tuple) : (𝐌).PRow :=
  (plusLab ws t.hE z).elim 0 fun ℓ =>
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKeyNone X b p ρ j c') (words := words)).val ℓ

/-- **The top labels of the keys of the discs of the body without a local tensor** (at the station `c₀`) at the labels
a tuple names, `1` where it names none. -/
def plusC1InnerTopOnNone (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (b : Body Letter 𝐀𝐏) (p : List Step) (ρ : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks)
    {a : ArrCode (𝐔).withMirrors.letters} (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes)
    (z : t.Tuple) : 𝐏 :=
  (plusLab ws t.hE z).elim 1 fun ℓ =>
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKeyNone X b p ρ j c₀) (words := words)).top ℓ

set_option maxHeartbeats 16000000 in
/-- **The facts `C1InnerValsHyp` and `C1InnerTopsHyp` of a key of Rule 1 without a local tensor** (Lemma 14.50): let
the expansion `eb₀` of a disc `.local _ none b` stand at the position `p` of the closed expression (at the coordinate
`oP`), its factors having the fronts of the items of the body, and let the front numbers of the keys be read at the
coordinates `fvp` of their positions, those of the discs of the body given by the construction. Read with mirrors, with
the readers at the colour coordinates `Q` replaced, let the arrangement of `b` have the code `a`, the labels `μ` of the
expansion being the labels of the disc read with mirrors with the readers replaced, and the front numbers `tw` read at
the coordinates of `p`. Then at the points `z` of a domain whose tuples `zD z` name labels, the values of the keys of
the discs of the body are the station rows of the discs of the filling of the decoded arrangement and their top labels
the lists of the holes of its reduced items. -/
theorem plusC1_inner_tops_none (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (b : Body Letter 𝐀𝐏) (p : List Step) {w v : List (Fin (𝐔).letters)} (eb₀ : Expr (𝐔).signature w v)
    (labP : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) eb₀) {WP : List (Fin (𝐔).letters)} {oP : ℕ} {rP : Equiv.Perm 𝐕}
    (hd : DiscAt (𝐓𝐋𝐔).σ eb₀ labP 1 t.E (plusRootLab ws t.hE (hid r₀ t)) p WP oP rP)
    (Q : ℕ → Bool) (hQ : ∀ i, Q i = cq r₀ t (i + oP)) (hfit : BodyFits List.length b eb₀)
    (leaf : 𝐃 → Bool) (capV : List Step → 𝐃 → List ℕ) (N : t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (fvp : List Step → List ℕ) (hfr : ∀ (k : PlusDiscKey X) z, frZ r₀ t k z = numsAt (N z) (fvp k.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV p (fvp p) b, fvp y.1 = y.2)
    (ρ : Equiv.Perm 𝐕) (hw : 𝐃 → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List Letter → List (Fin (𝐔).letters)) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b (dropReads Q ((𝐔).toMirrors eb₀)) = some a) (c₀ : Fin (𝐌).blocks)
    (hexj : ∀ j c', ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (plusC1InnerKeyNone X b p ρ (a := a) j c'))
    {Z : Type} (dom : Z → Prop) (zD : Z → t.Tuple)
    (hdom : ∀ z, dom z → ∃ ℓ, plusLab ws t.hE (zD z) = some ℓ)
    (μ : Z → Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors eb₀)))
    (hμ : ∀ z, μ z = dropLab Q ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors eb₀ (labP (zD z))))
    (tw : Z → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = v)
    (htw' : ∀ z, tw z = frontOfNums v (numsAt (N (zD z)) (fvp p))) :
    C1InnerValsHyp (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) dom ρ a.1 a.2
        (fun z => c1NoneLab hw lw b _ harr (μ z) (tw z) (htw z)) (fun z => c1NoneFill hw lw b _ harr (μ z))
        (fun j c' z => plusC1InnerVOnNone X hid frZ dfl cq (words := words) r₀ t b p ρ (a := a) j c' (zD z)) ∧
      C1InnerTopsHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) dom ρ a.1 a.2 (fun z => c1NoneLab hw lw b _ harr (μ z) (tw z) (htw z))
        (fun j z => plusC1InnerTopOnNone X hid frZ dfl cq (words := words) r₀ t b p ρ c₀ (a := a) j (zD z)) := by
  have hE : (𝐔).toMirrors (dropReads Q eb₀) = dropReads Q ((𝐔).toMirrors eb₀) := toMirrors_dropReads (𝐔) Q eb₀
  have hdec := arrOf_decode hw lw b _ harr
  have hfitE : BodyFits List.length b (dropReads Q ((𝐔).toMirrors eb₀)) :=
    bodyFits_dropReads List.length b _ Q (bodyFits_mapSig List.length _ _ _ b eb₀ hfit)
  have hlen := bodyDiscPaths_length List.length b _ hfitE
  have hPb : ∀ i, Q i = cq r₀ t (i + (0 + oP)) := fun i => by rw [hQ, Nat.zero_add]
  have hlook' : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (p ++ []) (fvp p) b, fvp y.1 = y.2 := by
    rw [List.append_nil]; exact hlook
  have key : ∀ (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks)
      (z : Z) (ℓ : PlusTextLabOn t), plusLab ws t.hE (zD z) = some ℓ →
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKeyNone X b p ρ j c) (words := words)).val ℓ =
          c1HoleRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ a.1 a.2 (c1NoneLab hw lw b _ harr (μ z) (tw z) (htw z))
            (c1NoneFill hw lw b _ harr (μ z)) j c ∧
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKeyNone X b p ρ j c) (words := words)).top ℓ =
          (holeGR (c1RItems (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2
            (c1NoneLab hw lw b _ harr (μ z) (tw z) (htw z)))).getD j 1 := by
    intro j c z ℓ hz
    set j' := Fin.cast (congrArg (fun p : Σ u v : List (Fin (𝐔).withMirrors.letters),
      C1Front (𝐔).withMirrors.signature u v => p.2.2.holes) hdec.symm).symm j with hj'
    set jE : Fin (c1FrontOf b ((𝐔).toMirrors (dropReads Q eb₀))).holes :=
      Fin.cast (congrArg (fun x => (c1FrontOf b x).holes) hE).symm j' with hjE
    have hsig := c1Front_sigma (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) b ρ hE
      (labelsToMirrors_dropLab (𝐔) Q eb₀ (labP (zD z))) (frontOfNums v (numsAt (N (zD z)) (fvp p)))
      (frontOfNums_letters _ _) jE
    have hjlt : jE.1 < (bodyDiscPaths b).length := lt_of_lt_of_eq j'.isLt hlen
    have hx : (bodyDiscPaths b)[jE.1]? = some (plusHolePath X b j.1) := by
      rw [List.getElem?_eq_getElem hjlt]
      change some _ = some ((bodyDiscPaths b).getD jE.1 _)
      rw [List.getD_eq_getElem _ _ hjlt]
    have hkey : plusC1InnerKeyNone X b p ρ j c = ((plusHolePath X b j.1).1, p ++ ([] ++ (plusHolePath X b j.1).2),
        (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Q eb₀))) jE, c)) := by
      have hlift : c1FrontLifts (𝐓𝐋𝐔).σ ρ (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2 j =
          c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Q eb₀))) jE :=
        (c1FrontLifts_cast (𝐓𝐋𝐔).σ ρ hdec.symm j).trans hsig.1.symm
      unfold plusC1InnerKeyNone
      rw [hlift]
      rfl
    have hG := plusKeyDiscSumOn_c1_inner_at X hid frZ dfl cq (words := words) r₀ t b p hd eb₀ labP
      (DiscAt.here rP) Q hPb hfit leaf capV N fvp hfr hlook' ρ jE (plusHolePath X b j.1) hx c (hkey ▸ hexj j c) hz
    have hL : c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z) (tw z) (htw z) =
        c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀))
          (dropLab Q ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors eb₀ (labP (zD z))))
          (frontOfNums v (numsAt (N (zD z)) (fvp p))) (frontOfNums_letters _ _) :=
      (c1LocalOf_tw_eq b _ (μ z) (htw' z) (htw z) (frontOfNums_letters _ _)).trans
        (congrArg (fun m => c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀)) m
          (frontOfNums v (numsAt (N (zD z)) (fvp p))) (frontOfNums_letters _ _)) (hμ z))
    have hF : c1FillingOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z) =
        c1FillingOf b (dropReads Q ((𝐔).toMirrors eb₀))
          (dropLab Q ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors eb₀ (labP (zD z)))) :=
      congrArg (fun m => c1FillingOf b (dropReads Q ((𝐔).toMirrors eb₀)) m) (hμ z)
    have hR := c1FrontRows_cast (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ hdec.symm
      (c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z) (tw z) (htw z))
      (c1FillingOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z)) j
    have hT := c1FrontTops_cast hdec.symm (c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z) (tw z) (htw z)) j
    have hLF : ∀ c, c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b (dropReads Q ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z) (tw z) (htw z))
        (c1FillingOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z)) j' c =
        c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b (dropReads Q ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀))
          (dropLab Q ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors eb₀ (labP (zD z))))
          (frontOfNums v (numsAt (N (zD z)) (fvp p))) (frontOfNums_letters _ _))
        (c1FillingOf b (dropReads Q ((𝐔).toMirrors eb₀))
          (dropLab Q ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors eb₀ (labP (zD z))))) j' c := fun c =>
      congrArg₂ (fun L F => c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ _ L F j' c) hL hF
    have hLT : c1FrontTops (c1FrontOf b (dropReads Q ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀)) (μ z) (tw z) (htw z)) j' =
        c1FrontTops (c1FrontOf b (dropReads Q ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads Q ((𝐔).toMirrors eb₀))
          (dropLab Q ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors eb₀ (labP (zD z))))
          (frontOfNums v (numsAt (N (zD z)) (fvp p))) (frontOfNums_letters _ _)) j' :=
      congrArg (fun L => c1FrontTops _ L j') hL
    rw [hkey]
    refine ⟨?_, ?_⟩
    · refine hG.1.trans ((hsig.2.1 c).trans ?_)
      refine ((hLF c).symm.trans ?_)
      refine ((congrFun hR c).symm.trans ?_)
      exact (congrFun (congrFun (c1HoleRows_eq (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ a.1 a.2 _ _) j) c).symm
    · refine hG.2.trans (hsig.2.2.trans ?_)
      refine hLT.symm.trans ?_
      refine hT.symm.trans ?_
      exact (holeGR_c1RItems (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2 _ j).symm
  refine ⟨fun z hz j c => ?_, fun z hz j => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := hdom z hz
    have h1 : plusC1InnerVOnNone X hid frZ dfl cq (words := words) r₀ t b p ρ j c (zD z) =
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKeyNone X b p ρ j c) (words := words)).val ℓ := by
      unfold plusC1InnerVOnNone
      rw [hℓ]
      rfl
    exact h1.trans (key j c z ℓ hℓ).1
  · obtain ⟨ℓ, hℓ⟩ := hdom z hz
    have h1 : plusC1InnerTopOnNone X hid frZ dfl cq (words := words) r₀ t b p ρ c₀ j (zD z) =
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKeyNone X b p ρ j c₀) (words := words)).top ℓ := by
      unfold plusC1InnerTopOnNone
      rw [hℓ]
      rfl
    exact h1.trans (key j c₀ z ℓ hℓ).2

end SymPlGH.Paper.Section14Record
