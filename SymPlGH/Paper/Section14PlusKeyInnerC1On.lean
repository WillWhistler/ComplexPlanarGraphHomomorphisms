module

public import SymPlGH.Paper.Section14PlusKeyInnerC1
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn

/-!
# The values and top labels of the keys of the discs of a key of Rule 1, at the code of its body, at a closed text
(proof of Lemma 14.36)

As the keys of `Section14PlusKeyInnerC1`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:
`plusC1InnerVOn`, `plusC1InnerTopOn` (the values and top labels of the keys of the discs of the body) and
`plusC1_inner_hyps_on` (the facts `C1InnerValsHyp`, `C1InnerTopsHyp`).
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

/-! ## The facts of the keys of the discs of a key of Rule 1 -/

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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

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


/-- **The values of the keys of the discs of the body** at the labels a tuple names, `0` where it names none. -/
def plusC1InnerVOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ρ : Equiv.Perm 𝐕) {a : ArrCode (𝐔).withMirrors.letters}
    (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks) (z : t.Tuple) :
    (𝐌).PRow :=
  (plusLab ws t.hE z).elim 0 fun ℓ =>
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).val ℓ

/-- **The top labels of the keys of the discs of the body** (at the station `c₀`) at the labels a tuple names, `1`
where it names none. -/
def plusC1InnerTopOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ρ : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) {a : ArrCode (𝐔).withMirrors.letters}
    (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (z : t.Tuple) : 𝐏 :=
  (plusLab ws t.hE z).elim 1 fun ℓ =>
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c₀) (words := words)).top ℓ

set_option maxHeartbeats 8000000 in
/-- **The facts `C1InnerValsHyp` and `C1InnerTopsHyp` of a key of Rule 1** (Lemma 14.50, in the proof of Lemma 14.36):
let the expansion `comp eΛ eb₀` of a disc of Rule 1 with body `b` stand at the position `p` of the closed expression
(at the coordinate `oP`), the factors of `eb₀` having the fronts of the items of the body, and let the front numbers of
the keys be read at the coordinates `fvp` of their positions, those of the discs of the body given by the construction.
Read with mirrors, with the readers at the colour turns `Q` replaced, let the arrangement of `b` have the code `a`, the
labels `μ z` of the composite having, on the body, the labels of the disc read down, and the front numbers `tw z` being
read at the coordinates of `p`. Then at the tuples that name labels, the keys of the discs of the body with the colour
summands summed have as values the station rows of the discs of the filling of the decoded arrangement and as top labels
the lists of the holes of its reduced items. -/
theorem plusC1_inner_hyps_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) {u w v : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (eb₀ : Expr (𝐔).signature w v)
    (labP : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (Evaluation.Odd.Record.Expr.comp eΛ eb₀)) {WP : List (Fin
        (𝐔).letters)} {oP : ℕ}
    {rP : Equiv.Perm 𝐕}
    (hd : DiscAt (𝐓𝐋𝐔).σ (Evaluation.Odd.Record.Expr.comp eΛ eb₀) labP 1 t.E (plusRootLab ws t.hE (hid
        r₀ t)) p WP oP rP)
    (Q : ℕ → Bool) (hQ : ∀ i, Q i = cq r₀ t (i + oP)) (hfit : BodyFits List.length b eb₀)
    (leaf : 𝐃 → Bool) (capV : List Step → 𝐃 → List ℕ) (N : t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (fvp : List Step → List ℕ) (hfr : ∀ (k : PlusDiscKey X) z, frZ r₀ t k z = numsAt (N z) (fvp k.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (p ++ [Step.compR]) (fvp p) b, fvp y.1 = y.2)
    (ρ : Equiv.Perm 𝐕) (hw : 𝐃 → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List Letter → List (Fin (𝐔).letters)) {a : ArrCode (𝐔).withMirrors.letters}
    (harr : arrOf hw lw b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) =
      some a)
    (μ : t.Tuple → (𝐔).withMirrors.Perms ×
      Expr.Labels (𝐔).withMirrors.Perms (𝐔).withMirrors.readerCount
        (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) ×
      Expr.Labels (𝐔).withMirrors.Perms (𝐔).withMirrors.readerCount
        (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
    (hμ : ∀ z, (μ z).2.2 = dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)
      ((𝐔).labelsToMirrors eb₀ (labP z).2.2))
    (tw : t.Tuple → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = v)
    (htw' : ∀ z, tw z = frontOfNums v (numsAt (N z) (fvp p))) (dom : t.Tuple → Prop)
    (hdom : ∀ z, dom z → ∃ ℓ, plusLab ws t.hE z = some ℓ) (c₀ : Fin (𝐌).blocks)
    (hexj : ∀ j c, ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (plusC1InnerKey X b p ρ (a := a) j c)) :
    C1InnerValsHyp (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) dom ρ a.1 a.2
        (fun z => c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ))
          (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) harr (μ z) (tw z)
          (htw z))
        (fun z => c1KeyFill hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ))
          (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) harr (μ z))
        (plusC1InnerVOn X hid frZ dfl cq (words := words) r₀ t b p ρ) ∧
      C1InnerTopsHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) dom ρ a.1 a.2
        (fun z => c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ))
          (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) harr (μ z) (tw z)
          (htw z))
        (plusC1InnerTopOn X hid frZ dfl cq (words := words) r₀ t b p ρ c₀) := by
  -- the expressions
  have hE : (𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) eb₀) = dropReads (fun i
      => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) := toMirrors_dropReads (𝐔) (fun i => Q (i +
      (1 + Expr.arity ((𝐔).toMirrors eΛ)))) eb₀
  have hdec := arrOf_decode hw lw b _ harr
  have hfitE : BodyFits List.length b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ))))
      ((𝐔).toMirrors eb₀)) :=
    bodyFits_dropReads List.length b _ (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) (bodyFits_mapSig
        List.length _ _ _ b eb₀ hfit)
  have hlen := bodyDiscPaths_length List.length b _ hfitE
  have hb : DiscAt (𝐓𝐋𝐔).σ eb₀ (fun z => (labP z).2.2) rP (Evaluation.Odd.Record.Expr.comp eΛ eb₀) labP
      [Step.compR] [] (0 + (1 + Expr.arity eΛ)) rP := DiscAt.compR (DiscAt.here rP)
  have har : Expr.arity ((𝐔).toMirrors eΛ) = Expr.arity eΛ := Expr.arity_mapSig _ _ _ eΛ
  have hPb : ∀ i, (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) i = cq r₀ t (i + ((0 + (1 + Expr.arity eΛ))
      + oP)) := by
    intro i
    refine (hQ _).trans ?_
    congr 1
    rw [har]
    omega
  -- the disc `j` of the arrangement, on the expansion read down and then with mirrors
  have key : ∀ (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks)
      (z : t.Tuple) (ℓ : PlusTextLabOn t), plusLab ws t.hE z = some ℓ →
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).val ℓ =
          c1HoleRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ a.1 a.2
            (c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) (dropReads (fun i => Q (i + (1 +
                Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
              harr (μ z) (tw z) (htw z))
            (c1KeyFill hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) (dropReads (fun i => Q (i + (1 +
                Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
              harr (μ z)) j c ∧
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).top ℓ =
          (holeGR (c1RItems (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2
            (c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) (dropReads (fun i => Q (i + (1 +
                Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
              harr (μ z) (tw z) (htw z)))).getD j 1 := by
    intro j c z ℓ hz
    set j' := Fin.cast (congrArg (fun p : Σ u v : List (Fin (𝐔).withMirrors.letters),
      C1Front (𝐔).withMirrors.signature u v => p.2.2.holes) hdec.symm).symm j with hj'
    set jE : Fin (c1FrontOf b ((𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ))))
        eb₀))).holes :=
      Fin.cast (congrArg (fun x => (c1FrontOf b x).holes) hE).symm j' with hjE
    have hsig := c1Front_sigma (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) b ρ hE
      (labelsToMirrors_dropLab (𝐔) (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) eb₀ (labP z).2.2)
          (frontOfNums v (numsAt (N z) (fvp p)))
      (frontOfNums_letters _ _) jE
    have hjlt : jE.1 < (bodyDiscPaths b).length := by
      exact lt_of_lt_of_eq j'.isLt hlen
    have hx : (bodyDiscPaths b)[jE.1]? = some (plusHolePath X b j.1) := by
      rw [List.getElem?_eq_getElem hjlt]
      change some _ = some ((bodyDiscPaths b).getD jE.1 _)
      rw [List.getD_eq_getElem _ _ hjlt]
    have hkey : plusC1InnerKey X b p ρ j c = ((plusHolePath X b j.1).1, p ++ Step.compR :: (plusHolePath X b j.1).2,
        (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity
            ((𝐔).toMirrors eΛ)))) eb₀))) jE, c)) := by
      have hlift : c1FrontLifts (𝐓𝐋𝐔).σ ρ (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2 j =
          c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity
              ((𝐔).toMirrors eΛ)))) eb₀))) jE :=
        (c1FrontLifts_cast (𝐓𝐋𝐔).σ ρ hdec.symm j).trans hsig.1.symm
      unfold plusC1InnerKey
      rw [hlift]
    have hG := plusKeyDiscSumOn_c1_inner X hid frZ dfl cq (words := words) r₀ t b p hd eb₀ (fun z => (labP z).2.2) hb
      (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) hPb hfit leaf capV N fvp hfr hlook ρ jE (plusHolePath X
          b j.1) hx c (hkey ▸ hexj j c) hz
    have hL : c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ
        z).2.2 (tw z) (htw z) =
        c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _) := by
      rw [c1LocalOf_tw_eq b _ (μ z).2.2 (htw' z) (htw z) (frontOfNums_letters _ _), hμ z]
      rfl
    have hF : c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ
        z).2.2 =
        c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2)) := by
      rw [hμ z]
    have hR := c1FrontRows_cast (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ hdec.symm
      (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2
          (tw z) (htw z))
      (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2) j
    have hT := c1FrontTops_cast hdec.symm (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors
        eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2 (tw z) (htw z)) j
    have hLF : ∀ c, c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity
        ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2
            (tw z) (htw z))
        (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ
            z).2.2) j' c =
        c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity
            ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _))
        (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))) j' c := fun c =>
      congrArg₂ (fun L F => c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ _ L F j' c) hL hF
    have hLT : c1FrontTops (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ))))
        ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2
            (tw z) (htw z)) j' =
        c1FrontTops (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _)) j' :=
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
    have h1 : plusC1InnerVOn X hid frZ dfl cq (words := words) r₀ t b p ρ j c z =
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).val ℓ := by
      unfold plusC1InnerVOn
      rw [hℓ]
      rfl
    exact h1.trans (key j c z ℓ hℓ).1
  · obtain ⟨ℓ, hℓ⟩ := hdom z hz
    have h1 : plusC1InnerTopOn X hid frZ dfl cq (words := words) r₀ t b p ρ c₀ j z =
        (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c₀) (words := words)).top ℓ := by
      unfold plusC1InnerTopOn
      rw [hℓ]
      rfl
    exact h1.trans (key j c₀ z ℓ hℓ).2

end SymPlGH.Paper.Section14Record
