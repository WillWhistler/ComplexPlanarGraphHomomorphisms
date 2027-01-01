module

public import SymPlGH.Paper.Section14PlusKeyInnerC1On
public import SymPlGH.Paper.Section14PlusDiscC1PlusVal
public import SymPlGH.Paper.Section14PlusDiscC1KeyValOn
public import SymPlGH.Paper.Section14PlusDiscC1DecodePlus
public import SymPlGH.Paper.Section14PlusC1ArrSem

/-!
# The value of a key of Rule 1 at a closed text as `Λ_𝐥` on the code of its body (Lemma 14.50, in the proof of
Lemma 14.36)

At a closed text `t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c`, let a key carry a disc (C1)
`.local p (some l) b` standing in the closed expression (data `d`). The expansion of the disc is a composite
`comp eΛ₀ eb₀` of the expansions of `l` and of `b` (`plusKeyC1_split`). Read with mirrors, with the readers at the colour
coordinates `Q` replaced, the arrangement of `b` has the code `(arrBodyItems b, [[]])` (`plusC1Body_arrOf`). At the
labels named by a tuple, the value of the key with the colour summands summed is `Λ_𝐥` on the decoded arrangement, at
the labels `c1PlusMu Q` of the composite carried from the labels of the disc and the front numbers of the key
(`plusKeyDiscSumOn_val_rule1`): the fact `hval` of `SafeC1Facts`.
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

section Split

variable {n : ℕ} {S : CouponSignature n} {X₀ : CompressedExpansion S} {ws₀ : WordProgram}

/-- **The expansion of a composite is the composite of the expansions**, read at the ports of the expansion. -/
theorem expandVars_comp_split_sigma {f g : CExpr S} (E : Σ u v, Expr S u v) {ps : List ℕ}
    (h : CExpr.expandVars X₀ ws₀ (.comp f g) = some (E, ps)) :
    ∃ (w : List (Fin n)) (ef : Expr S E.1 w) (eg : Expr S w E.2.1) (pf pg : List ℕ),
      CExpr.expandVars X₀ ws₀ f = some (⟨E.1, w, ef⟩, pf) ∧ CExpr.expandVars X₀ ws₀ g = some (⟨w, E.2.1, eg⟩, pg) ∧
        E.2.2 = Expr.comp ef eg := by
  obtain ⟨u, v, w, ef, eg, pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv h
  exact ⟨v, ef, eg, pf, pg, hf, hg, rfl⟩

end Split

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

/-! ## The labels carried along an equality of expressions -/

/-- **The station row on the expansion read with mirrors, with readers replaced afterwards, at labels of the
expansion, carried along an equality of expressions.** -/
theorem stationRow_dropMirror_congr (Q : ℕ → Bool) {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v}
    (h : e = e') (l : Expr.Labels 𝐏 (𝐫𝐝) e) (ρ : Equiv.Perm 𝐕) (tw : TSel (𝐫𝐝)) (htw : tw.letters = v)
    (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ (dropReads Q ((𝐔).toMirrors e))
        (dropMirrorLab (𝐔) Q e (dropLab Q e l)) tw htw c =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ (dropReads Q ((𝐔).toMirrors e'))
        (dropMirrorLab (𝐔) Q e' (dropLab Q e' (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) h) l))) tw htw c := by
  subst h
  rfl

/-! ## The expansion of a key of Rule 1 -/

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

set_option maxHeartbeats 4000000 in
/-- **The expansion of the disc (C1) of a key standing in a closed text is a composite** of the expansions of its local
tensor and of its body. -/
theorem plusKeyC1_split {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {p : Word} {l : Term Letter 𝐀𝐏}
    {b : Body Letter 𝐀𝐏} (hk : k.1 = .local p (some l) b) :
    ∃ (w : List (Fin (𝐔).letters)) (eΛ : Expr (𝐔).signature hex.choose.u w)
      (eb : Expr (𝐔).signature w hex.choose.v) (pΛ pb : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
          (flatten (concreteCat X) r₀.program l) = some (⟨hex.choose.u, w, eΛ⟩, pΛ) ∧
        CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
          (flatten (concreteCat X) r₀.program (b.term (plusKinds (concreteCat X) r₀.program))) =
            some (⟨w, hex.choose.v, eb⟩, pb) ∧
        hex.choose.e = Expr.comp eΛ eb := by
  have h := hex.choose_spec.1
  simp only [plusKeyFlat, hk] at h
  exact expandVars_comp_split_sigma ⟨hex.choose.u, hex.choose.v, hex.choose.e⟩ h

set_option maxHeartbeats 4000000 in
/-- **The code of the arrangement of a body of `D⁺` survives the replacement of readers**: read with mirrors, with the
readers at `Q` replaced, the arrangement of `b` on the body of a composite has the code `(arrBodyItems b, [[]])`. -/
theorem plusC1Body_arrOf (r₀ : Record) (b : Body Letter 𝐀𝐏) {u w v : List (Fin (𝐔).letters)}
    (eΛ : Expr (𝐔).signature u w) {eb : Expr (𝐔).signature w v} {pb : List ℕ}
    (heb : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (b.term (plusKinds (concreteCat X) r₀.program))) = some (⟨w, v, eb⟩, pb))
    (hlegs : Body.LegsListed (concreteCat X) b) (hwords : BodyDiscWords (concreteCat X) r₀.program b)
    (Q : ℕ → Bool) :
    arrOf (arrHw0 (n := (𝐔).letters)) (arrLw0 (n := (𝐔).letters)) b (c1PlusBody Q eΛ eb) =
      some (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]]) :=
  arrOf_dropReads (arrHw0 (n := (𝐔).letters)) (arrLw0 (n := (𝐔).letters)) b ((𝐔).toMirrors eb)
    (plus_arrOf_eq (concreteCat X) r₀.program b heb hlegs hwords) _

set_option maxHeartbeats 8000000 in
/-- **The value of a key of Rule 1 at a closed text is `Λ_𝐥` on the code of its body** (the fact `hval` of
`SafeC1Facts`, Lemma 14.50): at a key whose disc `.local p (some l) b` stands in the closed text (data `hex.choose`),
whose expansion is `comp eΛ₀ eb₀` with a front of old letters and the legs of `b` on listed letters, with `Q` the colour
coordinates of the text shifted to the disc and the code `(arrBodyItems b, [[]])` of the arrangement of `b`, at the
labels `ℓ` a tuple `z` names, the value of the key with the colour summands summed is `Λ_𝐥` at the lift and the block
of the key, on the local tensor of the code, at the labels `μ = c1PlusMu Q` of the composite carried from the labels
of the disc at `z` and the front numbers of the key at `z`. -/
theorem plusKeyDiscSumOn_val_rule1 {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {p : Word} {l : Term Letter 𝐀𝐏}
    {b : Body Letter 𝐀𝐏} (hk : k.1 = .local p (some l) b) {w : List (Fin (𝐔).letters)}
    (eΛ₀ : Expr (𝐔).signature hex.choose.u w) (eb₀ : Expr (𝐔).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀)
    (hfront : ∀ a ∈ hex.choose.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hlegs : Body.LegsListed (concreteCat X) b) (Q : ℕ → Bool) (hQ : ∀ i, Q i = cq r₀ t (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ₀)))) ((𝐔).toMirrors eb₀)) =
      some (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]]))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ((concreteCat X).plusProgram r₀.program) t.hE z = some ℓ)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors (Expr.comp eΛ₀ eb₀))))
    (hμ : μ = dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀)
      (dropLab Q (Expr.comp eΛ₀ eb₀) (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab z))))
    (tw : TSel (𝐫𝐝)) (htw : tw.letters = hex.choose.v) (htw' : tw = frontOfNums hex.choose.v (frZ r₀ t k z)) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
      rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) k.2.2.1 k.2.2.2
        (c1KeyLam 𝐡𝐰 𝐥𝐰 b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ₀)) _ harr)
        (c1KeyMuLam 𝐡𝐰 𝐥𝐰 b _ _ harr μ) (c1KeyTop _ _ μ)
        (decodeArr _ (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]).2.2
        (c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr μ tw htw)
        (c1Vals (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 k.2.2.2
          (decodeArr _ (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]).2.2
          (c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr μ tw htw) (c1KeyFill 𝐡𝐰 𝐥𝐰 b _ _ harr μ)) := by
  have hQe : Q = fun i => cq r₀ t (i + hex.choose.o) := funext hQ
  subst hQe hμ htw'
  have hE := hex.choose_spec.1
  simp only [plusKeyFlat, hk] at hE
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl cq hex hz]
  refine (stationRow_cast (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
    (toMirrors_dropReads (𝐔) (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e) _ _ _ _).trans ?_
  refine (stationRow_dropMirror_congr X (fun i => cq r₀ t (i + hex.choose.o)) he₀ (hex.choose.lab z) _ _ _ _).trans ?_
  obtain ⟨w', eΛ, eb, he', H⟩ := plusC1_hval X (routeTyping X) (concExtra X) (concreteCat X) r₀.program p l b hE
    hfront hlegs 𝐡𝐰 𝐥𝐰
  have hc : Expr.comp eΛ₀ eb₀ = Expr.comp eΛ eb := he₀.symm.trans he'
  obtain ⟨rfl, h1, h2⟩ := Expr.comp.inj hc
  cases h1
  cases h2
  obtain ⟨a, ha, H'⟩ := H (fun i => cq r₀ t (i + hex.choose.o))
  have hae : a = (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]]) := Option.some.inj (ha.symm.trans harr)
  subst hae
  exact H' _ _ _ _ _

end SymPlGH.Paper.Section14Record
