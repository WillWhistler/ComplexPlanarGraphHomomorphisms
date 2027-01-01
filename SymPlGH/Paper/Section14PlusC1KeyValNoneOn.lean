module

public import SymPlGH.Paper.Section14PlusC1SeamFoldVals
public import SymPlGH.Paper.Section14PlusDiscRule1None
public import SymPlGH.Paper.Section14PlusC1DecodeNone
public import SymPlGH.Paper.Section14PlusC1InnerNoneOn

/-!
# The value of a key of Rule 1 without a local tensor (Lemma 14.50, in the proof of Lemma 14.36)

A disc (C1) `.local p none b` of `D⁺` is Rule 1 with the identity as its local tensor. At a closed text, at a key whose
disc is such a disc standing in the text, with `Q` the colour coordinates of the text shifted to the disc and the code
`(arrBodyItems b, [[]])` of the arrangement of `b` on the expansion of the disc read with mirrors, the readers at `Q`
replaced, the value of the key at the labels a tuple names is `Λ_𝐥` on the decoded arrangement with the identity local
tensor, the top label of the composite and the local labels and the filling of the decoded arrangement
(`plusKeyDiscSumOn_val_rule1_none`); at the tuples of an input, at a key of the list at the root with seams
(`plusC1_hval_seam_none`, the fact `hval` of `SafeC1Facts`).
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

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




/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X S (plusSeamCands X) x
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

/-- **`Λ_𝐥` with the identity local tensor on an arrangement is `Λ_𝐥` on an equal arrangement**, with the local labels
and the filling read along the equality. -/
theorem rule1Lam_id_transport {D' : Σ w v : List (Fin (𝐔).letters), C1Front 𝐄 w v} {w v : List (Fin (𝐔).letters)}
    {F : C1Front 𝐄 w v} (hD : D' = ⟨w, v, F⟩) (ρ : Equiv.Perm 𝐕) (c : Fin (𝐌).blocks) (k : 𝐏)
    (lab : F.Local (𝐫𝐝) 𝐏) (x : F.Filling (𝐫𝐝) 𝐏) :
    rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) ρ c (Expr.id D'.1) (1 : 𝐏) k D'.2.2
        (cast (congrArg (fun p : Σ u v : List (Fin (𝐔).letters), C1Front 𝐄 u v => p.2.2.Local (𝐫𝐝) 𝐏) hD.symm) lab)
        (c1Vals (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ c D'.2.2
          (cast (congrArg (fun p : Σ u v : List (Fin (𝐔).letters), C1Front 𝐄 u v => p.2.2.Local (𝐫𝐝) 𝐏) hD.symm) lab)
          (cast (congrArg (fun p : Σ u v : List (Fin (𝐔).letters), C1Front 𝐄 u v => p.2.2.Filling (𝐫𝐝) 𝐏) hD.symm)
            x)) =
      rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) ρ c (Expr.id w) (1 : 𝐏) k F lab
        (c1Vals (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ c F lab x) := by
  subst hD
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

set_option maxHeartbeats 8000000 in
/-- **The value of a key of Rule 1 without a local tensor at a closed text** (the fact `hval` of `SafeC1Facts`, Lemma
14.50): at a key whose disc `.local p none b` stands in the closed text (data `hex.choose`) with a front of old letters,
with `Q` the colour coordinates of the text shifted to the disc and the code `(arrBodyItems b, [[]])` of the
arrangement of `b` on the expansion read with mirrors with the readers at `Q` replaced, at the labels `ℓ` a tuple `z`
names, the value of the key is `Λ_𝐥` at the lift and the block of the key with the identity local tensor, the top label
of the composite, and the local labels and the filling of the decoded arrangement at the labels `μ` of the expansion
carried from the labels of the disc at `z` and the front numbers `tw` of the key at `z`. -/
theorem plusKeyDiscSumOn_val_rule1_none {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {p : Word} {b : Body Letter 𝐀𝐏}
    (hk : k.1 = .local p none b)
    (hfront : ∀ a ∈ hex.choose.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (Q : ℕ → Bool) (hQ : ∀ i, Q i = cq r₀ t (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads Q ((𝐔).toMirrors hex.choose.e)) =
      some (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b, [[]]))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ((concreteCat X).plusProgram r₀.program) t.hE z = some ℓ)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors hex.choose.e)))
    (hμ : μ = dropMirrorLab (𝐔) Q hex.choose.e (dropLab Q hex.choose.e (hex.choose.lab z)))
    (tw : TSel (𝐫𝐝)) (htw : tw.letters = hex.choose.v) (htw' : tw = frontOfNums hex.choose.v (frZ r₀ t k z)) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
      rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) k.2.2.1 k.2.2.2
        (Expr.id (decodeArr 𝐄 (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]).1) (1 : 𝐏)
        (Expr.top (dropReads Q ((𝐔).toMirrors hex.choose.e)) μ)
        (decodeArr 𝐄 (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]).2.2
        (c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr μ tw htw)
        (c1Vals (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 k.2.2.2
          (decodeArr 𝐄 (arrBodyItems (concreteCat X) r₀.program 𝐥𝐨 b) [[]]).2.2
          (c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr μ tw htw) (c1NoneFill 𝐡𝐰 𝐥𝐰 b _ harr μ)) := by
  have hQe : Q = fun i => cq r₀ t (i + hex.choose.o) := funext hQ
  subst hQe hμ htw'
  have hE := hex.choose_spec.1
  simp only [plusKeyFlat, hk] at hE
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl cq hex hz]
  refine (stationRow_cast (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
    (toMirrors_dropReads (𝐔) (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e) _ _ _ _).trans ?_
  obtain ⟨-, H⟩ := plusDisc_rule1_none X (routeTyping X) (concExtra X) (concreteCat X) r₀.program p b hE hfront
  refine (H (fun i => cq r₀ t (i + hex.choose.o)) k.2.2.1 k.2.2.2 _ _ _).trans ?_
  have hone : plusAct X (routeTyping X) (concExtra X) (nodeTwist (𝐓𝐋𝐔).σ hex.choose.u hex.choose.v k.2.2.1)
      (Expr.top (readers := 𝐫𝐝) (Expr.id (S := (𝐔).withMirrors.signature) hex.choose.u) (1 : 𝐏)) = 1 :=
    RecordDatum.act_one_right (plusTD_laws X (routeTyping X) (concExtra X))
      (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _
  rw [hone, mul_one]
  exact (rule1Lam_id_transport X (arrOf_decode 𝐡𝐰 𝐥𝐰 b _ harr) k.2.2.1 k.2.2.2 _ _ _).symm

variable (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
  (ω₀ : 𝐎) (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)

/-- The values of the keys with the root gate, read at the data of the root, at the list at the root with seams. -/
local notation "𝐕𝐬" => plusGateVal X S (plusRunDisc' X S (plusSeamCands X)) (plusRunLeaf X)
  (plusRunStations' X S (plusSeamCands X)) ω₀
  (fun x k => plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X S x) k) topOk

/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD

set_option maxHeartbeats 8000000 in
/-- **The fact `hval` of `SafeC1Facts` at a key of Rule 1 without a local tensor of the list at the root with seams**
(Lemma 14.50, in the proof of Lemma 14.36): as `plusC1_hval_seam`, at a key whose disc is `.local p none b`, with the
identity local tensor, the top label of the composite and the local labels and the filling of the decoded arrangement
at the labels `μ z` of the expansion carried from the labels of the disc at the carried tuple. -/
theorem plusC1_hval_seam_none {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length)
    {p : Word} {b : Body Letter 𝐀𝐏} (hδ : (𝐋' x)[t].1 = .local p none b)
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋' x)[t])
    (hfront : ∀ a ∈ hex.choose.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (Q : ℕ → Bool) (hQ : ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads Q ((𝐔).toMirrors hex.choose.e)) =
      some (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]]))
    (hrel : ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ))
    (μ : (Fin (plusFoldArity X S x) → Fin 𝐝) → Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors hex.choose.e)))
    (hμ : ∀ z, μ z = dropMirrorLab (𝐔) Q hex.choose.e (dropLab Q hex.choose.e
      (hex.choose.lab (plusFoldTupleD X S rd hT z))))
    (tw : (Fin (plusFoldArity X S x) → Fin 𝐝) → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = hex.choose.v)
    (htw' : ∀ z, tw z = frontOfNums hex.choose.v (frZ r (𝐭𝐃 x r tT) (𝐋' x)[t] (plusFoldTupleD X S rd hT z))) :
    ∀ z, plusFoldDom X S words x z →
      𝐕𝐬 x t z = rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) (𝐋' x)[t].2.2.1 (𝐋' x)[t].2.2.2
        (Expr.id (decodeArr 𝐄 (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).1) (1 : 𝐏)
        (Expr.top (dropReads Q ((𝐔).toMirrors hex.choose.e)) (μ z))
        (decodeArr 𝐄 (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).2.2
        (c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr (μ z) (tw z) (htw z))
        (c1Vals (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐋' x)[t].2.2.1 (𝐋' x)[t].2.2.2
          (decodeArr 𝐄 (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).2.2
          (c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr (μ z) (tw z) (htw z)) (c1NoneFill 𝐡𝐰 𝐥𝐰 b _ harr (μ z))) := by
  intro z hz
  rw [plusGateVal_seam X S frZ dfl rd ω₀ topOk hT ht z]
  have hd := (plusFoldDom_seam X S words hT z).mp hz
  obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
  rw [hℓ]
  exact plusKeyDiscSumOn_val_rule1_none X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex hδ hfront Q hQ harr
    (hrel _ _ hd hℓ) (μ z) (hμ z) (tw z) (htw z) (htw' z)

set_option maxHeartbeats 16000000 in
/-- **The facts `hinner` and `htops` of `SafeC1Facts` at a key of Rule 1 without a local tensor of the list at the root
with seams** (Lemma 14.50, in the proof of Lemma 14.36): at the data of `plusC1_hval_seam_none`, the factors of the
expansion of the disc having the fronts of the items of the body, the front numbers of the keys read at the coordinates
`fvp` of their positions, and the keys of the discs of the body standing in the closed text of the data of the root at
every station: at the tuples of the domain of the fold, the values of the keys of the discs of the body at the carried
tuples (`plusC1InnerVOnNone`) are the station rows of the discs of the filling, and their top labels at a station `c₀`
(`plusC1InnerTopOnNone`) are the lists of the holes of the reduced items. -/
theorem plusC1_inner_tops_seam_none {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length) {b : Body Letter 𝐀𝐏}
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋' x)[t])
    (hfit : BodyFits List.length b hex.choose.e) (Q : ℕ → Bool)
    (hQ : ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads Q ((𝐔).toMirrors hex.choose.e)) =
      some (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]]))
    (leaf : Disc Letter 𝐀𝐏 → Bool) (capV : List Step → Disc Letter 𝐀𝐏 → List ℕ)
    (N : (𝐭𝐃 x r tT).Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a)) (fvp : List Step → List ℕ)
    (hfr : ∀ (k' : PlusDiscKey X) z, frZ r (𝐭𝐃 x r tT) k' z = numsAt (N z) (fvp k'.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (𝐋' x)[t].2.1 (fvp (𝐋' x)[t].2.1) b, fvp y.1 = y.2)
    (c₀ : Fin (𝐌).blocks)
    (hexj : ∀ j c', ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT))
      (plusC1InnerKeyNone X b (𝐋' x)[t].2.1 (𝐋' x)[t].2.2.1
        (a := (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]])) j c'))
    (hrel : ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ))
    (μ : (Fin (plusFoldArity X S x) → Fin 𝐝) → Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors hex.choose.e)))
    (hμ : ∀ z, μ z = dropMirrorLab (𝐔) Q hex.choose.e (dropLab Q hex.choose.e
      (hex.choose.lab (plusFoldTupleD X S rd hT z))))
    (tw : (Fin (plusFoldArity X S x) → Fin 𝐝) → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = hex.choose.v)
    (htw' : ∀ z, tw z = frontOfNums hex.choose.v (frZ r (𝐭𝐃 x r tT) (𝐋' x)[t] (plusFoldTupleD X S rd hT z))) :
    C1InnerValsHyp (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) (plusFoldDom X S words x) (𝐋' x)[t].2.2.1
        (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]
        (fun z => c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr (μ z) (tw z) (htw z)) (fun z => c1NoneFill 𝐡𝐰 𝐥𝐰 b _ harr (μ z))
        (fun j c' z => plusC1InnerVOnNone X (plusHidOn X) frZ dfl (plusColourCoordsOn X) (words := words) r
          (𝐭𝐃 x r tT) b (𝐋' x)[t].2.1 (𝐋' x)[t].2.2.1 (a := (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]])) j c'
          (plusFoldTupleD X S rd hT z)) ∧
      C1InnerTopsHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) (plusFoldDom X S words x) (𝐋' x)[t].2.2.1
        (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]
        (fun z => c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr (μ z) (tw z) (htw z))
        (fun j z => plusC1InnerTopOnNone X (plusHidOn X) frZ dfl (plusColourCoordsOn X) (words := words) r
          (𝐭𝐃 x r tT) b (𝐋' x)[t].2.1 (𝐋' x)[t].2.2.1 c₀ (a := (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]])) j
          (plusFoldTupleD X S rd hT z)) :=
  plusC1_inner_tops_none X (plusHidOn X) frZ dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
    (𝐋' x)[t].2.1 hex.choose.e hex.choose.lab hex.choose_spec.2 Q hQ hfit leaf capV N fvp hfr hlook
    (𝐋' x)[t].2.2.1 𝐡𝐰 𝐥𝐰 harr c₀ hexj (plusFoldDom X S words x) (plusFoldTupleD X S rd hT)
    (fun z hz => by
      have hd := (plusFoldDom_seam X S words hT z).mp hz
      obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
      exact ⟨_, hrel _ _ hd hℓ⟩)
    μ (fun z => (hμ z).trans (dropLab_toMirrors_eq_cast (𝐔) Q hex.choose.e _).symm) tw htw
    (fun z => (htw' z).trans (by rw [hfr]))

end SymPlGH.Paper.Section14Record
