module

public import SymPlGH.Paper.Section14PlusC1InnerRule1On
public import SymPlGH.Paper.Section14PlusTableRootGate
public import SymPlGH.Paper.Section14PlusFoldRootRead
public import SymPlGH.Paper.Section14PlusDiscRunRoots

/-!
# The value of a key of Rule 1 of the list at the root with seams, at the tuples of an input (proof of Lemma 14.36)

At an input with the closed text `tT` (`plusFoldText x = some ⟨r, tT⟩`) and the data `rd` of the root, a tuple `z` of the
table of the input is a tuple of `tT` (`plusFoldTupleT`), carried to the closed text of the data of the root by its
bridge (`plusFoldTupleD`). The domain of the fold is `Inv` of `tT` there (`plusFoldDom_seam`), and the value with the root
gate of the key at the position `t` of the list at the root with seams is the value of that key at the labels of the
data of the root (`plusGateVal_seam`). At a key of Rule 1 this is `Λ_𝐥` on the code of its body
(`plusC1_hval_seam`, the fact `hval` of `SafeC1Facts`), and the facts `C1InnerValsHyp` and `C1InnerTopsHyp` hold at the
values and top labels of the keys of the discs of the body (`plusC1_inner_tops_seam`).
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

/-! ## The tuples of an input at its closed text -/

/-- **A tuple of the table of an input is a tuple of its closed text.** -/
def plusFoldTupleT {x : Input D} {r : Record} {tT : PlusClosedText X Cp r} (hT : plusFoldText X S x = some ⟨r, tT⟩)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) : PlusTextTuple X r tT :=
  cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z

theorem plusTextDom_aux (words : List GroupWordNode) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) {r : Record} {tT : PlusClosedText X Cp r}
      (hT : o = some ⟨r, tT⟩) (z : Fin (plusTextArity X o) → Fin 𝐝),
      plusTextDom X words o z ↔ plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words
        (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)
  | _, _, _, rfl, _ => Iff.rfl

/-- **The domain of the fold at an input is `Inv` of its closed text.** -/
theorem plusFoldDom_seam (words : List GroupWordNode) {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusFoldDom X S words x z ↔
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words (plusFoldTupleT X S hT z) :=
  plusTextDom_aux X words _ hT z

theorem plusTextVal_aux {κ : Type}
    (G : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → (𝐌).PRow)
    (k : κ) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) {r : Record} {tT : PlusClosedText X Cp r}
      (hT : o = some ⟨r, tT⟩) (z : Fin (plusTextArity X o) → Fin 𝐝) (n : Option (PlusTextLabels X o)),
      plusTextNames X o z = n →
      (match n with
        | some ℓ => plusTextValOf X G o k ℓ
        | none => 0) =
      (plusLab (runWs X Cp r) tT.hE (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)).elim 0
        (G r tT k)
  | _, r, tT, rfl, z, n, h => by
      subst h
      simp only [plusTextNames, plusTextValOf, cast_eq]
      cases plusLab (runWs X Cp r) tT.hE z <;> rfl

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
  (ω₀ : 𝐎) (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)

/-- **A tuple of the table of an input carried to the closed text of the data of the root** by its bridge. -/
def plusFoldTupleD {x : Input D} {r : Record} {tT : PlusClosedText X Cp r} (hT : plusFoldText X S x = some ⟨r, tT⟩)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) : (rd x r tT).tD.Tuple :=
  (rd x r tT).B.tuple (plusFoldTupleT X S hT z)

/-- The values of the keys with the root gate, read at the data of the root, at the list at the root with seams. -/
local notation "𝐕𝐬" => plusGateVal X S (plusRunDisc' X S (plusSeamCands X)) (plusRunLeaf X)
  (plusRunStations' X S (plusSeamCands X)) ω₀
  (fun x k => plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X S x) k) topOk

set_option maxHeartbeats 4000000 in
/-- **The value with the root gate of a key of the list at the root with seams** at a tuple of an input is the value of
the key at the labels of the data of the root named by the tuple of the closed text, zero where it names none. -/
theorem plusGateVal_seam {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    𝐕𝐬 x t z = (plusLab (runWs X Cp r) tT.hE (plusFoldTupleT X S hT z)).elim 0 (fun ℓ =>
      plusRootValOn X frZ dfl r (rd x r tT).tD (𝐋' x)[t] ((rd x r tT).relabel ℓ) (words := words)) := by
  have hk : (plusGateKeys (plusRunDisc' X S (plusSeamCands X)) (plusRunLeaf X)
      (plusRunStations' X S (plusSeamCands X)) x).getD t none = some ((𝐋' x)[t]) := by
    unfold plusGateKeys
    rw [List.getD_append _ _ _ _ (by rw [List.length_map]; exact ht),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]
    rfl
  unfold plusGateVal
  rw [hk]
  have h := plusTextVal_aux X (plusRootReadVal X frZ dfl rd x (words := words)) (𝐋' x)[t] _ hT z (plusFoldNames X S x z) rfl
  revert h
  rcases plusFoldNames X S x z with _ | ℓ <;> exact id

/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD

set_option maxHeartbeats 8000000 in
/-- **The fact `hval` of `SafeC1Facts` at a key of Rule 1 of the list at the root with seams** (Lemma 14.50, in the proof
of Lemma 14.36): at an input with the closed text `tT`, at the key at the position `t` whose disc `.local p (some l) b`
stands in the closed text of the data of the root (data `hex.choose`) with the expansion `comp eΛ₀ eb₀`, a front of old
letters and the legs of `b` on listed letters, with `Q` the colour coordinates of that text shifted to the disc and the
code `(arrBodyItems b, [[]])`, when the bridge carries the tuples of `Inv` naming labels to tuples naming their
relabelling, at every tuple of the domain of the fold the value of the key with the root gate is `Λ_𝐥` at the lift and
the block of the key, at the labels `μ z = c1PlusMu Q` of the composite carried from the labels of the disc at the
carried tuple and the front numbers `tw z` of the key there. -/
theorem plusC1_hval_seam {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length)
    {p : Word} {l : Term Letter 𝐀𝐏} {b : Body Letter 𝐀𝐏} (hδ : (𝐋' x)[t].1 = .local p (some l) b)
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋' x)[t])
    {w : List (Fin (𝐔).letters)} (eΛ₀ : Expr (𝐔).signature hex.choose.u w)
    (eb₀ : Expr (𝐔).signature w hex.choose.v) (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀)
    (hfront : ∀ a ∈ hex.choose.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hlegs : Body.LegsListed (concreteCat X) b) (Q : ℕ → Bool)
    (hQ : ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ₀)))) ((𝐔).toMirrors eb₀)) =
      some (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]]))
    (hrel : ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ))
    (μ : (Fin (plusFoldArity X S x) → Fin 𝐝) → Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors (Expr.comp eΛ₀ eb₀))))
    (hμ : ∀ z, μ z = dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀) (dropLab Q (Expr.comp eΛ₀ eb₀)
      (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab (plusFoldTupleD X S rd hT z)))))
    (tw : (Fin (plusFoldArity X S x) → Fin 𝐝) → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = hex.choose.v)
    (htw' : ∀ z, tw z = frontOfNums hex.choose.v (frZ r (𝐭𝐃 x r tT) (𝐋' x)[t] (plusFoldTupleD X S rd hT z))) :
    ∀ z, plusFoldDom X S words x z →
      𝐕𝐬 x t z = rule1Lam (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐚𝐜𝐭) (𝐋' x)[t].2.2.1 (𝐋' x)[t].2.2.2
        (c1KeyLam 𝐡𝐰 𝐥𝐰 b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ₀)) _ harr)
        (c1KeyMuLam 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z)) (c1KeyTop _ _ (μ z))
        (decodeArr _ (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).2.2
        (c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z) (tw z) (htw z))
        (c1Vals (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐋' x)[t].2.2.1 (𝐋' x)[t].2.2.2
          (decodeArr _ (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).2.2
          (c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z) (tw z) (htw z)) (c1KeyFill 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z))) := by
  intro z hz
  rw [plusGateVal_seam X S frZ dfl rd ω₀ topOk hT ht z]
  have hd := (plusFoldDom_seam X S words hT z).mp hz
  obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
  rw [hℓ]
  exact plusKeyDiscSumOn_val_rule1 X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex hδ eΛ₀ eb₀ he₀ hfront hlegs Q hQ
    harr (hrel _ _ hd hℓ) (μ z) (hμ z) (tw z) (htw z) (htw' z)

set_option maxHeartbeats 16000000 in
/-- **The facts `hinner` and `htops` of `SafeC1Facts` at a key of Rule 1 of the list at the root with seams** (Lemma
14.50, in the proof of Lemma 14.36): at the data of `plusC1_hval_seam`, the factors of `eb₀` having the fronts of the
items of the body, the front numbers of the keys read at the coordinates `fvp` of their positions (those of the discs of
the body given by the construction), and the keys of the discs of the body standing in the closed text of the data of
the root at every station: at the tuples of the domain of the fold, the values of the keys of the discs of the body at
the carried tuples (`plusC1InnerVOn`) are the station rows of the discs of the filling, and their top labels at a
station `c₀` (`plusC1InnerTopOn`) are the lists of the holes of the reduced items. -/
theorem plusC1_inner_tops_seam {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length)
    {b : Body Letter 𝐀𝐏}
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋' x)[t])
    {w : List (Fin (𝐔).letters)} (eΛ₀ : Expr (𝐔).signature hex.choose.u w)
    (eb₀ : Expr (𝐔).signature w hex.choose.v) (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀)
    (hfit : BodyFits List.length b eb₀) (Q : ℕ → Bool)
    (hQ : ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o))
    (harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ₀)))) ((𝐔).toMirrors eb₀)) =
      some (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]]))
    (leaf : Disc Letter 𝐀𝐏 → Bool) (capV : List Step → Disc Letter 𝐀𝐏 → List ℕ)
    (N : (𝐭𝐃 x r tT).Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a)) (fvp : List Step → List ℕ)
    (hfr : ∀ (k' : PlusDiscKey X) z, frZ r (𝐭𝐃 x r tT) k' z = numsAt (N z) (fvp k'.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV ((𝐋' x)[t].2.1 ++ [Step.compR]) (fvp (𝐋' x)[t].2.1) b,
      fvp y.1 = y.2)
    (c₀ : Fin (𝐌).blocks)
    (hexj : ∀ j c', ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT))
      (plusC1InnerKey X b (𝐋' x)[t].2.1 (𝐋' x)[t].2.2.1
        (a := (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]])) j c'))
    (hrel : ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ))
    (μ : (Fin (plusFoldArity X S x) → Fin 𝐝) → Expr.Labels 𝐏 (𝐫𝐝) (dropReads Q ((𝐔).toMirrors (Expr.comp eΛ₀ eb₀))))
    (hμ : ∀ z, μ z = dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀) (dropLab Q (Expr.comp eΛ₀ eb₀)
      (cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab (plusFoldTupleD X S rd hT z)))))
    (tw : (Fin (plusFoldArity X S x) → Fin 𝐝) → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = hex.choose.v)
    (htw' : ∀ z, tw z = frontOfNums hex.choose.v (frZ r (𝐭𝐃 x r tT) ((𝐋' x)[t]) (plusFoldTupleD X S rd hT z))) :
    C1InnerValsHyp (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) (plusFoldDom X S words x) ((𝐋' x)[t]).2.2.1
        (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]
        (fun z => c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z) (tw z) (htw z))
        (fun z => c1KeyFill 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z))
        (fun j c' z => plusC1InnerVOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
          ((𝐋' x)[t]).2.1 ((𝐋' x)[t]).2.2.1 (a := (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]])) j c'
          (plusFoldTupleD X S rd hT z)) ∧
      C1InnerTopsHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) (plusFoldDom X S words x) ((𝐋' x)[t]).2.2.1
        (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]
        (fun z => c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr (μ z) (tw z) (htw z))
        (fun j z => plusC1InnerTopOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
          ((𝐋' x)[t]).2.1 ((𝐋' x)[t]).2.2.1 c₀ (a := (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b, [[]])) j
          (plusFoldTupleD X S rd hT z)) :=
  plusC1_inner_tops_rule1 X (plusHidOn X) frZ dfl (plusColourCoordsOn X) (words := words) hex eΛ₀ eb₀ he₀ hfit Q hQ
    harr leaf capV N fvp hfr hlook c₀ hexj (plusFoldDom X S words x) (plusFoldTupleD X S rd hT)
    (fun z hz => by
      have hd := (plusFoldDom_seam X S words hT z).mp hz
      obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
      exact ⟨_, hrel _ _ hd hℓ⟩)
    μ hμ tw htw htw'

end SymPlGH.Paper.Section14Record
