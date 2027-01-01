module

public import SymPlGH.Paper.Section14PlusC1SeamFoldVals
public import SymPlGH.Paper.Section14PlusDiscCOffFam

/-!
# The keys of the discs of the body of an entry of Rule 1 of the list at the root with seams (proof of Lemma 14.36)

A key of the pruned family of the disc with seams of the root stands in every closed text of the expansion of that disc,
at every station (`plusKeyValid_seam`): its term is the subterm of the root at its position. At an entry of Rule 1 of
the list, the discs of its body at the positions of their arms are keys of the pruned family (`plusChildKey_mem_seam`).

The lookup of the rows of the list is the index of a key by its position and station. A lookup before an entry is the
position of a key of the list; so the value with the root gate at the index of a key of the pruned family, looked up
before an entry, is the value of that key at the labels of the data of the root (`plusGateVal_seam_idx`). At the
tuples of the domain, this is the value of the key at the carried tuple (`plusKeyValOnT`,
`plusGateVal_seam_idx_dom`): the bridge from the codes of the candidate rows to the values of the keys of the discs of the
body.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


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
/-- The disc with seams of the root. -/
local notation "𝚫'" x => plusRunDisc' X S (plusSeamCands X) x

/-! ## The keys of the pruned family stand in the closed text -/

set_option maxHeartbeats 4000000 in
/-- **A key of the pruned family of the disc with seams of the root stands in a closed text of the expansion of that
disc**, at every station. -/
theorem plusKeyValid_seam {x : Input D} {r : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r.program) c}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program ((𝚫' x).term (plusKinds (concreteCat X) r.program))) =
        some (⟨[], [], t.E⟩, t.ps))
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {δ : Disc Letter 𝐀𝐏} {pp : List Step}
    (hm : (δ, pp) ∈ discPrunedFamily (plusRunLeaf X) (𝚫' x)) (ω : 𝐎) :
    ∃ d : PlusDiscAtDataOn X r t, d.Valid hidt (δ, pp, ω) :=
  plusDiscAtDataOn_exists X r t (δ, pp, ω) hidt _ hR
    (Section14Record.Disc.family_sub_term _ _ _ (mem_family_of_mem_discPruned _ _ _ hm)) rfl

/-- **A key of the list at the root with seams is a key of the pruned family.** -/
theorem plusListKey_mem_seam (x : Input D) {t : ℕ} (ht : t < (𝐋' x).length) :
    ((𝐋' x)[t].1, (𝐋' x)[t].2.1) ∈ discPrunedFamily (plusRunLeaf X) (𝚫' x) :=
  (mem_plusDiscList.mp (show ((𝐋' x)[t].1, (𝐋' x)[t].2.1, (𝐋' x)[t].2.2) ∈ 𝐋' x from List.getElem_mem ht)).1

/-! ## The value at the index of a key -/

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

/-- **The value of a key at a tuple of a closed text**: at the labels the tuple names, zero where it names none. -/
def plusKeyValOnT
    (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (cq : (r₀ : Record) → {ws : WordProgram} →
      {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} → ClosedTextOn X ws c → ℕ → Bool)
    (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (z : t.Tuple) : (𝐌).PRow :=
  (plusLab ws t.hE z).elim 0 fun ℓ => (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).val ℓ

/-- The values of the keys with the root gate, read at the data of the root, at the list at the root with seams. -/
local notation "𝐕𝐬" => plusGateVal X S (plusRunDisc' X S (plusSeamCands X)) (plusRunLeaf X)
  (plusRunStations' X S (plusSeamCands X)) ω₀
  (fun x k => plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X S x) k) topOk

/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD

set_option maxHeartbeats 4000000 in
/-- **A lookup before an entry is the position of a key of the list**: the key of the pruned family at the looked up
position and station. -/
theorem plusRunIndex'_key {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {δ : Disc Letter 𝐀𝐏} {pp : List Step}
    {ω : 𝐎} (hm : (δ, pp) ∈ discPrunedFamily (plusRunLeaf X) (𝚫' x))
    (hlt : plusRunIndex' X S (plusSeamCands X) x pp ω < t) :
    ∃ h : plusRunIndex' X S (plusSeamCands X) x pp ω < (𝐋' x).length,
      (𝐋' x)[plusRunIndex' X S (plusSeamCands X) x pp ω] = (δ, pp, ω) := by
  have hl : plusRunIndex' X S (plusSeamCands X) x pp ω < ((𝐋' x).map Prod.snd).length := by
    rw [List.length_map]; omega
  obtain ⟨e, he, hsnd⟩ := List.mem_map.mp (List.idxOf_lt_length_iff.mp hl)
  have h2 := (mem_plusDiscList.mp (show (e.1, e.2.1, e.2.2) ∈ 𝐋' x from he)).2
  rw [hsnd] at h2
  exact plusRunIndexG_mem X S (plusRunDisc' X S (plusSeamCands X)) (mem_plusDiscList.mpr ⟨hm, h2⟩)

set_option maxHeartbeats 4000000 in
/-- **The value with the root gate at a lookup before an entry** of a key of the pruned family is the value of that key at
the labels of the data of the root named by the tuple of the closed text. -/
theorem plusGateVal_seam_idx {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length) {δ : Disc Letter 𝐀𝐏}
    {pp : List Step} {ω : 𝐎} (hm : (δ, pp) ∈ discPrunedFamily (plusRunLeaf X) (𝚫' x))
    (hlt : plusRunIndex' X S (plusSeamCands X) x pp ω < t) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    𝐕𝐬 x (plusRunIndex' X S (plusSeamCands X) x pp ω) z =
      (plusLab (runWs X Cp r) tT.hE (plusFoldTupleT X S hT z)).elim 0 (fun ℓ =>
        plusRootValOn X frZ dfl r (𝐭𝐃 x r tT) (δ, pp, ω) ((rd x r tT).relabel ℓ) (words := words)) := by
  obtain ⟨h, he⟩ := plusRunIndex'_key X S ht hm hlt
  rw [plusGateVal_seam X S frZ dfl rd ω₀ topOk hT h z, he]

set_option maxHeartbeats 4000000 in
/-- **The bridge from the candidate rows to the values of the keys of the discs of the body**: at the tuples of the domain
of the fold, when the bridge carries the tuples of `Inv` naming labels to tuples naming their relabelling, the value with
the root gate at a lookup before an entry of a key of the pruned family is the value of that key at the carried tuple. -/
theorem plusGateVal_seam_idx_dom {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length) {δ : Disc Letter 𝐀𝐏}
    {pp : List Step} {ω : 𝐎} (hm : (δ, pp) ∈ discPrunedFamily (plusRunLeaf X) (𝚫' x))
    (hlt : plusRunIndex' X S (plusSeamCands X) x pp ω < t)
    (hrel : ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ)) :
    ∀ z, plusFoldDom X S words x z →
      𝐕𝐬 x (plusRunIndex' X S (plusSeamCands X) x pp ω) z =
        plusKeyValOnT X frZ dfl (plusHidOn X) (plusColourCoordsOn X) r (𝐭𝐃 x r tT) (δ, pp, ω)
          (plusFoldTupleD X S rd hT z) := by
  intro z hz
  rw [plusGateVal_seam_idx X S frZ dfl rd ω₀ topOk hT ht hm hlt z]
  have hd := (plusFoldDom_seam X S words hT z).mp hz
  obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
  unfold plusKeyValOnT plusFoldTupleD
  rw [hℓ, hrel _ _ hd hℓ]
  rfl

/-- The values of the keys of the discs of the body of a key of Rule 1 are the values of their keys. -/
theorem plusC1InnerVOn_eq_keyVal
    (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (cq : (r₀ : Record) → {ws : WordProgram} →
      {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} → ClosedTextOn X ws c → ℕ → Bool)
    (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (b : Body Letter 𝐀𝐏) (p : List Step) (ρ : Equiv.Perm 𝐕)
    {a : ArrCode (𝐔).withMirrors.letters} (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes)
    (c' : Fin (𝐌).blocks) (z : t.Tuple) :
    plusC1InnerVOn X hid frZ dfl cq (words := words) r₀ t b p ρ j c' z =
      plusKeyValOnT X frZ dfl hid cq (words := words) r₀ t (plusC1InnerKey X b p ρ j c') z := rfl

/-! ## The discs of the body of an entry of Rule 1 -/

set_option maxHeartbeats 4000000 in
/-- **The discs of the body of an entry of Rule 1 of the list at the root with seams are keys of the pruned family** at
the positions of their arms, at the lift of the arrangement. -/
theorem plusChildKey_mem_seam {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ}
    (hi : i < (plusRunList' X H.concrete (plusSeamCands X) x).length) {pair : Bool} {lam : Option (Term Letter 𝐀𝐏)}
    {b : Body Letter 𝐀𝐏} (hb : ChildBody (plusRunList' X H.concrete (plusSeamCands X) x)[i].1 pair lam b)
    (j : Fin (decodeArr 𝐄 (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).2.2.holes) :
    (((bodyDiscPaths b).getD j.val (.bend [], [])).1,
      (plusRunList' X H.concrete (plusSeamCands X) x)[i].2.1 ++
        childArmPos pair lam.isSome ((bodyDiscPaths b).getD j.val (.bend [], [])).2) ∈
      discPrunedFamily (plusRunLeaf X) (plusRunDisc' X H.concrete (plusSeamCands X) x) ∧
    c1FrontLifts (𝐓𝐋𝐔).σ (plusRunList' X H.concrete (plusSeamCands X) x)[i].2.2.1
        (decodeArr 𝐄 (arrBodyItems (concreteCat X) r.program 𝐥𝐨 b) [[]]).2.2 j =
      pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)
        ((plusRunList' X H.concrete (plusSeamCands X) x)[i].2.1 ++
          childArmPos pair lam.isSome ((bodyDiscPaths b).getD j.val (.bend [], [])).2) :=
  let hg := childRunGeometryG X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) h (plusRunDisc'_valid X H h)
    hi hb j
  ⟨hg.2.1, hg.2.2⟩

end SymPlGH.Paper.Section14Record
