module

public import SymPlGH.Paper.Section14PlusDiscFamilyCandRun
public import SymPlGH.Paper.Section14PlusDiscFamilyCandIndex
public import SymPlGH.Paper.Section14PlusDiscSeamRowsIndex
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamClosed

/-!
# The list of the disc segment of the fold at any root, and at the root with seams (Lemma 14.36)

The list of the disc segment of the fold, its stations, its lookup of rows and its entries are built from the disc of the
root (`plusRunDisc`) and its wrap keys alone. This file builds them from an arbitrary root `dsc` and arbitrary wrap keys
`wk`: at `plusRunDisc` and `plusRunWrapKeys` they are the list of the disc segment of the fold (`plusRunList`), at the
disc with seams of the root and its wrap keys they are the list at the root with seams (`plusRunList'`), both by
definition. The facts of the lookup of the rows and of the candidate rows of an entry of Rule 1 hold at every root that
is valid at every outcome, and the disc with seams of the root is valid (`plusRunDisc'_valid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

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
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

variable (S : Section14Concrete X Cp)

variable (S : Section14Concrete X Cp)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

variable (dsc : Input D → 𝐃𝐱) (wk : Input D → List (List Step × WrapKey))

/-- The lift function of an input at the root `dsc`. -/
def plusRunStepLiftG (x : Input D) : List Step → Equiv.Perm 𝐕 :=
  match (S.pieces.run x).outcome with
  | none => fun _ => 1
  | some (r, _) => plusRootStepLift X r ((dsc x).term (plusKinds 𝐂 r.program))

/-- The reached stations at the right offset of a position, at the root `dsc`. -/
def plusRunStationsG (x : Input D) : 𝐃𝐱 → List Step → List (𝐎) :=
  plusStations 𝐓𝐋𝐔 𝐌 (plusRunStepLiftG X S dsc x)

/-- The list indexing the disc segment of the fold at the root `dsc`. -/
def plusRunListG (x : Input D) : List (𝐃𝐱 × List Step × (𝐎)) :=
  plusDiscList (dsc x) (plusRunLeaf X) (plusRunStationsG X S dsc x)

/-- Index of a row of the list at the root `dsc` by position and station, with the length as the absent value. -/
def plusRunIndexG (x : Input D) : List Step → (𝐎) → ℕ :=
  plusRowIdx (dsc x) (plusRunLeaf X) (plusRunStationsG X S dsc x)

/-- The row of a key of the list with the wrap keys `wk`. -/
def plusRunEntryG (x : Input D) (k : 𝐃𝐱 × List Step × (𝐎)) : DiscEntry 𝐏 × (𝐎) :=
  (discEntryOf (wk x) (k.1, k.2.1), k.2.2)

/-! The list of the disc segment of the fold is the list at the root `plusRunDisc`. -/

theorem plusRunStepLiftG_plain : plusRunStepLiftG X S (plusRunDisc X S) = plusRunStepLift X S := rfl
theorem plusRunStationsG_plain : plusRunStationsG X S (plusRunDisc X S) = plusRunStations X S := rfl
theorem plusRunListG_plain : plusRunListG X S (plusRunDisc X S) = plusRunList X S := rfl
theorem plusRunIndexG_plain : plusRunIndexG X S (plusRunDisc X S) = plusRunIndex X S := rfl
theorem plusRunEntryG_plain : plusRunEntryG X (plusRunWrapKeys X S) = plusRunEntry X S := rfl

/-! The list at the root with seams is the list at the root `plusRunDisc'`. -/

variable (cands : Bool → List Letter)

theorem plusRunStepLiftG_seam : plusRunStepLiftG X S (plusRunDisc' X S cands) = plusRunStepLift' X S cands := rfl
theorem plusRunStationsG_seam : plusRunStationsG X S (plusRunDisc' X S cands) = plusRunStations' X S cands := rfl
theorem plusRunListG_seam : plusRunListG X S (plusRunDisc' X S cands) = plusRunList' X S cands := rfl
theorem plusRunIndexG_seam : plusRunIndexG X S (plusRunDisc' X S cands) = plusRunIndex' X S cands := rfl
theorem plusRunEntryG_seam : plusRunEntryG X (plusRunWrapKeys' X S cands) = plusRunEntry' X S cands := rfl

/-! The lookup of the rows at any root. -/

theorem plusRunStationsG_nodup (x : Input D) (d : 𝐃𝐱) (p : List Step) :
    (plusRunStationsG X S dsc x d p).Nodup :=
  reachedAt_nodup 𝐓𝐋𝐔 𝐌 _

theorem plusRunIndexG_get (x : Input D) (i : ℕ) (hi : i < (plusRunListG X S dsc x).length) :
    plusRunIndexG X S dsc x (plusRunListG X S dsc x)[i].2.1 (plusRunListG X S dsc x)[i].2.2 = i :=
  plusRowIdx_get _ _ _ (plusRunStationsG_nodup X S dsc x) i hi

theorem plusRunIndexG_mem {x : Input D} {d : 𝐃𝐱} {p : List Step} {ω : 𝐎}
    (hm : (d, p, ω) ∈ plusRunListG X S dsc x) :
    ∃ hi : plusRunIndexG X S dsc x p ω < (plusRunListG X S dsc x).length,
      (plusRunListG X S dsc x)[plusRunIndexG X S dsc x p ω] = (d, p, ω) :=
  plusRowIdx_mem _ _ _ (plusRunStationsG_nodup X S dsc x) hm

/-- A reached child at a nonempty path suffices to prove the row bound. -/
theorem plusRunIndexG_child_lt {x : Input D} {i : ℕ} (hi : i < (plusRunListG X S dsc x).length)
    {d : 𝐃𝐱} {q : List Step} {ω : 𝐎} (hq : q ≠ [])
    (hm : (d, (plusRunListG X S dsc x)[i].2.1 ++ q, ω) ∈ plusRunListG X S dsc x) :
    plusRunIndexG X S dsc x ((plusRunListG X S dsc x)[i].2.1 ++ q) ω < i :=
  plusRowIdx_child_lt _ _ _ (plusRunStationsG_nodup X S dsc x) hi hq hm

/-- The same lookup program works inside an arbitrary input context. -/
theorem plusRunIndexG_run {I : Type} {eI : BitEncoding I}
    (ep : Program I (List (DiscEntry 𝐏 × (𝐎))) eI
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (pp : Program I (List Step) eI stepsBits) (op : Program I (𝐎) eI (finTypeBits _))
    (y : I) (x : Input D) (he : ep.run y = (plusRunListG X S dsc x).map (plusRunEntryG X wk x)) :
    (rowFindP ep pp op).run y = plusRunIndexG X S dsc x (pp.run y) (op.run y) := by
  rw [rowFindP_run, he, List.map_map]
  rfl

/-- **The stations do not change along the step `compL`** at any root. -/
theorem plusRunStationsG_compL (x : Input D) (d d' : 𝐃𝐱) (p : List Step) :
    plusRunStationsG X S dsc x d (p ++ [Step.compL]) = plusRunStationsG X S dsc x d' p := by
  unfold plusRunStationsG plusStations
  rw [pathOffset_append]
  have h1 : plusRunStepLiftG X S dsc x (p ++ [Step.compL]) = 1 := by
    unfold plusRunStepLiftG
    rcases (S.pieces.run x).outcome with _ | ⟨r, root⟩
    · rfl
    · simp [termStepLift]
  rw [h1, one_mul]

/-! The candidate rows at any root. -/

section Cand

variable {I : Type} {eI : BitEncoding I}
    (ep : Program I (List (DiscEntry 𝐏 × (𝐎))) eI
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (pathsP : Program I (List (List Step)) eI (listBitEncoding stepsBits))

/-- Every occurrence at a given position in the list at the root `dsc` carries its path offset. -/
theorem rawC1RowP_plusG (y : I) (x : Input D)
    (he : ep.run y = (plusRunListG X S dsc x).map (plusRunEntryG X wk x)) :
    (rawC1RowP ep pathsP).run y = rawC1Row (pathsP.run y) (fun p b =>
      plusRunIndexG X S dsc x p (pathOffset (plusRunStepLiftG X S dsc x) p, b)) := by
  rw [rawC1RowP_run, he, List.map_map]
  apply congrArg (rawC1Row (B := (𝐌).blocks) (pathsP.run y))
  funext p b
  have h : ∀ a ∈ (plusRunListG X S dsc x).map Prod.snd,
      a.2.1 = pathOffset (plusRunStepLiftG X S dsc x) a.1 := by
    intro a ha
    obtain ⟨⟨d,q,ω⟩,hm,rfl⟩ := List.mem_map.mp ha
    exact ((mem_reachedAt 𝐓𝐋𝐔 𝐌).mp (mem_plusDiscList.mp hm).2).1
  have ht := rawC1Row_idx (pathOffset (plusRunStepLiftG X S dsc x)) _ h p b
  rw [List.map_map] at ht
  exact ht

theorem rawC1RowP_plus_slotG (y : I) (x : Input D)
    (he : ep.run y = (plusRunListG X S dsc x).map (plusRunEntryG X wk x))
    {j : ℕ} {p : List Step} (hj : (pathsP.run y)[j]? = some p) (ω : 𝐎)
    (hoff : ω.1 = pathOffset (plusRunStepLiftG X S dsc x) p) :
    ((rawC1RowP ep pathsP).run y)[j * (𝐌).blocks + ω.2.val]? = some (plusRunIndexG X S dsc x p ω) := by
  rw [rawC1RowP_plusG X S dsc wk ep pathsP y x he, rawC1Row_get _ hj ω.2, ← hoff]

end Cand

local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐀" => Section14Composite.Piece 𝐏
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐅" r:max b:max => (decodeArr 𝐄 (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b) [[]]).2.2
local notation "𝐋" x => plusRunListG X S dsc x
local notation "𝐑𝐎" x => pathOffset (plusRunStepLiftG X S dsc x)

/-- The parent entry supplies its own offset and reach, on every input, at any root. -/
theorem childRunParentG (x : Input D) (i : ℕ) (hi : i < (𝐋 x).length) :
    let e := (𝐋 x)[i]
    (e.1, e.2.1) ∈ discPrunedFamily (plusRunLeaf X) (dsc x) ∧
    e.2.2.1 = (𝐑𝐎 x) e.2.1 ∧ (𝐓𝐋𝐔).Reached (𝐌) e.2.2.1 e.2.2.2 := by
  intro e
  have h := mem_plusDiscList.mp (show (e.1,e.2.1,e.2.2) ∈ plusDiscList (dsc x)
    (plusRunLeaf X) (plusRunStationsG X S dsc x) from List.getElem_mem hi)
  exact ⟨h.1, (mem_reachedAt 𝐓𝐋𝐔 𝐌).mp h.2⟩

set_option maxHeartbeats 1800000 in
/-- At a root valid at the outcome, hitting a parent fixes the occurrence and the offset of every child. -/
theorem childRunGeometryG {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (hv : (dsc x).Valid (plusKinds 𝐂 r.program))
    {i : ℕ} (hi : i < (𝐋 x).length) {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 pair lam b) (j : Fin (𝐅 r b).holes) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let q := childArmPos pair lam.isSome e.2
    let pp := (𝐋 x)[i].2.1 ++ q
    q ≠ [] ∧ (e.1, pp) ∈ discPrunedFamily (plusRunLeaf X) (dsc x) ∧
      c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j = (𝐑𝐎 x) pp := by
  obtain ⟨hm, he, -⟩ := childRunParentG X S dsc x i hi
  rw [he]
  simp only [plusRunStepLiftG, h]
  exact childC1Geometry 𝐂 r.program (𝐓𝐋𝐔).σ 𝐥𝐨 𝐄 (plusRunLeaf X) hv hm hb j

open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)

local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntryG X wk x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)
local notation "𝐚" r:max b:max => arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b

set_option maxHeartbeats 1800000 in
/-- The exact candidate row lookup of an entry of Rule 1 at a root valid at the outcome, including the unsuccessful
index at an absent station. -/
theorem c1CandRowP_slotG {N Dn : ℕ} {eA : BitEncoding (ArrBItems (𝐔).letters N Dn)}
    (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (aP : Program 𝐈𝐧 (ArrBItems (𝐔).letters N Dn) 𝐈𝐧𝐁 eA)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (hv : (dsc x).Valid (plusKinds 𝐂 r.program))
    (he : ep.run x = (𝐋 x).map (plusRunEntryG X wk x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚 r b))
    (hb : ArrCode.Bnd Dn N (𝐚 r b, [[]])) (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    ((c1CandRowP ep aP).run (𝐲 x i hi))[j.val * (𝐌).blocks + c.val]? =
      some (plusRunIndexG X S dsc x pp (ρ, c)) := by
  intro e pp ρ
  let y := 𝐲 x i hi
  have hentry : (c1CandEntryP (eI := InputBits D) (P := 𝐏) (Ω := 𝐎)).run y =
      discEntryOf (wk x) (.local p lam b, (𝐋 x)[i].2.1) := by
    change discEntryOf (wk x) ((𝐋 x)[i].1, (𝐋 x)[i].2.1) = _
    rw [hδ]
  have hpath : ((rawC1PathsP c1CandEntryP aP).run y)[j.val]? = some pp :=
    rawC1PathsP_slot _ aP y _ p lam b _ hentry 𝐂 r.program 𝐥𝐨 𝐄 ha hb.1.2 hb.1.1 j
  have hbody : ChildBody (𝐋 x)[i].1 false lam b := ⟨p,hδ⟩
  have hoff := (childRunGeometryG X S dsc h hv hi hbody j).2.2
  exact rawC1RowP_plus_slotG X S dsc wk (inProgram ep) (rawC1PathsP c1CandEntryP aP)
    y x he hpath (ρ,c) hoff

set_option maxHeartbeats 1800000 in
/-- The raw direction index of an entry of Rule 1 at a root valid at the outcome, including unreached blocks. -/
theorem c1CandDirP_runG {N Dn : ℕ} {eA : BitEncoding (ArrBItems (𝐔).letters N Dn)}
    (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (aP : Program 𝐈𝐧 (ArrBItems (𝐔).letters N Dn) 𝐈𝐧𝐁 eA)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (hv : (dsc x).Valid (plusKinds 𝐂 r.program))
    (he : ep.run x = (𝐋 x).map (plusRunEntryG X wk x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚 r b))
    (hb : ArrCode.Bnd Dn N (𝐚 r b, [[]])) (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks)
    {r' : ℕ} (κ : Fin r') (baseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    (rawC1DirP (𝐌).blocks r' baseP (c1CandRowP ep aP) c1CandParentP).run
      ((j.val, c.val, κ.val), 𝐲 x i hi) =
        plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndexG X S dsc x pp (ρ,c)) κ := by
  intro e pp ρ
  exact rawC1DirP_run _ _ _ _ _ _ _ _ _ (c1CandRowP_slotG X S dsc wk ep aP h hv he hi hδ ha hb j c)

/-! The disc with seams of the root is valid. -/

set_option maxHeartbeats 1000000 in
/-- **The disc with seams of the root is valid** (C1)–(C3) at every outcome, with the candidate wires of the seams of
the datum. -/
theorem plusRunDisc'_valid {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    (plusRunDisc' X H.concrete (plusSeamCands X) x).Valid (plusKinds 𝐂 r.program) := by
  obtain ⟨Δ', hΔ', -⟩ := discAt'_root_closed H h
  have hΔ := plusRunDisc_at X H h
  obtain ⟨hH, hroot, hlt, -⟩ := p2_run_facts H h hΔ
  rw [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hΔ']
  exact discAt'_valid hH.value hH.noColour (plusSeamWiresExist X r.program) hlt hΔ'

end SymPlGH.Paper.Section14Record
