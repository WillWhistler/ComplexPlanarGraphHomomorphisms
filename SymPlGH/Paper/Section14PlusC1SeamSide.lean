module

public import SymPlGH.Paper.Section14PlusC1SeamKeys
public import SymPlGH.Paper.Section14PlusC3RootDiscFacts
public import SymPlGH.Paper.Section14PlusSeamRotSafe
public import SymPlGH.Paper.Section14PlusCapPlus
public import SymPlGH.Paper.Section14PlusDiscFamilyChildData
public import SymPlGH.Paper.Section14PlusDiscSeamFamily
public import SymPlGH.Paper.Section14PlusKeyInnerCoords
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The facts of the discs of the entries of Rule 1 of the list at the root with seams (proof of Lemma 14.36)

At an outcome of the run, every disc of the list at the root with seams is valid, its parts denote their values and its
front has old letters (`plusSeamListKey_facts`); so the front of the expansion at its key is of old letters
(`plusKeyFront_old`, the premise `hfront` of Rule 1). The body of an entry of Rule 1 has its legs on listed letters, the
ports and fronts of its discs as the words of their expansions, its parts denoting their values, and is valid
(`plusSeamChildBody_facts`: the premises `hlegs`, `hwords` and, with `plus_bodyFits`, `hfit`).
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
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The pieces of the discs of the keys. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐀𝐏" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))




/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

set_option maxHeartbeats 4000000 in
/-- **The facts of the discs of the list at the root with seams** at an outcome: the piece hypotheses, and every disc of
the list is valid, its parts denote their values and its front has old letters. -/
theorem plusSeamListKey_facts {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {k : PlusDiscKey X} (hk : k ∈ 𝐋' x) :
    PieceHyps (concreteCat X) r.program (routeTable X (routeTyping X)).alphabet.dim ∧ k.1.Valid (𝐊 r) ∧
      PartsDen (concreteCat X) r.program (k.1.term (𝐊 r)) ∧ ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames := by
  have hΔ' := plusRunDisc'_at_run X H h
  obtain ⟨hP, hv, hf0, hpd, -, -, hlt, -⟩ := plusRootDisc'_facts X H h hΔ'
  obtain ⟨Δ, hΔ, -⟩ := discAt'_exists (plusSeamWiresExist X r.program) hΔ'
  obtain ⟨hH, -, -, -, -⟩ := p2_run_facts H h hΔ
  have hold := partsAt'_plusDiscList_old (concreteCat X) _ (plusSeamCands X)
    (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X)) hH.value.typed hlt hΔ' hv
    (by rw [hf0]; intro a ha; exact absurd ha List.not_mem_nil) hk
  have hfam := mem_family_of_mem_discPruned _ _ _ (mem_plusDiscList.mp hk).1
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r) _ hv _ hfam
  exact ⟨hP, hold.2.1, partsDen_at_sub hpd hsub, hold.1⟩

set_option maxHeartbeats 4000000 in
/-- **The front of the expansion at a key is of old letters** (the premise `hfront` of Rule 1): at a key whose disc is
valid, whose parts denote their values and whose front has old letters, standing in a closed text over the program of
the record, the letters of the front of the expansion are old. -/
theorem plusKeyFront_old {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid hidt k)
    {dimE : ℕ → ℕ} (hP : PieceHyps (concreteCat X) r₀.program dimE) (hv : k.1.Valid (𝐊 r₀))
    (hpd : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames) :
    ∀ a ∈ hex.choose.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  obtain ⟨e, ps, he⟩ := expandVars_at_disc hP hpd hv
  have h1 := hex.choose_spec.1
  have hx := Option.some.inj (h1.symm.trans he)
  have hvv : hex.choose.v = (k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf :=
    congrArg (fun y => y.1.2.1) hx
  rw [hvv]
  exact plusDisc_front_mapped_old X (routeTyping X) (concExtra X) _ hold

set_option maxHeartbeats 4000000 in
/-- **The body of an entry of Rule 1 of the list at the root with seams**: its legs lie on listed letters, the words of
the expansions of its discs are their ports and fronts, its parts denote their values and it is valid. -/
theorem plusSeamChildBody_facts {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ} (hi : i < (𝐋' x).length)
    {pair : Bool} {lam : Option (Term Letter 𝐀𝐏)} {b : Body Letter 𝐀𝐏}
    (hb : ChildBody (𝐋' x)[i].1 pair lam b) :
    Body.LegsListed (concreteCat X) b ∧ BodyDiscWords (concreteCat X) r.program b ∧
      PartsDen (concreteCat X) r.program (b.term (𝐊 r)) ∧ b.Valid (𝐊 r) := by
  obtain ⟨hP, hv, hpd, -⟩ := plusSeamListKey_facts X H h (k := (𝐋' x)[i]) (List.getElem_mem hi)
  have hbv := ChildBody.valid _ hb hv
  have hbpd : PartsDen (concreteCat X) r.program (b.term (𝐊 r)) := by
    cases pair with
    | false =>
      obtain ⟨p, hp⟩ := hb
      rw [hp] at hpd
      cases lam with
      | none => exact hpd
      | some _ => exact (partsDen_comp_iff.mp hpd).2
    | true =>
      obtain ⟨p, L, Y, R, a, hp⟩ := hb
      rw [hp] at hpd
      have hlocal := (partsDen_comp_iff.mp hpd).1
      cases lam with
      | none => exact hlocal
      | some _ => exact (partsDen_comp_iff.mp hlocal).2
  obtain ⟨hl, hw⟩ := childBodyWords hP b hbv hbpd
  exact ⟨hl, hw, hbpd, hbv⟩

section CoordsNone

variable {W' A' : Type} (wl : List W' → ℕ) (leaf : Disc W' A' → Bool) (capV : List Step → Disc W' A' → List ℕ)

/-- **At a disc of a construction (C1) without a local tensor of the pruned family, the coordinates looked up at the
positions of the discs of its body are those the construction gives them** from the coordinates looked up at the disc
(as `frontVarsAt_body`, the body at the position of the disc). -/
theorem frontVarsAt_body_none (Δ : Disc W' A') {pt : List W'} {b : Body W' A'} {p : List Step}
    (hm : (Disc.local pt none b, p) ∈ discPrunedFamily leaf Δ) :
    ∀ y ∈ bodyFrontVarsOf List.length leaf capV p (((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD []) b,
      ((frontVarsOf List.length leaf capV [] [] Δ).lookup y.1).getD [] = y.2 := by
  have hnd : ((frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst).Nodup := by
    rw [map_fst_frontVarsOf_nil]
    exact nodup_discPrunedFamily leaf Δ
  obtain ⟨fr', h⟩ := frontVarsOf_sub List.length leaf capV [] [] Δ _ hm
  have hp : ((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD [] = fr'.take (bFrontLen List.length b) := by
    rw [lookup_eq_of_mem (b := fr'.take (bFrontLen List.length b)) hnd (h _ (by simp [frontVarsOf]))]
    rfl
  intro y hy
  rw [hp] at hy
  rw [lookup_eq_of_mem hnd (h y (by simp only [List.nil_append, frontVarsOf]; exact List.mem_cons_of_mem _ hy))]
  rfl

end CoordsNone

/-- **The front numbers of the keys read at the coordinates of their positions** (the premise `hfr`): the front numbers
`plusFrontVarNumsOn` at the coordinates `fvF` of the position of a key are the names of the root at those coordinates. -/
theorem plusFrontVarNumsOn_numsAt {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) (fvF : List Step → List ℕ) (k : PlusDiscKey X) (z : t.Tuple) :
    plusFrontVarNumsOn X r₀ t hidt (fvF k.2.1) z =
      numsAt (fun i a => plusPresNum ws t.hE hidt z i a) (fvF k.2.1) := rfl

/-- **The disc with seams of the root of a record**: the disc of its root node with the seams, the empty bend without
one. It depends on the record alone. -/
def plusSeamRootDisc (r : Record) : Disc Letter 𝐀𝐏 :=
  (Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
    (recordKit X Cp.tagPeriod) r r.rootNode).getD (.bend [])

set_option maxHeartbeats 4000000 in
/-- **At an outcome, the disc with seams of the root of the record is the disc with seams of the root of the input.** -/
theorem plusSeamRootDisc_eq {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    plusSeamRootDisc X (Cp := Cp) r = plusRunDisc' X H.concrete (plusSeamCands X) x := by
  obtain ⟨-, hroot, -, -, -⟩ := p2_run_facts H h (plusRunDisc_at X H h)
  unfold plusSeamRootDisc
  rw [hroot, plusRunDisc'_at_run X H h]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The premise `hlook` at an entry of Rule 1 with a local tensor**, the coordinates of the fronts looked up in the
disc with seams of the root of the record: at the positions of the discs of the body they are those the construction
gives them from the coordinates looked up at the entry. -/
theorem plusSeam_hlook_some (capV : List Step → Disc Letter 𝐀𝐏 → List ℕ) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ} (hi : i < (𝐋' x).length) {pt : Word}
    {l : Term Letter 𝐀𝐏} {b : Body Letter 𝐀𝐏} (hδ : (𝐋' x)[i].1 = .local pt (some l) b) :
    ∀ y ∈ bodyFrontVarsOf List.length (plusRunLeaf X) capV ((𝐋' x)[i].2.1 ++ [Step.compR])
        (((frontVarsOf List.length (plusRunLeaf X) capV [] [] (plusSeamRootDisc X (Cp := Cp) r)).lookup
          (𝐋' x)[i].2.1).getD []) b,
      ((frontVarsOf List.length (plusRunLeaf X) capV [] [] (plusSeamRootDisc X (Cp := Cp) r)).lookup y.1).getD [] =
        y.2 := by
  have hm := plusListKey_mem_seam X H.concrete x hi
  rw [hδ, ← plusSeamRootDisc_eq X H h] at hm
  exact frontVarsAt_body (plusRunLeaf X) capV _ hm

set_option maxHeartbeats 4000000 in
/-- **The premise `hlook` at an entry of Rule 1 without a local tensor**, the coordinates of the fronts looked up in the
disc with seams of the root of the record. -/
theorem plusSeam_hlook_none (capV : List Step → Disc Letter 𝐀𝐏 → List ℕ) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ} (hi : i < (𝐋' x).length) {pt : Word}
    {b : Body Letter 𝐀𝐏} (hδ : (𝐋' x)[i].1 = .local pt none b) :
    ∀ y ∈ bodyFrontVarsOf List.length (plusRunLeaf X) capV (𝐋' x)[i].2.1
        (((frontVarsOf List.length (plusRunLeaf X) capV [] [] (plusSeamRootDisc X (Cp := Cp) r)).lookup
          (𝐋' x)[i].2.1).getD []) b,
      ((frontVarsOf List.length (plusRunLeaf X) capV [] [] (plusSeamRootDisc X (Cp := Cp) r)).lookup y.1).getD [] =
        y.2 := by
  have hm := plusListKey_mem_seam X H.concrete x hi
  rw [hδ, ← plusSeamRootDisc_eq X H h] at hm
  exact frontVarsAt_body_none (plusRunLeaf X) capV _ hm

end SymPlGH.Paper.Section14Record
