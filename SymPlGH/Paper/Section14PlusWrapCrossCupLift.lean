module

public import SymPlGH.Paper.Section14PlusCrossEntryIH
public import SymPlGH.Paper.Section14PlusCrossOwnAll
public import SymPlGH.Paper.Section14PlusWrapFamilyCrossHst
public import SymPlGH.Paper.Section14PlusWrapCupLift
public import SymPlGH.Paper.Section14PlusWrapOwnRun
public import SymPlGH.Paper.Section14PlusWrapFamilyBandCross
public import SymPlGH.Paper.Section14PlusDiscCOffFam

/-!
# Lemma 14.36: the read cup of the cup of the key of a crossing wrap stands at the lift of the entry

At every entry of the disc of the root with a key `(Y_n, o)` (a wrap by a nonempty string, in particular a crossing
wrap of Lemma 14.51), the lift of the station of the entry is the right lift of the cup of `D⁺` at the leaf of the
occurrence `o`, moved past the duals of the letters of its port before the occurrence, as soon as the entries of the
disc of the root carry the right lifts of their cups (`Record.CrossEntryLift`). The occurrence then stands at the first
port of that cup, and the read cup stands in the closed expression at the same right lift (Lemma 13.17).

* `Record.crossEntryLift_at_key`: the right lift of the cup of the key at a position of the keys;
* `plusWrapKeyLift_station`: **the station of an entry with a key is the right lift of the cup of its occurrence**;
* `plusWrapCrossCupLift_of`: the read cups of the keys of the crossing wraps, from the right lifts of the entries of
  the disc of the root;
* `plusWrapCrossCupLift`: **Lemma 14.36 for the read cups of the keys of the crossing wraps**
  (`PlusWrapCrossCupLift`), the entries of the disc of the root carrying the right lifts of their cups
  (`plusCrossEntry_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))

/-- **The right lift of the cup of the key at a position of the keys**: where the entries of the node `u` at the leaf
`o` carry the right lifts of their cups, the key `k` at the position `p` has the right lift of its cup at the lift
along `p`. -/
theorem Record.crossEntryLift_at_key {u o : ℕ} {d : Term Letter 𝐀} {l : H} {p : List Step} {k : OccKey}
    (hk : discKeyAt (Record.wrapKeys' Cat K r leg cands u o) p = some k)
    (hl : Record.CrossEntryLift Cat K r T d (Record.wrapEs' Cat K r leg cands u o).1 l) :
    bandTLift Cat K r T (bandKeyStart Cat K r k).1 (bandKeyStart Cat K r k).2 (tLift 𝐨 d p l) := by
  obtain ⟨⟨p', k'⟩, hfind, hkey⟩ := Option.map_eq_some_iff.mp hk
  have hp' : p' = p := by simpa using List.find?_some hfind
  change k' = k at hkey
  subst p' k'
  obtain ⟨⟨e₁, e₂, e₃⟩, he, hne, hek⟩ :=
    (Record.mem_wrapKeys' Cat K r leg cands).mp (List.mem_of_find?_eq_some hfind)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hek
  exact hl _ he hne

end Generic

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐬𝐜" => plusSeamCands X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐋'" x:max => plusRunList' X H.concrete 𝐬𝐜 x

/-- The entries of the disc of the root of an outcome carry the right lifts of their cups. -/
local notation "𝐑𝐋" => ∀ {x : Input D} {r : Record} {root : ℕ}, (H.concrete.pieces.run x).outcome = some (r, root) →
  Record.CrossEntryLift 𝐂 𝐊 r 𝐓𝐋𝐔 ((plusRunDisc' X H.concrete 𝐬𝐜 x).term (plusKinds 𝐂 r.program))
    (Record.wrapEs' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1 1

set_option maxHeartbeats 5000000 in
/-- **The station of an entry with a key is the right lift of the cup of its occurrence**: where the entries of the
disc of the root carry the right lifts of their cups, the lift of the station of an entry with the key `(Y_n, o)` is
the right lift of the cup at the leaf of `o`, at the offset of `o` in the ports of that leaf. -/
theorem plusWrapKeyLift_station {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete 𝐬𝐜 x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    (hl : Record.CrossEntryLift 𝐂 𝐊 r 𝐓𝐋𝐔 ((plusRunDisc' X H.concrete 𝐬𝐜 x).term (plusKinds 𝐂 r.program))
      (Record.wrapEs' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1 1) :
    bandTLift 𝐂 𝐊 r 𝐓𝐋𝐔 (Record.occOf 𝐂 𝐊 r o).leaf
      ((Record.occOf 𝐂 𝐊 r o).port + (Record.occOf 𝐂 𝐊 r o).off) ((𝐋' x)[t]).2.2.1 := by
  obtain ⟨-, -, -, -, -, -, -, hroot, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hΔ := plusRunDisc'_at_run X H h
  obtain ⟨hpieces, hv, -, hd, -⟩ := plusRootDisc'_facts X H h hΔ
  have hmem : (((𝐋' x)[t]).1, ((𝐋' x)[t]).2.1, ((𝐋' x)[t]).2.2) ∈ 𝐋' x := List.getElem_mem ht
  have hf := mem_family_of_mem_discPruned (plusRunLeaf X) _ _ (mem_plusDiscList.mp hmem).1
  have he : discKeyAt (Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0)
      ((𝐋' x)[t]).2.1 = some (Yn, o) := by
    change discKeyAt (plusRunWrapKeys' X H.concrete 𝐬𝐜 x) ((𝐋' x)[t]).2.1 = _ at hkey
    simpa only [plusRunWrapKeys', h, hroot] using hkey
  have hs := Record.crossEntryLift_at_key 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐓𝐋𝐔 he hl
  rw [tLift_at_tgt (T := 𝐓𝐋𝐔) hpieces (Disc.term_typed (plusKinds 𝐂 r.program) _ hv).1 hd] at hs
  beta_reduce at hs
  have hsubT := Disc.family_sub_term (K := plusKinds 𝐂 r.program) _ _ hf
  dsimp only at hsubT
  erw [tLift_termStepLift (plusKinds 𝐂 r.program) 𝐓𝐋𝐔.σ (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf
      hsubT 1, mul_one] at hs
  have hρ := (plusKey_reached_offset X (plusRunStepLift' X H.concrete 𝐬𝐜 x) hmem).2
  simp only [plusRunStepLift', h] at hρ
  rw [hρ]
  exact hs

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

set_option maxHeartbeats 5000000 in
/-- **Lemma 14.36 for the read cups of the keys of the crossing wraps**: where the entries of the disc of the root of
each outcome carry the right lifts of their cups, at every entry of a crossing wrap by a nonempty string with a key
`(Y_n, o)` the occurrence `o` stands in the port of a cup `(Q, b)` of the compressed text at a position `p'`, whose
read cup stands in the closed expression at a lift `ρc`, and the lift of the station of the entry is `ρc` moved past
the duals of the letters of the port before the occurrence. -/
theorem plusWrapCrossCupLift_of (hR : 𝐑𝐋) : PlusWrapCrossCupLift X H := by
  intro x r root h t ht p Yw chi d hk _hs hne Yn o hkey tT _hT
  obtain ⟨qc, iT, vbT, ρ, hp, hμ⟩ := plusWrapKeyLift_station X H h ht hkey (hR h)
  obtain ⟨p', hsub, hbase, hlift⟩ := hp.exists_path
  have hport : (Record.occOf 𝐂 𝐊 r o).port = 0 := by
    obtain ⟨hcl, -, -, -, -, hpl, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
    obtain ⟨-, -, hpath, -⟩ := plusWrap_keyWord X H h ht hk hne hkey
    have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
    have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
    have hB := occAt_of_mem_path htr hpl.covered hcl hpl.runs hflat hpath
    have hs0 : SitsAt 𝐂 r.program (Record.plusD 𝐂 𝐊 r) (Record.plusD 𝐂 𝐊 r) 0 := subAt_self _
    have hle := (hs0.of_compressedSub hsub).2.1 _ (List.mem_singleton_self _)
    rw [hbase] at hle
    exact (occAt_cup_portOccs hB (Record.bend_tagged htr hpl.covered (Or.inl rfl) hle)).1
  have hsub' : compressedSub (runText X Cp r) p' = some (.cup qc) := hsub
  have hcup : CExpr.expandVars 𝐗 (runWs X Cp r) (CExpr.cup qc) =
      some (⟨_, _, readCup (𝐥) (𝐜𝐮) (portWordAt (runWs X Cp r) qc)⟩, []) := rfl
  obtain ⟨Wc, O, lab, hD⟩ := exists_discAt_compressed 𝐓𝐋𝐔 𝐗 (runWs X Cp r) _ [] p' (runText X Cp r) _ hsub' hcup 1
    tT.E tT.ps (plusRootLab (runWs X Cp r) tT.hE (plusRouteHid X r tT)) tT.hE
  refine ⟨p', qc.1, qc.2, _, Wc, O, lab, hsub', hbase.symm, hD, ?_⟩
  rw [hμ, ← hlift]
  rw [hport, Nat.zero_add]
  rfl

/-- **Lemma 14.36 for the read cups of the keys of the crossing wraps**: at every entry of a crossing wrap by a
nonempty string with a key `(Y_n, o)`, the occurrence `o` stands in the port of a cup `(Q, b)` of the compressed text
at a position `p'`, whose read cup stands in the closed expression at a lift `ρc`, and the lift of the station of the
entry is `ρc` moved past the duals of the letters of the port before the occurrence. -/
theorem plusWrapCrossCupLift : PlusWrapCrossCupLift X H :=
  plusWrapCrossCupLift_of X H (fun h => plusCrossEntry_root X H h)

end SymPlGH.Paper.Section14Record
