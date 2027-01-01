module

public import SymPlGH.Even.Direct.Route.RouteFamSplitLifts
public import SymPlGH.Even.Direct.Route.RouteFamStatesEnv
public import SymPlGH.Even.Direct.Route.RouteEnvOrigins
public import SymPlGH.Even.Direct.Route.RouteEnvInParts
public import SymPlGH.Even.Direct.Route.RouteLeafRefs
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld
public import SymPlGH.Even.Direct.Route.RouteInputShape
public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Util.KernelRefl

/-!
# The facts of the merged tables of the entries of the route at the programs of their parts

Lemmas 14.36 and 14.37.

At every input `x` and every tuple `y`, the programs of the parts of an entry of the route (`routeEnvPhiP`,
`routeEnvPcP`, `routeEnvSharedP`, `routeEnvOrigTP`) compute the address map, the compressed program, the build of the
reads and the table of origins of the walk at the final state of the replay of `x` (`routeEnvPhiP_run_at`,
`routeEnvPcP_run_at`, `routeEnvSharedP_run_at`, `routeEnvOrigTP_run_at`). There the final state has the facts of the
final state of a walk (`routeFamStates_env`), so the facts of the merged table at that state hold at the programs:

* the moved pieces of the origins are pure (`routeEnvParts_hpure`, from `routeFam_hpure`);
* at every word node of a split kind the merged value is a term along one path with an aligned midpoint
  (`routeEnvParts_hsplit`, from `routeFam_hsplit`);
* the turn coordinates carry the readers of the letters of the merged values (`routeEnvParts_hletM`, from
  `routeWalk_letterFit_route`);
* the merged values at the island leaves have references of at most one letter (`routeEnvParts_honeM`, from
  `routeLeafRefs`).

The leaf labels of the data of the island cores at the respelled final states of the replay are the leaves of the
core kinds of the route (`routeIslandCReplayOld_leafL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The labels of the data of the island cores -/

/-- **The leaf labels of the data of the island cores at the respelled final states of a replay are the leaves of
the core kinds of the route** (Lemma 14.37). -/
theorem routeIslandCReplayOld_leafL
    {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
    {hB1 : B 1 = 1}
    {M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) laws}
    {hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a →
        lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true}
    {ι : Type} {final : ι → MacroState} {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    {hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length}
    {typed : ∀ x, (final x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X)}
    {shapes : ∀ x, RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x)} :
    (routeIslandCReplayOld X hB1 M hlineOld final hwf typed shapes).leafL =
      leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) := by
  funext l
  show coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l =
    leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l
  unfold coreLeafL leafOfCore
  cases routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l with
  | none => rfl
  | some k => cases k <;> rfl

/-- The rails of the route as a program are the rails of the route. -/
theorem routeRailProgram_run_eq : (routeRailP X).run = routeRail X :=
  funext (routeRailProgram_run X)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TLab) (coreOf := CO) LO
local notation "SK" => routeEnvS X d Cp finite
local notation "SSt" => routeEnvSs X d Cp finite
local notation "RDs" => routeEnvRd X d Cp finite
local notation "CRB" x:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (PF x)) HP TLab CO (routeRail X) LO TS (respellState (PF x)) TPr (SSt x) (RDs x)).build
local notation "PCW" x:max => compactDecoW (respellState (PF x)) (slpChains (respellState (PF x)) (SK x))
  (routeRecipeDatum X (PF x)).cuts
local notation "PHI" x:max => phiTableW (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x))
  (slpChains (respellState (PF x)) (SK x)) (routeRecipeDatum X (PF x)).cuts
local notation "PFE" => routeFamPf X PFf HP (fun _ => TPr) SSt RDs SK
local notation "CFE" => routeFamCf X PFf HP SK
local notation "TLL" => routeLiftedL (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐘" => List (Fin (textLabelCount (routeTDatum X)))
local notation "MZ" x:max y:max => routeMerged ((routeEnvSharedP X d Cp finite).run (x, y))
  ((routeEnvPcP X d Cp finite).run (x, y)) ((routeEnvPhiP X d Cp finite).run (x, y)) (routeRailP X).run
  ((routeEnvSharedP X d Cp finite).run (x, y)).turns ((routeEnvOrigTP X d Cp finite).run (x, y))

/-! ## The programs of the parts at an input -/

/-- **The address map of an entry at an input and a tuple** is the table of the address map of the compressed
program of the walk (Lemma 14.37; `routeEnv_pc`). -/
theorem routeEnvPhiP_run_at (x : Input D) (y : 𝐘) : (routeEnvPhiP X d Cp finite).run (x, y) = PHI x := by
  simp only [routeEnvPhiP, Program.comp_run, projectFirst_run]
  exact (routeEnv_pc X d Cp finite x).2

/-- **The compressed program of an entry at an input and a tuple** is the compressed program of the walk
(Lemma 14.37; `routeEnv_pc`). -/
theorem routeEnvPcP_run_at (x : Input D) (y : 𝐘) : (routeEnvPcP X d Cp finite).run (x, y) = PCW x := by
  simp only [routeEnvPcP, Program.comp_run, projectFirst_run]
  exact (routeEnv_pc X d Cp finite x).1

/-- **The positions with sharing of an entry at an input and a tuple** are the build of the reads of the cut graph
of the walk (Lemma 14.37; `routeEnv_positions`). -/
theorem routeEnvSharedP_run_at (x : Input D) (y : 𝐘) : (routeEnvSharedP X d Cp finite).run (x, y) = CRB x := by
  simp only [routeEnvSharedP, Program.comp_run, projectFirst_run]
  kernel_exact routeEnv_positions X d Cp finite x

/-- **The origin table of the turns of an entry at an input and a tuple** is the table of origins of the keys of the
route at the final state of the replay (Lemma 14.37; `routeEnv_origT`). -/
theorem routeEnvOrigTP_run_at (x : Input D) (y : 𝐘) :
    (routeEnvOrigTP X d Cp finite).run (x, y) = routeOriginTable X (PF x) HP := by
  simp only [routeEnvOrigTP, Program.comp_run, projectFirst_run]
  kernel_exact routeEnv_origT X d Cp finite x

attribute [local irreducible] routeFamPf routeFamCf WordNodesFit

/-! ## The facts of the merged tables at the programs -/

/-- **The moved pieces of the origins of an entry are pure** at the programs of its parts (Lemmas 14.36 and 14.37;
`routeFam_hpure` at the final state of the replay). -/
theorem routeEnvParts_hpure (x : Input D) (y : 𝐘) :
    ∀ o ∈ moveOrigins ((routeEnvPhiP X d Cp finite).run (x, y)) ((routeEnvOrigTP X d Cp finite).run (x, y)),
      ∀ tq ∈ o.2, PiecePure (PFE x) (routeRailP X).run tq := by
  have hst := routeFamStates_env X d Cp finite x
  rw [routeEnvPhiP_run_at X d Cp finite x y, routeEnvOrigTP_run_at X d Cp finite x y, routeRailProgram_run_eq X]
  kernel_exact routeFam_hpure X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups HP hst.hS TPr
    (SSt x) (RDs x)

/-- **The merged table of an entry at the programs of its parts is the merged table of the walk** (Lemma 14.37). -/
theorem routeEnvParts_merged (x : Input D) (y : 𝐘) :
    MZ x y = routeFamMerged X PFf HP (fun _ => TPr) SSt RDs SK x := by
  simp only [routeEnvSharedP_run_at X d Cp finite x y, routeEnvPcP_run_at X d Cp finite x y,
    routeEnvPhiP_run_at X d Cp finite x y, routeEnvOrigTP_run_at X d Cp finite x y, routeRailProgram_run_eq X]
  kernel_refl

/-- **The split values of an entry are aligned** at the programs of its parts (Lemma 14.37;
`routeFam_hsplit` at the final state of the replay), at any strip labels equal to the island strips. -/
theorem routeEnvParts_hsplit (stripL : ℕ → Bool) (hstrip : stripL = routeStripL X) (x : Input D) (y : 𝐘) :
    WordNodesFit TLL (routeEx X) (eraseDecorated (PFE x)) (fun _ J off =>
      ((wordKinds stripL TLab J).getD 0 0 ≠ 0 → PathTerm (((MZ x y).1.lookup off).getD (.lit []))) ∧
      ((wordKinds stripL TLab J).getD 0 0 = 1 ∨ (wordKinds stripL TLab J).getD 0 0 = 2 →
        MidAligned (PFE x) (((MZ x y).1.lookup off).getD (.lit [])))) 1 (CFE x) 0 := by
  subst hstrip
  rw [routeEnvParts_merged X d Cp finite x y]
  kernel_exact routeFam_hsplit X (routeFamStates_env X d Cp finite x) HP TPr

/-- **The turn coordinates of an entry carry the readers of the letters of its merged values** at the programs of
its parts (Lemmas 14.36 and 14.37; `routeWalk_letterFit_route` at the final state of the replay). -/
theorem routeEnvParts_hletM (x : Input D) (y : 𝐘) :
    WordNodesFit TLL (routeEx X) (eraseDecorated (PFE x)) (fun _ J off => NodeLetterFit (routeEx X)
      (eraseDecorated (PFE x)) (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (PFE x))) (MZ x y).1
      (PFE x) J off) 1 (CFE x) 0 := by
  have hst := routeFamStates_env X d Cp finite x
  rw [routeEnvParts_merged X d Cp finite x y]
  kernel_exact routeWalk_letterFit_route X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups HP
    hst.hS
    TPr hst.hss hst.hrd TLL 1

/-- **The merged values of an entry at the island leaves have references of at most one letter** at the programs of
its parts (Lemma 14.37; `routeLeafRefs` at the final state of the replay), at any leaf labels equal to the leaves
of the core kinds. -/
theorem routeEnvParts_honeM (leafL : ℕ → Bool) (hleaf : leafL = leafOfCore CO) (x : Input D) (y : 𝐘) :
    WordNodesFit TLL (routeEx X) (eraseDecorated (PFE x)) (fun _ J off => leafFlagOf leafL J = true →
      RefsOneLetter (PFE x) (((MZ x y).1.lookup off).getD (.lit []))) 1 (CFE x) 0 := by
  subst hleaf
  have hst := routeFamStates_env X d Cp finite x
  rw [routeEnvParts_merged X d Cp finite x y]
  kernel_exact routeLeafRefs X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC HP (S := SK x) TPr (SSt x) (RDs x) TLL 1

/-! ## The fields at the tuples of a domain -/

/-- `routeEnvParts_hpure` at every tuple of a domain: the field `hpure` of the open facts of a context. -/
theorem routeEnvParts_hpureD (x : Input D) {m : ℕ} (Dm : (Fin m → Fin (textLabelCount (routeTDatum X))) → Prop) :
    ∀ z, Dm z → ∀ o ∈ moveOrigins ((routeEnvPhiP X d Cp finite).run (x, List.ofFn z))
      ((routeEnvOrigTP X d Cp finite).run (x, List.ofFn z)), ∀ tq ∈ o.2, PiecePure (PFE x) (routeRailP X).run tq := by
  intro z _
  kernel_exact routeEnvParts_hpure X d Cp finite x (List.ofFn z)

/-- `routeEnvParts_hsplit` at every tuple of a domain: the field `hsplit` of the open facts of a context. -/
theorem routeEnvParts_hsplitD (stripL : ℕ → Bool) (hstrip : stripL = routeStripL X) (x : Input D) {m : ℕ}
    (Dm : (Fin m → Fin (textLabelCount (routeTDatum X))) → Prop) :
    ∀ z, Dm z → WordNodesFit TLL (routeEx X) (eraseDecorated (PFE x)) (fun _ J off =>
      ((wordKinds stripL TLab J).getD 0 0 ≠ 0 →
        PathTerm (((MZ x (List.ofFn z)).1.lookup off).getD (.lit []))) ∧
      ((wordKinds stripL TLab J).getD 0 0 = 1 ∨ (wordKinds stripL TLab J).getD 0 0 = 2 →
        MidAligned (PFE x) (((MZ x (List.ofFn z)).1.lookup off).getD (.lit [])))) 1 (CFE x) 0 := by
  intro z _
  kernel_exact routeEnvParts_hsplit X d Cp finite stripL hstrip x (List.ofFn z)

/-- `routeEnvParts_hletM` at every tuple of a domain: the field `hletM` of the open facts of a context. -/
theorem routeEnvParts_hletMD (x : Input D) {m : ℕ} (Dm : (Fin m → Fin (textLabelCount (routeTDatum X))) → Prop) :
    ∀ z, Dm z → WordNodesFit TLL (routeEx X) (eraseDecorated (PFE x)) (fun _ J off => NodeLetterFit (routeEx X)
      (eraseDecorated (PFE x)) (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (PFE x)))
      (MZ x (List.ofFn z)).1 (PFE x) J off) 1 (CFE x) 0 := by
  intro z _
  kernel_exact routeEnvParts_hletM X d Cp finite x (List.ofFn z)

/-- `routeEnvParts_honeM` at every tuple of a domain: the field `honeM` of the open facts of a context. -/
theorem routeEnvParts_honeMD (leafL : ℕ → Bool) (hleaf : leafL = leafOfCore CO) (x : Input D) {m : ℕ}
    (Dm : (Fin m → Fin (textLabelCount (routeTDatum X))) → Prop) :
    ∀ z, Dm z → WordNodesFit TLL (routeEx X) (eraseDecorated (PFE x)) (fun _ J off => leafFlagOf leafL J = true →
      RefsOneLetter (PFE x) (((MZ x (List.ofFn z)).1.lookup off).getD (.lit []))) 1 (CFE x) 0 := by
  intro z _
  kernel_exact routeEnvParts_honeM X d Cp finite leafL hleaf x (List.ofFn z)

end Route

end SymPlGH.Record.Direct
