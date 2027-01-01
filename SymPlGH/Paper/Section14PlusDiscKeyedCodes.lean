module

public import SymPlGH.Paper.Section14PlusDiscVarRun
public import SymPlGH.Paper.Section14PlusRootInputPair
public import SymPlGH.Paper.Section14PlusTextDiscHrel
public import SymPlGH.Paper.Section14PlusRotNoneLeaves
public import SymPlGH.Paper.Section14RecordTableLedger
public import SymPlGH.Paper.Section14PlusRotFillBlocks

/-!
# The codes of the keyed variables at the tuple of the bridge (Lemma 14.47, Lemma 14.36)

Along the bridge read through the keys with the permutations of the lifts (`keyBridgeL`), a variable `v` of `D` with
the key of the variable `v'` of `T` has, at the tuple `B.tuple z` of `D`, the label that `z` names at `v'`, when the
two variables form a keyed pair with the same kind index or of corresponding readers (`keyBridgeL_label_eq`).

At the closed record of an outcome of the run, with the bridge `plusRunBridge'` from the closed text of the expansion
to the closed text of the disc of the root of the family with the seams, the codes of a tuple `zT` of `T` and the codes
of its tuple `B.tuple zT` of `D` agree at every pair of variables with the same key (`keyedCodes_run_of_names`, the
input `hkeyed` of `letterStepSimOnS_run`): the keys of `T` list its variables once each (`Record.textKeys_nodup`), so
the two variables are related through the bridge, and every keyed pair has the same kind index or is a pair of
corresponding readers (`keyedPair_root`). On `Inv` of `T`, with the slots `fill z` decoding at the variables of the
disc with no key of `T`, the tuple of `D` names labels (`plusRunBridge'_labMaps`), which gives the same agreement
(`keyedCodes_run_of_inv`), in particular at the admissible pairs of codes on `Inv` (`keyedCodes_run_of_admInv`), and
so for the slots of the chosen blocks with the code of `1` (`plusFillTuple`, `keyedCodes_admInv_fill_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

end Plus

section Run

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The keys of the maps of rotated forms in the expansion. -/
local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
/-- The keys of the maps of rotated forms in the discs with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys 𝐂 𝐊 (𝐫𝐓) r
/-- The keys of the disc of the root. -/
local notation "𝐤𝐃" => Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The bridge from the closed text of the expansion to the closed text of the disc of the root. -/
local notation "𝐁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok
/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))

set_option maxHeartbeats 4000000 in
/-- **The codes of the keyed variables agree at the tuple of the bridge** (the input `hkeyed` of
`letterStepSimOnS_run`, Lemma 14.47): at the closed record of an outcome of the run, for a tuple `zT` of the closed text
of the expansion naming labels and whose tuple `B.tuple zT` of the closed text of the disc of the root names labels,
the codes of `zT` at a variable of `T` and the codes of `B.tuple zT` at a variable of the disc with the same key agree. -/
theorem keyedCodes_run_of_names {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (zT : plusTextTupleOf t.hE) {cz : Fin t.ps.length → 𝐂𝐨} {cz' : Fin tD.ps.length → 𝐂𝐨}
    (hz : PlusNames (𝐰) t.hE zT cz) (hz' : PlusNames (𝐰) tD.hE ((𝐁).tuple zT) cz') :
    ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = (𝐤𝐃)[vD]? → ((𝐤𝐓)[vT]?).isSome →
      (List.ofFn (plusCodes (𝐰) t.hE zT))[vT]? = (List.ofFn (plusCodes (𝐰) tD.hE ((𝐁).tuple zT)))[vD]? := by
  have hF := runRecordFacts H h
  have hre : r.rootNode = root := hF.rootEq
  subst hre
  intro vT vD hk hs
  obtain ⟨key, hkT⟩ := Option.isSome_iff_exists.mp hs
  have hkD : (𝐤𝐃)[vD]? = some key := hk.symm.trans hkT
  -- the lengths
  have hrl : r.rootNode < r.exprs.length := hF.root_lt
  obtain ⟨c₀, hc⟩ := Record.plusAt_rootNode 𝐂 (Record.runStarts 𝐂 𝐊 r) 𝐊 r hF.wordsListed hF.oldWords
    hF.value.typed hF.covered hrl
  have hlenT : t.ps.length = (𝐤𝐓).length := by
    rw [← Record.envTR_root, Record.envTR_count hc, ← CExpr.length_varKinds _ _ _ t.hE]
    have hct : runText X Cp r = c₀ := by
      show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
        (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
      rw [show (PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
        (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none = some c₀ from hc]
      rfl
    rw [hct]; rfl
  have hRN := discRotNone_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) (plusSeamCands X)
    r.rootNode tD.Δ hroot
  have hlenD : tD.ps.length = (𝐤𝐃).length := by
    rw [hRN.length_eq, plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length _
  have hvT : vT < t.ps.length := hlenT ▸ (List.getElem?_eq_some_iff.mp hkT).1
  have hvD : vD < tD.ps.length := hlenD ▸ (List.getElem?_eq_some_iff.mp hkD).1
  -- the relation through the bridge
  have hnd := Record.textKeys_nodup 𝐂 𝐊 hF.backward hF.belowNodup
  obtain ⟨_, hrel⟩ := plusKappaRel_runBridge'_of_key X (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) r.rootNode t tD fill ok hnd hvD hvT
    hkD hkT
  obtain ⟨v', hv', hv'T⟩ := Option.map_eq_some_iff.mp hrel
  have hv'e : v' = ⟨vT, hvT⟩ := Fin.ext hv'T
  subst hv'e
  have hpair := keyedPair_root (plusSeamCands X) r.rootNode t tD hroot ⟨vD, hvD⟩ ⟨vT, hvT⟩ hv'
  have he := keyBridgeL_label_eq fill ok hz hz' hv' hpair
  have hcT : plusCodes (𝐰) t.hE zT = cz := by
    unfold plusCodes; rw [(plusLab_eq_some_iff _ _ zT cz).mpr hz]; rfl
  have hcD : plusCodes (𝐰) tD.hE ((plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) r.rootNode t tD fill ok).tuple zT) =
      cz' := by
    unfold plusCodes; rw [(plusLab_eq_some_iff _ _ _ cz').mpr hz']; rfl
  rw [hcT, hcD, List.getElem?_ofFn, List.getElem?_ofFn]
  simp only [hvT, hvD, dite_true]
  exact congrArg some he.symm

set_option maxHeartbeats 4000000 in
/-- **The codes of the keyed variables agree at the tuple of the bridge, on `Inv`** (the input `hkeyed` of
`letterStepSimOnS_run`, Lemma 14.47): at the closed record of an outcome of the run, for a tuple `zT` of `Inv` of the
closed text of the expansion, when the slots `fill z` decode at the variables of the disc with no key of `T`, the codes
of `zT` at a variable of `T` and the codes of `B.tuple zT` at a variable of the disc with the same key agree. -/
theorem keyedCodes_run_of_inv {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hfill : ∀ (z : plusTextTupleOf t.hE) (cz : Fin t.ps.length → 𝐂𝐨),
      PlusNames (𝐰) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (𝐤𝐓)
        (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) root) v = none →
        ∃ c, (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (𝐰) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (words : List GroupWordNode) (zT : plusTextTupleOf t.hE)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰) t.hE words zT) :
    ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = (𝐤𝐃)[vD]? → ((𝐤𝐓)[vT]?).isSome →
      (List.ofFn (plusCodes (𝐰) t.hE zT))[vT]? = (List.ofFn (plusCodes (𝐰) tD.hE ((𝐁).tuple zT)))[vD]? := by
  have hlab := plusRunBridge'_labMaps (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok
    (keyedPair_root (plusSeamCands X) root t tD hroot) hfill
  obtain ⟨cz, hcz⟩ := plusLab_isSome (𝐰) t.hE words hz
  obtain ⟨cz', hcz', -⟩ := hlab zT cz hcz
  exact keyedCodes_run_of_names X H h t tD hroot fill ok zT ((plusLab_eq_some_iff _ _ _ _).mp hcz)
    ((plusLab_eq_some_iff _ _ _ _).mp hcz')

set_option maxHeartbeats 4000000 in
/-- **The codes of the keyed variables agree at the admissible pairs of codes on `Inv`** (the input `hkeyed` of
`letterStepSimOnS_run` at the pairs `plusAdmInv` of `Record.TotalA`, Lemma 14.47). -/
theorem keyedCodes_run_of_admInv {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hfill : ∀ (z : plusTextTupleOf t.hE) (cz : Fin t.ps.length → 𝐂𝐨),
      PlusNames (𝐰) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (𝐤𝐓)
        (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) root) v = none →
        ∃ c, (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (𝐰) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (words : List GroupWordNode) {yD yT : List 𝐂𝐨} (hA : plusAdmInv X words (𝐁) yD yT) :
    ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = (𝐤𝐃)[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]? := by
  obtain ⟨zT, hz, rfl, rfl⟩ := hA
  exact keyedCodes_run_of_inv X H h t tD hroot fill ok hfill words zT hz

set_option maxHeartbeats 4000000 in
/-- **The codes of the keyed variables agree at the admissible pairs of codes on `Inv`, for the slots of the chosen
blocks with the code of `1`** (the input `hkeyed` of `letterStepSimOnS_run` at the pairs of `Record.TotalA`,
Lemma 14.47): the slots `plusFillTuple` decode at every variable of the disc (`plusFillTuple_blocks`). -/
theorem keyedCodes_admInv_fill_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (ok : plusTextTupleOf t.hE → Prop)
    (words : List GroupWordNode) :
    ∀ yD yT : List 𝐂𝐨, plusAdmInv X words (plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)) s₁)
        ok) yD yT →
      ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = (𝐤𝐃)[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]? :=
  fun _ _ hA => keyedCodes_run_of_admInv X H h t tD hroot _ ok
    (fun _ _ _ v _ => plusFillTuple_blocks tD.hE _ s₁ v) words hA

end Run

end SymPlGH.Paper.Section14Record
