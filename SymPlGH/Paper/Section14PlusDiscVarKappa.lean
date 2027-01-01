module

public import SymPlGH.Paper.Section14PlusKeyRootInst
public import SymPlGH.Paper.Section14PlusHidCupQ1
public import SymPlGH.Paper.Section14PlusRunRecordFacts

/-!
# The relation of the variables of the disc of the root to those of the expansion (Lemma 14.47, Lemma 14.36)

The bridge from the closed text of the expansion `T` of a record to the closed text of the disc of its node `root` in
the family with the seams reads the variables through their keys: the variable `vD` of the disc is related to the
variable `vT` of `T` (`plusKappaRel`) exactly when the key of `vD` is the key of `vT`
(`plusKappaRel_runBridge'_iff`). Every key of `T` other than that of a local tensor of a map of a rotated form occurs in
the disc at most once, and `T` has no such key, so at most one variable of the disc is related to a variable of `T`
(`plusKappaRel_runBridge'_inj`, and at the closed record of an outcome of the run `plusKappaRel_run_inj`).

The admissible pairs of codes are taken on `Inv` of `T` (`plusAdmInv`); those of the support of the table of `T`
(`plusAdm`) are among them (`plusAdm_imp_inv`), and the facts of `Record.TotalA` pass to a smaller set of pairs
(`Record.totalA_mono`, `totalA_plusAdm_of_inv`).

A letter map that takes the reader of a variable of `T` on a run of a labelled leaf to the reader of a variable of the
disc with the same key gives the variables `hvar` of `totalA_of_simS` and of `plusTurnName_witOn`
(`hvar_of_readerKeys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {RT : RecordDatum P.L} {G : Type}
  [Group G] {TL : LiftedLetters RT P.R.letters G} {act : G → RT.Perms → RT.Perms} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {κrel : ℕ → ℕ → Prop} {c : CExpr P.R.signature}

/-- **The facts of `Record.TotalA` pass to a smaller set of admissible pairs.** -/
theorem Record.totalA_mono {Adm Adm' : List (Fin d) → List (Fin d) → Prop} (h : ∀ y yT, Adm' y yT → Adm y yT)
    (hT : Record.TotalA Cat K r TL act code κrel c Adm) : Record.TotalA Cat K r TL act code κrel c Adm' := by
  intro Y x hx p hp hl
  obtain ⟨h1, ℓ, h2⟩ := hT Y x hx p hp hl
  exact ⟨fun y yT hA => h1 y yT (h y yT hA), ℓ, fun y yT hA => h2 y yT (h y yT hA)⟩

end SymPlGH.Paper.Decorations

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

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

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the maps of rotated forms in the expansion. -/
local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
/-- The keys of the maps of rotated forms in the discs with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))

/-! ## The relation of the variables through the keys -/

/-- **A variable of the disc is related to a variable of `T` through the bridge read off the keys exactly when the
variable of `T` is the one with the key of the variable of the disc.** -/
theorem plusKappaRel_runBridge'_iff (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop) (vD vT : ℕ) :
    plusKappaRel X (plusRunBridge' cands rotT rotD root t tD fill ok) vD vT ↔
      ∃ h : vD < tD.ps.length,
        (keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
          (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) ⟨vD, h⟩).map Fin.val =
          some vT :=
  Iff.rfl

/-- **The key form of the relation**: when the keys of `T` list its variables without repetition, a variable `vD` of
the disc with the key of the variable `vT` of `T` is related to it. -/
theorem plusKappaRel_runBridge'_of_key (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (hnd : (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r).Nodup)
    {vD vT : ℕ} (hvD : vD < tD.ps.length) (hvT : vT < t.ps.length) {k : PlusVarKey}
    (hkD : (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root)[vD]? = some k)
    (hkT : (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)[vT]? = some k) :
    plusKappaRel X (plusRunBridge' cands rotT rotD root t tD fill ok) vD vT := by
  refine ⟨hvD, ?_⟩
  have hlt : vT < (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r).length :=
    (List.getElem?_eq_some_iff.mp hkT).1
  have hidx : (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r).idxOf k = vT := by
    obtain ⟨hlt', he⟩ := List.getElem?_eq_some_iff.mp hkT
    rw [← he]
    exact hnd.idxOf_getElem vT hlt'
  show (keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
    (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) ⟨vD, hvD⟩).map Fin.val = some vT
  unfold keyVarMap
  simp only [hkD]
  simp [hidx, hvT]

set_option maxHeartbeats 4000000 in
/-- **At most one variable of the disc of the root is related to a variable of `T`** (the injectivity `hκ` of
`plusTurnName_cup`, `startSort_of_simS`), at a record whose nodes refer to earlier nodes only and below whose root and
`root` no node lies twice: every key of the disc other than that of a local tensor of a map of a rotated form occurs
once (`Record.discKeys'_countOK`) and no variable of `T` has the key of such a local tensor (`textTrans_root`). -/
theorem plusKappaRel_runBridge'_inj (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hB : r.ExprsBackward) (hND : (r.below (r.exprs.length + 1) root).Nodup) :
    ∀ vD vD' vT, plusKappaRel X (plusRunBridge' cands 𝐫𝐓 𝐫𝐃 root t tD fill ok) vD vT →
      plusKappaRel X (plusRunBridge' cands 𝐫𝐓 𝐫𝐃 root t tD fill ok) vD' vT → vD = vD' := by
  intro vD vD' vT hk1 hk2
  obtain ⟨h1, e1⟩ := hk1
  obtain ⟨h2, e2⟩ := hk2
  obtain ⟨v', hv', hv'T⟩ := Option.map_eq_some_iff.mp e1
  obtain ⟨w', hw', hvw⟩ := Option.map_eq_some_iff.mp e2
  have hvw' : w' = v' := Fin.ext (hvw.trans hv'T.symm)
  subst hvw'
  change keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 ⟨vD, h1⟩ = some w' at hv'
  change keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 ⟨vD', h2⟩ = some w' at hw'
  have hD := discDLeaf_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ hroot
  have hpsD0 : tD.ps.length =
      (plusVarLeaves (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) _
  have hcD := Record.discKeys'_countOK (concreteCat X) (recordKit X Cp.tagPeriod) cands hB seamCtrA seamCtrI root hND
  cases hox : (PlusCatalogue.plusFrom (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none with
  | none =>
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have h0 : t.ps.length = 0 := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]; rfl
      exact absurd w'.2 (by omega)
  | some x =>
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hT := textTrans_root (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) _ hox
      have hpsT0 : t.ps.length = (plusVarLeaves x).length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]
        exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) x
      have hpsT : t.ps.length = 𝐤𝐓.length := hpsT0.trans hT.length_eq.symm
      obtain ⟨k1, h1D, h1T⟩ := keyVarMap_key (le_of_eq hpsT) hv'
      obtain ⟨k2, h2D, h2T⟩ := keyVarMap_key (le_of_eq hpsT) hw'
      rw [h1T] at h2T
      cases h2T
      by_cases hrn : k1.IsRotNone
      · exfalso
        obtain ⟨i, j, rfl⟩ := hrn
        obtain ⟨yT, hyT⟩ : ∃ y, (plusVarLeaves x)[w'.val]? = some y :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hpsT0]; exact w'.2)⟩
        exact forall₂_rel_getElem? hT w'.val _ yT h1T hyT
      · exact getElem?_eq_of_countOK hcD hrn h1D h2D

set_option maxHeartbeats 4000000 in
/-- **At most one variable of the disc of the root is related to a variable of `T`, at the closed record of an outcome
of the run** (`plusKappaRel_runBridge'_inj` with the facts of the run, `runRecordFacts`). -/
theorem plusKappaRel_run_inj {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (cands : Bool → List Letter)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop) :
    ∀ vD vD' vT, plusKappaRel X (plusRunBridge' cands 𝐫𝐓 𝐫𝐃 root t tD fill ok) vD vT →
      plusKappaRel X (plusRunBridge' cands 𝐫𝐓 𝐫𝐃 root t tD fill ok) vD' vT → vD = vD' := by
  have hF := runRecordFacts H h
  have hND : (r.below (r.exprs.length + 1) root).Nodup := hF.rootEq ▸ hF.belowNodup
  exact plusKappaRel_runBridge'_inj X cands root t tD hroot fill ok hF.backward hND

/-! ## The admissible pairs of codes on `Inv` -/

/-- **The admissible pairs of codes on `Inv` of `T`**: the codes of the tuple `B.tuple zT` of the disc and of the tuple
`zT` of the expansion, for a tuple `zT` of `Inv` of `T`. -/
def plusAdmInv (words : List GroupWordNode) {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    (B : PlusTextBridge t.hE tD.hE) (y yT : List (Fin (textLabelCount (𝐃)))) : Prop :=
  ∃ zT : plusTextTupleOf t.hE, plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT ∧
    y = List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT)) ∧ yT = List.ofFn (plusCodes (𝐰) t.hE zT)

/-- The admissible pairs of the support of the table of `T` are admissible pairs on `Inv`. -/
theorem plusAdm_imp_inv (words : List GroupWordNode) {r : Record} {t : PlusClosedText X Cp r}
    {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE) {y yT : List (Fin (textLabelCount (𝐃)))}
    (h : plusAdm X B y yT) : plusAdmInv X words B y yT := by
  obtain ⟨zT, hl, hy, hyT⟩ := h
  exact ⟨zT, plusLiftedTable_support_inv (runWs X Cp r) t.hE words zT hl, hy, hyT⟩

/-- **`Record.TotalA` at the admissible pairs on `Inv` gives it at the admissible pairs of the support** (the form of
`plusTurnName_cup`). -/
theorem totalA_plusAdm_of_inv (words : List GroupWordNode) {r : Record} {t : PlusClosedText X Cp r}
    {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE) {κrel : ℕ → ℕ → Prop}
    {c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    (hT : Record.TotalA (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (plusAct X (routeTyping X) (concExtra X))
      (textLabelCode (𝐃)) κrel c (plusAdmInv X words B)) :
    Record.TotalA (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (plusAct X (routeTyping X) (concExtra X))
      (textLabelCode (𝐃)) κrel c (plusAdm X B) :=
  Record.totalA_mono (fun _ _ h => plusAdm_imp_inv X words B h) hT

/-! ## The variables from a letter map keeping the keys of the readers -/

set_option maxHeartbeats 4000000 in
/-- **The variables `hvar` from a letter map keeping the keys of the readers**: when the letter map takes the reader
of every variable `v` of `T` on a run of a labelled leaf to the reader of a variable of the disc with the key of `v`,
the variables of `T` there map under it to related variables of the disc, at a record whose keys of `T` list its
variables once each. -/
theorem hvar_of_readerKeys (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (hnd : (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r).Nodup)
    (hlenT : t.ps.length = (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r).length)
    (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
    (hkeys : ∀ x v, U x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 → ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root)[vD]? =
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)[v]?) :
    ∀ x v, U x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X (plusRunBridge' cands rotT rotD root t tD fill ok) vD v := by
  intro x v hU hv
  obtain ⟨vD, hvD, hk⟩ := hkeys x v hU hv
  have hvT : v < t.ps.length := by
    have h1 := (varLetters_snd_range _ 0 0 x v hv).2
    rw [Nat.zero_add] at h1
    exact h1.trans_eq (CExpr.length_varKinds _ _ _ t.hE)
  have hvD' : vD < tD.ps.length := by
    have h1 := (varLetters_snd_range _ 0 0 _ vD hvD).2
    rw [Nat.zero_add] at h1
    exact h1.trans_eq (CExpr.length_varKinds _ _ _ tD.hE)
  obtain ⟨k, hkT⟩ : ∃ k, (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)[v]? = some k :=
    ⟨_, List.getElem?_eq_getElem (hlenT ▸ hvT)⟩
  exact ⟨vD, hvD, plusKappaRel_runBridge'_of_key X cands rotT rotD root t tD fill ok hnd hvD' hvT (hk.trans hkT) hkT⟩

end SymPlGH.Paper.Section14Record
