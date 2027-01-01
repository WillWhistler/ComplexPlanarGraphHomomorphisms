module

public import SymPlGH.Paper.Section14PlusTextDiscRootDataNat
public import SymPlGH.Paper.Section14PlusDiscKeysRepeat
public import SymPlGH.Paper.Section14PlusTextLeavesKeyedT
public import SymPlGH.Paper.Section14PlusTransCurrentsRoot
public import SymPlGH.Paper.Section14PlusRunTextReads

/-!
# The keys of the data of the root at the expansion and the disc of its root (proof of Lemma 14.36)

At a record, the closed text of its expansion `T` (`runText`, keys `Record.textKeys` with `rotTextKeys`) and the closed
text of the disc of its node `root` in the family with the seams (keys `Record.discKeys'` with `rotDiscKeysS` and the
counters `seamCtrA`, `seamCtrI`) satisfy `KeyRootOK'`:

* the keys of `T` list its variables (`textLeavesKeyed_rot`), once each (`Record.textKeys_nodup`);
* the keys of the disc list its variables (`discDLeaf_root'`), every key other than that of a local tensor of a map of
  a rotated form once (`Record.discKeys'_countOK`), and no variable of `T` has the key of such a local tensor
  (`textTrans_root`);
* a keyed pair has the same kind index or is a pair of corresponding readers (`keyedPair_ok`, with
  `transCurrentsMatch_root'`).

The labels `1` at the local tensors of the maps of rotated forms of the disc and the lifts at the keyed local tensors
are inputs.

* `discLeavesKeyed'_root`: the disc of the root of the family with the seams is keyed by its keys;
* `keyRootOK'_instance`: **the keys of the data of the root at the instance**.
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

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The disc of the node `root` of the family with the seams is keyed by its keys** (`Record.discKeys'` with
`rotDiscKeysS` and the counters `seamCtrA`, `seamCtrI`), at the legs of the discs. -/
theorem discLeavesKeyed'_root (cands : Bool → List Letter) (root : ℕ) (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r root = some Δ) :
    Keyed Cat K r (Record.discLeg Cat K r) (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))
      (Record.discKeys' Cat K cands r
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) root) :=
  (keyed_iff_forall₂ Cat K r _ _ _).mpr ((discDLeaf_root' (Cat := Cat) (K := K) (r := r) cands root Δ hΔ).imp
    fun _ _ h => h.1)

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

set_option maxHeartbeats 4000000 in
/-- **The keys of the data of the root at the instance**: the closed text of the expansion of a record and the closed
text of the disc of its node `root` of the family with the seams, at a record whose nodes refer to earlier nodes only
and below whose root and `root` no node lies twice, with the list `1` at the local tensors of the maps of rotated
forms of the disc on the named tuples where its labels are read (`hrotOne`) and the lifts at the keyed local tensors
(`hlift`). -/
theorem keyRootOK'_instance (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hB : r.ExprsBackward) (hNT : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hND : (r.below (r.exprs.length + 1) root).Nodup)
    (hrotOne : ∀ (v : Fin tD.ps.length) (i j : ℕ), 𝐤𝐃[v.val]? = some (.rot i j none) →
      ∀ (y : plusTextTupleOf tD.hE)
        (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
        PlusRelD t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok y → PlusNames (runWs X Cp r) tD.hE y cz' →
          cz' v = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)
    (hlift : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' → (Expr.coordCoupon tD.E (tD.ps.get v)).isSome →
      coordLift (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ 1 tD.E
          (tD.ps.get v) =
        coordLift (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ 1 t.E
          (t.ps.get v') ∨
      ((∀ (z : plusTextTupleOf t.hE)
          (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → PlusNames (runWs X Cp r) t.hE z cz →
            cz v' = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) ∧
        (∀ (y : plusTextTupleOf tD.hE)
          (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 → PlusNames (runWs X Cp r) tD.hE y cz' →
            cz' v = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1))) :
    KeyRootOK' t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok := by
  have hbank : ∀ (Y : Word) (M : ℕ), (concreteCat X).bank M → (concreteCat X).bank ((concreteCat X).trW Y M) :=
    fun Y M h => trW_bank X Y h
  have hwl : ∀ c : ℕ, (concreteCat X).bank c → ∃ a', (c, false) ∈ (concreteCat X).wl a' :=
    fun c hc => bank_mem_wl hc
  -- the disc
  have hD := discDLeaf_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ hroot
  have hkD := discLeavesKeyed'_root (concreteCat X) (recordKit X Cp.tagPeriod) r cands root tD.Δ hroot
  have hpsD0 : tD.ps.length =
      (plusVarLeaves (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) _
  have hpsD : tD.ps.length = 𝐤𝐃.length := hpsD0.trans hD.length_eq.symm
  have hcD := Record.discKeys'_countOK (concreteCat X) (recordKit X Cp.tagPeriod) cands hB seamCtrA seamCtrI root hND
  have hnT := Record.textKeys_nodup (concreteCat X) (recordKit X Cp.tagPeriod) hB hNT
  -- the expansion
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
      have hnone : ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none := by
        intro v
        cases h : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v with
        | none => rfl
        | some v' => exact absurd v'.2 (by omega)
      refine ⟨by omega, le_of_eq hpsD, fun a _ ha => by omega, ?_, ?_, ?_⟩
      rotate_left
      · intro v v' hv
        rw [hnone v] at hv
        cases hv
      · intro v v' hv
        rw [hnone v] at hv
        cases hv
      intro a b hab
      obtain ⟨k, hk⟩ : ∃ k, 𝐤𝐃[a.val]? = some k := ⟨_, List.getElem?_eq_getElem (hpsD ▸ a.2)⟩
      by_cases hrn : k.IsRotNone
      · obtain ⟨i, j, rfl⟩ := hrn
        right
        refine ⟨fun ⟨w', _⟩ => absurd w'.2 (by omega), fun y cz' hy hy' => ⟨hrotOne a i j hk y cz' hy hy',
          hrotOne b i j (hab ▸ hk) y cz' hy hy'⟩⟩
      · exact Or.inl (Fin.ext (getElem?_eq_of_countOK hcD hrn hk (hab ▸ hk)))
  | some x =>
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hT := textTrans_root (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) _ hox
      have hkT := textLeavesKeyed_rot (concreteCat X) (recordKit X Cp.tagPeriod) r hbank hwl x hox
      have hpsT0 : t.ps.length = (plusVarLeaves x).length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]
        exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) x
      have hpsT : t.ps.length = 𝐤𝐓.length := hpsT0.trans hT.length_eq.symm
      have hkT' : Keyed (concreteCat X) (recordKit X Cp.tagPeriod) r
          ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
            (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (runText X Cp r) 𝐤𝐓 := by
        rw [hc]; exact hkT
      refine ⟨le_of_eq hpsT, le_of_eq hpsD, ?_, ?_, ?_, hlift⟩
      · intro a b ha hb hab
        obtain ⟨k, hk⟩ : ∃ k, 𝐤𝐓[a]? = some k := ⟨_, List.getElem?_eq_getElem (hpsT ▸ ha)⟩
        exact keys_getElem?_eq_of_count_le_one _ a b (List.nodup_iff_count_le_one.mp hnT k) hk (hab ▸ hk)
      · intro a b hab
        obtain ⟨k, hk⟩ : ∃ k, 𝐤𝐃[a.val]? = some k := ⟨_, List.getElem?_eq_getElem (hpsD ▸ a.2)⟩
        by_cases hrn : k.IsRotNone
        · obtain ⟨i, j, rfl⟩ := hrn
          right
          refine ⟨?_, fun y cz' hy hy' => ⟨hrotOne a i j hk y cz' hy hy',
            hrotOne b i j (hab ▸ hk) y cz' hy hy'⟩⟩
          rintro ⟨w', hw'⟩
          rw [hk] at hw'
          have hyT : ∃ y, (plusVarLeaves x)[w'.val]? = some y :=
            ⟨_, List.getElem?_eq_getElem (by rw [← hpsT0]; exact w'.2)⟩
          obtain ⟨yT, hyT⟩ := hyT
          exact forall₂_rel_getElem? hT w'.val _ yT hw' hyT
        · exact Or.inl (Fin.ext (getElem?_eq_of_countOK hcD hrn hk (hab ▸ hk)))
      · exact keyedPair_ok (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) hkT' hkD
          (fun i j u v h o a => runLeg_eq_discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r h o a)
          (discLeg_leaves_subsingleton (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (transCurrentsMatch_root' cands root t tD hroot)

end Run

end SymPlGH.Paper.Section14Record
