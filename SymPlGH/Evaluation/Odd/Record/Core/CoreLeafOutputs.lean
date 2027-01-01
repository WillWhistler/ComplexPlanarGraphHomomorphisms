module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreOutputClassesRoute
public import SymPlGH.Evaluation.Odd.Record.Core.CoreTensorOutputs

/-!
# The output classes of the block of an island core

Lemma 14.36 (the output classes over a concatenation), Lemma 14.36,
Lemma 14.37 (the old output of each child fixes the middle block).

The output-class fields of the data of the block of an island core (`CoreLeafData`): the output classes of the visits
of the walk of the core are `coreOutCls`, the table of a leaf is `coreOutT`, the representative of a class is the
column of its representative, and the output classes of the island node are those of the root of the walk of the core
(`coreOutCls_root`). They satisfy the recursion of Lemma 14.36 (`coreOutputClasses_route`). That recursion needs the
output letters of the tensor products of the core to be lines, and they are when the leaves of the core read words of
line letters and the outer words of its word subdivisions are lines (`coreTensor_outLetters`): `coreLeaf_outputs`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr Word LeafNodesAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {S : CouponSignature n} {d N q : ℕ} {VC : WordClasses T M}
  {Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {D : (Fin N → Fin q) → Prop} {closeL localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}
  {X : CompressedExpansion S} {Zs : List Word}
  {v₀ vm : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {cl U : CExpr S}

/-- **The output classes of the block of an island core** (Lemma 14.36): at the visit `vm` of the island node
of the walk of the text, whose arms are the closure `cl` and the enlarged root `U`, the output classes `coreOutCls` of
the visits of the walk of its core satisfy the recursion of Lemma 14.36 through the tables `coreOutT` and the
representatives of the classes, and the output classes of the island node are those of the root of the walk of the
core. The tensor products of the core have line output letters (`coreTensor_outLetters`): its leaves read words `Zs` of
line letters (`hL`, `hZ`), it has the outer words of its word subdivisions (`hp`), which are lines (`hstrip`). -/
theorem coreLeaf_outputs {tq β : ℕ}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ vm)
    (hcl : vm.node = .comp cl U) (hocc : occReadNode carries cl U = false) (hU : EnlargedC localL stripL leafL U)
    (hroot : ∃ E ps, CExpr.expandVars X Wk.ws v₀.node = some (E, ps))
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      Wk.outP c = wordPerm T.σ E.2.1)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      Wk.inProgram c = wordPerm T.σ E.1)
    (hcR : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
      ∀ f g, v.node = .comp f g → ∀ z, D z →
        v.CompRelift readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL f g z)
    (hTv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
      ∀ f g, v.node = .tensor f g → ∀ z, D z → v.TensorMoves readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g z)
    (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
      ∀ z, D z → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
    (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, ∀ l, M.isLine (T.lo l (X.letterOf y)))
    (hstrip : StripOuterLetters X Wk.ws (fun a => ∀ l, M.isLine (T.lo l a)) stripL)
    (hL : LeafNodesAt leafL Zs Wk.ws U) (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U)
    (turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)) :
    CoreOutputClasses Wk Ev (fun l c => T.Reached M l c) D localL stripL leafL VC.classes carries turnsProgram
      (coreOutCls T readers hreaders VC Wk D localL stripL leafL) (coreOutT T readers hreaders VC Wk)
      (fun K => (VC.rep K).2) (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U, tq, β) ∧
    ∀ col K z, vm.outCls T readers hreaders Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC D col K z ↔
      D z ∧ CoreVisit.OcF Wk localL stripL leafL (coreOutCls T readers hreaders VC Wk D localL stripL leafL)
        (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) col K z := by
  have hUE : ∃ E ps, CExpr.expandVars X Wk.ws U = some (E, ps) := by
    obtain ⟨E, ps, hE⟩ := expands_of_rowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
      (fun _ => false) X v₀ hroot _ h₀
    rw [hcl] at hE
    obtain ⟨u, v, w, e, e', pf, pg, -, hg, -, -⟩ := expandVars_comp_inv hE
    exact ⟨_, _, hg⟩
  have hLt := coreTensor_outLetters (Wk := Wk) (Ev := Ev) (nC := VC.classes) (carries := carries)
    (v := CoreVisit.ofRow Wk vm) (cl := cl) (tq := tq) (β := β) hdisj hZ hstrip hU hUE hL hp
  exact ⟨coreOutputClasses_route h₀ hcl hocc hU hroot houtP hinP hcR hTv hletv hvis hrep turnsProgram hLt,
    coreOutCls_root h₀ hcl hU hroot houtP hinP hcR (fun l h => (hdisj l h).2)⟩

end SymPlGH.Evaluation.Odd.Record
