module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafInputs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkFields

/-!
# The output classes of the visits of an island core

Lemma 14.36, Lemma 14.37 (the enlarged recursion), Lemma 14.37 (the output
word of a leaf in the value of its reading), read in the labelled frame of Section 14.

The walk of an island core is the walk of the text at the lifts (`CoreWalk` with the data of the walk of the text),
from the second arm of the island node read as a visit (`CoreVisit.ofRow`). The output class of a visit
(`coreOutCls`) is, at a leaf, the visible class of the left block of the column under the output selected word of the
visit, read through the table `coreOutT` of the values of the reading of the leaf; at every other node it is the
output class of its node of the walk of the text (`RowVisit.outCls`).

* `coreSv_outSel`: at every visit of the walk of the core other than the coupons of the first arms, the output selected
  word of the visit is the selected output word of its node (the first part of the output at the left arm of a tensor
  product, the rest at its right arm, unchanged at the second arm of a composite);
* `coreOutputClasses_route`: the output classes of the visits satisfy the recursion of Lemma 14.36 over the walk of the
  core (`CoreOutputClasses`);
* `coreOutCls_root`: the output class of the island node of the walk of the text is the output class of the root of
  the walk of its core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr decoderExpr)

section Classes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} {d N q : ℕ} (VC : WordClasses T M)
  (Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool)

/-- **The table of the output classes of a leaf** (Lemmas 14.36 and 14.37): at a value of its reading, the visible
class of the left block of the column under the output word of the value, at the left lift of the output of the
node. -/
def coreOutT (c : CExpr S) (_off : ℕ) (ρ : H) (a : CoreValue readers d) (col : Fin M.blocks) :
    Option (Fin VC.classes) :=
  (M.leftOf (T.selWord readers hreaders a.2.2 (permLift (Wk.outP c) ρ)) col).bind
    (VC.classOf (permLift (Wk.outP c) ρ))

/-- **The output class of a visit of the walk of a core** (Lemma 14.36): on the domain, at a column reached at the right
lift of the visit, at a leaf the class of the table `coreOutT` at the output selected word of the visit; at every
other node the output class of its node of the walk of the text. -/
def coreOutCls (w : CoreVisit.Of Wk) (col : Fin M.blocks) (K : Fin VC.classes) (z : Fin N → Fin q) : Prop :=
  if coreKind localL stripL leafL w.row.node = .leaf then
    D z ∧ T.Reached M w.row.ρ col ∧
      (M.leftOf (T.selWord readers hreaders ((Wk.AL z).den (w.sv z)) (permLift (Wk.outP w.row.node) w.row.ρ))
        col).bind (VC.classOf (permLift (Wk.outP w.row.node) w.row.ρ)) = some K
  else
    w.row.outCls T readers hreaders Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC D col K z

/-- **The output selected word of a visit is the selected output word of its node** on the domain. -/
def CoreSvOut (w : CoreVisit.Of Wk) : Prop :=
  ∀ z, D z → (Wk.AL z).den (w.sv z) = w.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z

variable {T readers hreaders VC Wk D localL stripL leafL}

/-- **The output class of a visit whose output selected word is that of its node is the output class of the node.** -/
theorem coreOutCls_iff_of_svOut {w : CoreVisit.Of Wk} (hw : CoreSvOut T readers hreaders Wk D w)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Fin N → Fin q) :
    coreOutCls T readers hreaders VC Wk D localL stripL leafL w col K z ↔
      w.row.outCls T readers hreaders Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC D col K z := by
  unfold coreOutCls
  split_ifs
  · unfold RowVisit.outCls
    exact and_congr_right fun hz => by rw [hw z hz]
  · exact Iff.rfl

/-- The output selected word of the second arm of a composite is that of its node, where the input permutation of
the composite is that of its first arm and the output of the first arm keeps the re-lift. -/
theorem CoreSvOut.armCR {w : CoreVisit.Of Wk} (hw : CoreSvOut T readers hreaders Wk D w) {f g : CExpr S}
    (hn : w.row.node = .comp f g) (hinPc : Wk.inProgram (.comp f g) = Wk.inProgram f)
    (hcr : ∀ z, D z → w.row.CompRelift readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL f g z) :
    CoreSvOut T readers hreaders Wk D (CoreVisit.armCR Wk w f g) := fun z hz =>
  (hw z hz).trans (w.row.outSel_comp readers hn hinPc z (hcr z hz)).symm

/-- The output selected words of the arms of a tensor product are those of their nodes, when the output of the left
arm has the length of the output of its node and the moves at the arms are those of the inputs of the arms. -/
theorem CoreSvOut.arm_t {w : CoreVisit.Of Wk} (hw : CoreSvOut T readers hreaders Wk D w) {f g : CExpr S}
    (hn : w.row.node = .tensor f g)
    (hm : ∀ z, D z → w.row.TensorMoves readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g z)
    (hlen : ∀ z, D z → ((w.row.tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g).outSel readers Wk.code Wk.act
      Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z).length = outLenC Wk.ws f) :
    CoreSvOut T readers hreaders Wk D (CoreVisit.armTL Wk w f g) ∧
      CoreSvOut T readers hreaders Wk D (CoreVisit.armTR Wk w f g) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · show (Wk.AL z).den ((Wk.AL z).take (outLenC Wk.ws f) (w.sv z)) = _
    rw [(Wk.AL z).den_take, hw z hz, w.row.outSel_tensor readers hn z (hm z hz), ← hlen z hz]
    exact List.take_left
  · show (Wk.AL z).den ((Wk.AL z).drop (outLenC Wk.ws f) (w.sv z)) = _
    rw [(Wk.AL z).den_drop, hw z hz, w.row.outSel_tensor readers hn z (hm z hz), ← hlen z hz]
    exact List.drop_left

end Classes

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {S : CouponSignature n} {d N q : ℕ} {VC : WordClasses T M}
  {Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}
  {X : CompressedExpansion S}
  {v₀ vm : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {cl U : CExpr S}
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
  (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v → ∀ z, D z →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws v.node = some (E, ps) →
      TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
  (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
  (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)

include h₀ hcl hocc in
/-- The rows of the visits of the walk of the core are nodes of the walk of the text without islands. -/
theorem coreRow_rowVisits {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL VC.classes carries (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U, tq, β) p) :
    RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ p.1.row :=
  rowVisits_of_coreReachedAt (v := CoreVisit.ofRow Wk vm) h₀ hcl hocc h

include hroot hletv in
/-- On the domain the output of the left arm of a tensor product of the walk has the length of the output of its
node: its letters are the output letters of its expansion. -/
theorem coreTensorL_outSel_length {w : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {f g : CExpr S}
    (hw : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ w)
    (hn : w.node = .tensor f g) (z : Fin N → Fin q) (hz : D z) :
    ((w.tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g).outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws
      Wk.AL Wk.HoutL z).length = outLenC Wk.ws f := by
  have hL := RowVisits.tensorL hw hn
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
    (fun _ => false) X v₀ hroot _ hL
  have h := hletv _ hL z hz hE
  rw [← outLenC_spec X Wk.ws f hE, ← h, TSel.letters, List.length_map]

include hroot hinP in
/-- The input permutation of a composite of the walk is that of its first arm. -/
theorem coreComp_inP {w : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {f g : CExpr S}
    (hw : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ w)
    (hn : w.node = .comp f g) : Wk.inProgram (.comp f g) = Wk.inProgram f := by
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
    (fun _ => false) X v₀ hroot _ hw
  rw [hn] at hE
  obtain ⟨u, w₁, w₂, ef, eg, pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE
  exact (hinP _ hE).trans (hinP f hf).symm

include h₀ hcl hocc hU hroot hinP hcR hTv hletv in
/-- **The output selected word of every visit of the walk of an island core is the selected output word of its
node** on the domain, but at the coupons of the first arms of the composites: at the root, the output of the island
node is that of its second arm; it is kept by the second arm of a composite and split at a tensor product. -/
theorem coreSv_outSel {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL VC.classes carries (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U, tq, β) p) :
    (∃ l s t, p.1.row.node = .table l s t) ∨ CoreSvOut T readers hreaders Wk D p.1 := by
  have hrow := fun {p'} (h' : CoreReachedAt Wk Ev leafL VC.classes carries
    (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U, tq, β) p') => coreRow_rowVisits h₀ hcl hocc h'
  induction h with
  | root =>
      right
      exact CoreSvOut.armCR (w := CoreVisit.ofRow Wk vm) (fun z _ => CoreVisit.den_ofRow_sv Wk vm z) hcl
        (coreComp_inP hroot hinP h₀ hcl) (hcR vm h₀ cl U hcl)
  | @compL p f g hp hc hni _ =>
      left
      have hok := coreNodeOK_of_reachedAt hU hp
      rw [hc] at hok
      rcases hok with h | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
      · cases h with
        | node _ _ => exact ⟨_, _, _, rfl⟩
        | strip _ _ => exact ⟨_, _, _, rfl⟩
        | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hni
      all_goals exact absurd h nofun
  | @compR p f g hp hc _ ih =>
      right
      rcases ih with ⟨_, _, _, h⟩ | ih
      · rw [hc] at h; cases h
      · exact CoreSvOut.armCR ih hc (coreComp_inP hroot hinP (hrow hp) hc) (hcR _ (hrow hp) f g hc)
  | @tensorL p f g hp hc ih =>
      right
      rcases ih with ⟨_, _, _, h⟩ | ih
      · rw [hc] at h; cases h
      · exact (CoreSvOut.arm_t ih hc (hTv _ (hrow hp) f g hc)
          (coreTensorL_outSel_length hroot hletv (hrow hp) hc)).1
  | @tensorR p f g hp hc ih =>
      right
      rcases ih with ⟨_, _, _, h⟩ | ih
      · rw [hc] at h; cases h
      · exact (CoreSvOut.arm_t ih hc (hTv _ (hrow hp) f g hc)
          (coreTensorL_outSel_length hroot hletv (hrow hp) hc)).2

include h₀ hcl hocc hU hroot houtP hinP hcR hTv hletv hvis hrep in
/-- **The output classes of the visits of an island core satisfy the recursion of Lemma 14.36** (`CoreOutputClasses`):
at a leaf through the table of the values of its reading, at a local composite or a word subdivision the class of its
second arm, at a tensor product the union over the classes of the right arm of the class of the left arm at the
representative (`rowVisits_comp_outCls`, `rowVisits_tensor_outCls` on the rows, which are nodes of the walk of the
text, with the output selected words of the visits read by `coreSv_outSel`), where the output words of the tensor
products of the core have line letters (`hLt`). -/
theorem coreOutputClasses_route {tq β : ℕ}
    (turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d))
    (hLt : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries
        (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U, tq, β) (w, tv, st) → w.row.node = .tensor f g →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws w.row.node = some (E, ps) →
        ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a)) :
    CoreOutputClasses Wk Ev (fun l c => T.Reached M l c) D localL stripL leafL VC.classes carries turnsProgram
      (coreOutCls T readers hreaders VC Wk D localL stripL leafL) (coreOutT T readers hreaders VC Wk)
      (fun K => (VC.rep K).2) (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U, tq, β) where
  leafO w tv st _ hk col K z := by
    unfold coreOutCls
    simp only [hk, ↓reduceIte]
    exact Iff.rfl
  compO w tv st f g hw hn _ col K z := by
    have hsv : CoreSvOut T readers hreaders Wk D w := by
      rcases coreSv_outSel h₀ hcl hocc hU hroot hinP hcR hTv hletv hw with ⟨_, _, _, h⟩ | h
      · rw [hn] at h; cases h
      · exact h
    have hrw := coreRow_rowVisits h₀ hcl hocc hw
    rw [coreOutCls_iff_of_svOut hsv, coreOutCls_iff_of_svOut (CoreSvOut.armCR hsv hn (coreComp_inP hroot hinP hrw hn)
      (hcR _ hrw f g hn))]
    exact rowVisits_comp_outCls (T := T) (readers := readers) (hreaders := hreaders) (D := D) (X := X) (v₀ := v₀)
      (island := fun _ => false) (hinP := hinP) (houtP := houtP) (hroot := hroot) (hcR := hcR) (VC := VC)
      (v := w.row) (f := f) (g := g) (hv := coreRow_rowVisits h₀ hcl hocc hw) (hn := hn) (col := col) (K := K) (z := z)
  tensO w tv st f g hw hn col K z := by
    have hsv : CoreSvOut T readers hreaders Wk D w := by
      rcases coreSv_outSel h₀ hcl hocc hU hroot hinP hcR hTv hletv hw with ⟨_, _, _, h⟩ | h
      · rw [hn] at h; cases h
      · exact h
    have hrw := coreRow_rowVisits h₀ hcl hocc hw
    obtain ⟨hL, hR⟩ := CoreSvOut.arm_t hsv hn (hTv _ hrw f g hn) (coreTensorL_outSel_length hroot hletv hrw hn)
    rw [coreOutCls_iff_of_svOut hsv]
    simp only [coreOutCls_iff_of_svOut hL, coreOutCls_iff_of_svOut hR]
    obtain ⟨E, ps, hE⟩ := expands_of_rowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
      (fun _ => false) X v₀ hroot _ hrw
    have hE₀ := hE
    rw [hn] at hE
    obtain ⟨u, w₁, u', w₂, ef, eg, pf, pg, hf, hgE, rfl, -⟩ := expandVars_tensor_inv hE
    have houtT : Wk.outP (.tensor f g) = Wk.outP g * Wk.outP f := by
      rw [houtP _ hE, houtP f hf, houtP g hgE]
      exact wordPerm_append T.σ w₁ w₂
    exact RowVisit.outCls_tensor T readers hreaders VC D w.row hn houtT (fun z hz => hTv _ hrw f g hn z hz)
      (fun z hz => by rw [hletv _ (RowVisits.tensorL hrw hn) z hz hf, houtP f hf])
      (fun z hz => by rw [hletv _ (RowVisits.tensorR hrw hn) z hz hgE, houtP g hgE])
      (fun z hz => T.isLine_of_mem_selWord readers hreaders _
        (by rw [hletv _ hrw z hz hE₀]; exact hLt w tv st f g hw hn hE₀) _)
      hvis hrep col K z

include h₀ hcl hU hroot hinP houtP hcR in
/-- **The output class of an island node is the output class of the root of the walk of its core** (Lemma 14.36): the
output class of the island node is that of its second arm (`rowVisits_comp_outCls`), the
enlarged root, whose kind is read by the probe evaluator (`isEntryKind_of_enlargedC`), and whose output selected word
is that of its node (`CoreSvOut.armCR`). -/
theorem coreOutCls_root (hdisj : ∀ l, stripL l = true → localL l = false) (col : Fin M.blocks)
    (K : Fin VC.classes) (z : Fin N → Fin q) :
    vm.outCls T readers hreaders Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC D col K z ↔
      D z ∧ CoreVisit.OcF Wk localL stripL leafL (coreOutCls T readers hreaders VC Wk D localL stripL leafL)
        (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) col K z := by
  have hsv : CoreSvOut T readers hreaders Wk D (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) :=
    CoreSvOut.armCR (w := CoreVisit.ofRow Wk vm) (fun z _ => CoreVisit.den_ofRow_sv Wk vm z) hcl
      (coreComp_inP hroot hinP h₀ hcl) (hcR vm h₀ cl U hcl)
  have hk : coreKind localL stripL leafL U ≠ .none := (isEntryKind_of_enlargedC hdisj hU).ne_none
  have hoc : CoreVisit.OcF Wk localL stripL leafL (coreOutCls T readers hreaders VC Wk D localL stripL leafL)
      (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) col K z ↔
      coreOutCls T readers hreaders VC Wk D localL stripL leafL
        (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) col K z := by
    unfold CoreVisit.OcF
    split
    · rename_i h; exact absurd h hk
    all_goals exact Iff.rfl
  rw [hoc, coreOutCls_iff_of_svOut hsv]
  exact rowVisits_comp_outCls (T := T) (readers := readers) (hreaders := hreaders) (D := D) (X := X) (v₀ := v₀)
    (island := fun _ => false) (hinP := hinP) (houtP := houtP) (hroot := hroot) (hcR := hcR) (VC := VC)
    (v := vm) (f := cl) (g := U) (hv := h₀) (hn := hcl) (col := col) (K := K) (z := z)

end Walk

end SymPlGH.Evaluation.Odd.Record
