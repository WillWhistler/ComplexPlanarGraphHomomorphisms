module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafAt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBudget
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafHubFacts

/-!
# The box of the closed tree of the hub in the final digon (Lemma 14.22, proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the hub is the end `x` and its closed tree before its normal form
is the tree of `x`. Its normal form reads, on the program of the normal forms, the string of the contour of the closed
tree with its crossings on legs that end nowhere removed (`Record.sl_hub_string`); the closed tree lies on the program
with distinct keys and its own removed crossings (`SlAt.th₀_facts`); and the box of the closed tree of the hub has the
facts the pipeline needs (`SlAt.hub_box`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {r : Record}

/-- **The string of the closed tree of the hub after its normal form**, in the final digon with the tip on the shore
`R`: the string of the closed tree before it with its crossings on legs that end nowhere removed. -/
theorem Record.sl_hub_string (Kt : OpenKit) (hrun : RunInv K r) (d : ℕ) (nm : Naming)
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hx : ∀ o ∈ (r.slTx d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand false) r.program o) :
    itemsString (r.slProgram d) (r.slHubTree d).contour =
      itemsString (r.slProgram d) (r.slTh₀ d).clearStubs.contour := by
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  have hth : r.slTh₀ d = r.slTx d := by rw [Record.slTh₀_eq r d hfin, if_pos hside]
  set σ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hσ
  have hlt : r.slHubTree d = ((r.slTx d).norm σ).1 := by unfold Record.slHubTree; rw [if_pos hside]; rfl
  have hlt' : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [if_pos hside]
  have hpre := Record.sl_pre_x hrun d
  have hBσ := (Record.sb_sLL_spec hrun d).2.1
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hrun d Kt false).grow
  have hws : r.slProgram d = ((r.slTx d).norm σ).2.1.1 ++ m := by unfold Record.slProgram; rw [hm]; rfl
  set nm' := normNaming ((r.slTx d).norm σ).2.2 nm with hnm'
  obtain ⟨hag, -, -, -⟩ := norm_agrees_ext Kt false hBσ hpre.1 hpre.2.1 hpre.2.2 nm m nm' fun κ _ => rfl
  have hrwu : (r.slHubTree d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hlt']
    exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_x hrun d (Kt.strand false) hx)
  have hrw₀ : (r.slTx d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hmr]; exact readoutWords_ext hrun.backward nm' hx
  rw [hth, ← RTree.word_toCTree _ _ nm' _ hrwu,
    ← RTree.word_toCTree _ _ nm' _ (RTree.readoutWords_clearStubs _ hrw₀), hlt, hws]
  exact hag.2.1

namespace SlAt

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The closed tree of the hub before its normal form**, in the final digon with the tip on the shore `R`: it lies
on the program of the normal forms, with its contour and the contour with its crossings on legs that end nowhere
removed; its keys are distinct; and the removed crossings of the normal forms on its keys are its own. -/
theorem th₀_facts (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) :
    (r.slTh₀ d).NodesBelow (r.slProgram d).length ∧
      (∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slProgram d).length) ∧
      (∀ x ∈ (r.slTh₀ d).clearStubs.contour, x.1 < (r.slProgram d).length) ∧
      (r.slTh₀ d).keys.Nodup ∧
      (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTh₀ d).keys)) = (r.slTh₀ d).deadCross := by
  have hrun := h.run
  have hS := h.slShape
  have hth : r.slTh₀ d = r.slTx d := by rw [Record.slTh₀_eq r d hfin, if_pos hside]
  have hx := Record.sl_norm_x hrun d shadedKit₀ false
  have hy := Record.sl_norm_y hrun d shadedKit₀ false
  have hpre := Record.sl_pre_x hrun d
  obtain ⟨a, ea⟩ := hx.grow
  obtain ⟨b, eb⟩ := hy.grow
  have hw : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
    unfold Record.slProgram; rw [eb, ea, List.append_assoc]
  have hb : (r.slTx d).NodesBelow (r.slProgram d).length :=
    RTree.nodesBelow_le (by rw [hw, List.length_append]; omega) _ hpre.1
  rw [hth]
  have hcx : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; simp [hfin]
  exact ⟨hb, RTree.contour_lt _ hb, RTree.contour_lt _ (RTree.nodesBelow_clearStubs _ hb),
    Record.sl_tx_nodup hrun hS hcx, Record.sl_stubs_filter_x hrun hS⟩

/-- **The box of the closed tree of the hub in normal form**, in the final digon with the tip on the shore `R`, on the
wire `N'` of the box test: the facts of `sl_box_chain_facts` against the closed tree of the hub before its normal
form. -/
theorem hub_box (laws : KitLaws Kt letters decs) {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N' : ℕ}
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (r.slHubTree d).NodesBelow (r.slProgram d).length ∧ K.bank (!r.graph.slSide d) (K.wire N') ∧
      (K.detached (r.slHubTree d) (r.slProgram d) N').src = [K.wire N'] ∧
      NaturalVal Kt (NVal.smul (K.const (scale N')) (K.detached (r.slHubTree d) (r.slProgram d) N')) ∧
      kgen K (NVal.smul (K.const (scale N')) (K.detached (r.slHubTree d) (r.slProgram d) N')) ∧
      (r.slHubTree d).items = some ((r.slHubTree d).contour.map fun x => Item.node x.1 x.2) ∧
      (K.detached (r.slHubTree d) (r.slProgram d) N').tgt =
        itemsWord (r.slProgram d) (dualItems ((r.slHubTree d).contour.map fun x => Item.node x.1 x.2)) ∧
      (∀ x ∈ dualItems ((r.slHubTree d).contour.map fun x => Item.node x.1 x.2),
        x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ []) ∧
      itemsWord (r.slProgram d) (dualItems ((r.slHubTree d).contour.map fun x => Item.node x.1 x.2)) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTh₀ d).clearStubs.contour) ∧
      ((r.slHubTree d).isEmptyEquality = true → (r.slTh₀ d).clearStubs.contour = []) := by
  have hrun := h.run
  obtain ⟨-, -, hh₀', -, -⟩ := h.th₀_facts hfin hside
  have hd0 := h.dart
  subst hd0
  have hok := SymPlGH.Paper.Section14Record.SLCase.Valid.hub_ok_final h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away h.applies laws
    hside hfin
  have hB : Backward (r.slProgram (e y).val) := (Record.sl_norm_y hrun (e y).val shadedKit₀ false).backward
  have hne : ∀ p < (r.slProgram (e y).val).length, (r.slProgram (e y).val).word p ≠ [] := fun p hp =>
    (sl_prog_ne_on hrun (e y).val h.on p hp).1
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨hxo, -⟩ := sl_end_readoutOk h.den h.uinv hrun h.applies he1 (SLCase.Valid.shoreX h.valid)
  have hstr := Record.sl_hub_string Kt hrun (e y).val (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
    hfin hside hxo
  rw [hside] at hN' ⊢
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := sl_box_chain_facts hBF r.graph false hB hne hok hN' hstr hh₀'
  exact ⟨hok.below, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩

end SlAt

end SymPlGH.Paper.Section14Record
