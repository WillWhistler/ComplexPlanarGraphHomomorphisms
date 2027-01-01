module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDetached
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeMates
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxState
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleState
public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The occurrences of the box of a closed tree carried down to its target (Lemma 14.40, (R3); Lemma 14.22)

The box of a closed tree (`slBoxStep`) is the map of the tree applied to the base vector of its wire. Every occurrence
of its expansion is chained to one standing at its target, read as the ports `Y` of the items of the tree, when the
ports of the target of the map of the tree carry the occurrences down to `Y` through the partners of their places
(`freshRepX_boxApply`). Regrouped along
a list of nodes whose ports receive the occurrences of `Y`, and with cups placed on the result, every occurrence is
chained to one standing at the final target, read as the ports of the final items (`freshRepX_boxCups`).

The target of the regrouped box with its cups is read by runs of leaves with one port, one for each port of its items
(`TgtRunsAt`, `tgtRunsAt_boxCups`): at every port each occurrence of the port stands at the target
(`tgtBlock_of_tgtRuns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## The target read by runs of leaves -/

variable (Cat ws) in
/-- **The target read by runs of leaves with one port**, the ports of the runs being `W`. -/
def TgtRunsAt (e : CExpr P.R.signature) (W : List (ℕ × Bool)) : Prop :=
  ∃ Rs : List PRun, tgtL (Cat.plusProgram ws) e 0 = Cat.runsLetters ws Rs ∧ Rs.map (·.2.1) = W ∧
    ∀ R ∈ Rs, RunLeaf Cat ws e 0 R

/-- **At every port of a target read by runs of leaves, each occurrence of the port stands at the target.** -/
theorem tgtBlock_of_tgtRuns {e : CExpr P.R.signature} {W : List (ℕ × Bool)} (h : TgtRunsAt Cat ws e W) {Q : ℕ}
    (j : ℕ) (hj : j < W.length) {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q (W[j]'hj)) :
    ∃ TB, TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB (W.take j) (W[j]'hj) (W.drop (j + 1)) kd := by
  obtain ⟨Rs, ht, hp, hl⟩ := h
  have hjR : j < Rs.length := by rw [← hp] at hj; simpa using hj
  have hRj : Rs[j]? = some Rs[j] := List.getElem?_eq_getElem hjR
  have hpj : Rs[j].2.1 = W[j]'hj := by
    have := congrArg (fun l => l[j]?) hp
    simp only [List.getElem?_map, hRj, Option.map_some, List.getElem?_eq_getElem hj, Option.some.injEq] at this
    exact this
  have hk' : kd ∈ portOccs (Cat.plusProgram ws) Q Rs[j].2.1 := by rw [hpj]; exact hk
  have := tgtBlock_runs ht hp hl hRj hk'
  rw [hpj] at this
  exact ⟨_, this⟩

theorem tgtRunsAt_idPorts_comp (x : CExpr P.R.signature) (W : List (ℕ × Bool)) :
    TgtRunsAt Cat ws (.comp x (Cat.idPorts ws W)) W :=
  ⟨idRuns W (leafCount x), by rw [tgtL_comp, Nat.zero_add, tgtL_idPorts_runs], idRuns_ports W _,
    fun R h => RunLeaf.comp_right (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws W _ h)⟩

theorem tgtRunsAt_cupStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    TgtRunsAt Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) :=
  ⟨cupStepRuns Cat ws x A y B, tgtL_cupStepRuns, cupStepRuns_ports, fun _ h => runLeaf_cupStepRuns h⟩

/-- **Along a chain of placed cups the target stays read by runs of leaves**, on the ports of the items. -/
theorem tgtRunsAt_cupChainE {l : List (ℕ × ℕ)} {a b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l a b) (h : TgtRunsAt Cat ws a.1 (Cat.ports ws a.2)) :
    TgtRunsAt Cat ws b.1 (Cat.ports ws b.2) := by
  induction hc with
  | nil => exact h
  | @cons x t c₁ c₂ k q l b hs _ ih =>
    apply ih
    have e : Cat.ports ws (c₁ ++ [Item.node q false, Item.node q true] ++ c₂) =
        Cat.ports ws c₁ ++ (Cat.flatAddr ws q, false) :: dualP (Cat.flatAddr ws q, false) :: Cat.ports ws c₂ := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
    rw [e]
    exact tgtRunsAt_cupStep x _ _ _

/-- **The target of the regrouped box with its cups is read by runs of leaves**, on the ports of its items. -/
theorem tgtRunsAt_boxCups {x0 : CExpr P.R.signature} {qs : List ℕ} (hqs : qs ≠ []) {l : List (ℕ × ℕ)}
    {b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l (.comp x0 (Cat.identChainE ws qs), qs.map (Item.node · false)) b) :
    TgtRunsAt Cat ws b.1 (Cat.ports ws b.2) := by
  apply tgtRunsAt_cupChainE hc
  simp only
  rw [identChainE_eq_idPorts_ne qs hqs, ports_nodes_false]
  exact tgtRunsAt_idPorts_comp x0 _

/-- **Every occurrence of the regrouped box with its cups is chained to one standing at its target** (see the head of
the file). -/
theorem freshRepX_boxCups {Q : ℕ} (hQl : 0 < Cat.qLen ws Q) {x0 : CExpr P.R.signature} {Y : List (ℕ × Bool)}
    {qs : List ℕ} (hqs : qs ≠ []) (h0 : FreshRepX Cat ws x0 Y Q)
    (hM : PortMap Cat ws Q Y (qs.map fun q => (Cat.flatAddr ws q, false))) {l : List (ℕ × ℕ)}
    {b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l (.comp x0 (Cat.identChainE ws qs), qs.map (Item.node · false)) b) :
    FreshRepX Cat ws b.1 (Cat.ports ws b.2) Q := by
  apply FreshRepX.cupChainE hQl hc
  simp only
  rw [identChainE_eq_idPorts_ne qs hqs, ports_nodes_false]
  exact FreshRepX.compDown h0 (FreshRepX.idPorts hQl _) (hdown_of_srcTied (srcTied_idPorts _) hM)

/-! ## The box applied to the base vector -/

variable {K : RecordKit} {R : Record}

theorem boxApply_flatW_listed (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact Cat.wl_listed b a hb

variable {Q : ℕ} (hQ : Q < Cat.n0 R.program) (hQl : 0 < Cat.qLen R.program Q)
include hQ hQl

/-- **Every occurrence of the expansion of a detached tree is chained to one standing at its target**, the ports of
the items of the tree, when the ports of the target of the map of the tree carry the occurrences down to them through the
partners of their places. -/
theorem freshRepX_detachedAt {j w : ℕ} {t : RTree} {m0 : Letter} (he : R.exprs[j]? = some (.detached t w))
    {X : CExpr P.R.signature} (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X)
    (hsrc : (K.detached t R.program w).src = [m0]) (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side m0) t) (hcov : Cat.TreeCovered R.program (Cat.side m0) t)
    (hports : ∀ l, t.items = some l → ∀ q ∈ Cat.ports R.program (dualItems l), q.1 < Cat.n1 R.program)
    (hlenY : ∀ l, t.items = some l →
      mapTreeLen Cat R.program t = Cat.pLen R.program (Cat.ports R.program (dualItems l)))
    (hM : ∀ l, t.items = some l →
      PortMapW Cat R.program Q (mapTreePorts Cat R.program (Cat.side m0) t) (Cat.ports R.program (dualItems l))
        (mapTreePart Cat R.program t)) :
    ∃ l, t.items = some l ∧ FreshRepX Cat R.program X (Cat.ports R.program (dualItems l)) Q := by
  obtain ⟨m, kI, kO, kW, l, tm, hm, hkI, hkO, htm, hkW, hl, rfl⟩ := plusAt_detached_eq (Cat := Cat) he hX
  rw [hsrc] at hm
  cases hm
  set ws := R.program
  set s := Cat.side m0
  have hc2 : ∀ a ∈ [Cat.colourLetter s true, Cat.colourLetter s false], a ∈ Cat.letters := by
    simp [hcol true, hcol false]
  have hc1 : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [hcol false]
  have hnil : ∀ a ∈ ([] : Word), a ∈ Cat.letters := by simp
  have htm' : Cat.treeMap ws (Cat.legTag ws) j s t 2 = some (tm.1, tm.2) := htm
  have hblk := (blk_treeMap (Cat := Cat) (ws := ws) j s t 2 hcov tm htm).1
  have hW := wrapOcc_lengths (Cat := Cat) (ws := ws) j tm.2 kW _ [] hc2 hnil 0
  refine ⟨l, hl, freshRepX_detShapeE hQ hQl hcol (hports l hl)
    (wrapOcc_dead hQ j 0 kI _ _ (Cat.wl_listed m0) hc2 0) (wrapOcc_dead hQ j 1 kO _ _ hnil hc1 0)
    (wrapOcc_dead hQ j tm.2 kW _ _ hc2 hnil 0) (by rw [length_srcLs, hW.1]; rfl) (by rw [length_tgtL, hW.2]; rfl)
    (freshRepX_treeMap_mates hQ hQl hcol htm' hok hblk (hM l hl)) ?_ (PortMap.refl Q _) rfl⟩
  obtain ⟨π, -, -, hlen, -⟩ := mapSpec_treeMap j s hcol t 2 tm.1 tm.2 htm' hok 0
  rw [length_tgtL, hlen, hlenY l hl]

/-- **Every occurrence of the box of a closed tree applied to the base vector of its wire is chained to one standing
at its target** (see the head of the file). -/
theorem freshRepX_boxApply (hT : R.WellTyped K) {n tag pw N c : ℕ} {t : RTree} {m0 : Letter}
    (h0 : R.exprs[n]? = some (.fixed tag [] [pw])) (h1 : R.exprs[n + 1]? = some (.detached t N))
    (h2 : R.exprs[n + 2]? = some (.scalar c (n + 1))) (h3 : R.exprs[n + 3]? = some (.apply (n + 2) n))
    (hpw : R.program.word pw = [m0])
    (hx0 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R n = some x)
    (hx1 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R (n + 1) = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters) (hok : TreeOK Cat R.program (Cat.side m0) t)
    (hcov : Cat.TreeCovered R.program (Cat.side m0) t)
    (hports : ∀ l, t.items = some l → ∀ q ∈ Cat.ports R.program (dualItems l), q.1 < Cat.n1 R.program)
    (hlenY : ∀ l, t.items = some l →
      mapTreeLen Cat R.program t = Cat.pLen R.program (Cat.ports R.program (dualItems l)))
    (hM : ∀ l, t.items = some l →
      PortMapW Cat R.program Q (mapTreePorts Cat R.program (Cat.side m0) t) (Cat.ports R.program (dualItems l))
        (mapTreePart Cat R.program t)) :
    ∃ x l, t.items = some l ∧ Record.ExpAt Cat K R (n + 3) x (dualItems l) ∧
      FreshRepX Cat R.program x (Cat.ports R.program (dualItems l)) Q := by
  obtain ⟨hn3, he3⟩ := exprs_get_of_getElem? h3
  obtain ⟨hn1, he1⟩ := exprs_get_of_getElem? h1
  obtain ⟨hn0, he0⟩ := exprs_get_of_getElem? h0
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    rw [exprLegs_eq K R n hn0, he0]; rfl
  obtain ⟨src1, tgt1, hlg1, -, -, -⟩ := hT (n + 1) hn1
  have hlg1' := hlg1
  rw [exprLegs_eq K R (n + 1) hn1, he1] at hlg1'
  simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hlg1'
  obtain ⟨l, hl, hsrc1, htgt1⟩ := hlg1'
  have hl1 : R.exprLegs K (n + 1) = some ((K.detached t R.program N).src.map Item.wire, dualItems l) := by
    rw [hlg1, hsrc1, htgt1]
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K h2 (by omega)
  rw [hl1] at hl2
  obtain ⟨src3, tgt3, hlg3, -⟩ := hT (n + 3) hn3
  have hlg3' := hlg3
  rw [exprLegs_eq K R (n + 3) hn3, he3] at hlg3'
  simp only [ENode.legs, show n < n + 3 by omega, show n + 2 < n + 3 by omega, ↓reduceIte, hl0, hl2,
    Option.bind_some] at hlg3'
  have hsrc : (K.detached t R.program N).src = [m0] := by
    split at hlg3'
    · next hc =>
      have : itemsWord R.program ((K.detached t R.program N).src.map Item.wire) =
          (K.detached t R.program N).src := by
        generalize (K.detached t R.program N).src = L
        induction L with
        | nil => rfl
        | cons a L ih => simp only [List.map_cons, itemsWord, List.flatMap_cons, Item.word] at ih ⊢; rw [ih]; rfl
      rw [this] at hc
      rw [← hc]; simp [itemsWord, Item.word, hpw]
    · cases hlg3'
  obtain ⟨x0, hx0⟩ := hx0
  obtain ⟨x1, hx1⟩ := hx1
  obtain ⟨k, hk, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) h0 hx0
  rw [← hp2] at hx1
  obtain ⟨hl3, hp3⟩ := plusAt_apply_sl Cat K hT h3 (by omega) (by omega) hx0 hx1 hl0 hl2
  rw [hp2] at hx1
  obtain ⟨l', hl', hF⟩ := freshRepX_detachedAt hQ hQl h1 hx1 hsrc hcol hok hcov hports hlenY hM
  rw [hl] at hl'
  cases hl'
  refine ⟨_, l, hl, ⟨hp3, hl3⟩, FreshRepX.comp_dead (wrapOcc_dead hQ n 0 k _ _ (boxApply_flatW_listed _) (boxApply_flatW_listed _) 0)
    hF⟩

end SymPlGH.Paper.Section14Record
