module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewNodes
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesReach
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesBox
public import SymPlGH.Paper.Section14RecordPlusRunsFormNC
public import SymPlGH.Paper.Section14RecordPlusRunsInvW
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxUnit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBoxFace

/-!
# The codes of the markers of a box of a closed tree (Lemma 14.40, (R3); Lemma 14.22)

The markers of the box of a closed tree, regrouped along its contour and with its cups (`coarseBox`), carry distinct
codes of legs of its fixed tensor and of its detached tree, the two first nodes that the box writes
(`coarseBox_codes`): the regrouping and the cups carry no code. So when neither node lies below the content of a face
of a record, the codes of the markers of its contents and of the box are distinct, and a tree put into the box keeps
the markers of distinct codes (`Record.treeBoxed_codes_of_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## A tree put into a box with markers of distinct codes -/

/-- **A tree put into a box keeps markers of distinct codes**, when the markers of the box have distinct codes, each
naming a node of `S`, and no node of `S` lies below the content of a face of the record. -/
theorem Record.treeBoxed_codes_of_nodes (htr : Cat.TransColour) {r : Record} (hcov : r.Covered Cat K)
    (hr : PlusRunInvW Cat K r) {i : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ} (S : ℕ → Prop)
    (hnd : (codesAt (Record.nodeTagged Cat K r c) 0).Nodup)
    (hS : ∀ x ∈ codesAt (Record.nodeTagged Cat K r c) 0, S (legOfCode x).1)
    (hsep : ∀ f, f < r.faces.length → ∀ j, S j → j ∉ r.below (r.exprs.length + 1) (Record.faceContent r f)) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c)
        (Record.faceContent (r.treeBoxed i t kf c) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c) (Record.faceContent (r.treeBoxed i t kf c) f')) →
      f < (r.treeBoxed i t kf c).faces.length → f' < (r.treeBoxed i t kf c).faces.length → e.2.1 = e'.2.1 →
      f = f' ∧ e = e' := by
  refine Record.treeBoxed_codes hr.codes ?_ ?_
  · intro e e' he he' hc
    rw [← markers_codes] at hnd
    exact List.inj_on_of_nodup_map hnd he he' hc
  · intro f hf e he e' he' hc
    have h₁ := markers_code_reach_len htr hcov _ e he
    have hm : e'.2.1 ∈ codesAt (Record.nodeTagged Cat K r c) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he'
    have h₂ := hS _ hm
    rw [← hc] at h₂
    exact hsep f hf _ h₂ h₁

/-! ## The codes of the box -/

theorem codesAt_identChainE (ws : WordProgram) : ∀ (qs : List ℕ) (o : ℕ), codesAt (Cat.identChainE ws qs) o = []
  | [], o => codesAt_identity _ _
  | [_], o => codesAt_identity _ _
  | q :: q' :: qs, o => by
      simp only [PlusCatalogue.identChainE]
      rw [codesAt_tensor, codesAt_identity, codesAt_identChainE ws (q' :: qs)]; rfl

theorem codesAt_cupStepM (ws : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    codesAt (Cat.cupStepM ws A y B) o = [] := by
  simp only [PlusCatalogue.cupStepM, codesAt_tensor, codesAt_idPorts, codesAt_cup, List.append_nil]

/-- **The cups of a chain carry no code.** -/
theorem codesAt_cupChainE {ws : WordProgram} {l : List (ℕ × ℕ)} {a b : CExpr P.R.signature × List Item}
    (h : CupChainE Cat ws l a b) : codesAt b.1 0 = codesAt a.1 0 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [ih, codesAt_comp, codesAt_cupStepM, List.append_nil]

section Coarse

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The markers of the box of a closed tree carry distinct codes of legs of its fixed tensor and of its detached
tree**, the nodes `n` and `n + 1` for the `n` expressions before the box, in a well-typed record that extends it. -/
theorem coarseBox_codes (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (coarseBox ops scale s t t₀ N stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t) :
    (codesAt (Record.nodeTagged Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node) 0).Nodup ∧
      ∀ x ∈ codesAt (Record.nodeTagged Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node) 0,
        (legOfCode x).1 = r.exprs.length ∨ (legOfCode x).1 = r.exprs.length + 1 := by
  set n := r.exprs.length with hn
  set rb := slBoxStep ops scale s t N r with hrb
  set cs := t₀.clearStubs.contour.reverse with hcs
  set rbg := slRegroup cs rb with hrbg
  have hcsne : cs ≠ [] := by rw [hcs]; simpa using hne
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set es : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n] with hes
  have hrb1 : rb.1 = r₁.pushExprs es := rfl
  have hrb2 : rb.2.node = n + 3 := rfl
  have hr₁n : r₁.exprs.length = n := rfl
  have hge : ∀ i (e : ENode), es[i]? = some e → rb.1.exprs[n + i]? = some e := fun i e h => by
    rw [hrb1, ← hr₁n]; exact pushExprs_getElem? r₁ es i e h
  have hrb_lt : rb.2.node < rb.1.exprs.length := by
    have := (List.getElem?_eq_some_iff.mp (hge 3 _ rfl)).1; rw [hrb2]; exact this
  obtain ⟨eG, ltG, expG⟩ := slRegroup_expAt Cat K hcsne hrb_lt
  have hpg : r.program.length ≤ rbg.1.program.length := by
    have h1 : r.program.length ≤ rb.1.program.length := by
      rw [hrb1, Record.pushExprs_program]; simp [hr₁]
    exact le_trans h1 eG.programLength_le
  have hcupn : ∀ c ∈ slStubCups r.program t₀ stubs, c.2.2.1 < rbg.1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, ltC, expC⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) ltG hcupn
  have hRg : rbg.1.Extends R := slExt_trans eC hR
  have hRb : rb.1.Extends R := slExt_trans eG hRg
  have hpw : R.program.word r.program.length = [K.wire N] := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    have hw' : R.program.word r.program.length = r₁.program.word r.program.length := by
      rw [hm]; exact WordProgram.word_append _ _ (by simp [hr₁])
    rw [hw', word_eq_readBefore]
    simp [hr₁]; rfl
  have hR0 := hRb.getElem?_mg (hge 0 _ rfl)
  have hR1 := hRb.getElem?_mg (hge 1 _ rfl)
  have hR2 := hRb.getElem?_mg (hge 2 _ rfl)
  have hR3 := hRb.getElem?_mg (hge 3 _ rfl)
  obtain ⟨X0, hX0⟩ := hsome n (List.getElem?_eq_some_iff.mp hR0).1
  obtain ⟨X1, hX1⟩ := hsome (n + 1) (List.getElem?_eq_some_iff.mp hR1).1
  obtain ⟨x0, l, -, hx0, -⟩ := sspec_boxApply (Cat := Cat) (K := K) hT (n := n) hR0 hR1 hR2 hR3 hpw
    ⟨X0, hX0⟩ ⟨X1, hX1⟩ hcol hok hw 0
  -- the applied box is the fixed tensor followed by the detached tree
  have hX2 : Record.plusAt Cat (Cat.legTag R.program) K R (n + 2) = some X1 := by
    rw [plusAt_scalar' (Cat := Cat) (K := K) hR2 (by omega)]; exact hX1
  have hx0e : x0 = .comp X0 X1 := by
    have h : Record.plusAt Cat (Cat.legTag R.program) K R (n + 3) = some (.comp X0 X1) := by
      obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp hR3
      rw [plusAt_eq Cat _ K R (n + 3) hj, hej]
      simp [PlusCatalogue.nodePlus, hX0, hX2]
    rw [hx0.1] at h
    exact Option.some.inj h
  -- through the regrouping and the cups
  have hx1 := expG R hRg hT _ _ hx0
  obtain ⟨l2, x2, t2, hch, -, hx2⟩ := expC R hR hT _ _ hx1
  rw [nodeTagged_eq_of_plusAt hx2.1, codesAt_cupChainE hch]
  simp only
  rw [codesAt_comp, codesAt_identChainE, List.append_nil, hx0e, codesAt_comp]
  -- the codes of the two nodes
  obtain ⟨k, -, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR0 hX0
  have h0 := legCodesIn_wrapOcc (Cat := Cat) R.program n 0 k (Cat.flatW (legWord R.program []))
    (Cat.flatW (legWord R.program [r.program.length]))
  have h1 := codes_detached (Cat := Cat) (K := K) hR1 hX1
  have t0 : ∀ x ∈ codesAt (Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program []))
      (Cat.flatW (legWord R.program [r.program.length]))) 0, (legOfCode x).1 = n := by
    intro x hx
    obtain ⟨j, o, -, -, rfl⟩ := h0.2 x hx
    rw [legOfCode_legCode]
  refine ⟨List.nodup_append.mpr ⟨h0.1, h1.1, fun a ha b hb hab => ?_⟩, fun x hx => ?_⟩
  · have e1 := t0 a ha
    have e2 := h1.2 b hb
    rw [hab] at e1
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inl (t0 x hx)
    · exact .inr (h1.2 x hx)

/-- **The markers of the box with no legs, regrouped along the contour and with its cups, carry no code**, in a
well-typed record that extends it. -/
theorem unitCoarse_codes (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (r : Record) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (unitCoarse ops t₀ stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x) :
    codesAt (Record.nodeTagged Cat K R (unitCoarse ops t₀ stubs r).2.node) 0 = [] := by
  set n := r.exprs.length with hn
  set rb := slUnitBox ops r with hrb
  set cs := t₀.clearStubs.contour.reverse with hcs
  set es : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)] with hes
  have hrb1 : rb.1 = r.pushExprs es := rfl
  have hrb2 : rb.2.node = n + 3 := rfl
  have hge : ∀ i (e : ENode), es[i]? = some e → rb.1.exprs[n + i]? = some e := fun i e h => by
    rw [hrb1]; exact pushExprs_getElem? r es i e h
  have hrb_lt : rb.2.node < rb.1.exprs.length := by
    have := (List.getElem?_eq_some_iff.mp (hge 3 _ rfl)).1; rw [hrb2]; exact this
  obtain ⟨eG, ltG, expG⟩ := Record.slRegroup_expAt' (Cat := Cat) (K := K) cs hrb_lt
  have hpg : r.program.length ≤ (slRegroup cs rb).1.program.length := by
    have h1 : r.program.length ≤ rb.1.program.length := by rw [hrb1, Record.pushExprs_program]
    exact le_trans h1 eG.programLength_le
  have hcupn : ∀ c ∈ slStubCups r.program t₀ stubs, c.2.2.1 < (slRegroup cs rb).1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, -, expC⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) ltG hcupn
  have hRg : (slRegroup cs rb).1.Extends R := slExt_trans eC hR
  have hRb : rb.1.Extends R := slExt_trans eG hRg
  have hR2 := hRb.getElem?_mg (hge 2 _ rfl)
  have hR3 := hRb.getElem?_mg (hge 3 _ rfl)
  obtain ⟨x0, hx0⟩ := hsome (n + 2) (List.getElem?_eq_some_iff.mp hR2).1
  obtain ⟨k, hkf, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR2 hx0
  obtain ⟨hl3, hp3⟩ := plusAt_scalar_sl Cat K hR3 (by omega)
  have hl2 : R.exprLegs K (n + 2) = some ([], []) := by
    obtain ⟨hj, hej⟩ := exprs_get_of_getElem? hR2
    rw [exprLegs_eq K R (n + 2) hj, hej]; rfl
  set base := Cat.wrapOcc R.program (Cat.legTag R.program (n + 2) 0) k (Cat.flatW (legWord R.program []))
    (Cat.flatW (legWord R.program []))
  have hbase : codesAt base 0 = [] := by
    have h0 := legCodesIn_wrapOcc (Cat := Cat) R.program (n + 2) 0 k (Cat.flatW (legWord R.program []))
      (Cat.flatW (legWord R.program []))
    simp only [base, PlusCatalogue.wrapOcc]
    rw [codesAt_comp, codesAt_readsAt_legTag, codesAt_comp, codesAt_occ, codesAt_readsAt_legTag]
    simp [legWord, PlusCatalogue.flatW]
  have hx0' : Record.ExpAt Cat K R rb.2.node base [] := ⟨by rw [hrb2, hp3]; exact hx0, by rw [hrb2, hl3, hl2]⟩
  have hx1 : ∃ x1 t1, Record.ExpAt Cat K R (slRegroup cs rb).2.node x1 t1 ∧ codesAt x1 0 = [] := by
    by_cases hcs0 : cs = []
    · have e : slRegroup cs rb = rb := by unfold slRegroup; rw [if_pos hcs0]
      exact ⟨base, [], by rw [e]; exact hx0', hbase⟩
    · obtain ⟨-, -, h3⟩ := slRegroup_expAt (Cat := Cat) (K := K) hcs0 hrb_lt
      refine ⟨_, _, h3 R hRg hT _ _ hx0', ?_⟩
      rw [codesAt_comp, codesAt_identChainE, hbase]; rfl
  obtain ⟨x1, t1, hx1, hc1⟩ := hx1
  obtain ⟨l2, x2, t2, hch, -, hx2⟩ := expC R hR hT _ _ hx1
  rw [nodeTagged_eq_of_plusAt hx2.1, codesAt_cupChainE hch]
  exact hc1

end Coarse

end SymPlGH.Paper.Section14Record
