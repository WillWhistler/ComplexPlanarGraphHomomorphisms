module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormShared
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherAt
public import SymPlGH.Paper.Section14RecordEntranceForms
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes
public import SymPlGH.Paper.Section14RecordEntranceFormsValues

/-!
# The runs of the stored forms of the entrance, step by step (Lemma 14.21, Lemma 14.39, the stored forms)

At a record `R` whose nodes have their expansions (`Record.ExpOK`) and which extends the record after a step that
writes a node with its form, the runs of the map of the form against its node (`Record.FormAtX`), with the target items
of the node nodes of the program, hold when no shared leaf occurs in the node (`Record.FormOK`). This holds for a cup
(`formOK_cupStep`), is kept by a fixed scalar (`formOK_scalarStep`), by a closing of both at the same letter
(`formOK_closeStep`) and, when `R` carries the runs through its rotations (`Record.RotRunsAt`), by a rotation
(`formOK_rotStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The codes of the markers of an expansion are distinct codes of legs of fixed maps** written at the nodes
`lo, …, hi - 1`. -/
def MapCodesIn (R : Record) (c : CExpr P.R.signature) (lo hi : ℕ) : Prop :=
  (codesAt c 0).Nodup ∧ ∀ l ∈ codesAt c 0, ∃ i t s g j, lo ≤ i ∧ i < hi ∧ R.exprs[i]? = some (ENode.fixedMap t s g) ∧
    l = legCode i 0 j

theorem MapCodesIn.mono {R : Record} {c : CExpr P.R.signature} {lo hi hi' : ℕ} (h : MapCodesIn R c lo hi)
    (hh : hi ≤ hi') : MapCodesIn R c lo hi' := by
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨i, t, s, g, j, h1, h2, h3, h4⟩ := h.2 l hl
  exact ⟨i, t, s, g, j, h1, by omega, h3, h4⟩

theorem MapCodesIn.same {R : Record} {c d : CExpr P.R.signature} {lo hi : ℕ} (h : MapCodesIn R c lo hi)
    (e : codesAt d 0 = codesAt c 0) : MapCodesIn R d lo hi := by
  unfold MapCodesIn; rw [e]; exact h

variable (Cat K) in
/-- **The runs of the form of a step at `R`**: the map and the node are nodes of the record after the step, and when no
shared leaf of `R` occurs in the node, the runs of the map against the node at `R` hold, the target items of the node
are nodes of the program, and the markers of the map carry distinct codes of legs of fixed maps written from the node
`lo` on. -/
def Record.FormOK (R : Record) (lo : ℕ) (rf : Record × BVForm) : Prop :=
  rf.2.map < rf.1.exprs.length ∧ rf.2.node < rf.1.exprs.length ∧
    (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) →
      Record.FormAtX Cat K R rf.2.map rf.2.node ∧ Record.TgtNodesAt K R rf.2.node ∧
        MapCodesIn R (Record.nodeTagged Cat K R rf.2.map) lo rf.1.exprs.length)

theorem Extends.getElem?_lt {s R : Record} (h : Extends s R) {i : ℕ} (hi : i < s.exprs.length) :
    R.exprs[i]? = s.exprs[i]? := by
  obtain ⟨es, rfl⟩ := h
  rw [Record.pushExprs_exprs, List.getElem?_append_left hi]

theorem Extends.getElem?_push {s R : Record} {es : List ENode} (h : Extends (s.pushExprs es) R) {i : ℕ}
    {e : ENode} (he : es[i]? = some e) : R.exprs[s.exprs.length + i]? = some e := by
  have hi : i < es.length := (List.getElem?_eq_some_iff.mp he).1
  rw [h.getElem?_lt (by rw [Record.pushExprs_exprs, List.length_append]; omega), Record.pushExprs_exprs,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, he]

/-- **The expressions of `R` begin with those of `s`.** -/
def ExtE (s R : Record) : Prop := ∃ es, R.exprs = s.exprs ++ es

theorem Extends.extE {s R : Record} (h : Extends s R) : ExtE s R := by
  obtain ⟨es, rfl⟩ := h
  exact ⟨es, Record.pushExprs_exprs _ _⟩

theorem ExtE.of_extends {a b R : Record} (h : Extends a b) (h' : ExtE b R) : ExtE a R := by
  obtain ⟨es, rfl⟩ := h
  obtain ⟨fs, hf⟩ := h'
  exact ⟨es ++ fs, by rw [hf, Record.pushExprs_exprs, List.append_assoc]⟩

theorem ExtE.getElem?_lt {s R : Record} (h : ExtE s R) {i : ℕ} (hi : i < s.exprs.length) :
    R.exprs[i]? = s.exprs[i]? := by
  obtain ⟨es, h⟩ := h
  rw [h, List.getElem?_append_left hi]

theorem ExtE.getElem?_push {s R : Record} {es : List ENode} (h : ExtE (s.pushExprs es) R) {i : ℕ}
    {e : ENode} (he : es[i]? = some e) : R.exprs[s.exprs.length + i]? = some e := by
  have hi : i < es.length := (List.getElem?_eq_some_iff.mp he).1
  rw [h.getElem?_lt (by rw [Record.pushExprs_exprs, List.length_append]; omega), Record.pushExprs_exprs,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, he]

theorem nodeTagged_scalar {R : Record} {j c a : ℕ} (he : R.exprs[j]? = some (.scalar c a)) (ha : a < j) :
    Record.nodeTagged Cat K R j = Record.nodeTagged Cat K R a := by
  have h := plusAt_scalar' (Cat := Cat) (K := K) he ha
  unfold Record.plusAt at h
  unfold Record.nodeTagged
  rw [h]

theorem exprLegs_scalar {R : Record} {j c a : ℕ} (he : R.exprs[j]? = some (.scalar c a)) (ha : a < j) :
    R.exprLegs K j = R.exprLegs K a := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [exprLegs_eq K R j hj, hej]
  simp [ENode.legs, ha]

variable {R : Record}

/-- **A fixed scalar of both keeps the runs.** -/
theorem formOK_scalarStep (c : ℕ) {lo : ℕ} {rf : Record × BVForm} (h : Record.FormOK Cat K R lo rf)
    (hx : ExtE (scalarStep c rf).1 R) : Record.FormOK Cat K R lo (scalarStep c rf) := by
  obtain ⟨hm, hn, hX⟩ := h
  have hlen : (scalarStep c rf).1.exprs.length = rf.1.exprs.length + 2 := by
    simp [scalarStep, Record.pushExprs_length]
  have e0 : R.exprs[rf.1.exprs.length]? = some (.scalar c rf.2.map) := hx.getElem?_push (i := 0) rfl
  have e1 : R.exprs[rf.1.exprs.length + 1]? = some (.scalar c rf.2.node) := hx.getElem?_push (i := 1) rfl
  refine ⟨by show rf.1.exprs.length < _; omega, by show rf.1.exprs.length + 1 < _; omega, fun hsh => ?_⟩
  show Record.FormAtX Cat K R rf.1.exprs.length (rf.1.exprs.length + 1) ∧ Record.TgtNodesAt K R (rf.1.exprs.length + 1) ∧
    MapCodesIn R (Record.nodeTagged Cat K R rf.1.exprs.length) lo (scalarStep c rf).1.exprs.length
  have t0 := nodeTagged_scalar (Cat := Cat) (K := K) e0 (by omega)
  have t1 := nodeTagged_scalar (Cat := Cat) (K := K) e1 (by omega)
  have l0 := exprLegs_scalar (K := K) e0 (by omega)
  have l1 := exprLegs_scalar (K := K) e1 (by omega)
  change Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (rf.1.exprs.length + 1)) at hsh
  rw [t1] at hsh
  obtain ⟨⟨⟨sa, ta, hla, hlc⟩, X⟩, hT, hC⟩ := hX hsh
  refine ⟨⟨⟨sa, ta, by rw [l0, hla], by rw [l1, hlc]⟩, by rw [t0, t1]; exact X⟩, fun sa' ta' h' => ?_,
    by rw [t0, hlen]; exact hC.mono (by omega)⟩
  rw [l1] at h'
  exact hT sa' ta' h'

/-- **A cup of the same node in both has the same runs.** -/
theorem formOK_cupStep (hE : Record.ExpOK Cat K R) (p : ℕ) (r : Record) (hx : ExtE (cupStep p r).1 R) :
    Record.FormOK Cat K R r.exprs.length (cupStep p r) := by
  have hlen : (cupStep p r).1.exprs.length = r.exprs.length + 2 := by simp [cupStep, Record.pushExprs_length]
  have e0 : R.exprs[r.exprs.length]? = some (.cup p) := hx.getElem?_push (i := 0) rfl
  have e1 : R.exprs[r.exprs.length + 1]? = some (.cup p) := hx.getElem?_push (i := 1) rfl
  refine ⟨by show r.exprs.length < _; omega, by show r.exprs.length + 1 < _; omega, fun hsh => ?_⟩
  show Record.FormAtX Cat K R r.exprs.length (r.exprs.length + 1) ∧ Record.TgtNodesAt K R (r.exprs.length + 1) ∧
    MapCodesIn R (Record.nodeTagged Cat K R r.exprs.length) r.exprs.length (cupStep p r).1.exprs.length
  obtain ⟨hj0, he0⟩ := List.getElem?_eq_some_iff.mp e0
  obtain ⟨hj1, he1⟩ := List.getElem?_eq_some_iff.mp e1
  have hl0 : R.exprLegs K r.exprs.length = some ([], [Item.node p false, Item.node p true]) := by
    rw [exprLegs_eq K R _ hj0, he0]; rfl
  have hl1 : R.exprLegs K (r.exprs.length + 1) = some ([], [Item.node p false, Item.node p true]) := by
    rw [exprLegs_eq K R _ hj1, he1]; rfl
  have p0 : Record.plusAt Cat (Cat.legTag R.program) K R r.exprs.length =
      some (.cup (Cat.flatAddr R.program p, false)) := by
    rw [plusAt_eq Cat _ K R _ hj0, he0]; rfl
  have p1 : Record.plusAt Cat (Cat.legTag R.program) K R (r.exprs.length + 1) =
      some (.cup (Cat.flatAddr R.program p, false)) := by
    rw [plusAt_eq Cat _ K R _ hj1, he1]; rfl
  change Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (r.exprs.length + 1)) at hsh
  rw [nodeTagged_eq_of_plusAt p1] at hsh
  refine ⟨⟨⟨[], _, hl0, hl1⟩, id, id, fun _ β => β, fun _ β => β, fun _ => False, fun _ => False, ?_⟩,
    fun sa ta h it hit => ?_, ?_⟩
  · rw [nodeTagged_eq_of_plusAt p0, nodeTagged_eq_of_plusAt p1]
    exact formRunsX_refl (by simp [runSrc]) hsh
  rw [hl1] at h
  cases h
  obtain ⟨s', t', hl', -, -, hon⟩ := hE.typed _ hj1
  rw [hl1] at hl'
  cases hl'
  have hp := hon (Item.node p false) (by simp)
  simp only [Item.InProgram] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl <;> simp [itemIsNode, hp]
  · rw [nodeTagged_eq_of_plusAt p0]
    exact ⟨by rw [codesAt_cup]; exact List.nodup_nil, fun l hl => by rw [codesAt_cup] at hl; simp at hl⟩

/-- **A closing of both at the same letter against the same node keeps the runs.** -/
theorem formOK_closeStep (hE : Record.ExpOK Cat K R) (i p : ℕ) {lo : ℕ} {rf : Record × BVForm}
    (h : Record.FormOK Cat K R lo rf) (hx : ExtE (closeStep i p rf).1 R) :
    Record.FormOK Cat K R lo (closeStep i p rf) := by
  obtain ⟨hm, hn, hX⟩ := h
  have hlen : (closeStep i p rf).1.exprs.length = rf.1.exprs.length + 2 := by
    simp [closeStep, Record.pushExprs_length]
  have e0 : R.exprs[rf.1.exprs.length]? = some (.close rf.2.map i p) := hx.getElem?_push (i := 0) rfl
  have e1 : R.exprs[rf.1.exprs.length + 1]? = some (.close rf.2.node i p) := hx.getElem?_push (i := 1) rfl
  refine ⟨by show rf.1.exprs.length < _; omega, by show rf.1.exprs.length + 1 < _; omega, fun hsh => ?_⟩
  change Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (rf.1.exprs.length + 1)) at hsh
  have hsh' := Record.noShOcc_of_close hE e1 (by omega) hsh
  obtain ⟨X, hT, hC⟩ := hX hsh'
  obtain ⟨X', hc, hT', -⟩ := Record.formAtX_closeNodes hE e0 e1 (by omega) (by omega) X hT hsh
  exact ⟨X', hT', (hC.same hc).mono (by rw [hlen]; omega)⟩

/-- **The codes of a fixed map with a marker on each leg** are the codes of its legs. -/
theorem mapCodesIn_wrapOcc {R : Record} {n t : ℕ} {A B : List ℕ} (e0 : R.exprs[n]? = some (.fixedMap t A B))
    (k : Fin P.R.signature.coupons) :
    MapCodesIn R (Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program A))
      (Cat.flatW (legWord R.program B))) n (n + 1) := by
  have hcw : codesAt (Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program A))
      (Cat.flatW (legWord R.program B))) 0 =
      (List.range (Cat.flatW (legWord R.program A)).length).map (fun j => legCode n 0 (0 + j)) ++
        (List.range (Cat.flatW (legWord R.program B)).length).map
          (fun j => legCode n 0 ((Cat.flatW (legWord R.program A)).length + j)) := by
    unfold PlusCatalogue.wrapOcc
    rw [codesAt_comp, codesAt_comp, codesAt_readsAt, codesAt_occ, codesAt_readsAt, List.nil_append]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hcw, List.nodup_append]
    refine ⟨(List.nodup_range).map_on fun a _ b _ h => ?_, (List.nodup_range).map_on fun a _ b _ h => ?_,
      fun a ha b hb hab => ?_⟩
    · have := (legCode_inj h).2.2; omega
    · have := (legCode_inj h).2.2; omega
    · simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨j, hj, rfl⟩ := ha
      obtain ⟨j', hj', rfl⟩ := hb
      have := (legCode_inj hab).2.2; omega
  · rw [hcw] at hl
    simp only [List.mem_append, List.mem_map, List.mem_range] at hl
    rcases hl with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · exact ⟨n, t, A, B, _, le_rfl, by omega, e0, rfl⟩
    · exact ⟨n, t, A, B, _, le_rfl, by omega, e0, rfl⟩

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation keeps the runs**, at a record that carries the runs through its rotations. -/
theorem formOK_rotStep (hE : Record.ExpOK Cat K R) (RA : Record.RotRunsAt Cat K R) (p k : ℕ) {lo : ℕ}
    {rf : Record × BVForm} (h : Record.FormOK Cat K R lo rf) (hx : ExtE (rotStep ops p k rf).1 R) :
    Record.FormOK Cat K R lo (rotStep ops p k rf) := by
  obtain ⟨hm, hn, hX⟩ := h
  have hlen : (rotStep ops p k rf).1.exprs.length = rf.1.exprs.length + 5 := by
    simp [rotStep, rotateNodes, Record.pushExprs_length]
  have hxi : ∀ i (e : ENode), (rotateNodes ops rf.1 rf.2 p k)[i]? = some e →
      R.exprs[rf.1.exprs.length + i]? = some e := fun i e he => hx.getElem?_push he
  have e4 : R.exprs[rf.1.exprs.length + 4]? = some (.rotate rf.2.node k) := hxi 4 _ rfl
  refine ⟨by show rf.1.exprs.length + 3 < _; omega, by show rf.1.exprs.length + 4 < _; omega, fun hsh => ?_⟩
  change Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (rf.1.exprs.length + 4)) at hsh
  have hsh' := Record.noShOcc_of_rotate hE e4 (by omega) hsh
  obtain ⟨X, hT, hC⟩ := hX hsh'
  obtain ⟨X', hc, hT', -⟩ := Record.formAtX_rotNodes ops hE RA hxi hm hn X hT hsh
  exact ⟨X', hT', (hC.same hc).mono (by rw [hlen]; omega)⟩

/-- **A juxtaposition of two forms keeps the runs**: the gathering fixed map before the juxtaposed maps, when the
gathered wires carry no colour letter. -/
theorem formOK_juxtStep (hE : Record.ExpOK Cat K R) (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    (banks : List ℕ) (base₀ : ℕ) {f₁ : BVForm} {rf : Record × BVForm} {s₁ : Record} {lo₁ lo₂ : ℕ}
    (h₁ : Record.FormOK Cat K R lo₁ (s₁, f₁)) (h₂ : Record.FormOK Cat K R lo₂ rf)
    (hl₁ : lo₁ ≤ s₁.exprs.length) (hs : s₁.exprs.length ≤ lo₂) (hl₂ : lo₂ ≤ rf.1.exprs.length)
    (hx : ExtE (juxtStep banks base₀ ops f₁ rf).1 R)
    (hcol : ∀ a ∈ Cat.flatW (legWord R.program (bankNodes banks base₀ f₁.right f₁.left ++
      bankNodes banks base₀ rf.2.right rf.2.left)), Cat.isColour a = false) :
    Record.FormOK Cat K R lo₁ (juxtStep banks base₀ ops f₁ rf) := by
  obtain ⟨hm₁, hn₁, hX₁⟩ := h₁
  obtain ⟨hm₂, hn₂, hX₂⟩ := h₂
  simp only at hm₁ hn₁ hX₁
  set g := rf.1.exprs.length with hg
  set tag := ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left
  set A := bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
    (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left)
  set B := bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left
  set ci := ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left
  set r₁ := rf.1.pushExpr (.fixedMap tag A B) with hr₁
  have hl₁ : r₁.exprs.length = g + 1 := Record.pushExpr_exprs_length _ _
  have hJ : (juxtStep banks base₀ ops f₁ rf).1 = r₁.pushExprs (juxtNodes r₁.exprs.length f₁ rf.2 g ci) := rfl
  rw [hJ] at hx
  have e0 : R.exprs[g]? = some (.fixedMap tag A B) := by
    rw [hx.getElem?_lt (by rw [Record.pushExprs_exprs, List.length_append]; omega), Record.pushExprs_exprs,
      List.getElem?_append_left (by omega)]
    simp [r₁, Record.pushExpr, g]
  have e1 : R.exprs[g + 1]? = some (.mtensor f₁.map rf.2.map) := by
    have := hx.getElem?_push (i := 0) (e := .mtensor f₁.map rf.2.map) rfl; rwa [hl₁] at this
  have e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1)) := by
    have := hx.getElem?_push (i := 1) (e := .mcomp g r₁.exprs.length) rfl; rwa [hl₁] at this
  have e3 : R.exprs[g + 3]? = some (.scalar ci (g + 2)) := by
    have := hx.getElem?_push (i := 2) (e := .scalar ci (r₁.exprs.length + 1)) rfl; rwa [hl₁] at this
  have e4 : R.exprs[g + 4]? = some (.juxt f₁.node rf.2.node) := by
    have := hx.getElem?_push (i := 3) (e := .juxt f₁.node rf.2.node) rfl; rwa [hl₁] at this
  have hform : (juxtStep banks base₀ ops f₁ rf).2 = ⟨g + 4, ops.gatherR f₁.right f₁.left rf.2.right rf.2.left,
      ops.gatherL f₁.right f₁.left rf.2.right rf.2.left, g + 3⟩ := by
    show (⟨r₁.exprs.length + 3, _, _, r₁.exprs.length + 2⟩ : BVForm) = _
    rw [hl₁]
  have hlen : (juxtStep banks base₀ ops f₁ rf).1.exprs.length = g + 5 := by
    rw [hJ, Record.pushExprs_length, hl₁]; simp [juxtNodes]
  refine ⟨by rw [hform, hlen]; show g + 3 < g + 5; omega, by rw [hform, hlen]; show g + 4 < g + 5; omega,
    fun hsh => ?_⟩
  rw [hform] at hsh ⊢
  simp only at hsh ⊢
  obtain ⟨hs₁, hs₂⟩ := Record.noShOcc_of_juxt hE e4 (by omega) (by omega) hsh
  obtain ⟨X₁, hT₁, hC₁⟩ := hX₁ hs₁
  obtain ⟨X₂, hT₂, hC₂⟩ := hX₂ hs₂
  obtain ⟨hg0, hge0⟩ := List.getElem?_eq_some_iff.mp e0
  have hcov := hE.cov _ (List.getElem_mem hg0)
  rw [hge0] at hcov
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show (Cat.fixed tag (legWord R.program A) (legWord R.program B)).isSome from hcov)
  have Y := Record.formRunsX_gather_at hinj htr hE hpos e0 e1 e2 (by omega) (by omega) hk hcol X₁ X₂
  obtain ⟨X, hc, hT⟩ := Record.formAtX_juxtNodes hE e0 e1 e2 e3 e4 (by omega) (by omega) (by omega) (by omega) hk Y X₁ X₂
    hT₁ hT₂
  refine ⟨X, hT, ?_⟩
  rw [hlen]
  have hG := mapCodesIn_wrapOcc (Cat := Cat) e0 k
  have hC₁' := hC₁.mono (show s₁.exprs.length ≤ lo₂ from hs)
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, List.nodup_append, List.nodup_append]
    refine ⟨hG.1, ⟨hC₁.1, hC₂.1, fun a ha b hb hab => ?_⟩, fun a ha b hb hab => ?_⟩
    · subst hab
      obtain ⟨i, -, -, -, j₁, -, hi, -, he⟩ := hC₁'.2 a ha
      obtain ⟨i', -, -, -, j₂, hi', -, -, he'⟩ := hC₂.2 a hb
      have := (legCode_inj (he.symm.trans he')).1; omega
    · subst hab
      obtain ⟨i, -, -, -, j₁, hi, -, -, he⟩ := hG.2 a ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨i', -, -, -, j₂, -, hi', -, he'⟩ := hC₁'.2 a hb
        have := (legCode_inj (he.symm.trans he')).1; omega
      · obtain ⟨i', -, -, -, j₂, -, hi', -, he'⟩ := hC₂.2 a hb
        have := (legCode_inj (he.symm.trans he')).1; omega
  · rw [hc] at hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, t₀, s₀, g₀, j, h1, h2, h3, h4⟩ := hG.2 l hl
      exact ⟨i, t₀, s₀, g₀, j, by omega, by omega, h3, h4⟩
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨i, t₀, s₀, g₀, j, h1, h2, h3, h4⟩ := hC₁'.2 l hl
        exact ⟨i, t₀, s₀, g₀, j, h1, by omega, h3, h4⟩
      · obtain ⟨i, t₀, s₀, g₀, j, h1, h2, h3, h4⟩ := hC₂.2 l hl
        exact ⟨i, t₀, s₀, g₀, j, by omega, by omega, h3, h4⟩

end SymPlGH.Paper.Section14Record
