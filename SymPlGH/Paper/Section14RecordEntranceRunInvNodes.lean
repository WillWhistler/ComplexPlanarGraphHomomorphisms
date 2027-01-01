module

public import SymPlGH.Paper.Section14RecordEntranceFormsFaces
public import SymPlGH.Paper.Section14RecordEntranceRunInvSteps

/-!
# The nodes of the expressions of the record of `D₀` with forms (Lemma 14.21, proof of Lemma 14.23)

Every step that writes the contents of the faces of `D₀` with their forms appends nodes that refer to earlier nodes
only; its closings are at nodes of the program of `D₀`; every snake bends one letter of a transport or an identity
on a node of the program of `D₀`; its fixed tensors and maps have at most six legs; and it writes no placed cup and
no detached tree (`ExprsOK`). So the expressions of `entranceWithForms` have these properties
(`entranceWithForms_exprsOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Nodes of the expressions written by the steps -/

/-- **A node of the expressions written by the steps**, at the address `i` of the list `es`: it refers to earlier
nodes; a closing is at a node below `N`; a snake bends one letter of a transport or an identity on a node below `N`;
a fixed tensor or map has at most six legs; it is no placed cup and no detached tree. -/
def StepEntryOK (N : ℕ) (es : List ENode) (i : ℕ) (e : ENode) : Prop :=
  (∀ c ∈ e.refs, c < i) ∧
  match e with
  | .close _ _ p => p < N
  | .rotMap tR _ _ k => k = 1 ∧ ∃ p, p < N ∧
      (es[tR]? = some (.ident p) ∨ ∃ (w : ℕ) (inv : Bool), es[tR]? = some (.transport p w inv))
  | .fixed _ s g => s.length + g.length ≤ 6
  | .fixedMap _ s g => s.length + g.length ≤ 6
  | .placeCup _ _ _ => False
  | .detached _ _ => False
  | _ => True

/-- Every node of a list of expressions is written by the steps. -/
def ExprsOK (N : ℕ) (es : List ENode) : Prop := ∀ (i : ℕ) (h : i < es.length), StepEntryOK N es i es[i]

theorem StepEntryOK.append {N : ℕ} {es : List ENode} {i : ℕ} {e : ENode} (h : StepEntryOK N es i e) (hi : i ≤ es.length)
    (more : List ENode) : StepEntryOK N (es ++ more) i e := by
  refine ⟨h.1, ?_⟩
  obtain ⟨h1, h2⟩ := h
  cases e with
  | rotMap tR tL j k =>
    have ht : tR < es.length := by have := h1 tR (by simp [ENode.refs]); omega
    obtain ⟨hk, p, hp, hq⟩ := h2
    refine ⟨hk, p, hp, ?_⟩
    rw [List.getElem?_append_left ht]
    exact hq
  | _ => exact h2

theorem exprsOK_append {N : ℕ} {es more : List ENode} (h : ExprsOK N es)
    (hm : ∀ (j : ℕ) (hj : j < more.length), StepEntryOK N (es ++ more) (es.length + j) more[j]) :
    ExprsOK N (es ++ more) := by
  intro i hi
  by_cases h' : i < es.length
  · rw [List.getElem_append_left h']
    exact (h i h').append (by omega) more
  · have hj : i - es.length < more.length := by simp at hi; omega
    rw [List.getElem_append_right (by omega)]
    have := hm (i - es.length) hj
    rwa [show es.length + (i - es.length) = i by omega] at this

/-! ## The steps -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ N : ℕ)

/-- **A step written by the steps**: the new record extends the old one, its expressions are written by the steps,
and the node and the map of the returned form are nodes of it. -/
def StepNodes (r : Record) (rf : Record × BVForm) : Prop :=
  Extends r rf.1 ∧ ExprsOK N rf.1.exprs ∧ rf.2.node < rf.1.exprs.length ∧ rf.2.map < rf.1.exprs.length

theorem length_bankNodes (R L : Option ℕ) : (bankNodes banks base₀ R L).length ≤ 2 := by
  cases R <;> cases L <;> simp [bankNodes]

theorem boxStep_nodes (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) (hr : ExprsOK N r.exprs)
    (hg : g.length ≤ 3) : StepNodes N r (boxStep banks base₀ R L tag t g r) := by
  have hb := length_bankNodes banks base₀ R L
  refine ⟨⟨_, rfl⟩, ?_, by simp [boxStep, Record.pushExprs_length], by simp [boxStep, Record.pushExprs_length]⟩
  show ExprsOK N (r.pushExprs _).exprs
  rw [Record.exprs_after_push]
  refine exprsOK_append hr fun j hj => ?_
  match j, hj with
  | 0, _ => exact ⟨by simp [ENode.refs], by simp only [List.getElem_cons_zero]; omega⟩
  | 1, _ => exact ⟨by simp [ENode.refs], by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; simp; omega⟩

theorem cupStep_nodes (p : ℕ) (r : Record) (hr : ExprsOK N r.exprs) : StepNodes N r (cupStep p r) := by
  refine ⟨⟨_, rfl⟩, ?_, by simp [cupStep, Record.pushExprs_length], by simp [cupStep, Record.pushExprs_length]⟩
  show ExprsOK N (r.pushExprs _).exprs
  rw [Record.exprs_after_push]
  refine exprsOK_append hr fun j hj => ?_
  match j, hj with
  | 0, _ => exact ⟨by simp [ENode.refs], trivial⟩
  | 1, _ => exact ⟨by simp [ENode.refs], trivial⟩

theorem closeStep_nodes (i p : ℕ) {r : Record} {rf : Record × BVForm} (h : StepNodes N r rf) (hp : p < N) :
    StepNodes N r (closeStep i p rf) := by
  obtain ⟨he, hok, hn, hm⟩ := h
  refine ⟨he.trans ⟨_, rfl⟩, ?_, by simp [closeStep, Record.pushExprs_length], by
    simp [closeStep, Record.pushExprs_length]⟩
  show ExprsOK N (rf.1.pushExprs _).exprs
  rw [Record.exprs_after_push]
  refine exprsOK_append hok fun j hj => ?_
  match j, hj with
  | 0, _ => exact ⟨by simp [ENode.refs]; omega, hp⟩
  | 1, _ => exact ⟨by simp [ENode.refs]; omega, hp⟩

theorem scalarStep_nodes (c : ℕ) {r : Record} {rf : Record × BVForm} (h : StepNodes N r rf) :
    StepNodes N r (scalarStep c rf) := by
  obtain ⟨he, hok, hn, hm⟩ := h
  refine ⟨he.trans ⟨_, rfl⟩, ?_, by simp [scalarStep, Record.pushExprs_length], by
    simp [scalarStep, Record.pushExprs_length]⟩
  show ExprsOK N (rf.1.pushExprs _).exprs
  rw [Record.exprs_after_push]
  refine exprsOK_append hok fun j hj => ?_
  match j, hj with
  | 0, _ => exact ⟨by simp [ENode.refs]; omega, trivial⟩
  | 1, _ => exact ⟨by simp [ENode.refs]; omega, trivial⟩

theorem rotSideNode_ok (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) (es : List ENode) (i : ℕ) :
    StepEntryOK N es i (rotSideNode ops s Q p o) := by
  cases o <;> (refine ⟨by simp [rotSideNode, ENode.refs], ?_⟩; simp only [rotSideNode])

theorem rotStep_nodes (p k : ℕ) {r : Record} {rf : Record × BVForm} (h : StepNodes N r rf) (hp : p < N)
    (hk : k = 1) : StepNodes N r (rotStep ops p k rf) := by
  obtain ⟨he, hok, hn, hm⟩ := h
  refine ⟨he.trans ⟨_, rfl⟩, ?_, by simp [rotStep, rotateForm, rotateNodes, Record.pushExprs_length], by
    simp [rotStep, rotateForm, rotateNodes, Record.pushExprs_length]⟩
  show ExprsOK N (rf.1.pushExprs _).exprs
  rw [Record.exprs_after_push]
  refine exprsOK_append hok fun j hj => ?_
  simp only [rotateNodes, List.length_cons, List.length_nil] at hj
  match j, hj with
  | 0, _ => exact rotSideNode_ok ops N _ _ _ _ _ _
  | 1, _ => exact rotSideNode_ok ops N _ _ _ _ _ _
  | 2, _ =>
    refine ⟨by simp [rotateNodes, ENode.refs]; omega, hk, p, hp, ?_⟩
    simp only [rotateNodes]
    rw [List.getElem?_append_right (by omega), Nat.sub_self]
    cases rf.2.right with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨_, _, rfl⟩
  | 3, _ => exact ⟨by simp [rotateNodes, ENode.refs], trivial⟩
  | 4, _ => exact ⟨by simp [rotateNodes, ENode.refs]; omega, trivial⟩

theorem juxtStep_nodes (f₁ : BVForm) {r : Record} {rf : Record × BVForm} (h : StepNodes N r rf)
    (h₁ : f₁.node < r.exprs.length) (h₁' : f₁.map < r.exprs.length) :
    StepNodes N r (juxtStep banks base₀ ops f₁ rf) := by
  obtain ⟨he, hok, hn, hm⟩ := h
  have hl := he.length_le
  refine ⟨he.trans ⟨_ :: _, rfl⟩, ?_, by simp [juxtStep, juxtNodes, Record.pushExprs_length], by
    simp [juxtStep, juxtNodes, Record.pushExprs_length]⟩
  show ExprsOK N ((rf.1.pushExpr _).pushExprs _).exprs
  rw [Record.exprs_after_push]
  show ExprsOK N ((rf.1.exprs ++ [_]) ++ _)
  have hb1 := length_bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
    (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left)
  have hb2 := length_bankNodes banks base₀ f₁.right f₁.left
  have hb3 := length_bankNodes banks base₀ rf.2.right rf.2.left
  refine exprsOK_append (exprsOK_append hok fun j hj => ?_) fun j hj => ?_
  · match j, hj with
    | 0, _ => exact ⟨by simp [ENode.refs], by simp only [List.getElem_cons_zero, List.length_append]; omega⟩
  · simp only [juxtNodes, List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => exact ⟨by simp [juxtNodes, ENode.refs]; omega, trivial⟩
    | 1, _ => exact ⟨by simp [juxtNodes, ENode.refs], trivial⟩
    | 2, _ => exact ⟨by simp [juxtNodes, ENode.refs], trivial⟩
    | 3, _ => exact ⟨by simp [juxtNodes, ENode.refs]; omega, trivial⟩

theorem scalarsStep_nodes : ∀ (cs : List ℕ) {r : Record} {rf : Record × BVForm}, StepNodes N r rf →
    StepNodes N r (scalarsStep cs rf)
  | [], _, _, h => h
  | c :: cs, _, _, h => scalarsStep_nodes cs (scalarStep_nodes N c h)

end Steps

/-! ## The contents of the faces of `D₀` -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

set_option quotPrecheck false in
local notation "𝐍" => (entranceAt C x wt).program.length

theorem sectorStep_nodes (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hkm : k < halfDegree x v) (r : Record)
    (hr : ExprsOK 𝐍 r.exprs) :
    StepNodes 𝐍 r (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r) := by
  have hs := site_lt' C x wt v
  have hm1 := halfDegree_pos x v
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  unfold nodesPerSite at hs
  unfold sectorStep
  split_ifs with h1 h0 h2
  · exact boxStep_nodes _ _ _ _ _ _ _ _ r hr (by simp)
  · exact cupStep_nodes _ _ r hr
  · exact rotStep_nodes ops _ _ _ (boxStep_nodes _ _ _ _ _ _ _ _ r hr (by simp)) (by omega) rfl
  · have ha := rotStep_nodes ops _ (o + 2 * m) 1 (boxStep_nodes banks (bankBase C x wt) 𝐍 (B.sR (shoreSide v) m m)
      (B.sL (shoreSide v) m m) (B.sTag (shoreSide v) m m) (C.split (shoreSide v) m) [o + m, keepDual m o k,
        o + 2 * m - 1] r hr (by simp)) (by omega) rfl
    set a := rotStep ops (o + 2 * m) 1 (boxStep banks (bankBase C x wt) (B.sR (shoreSide v) m m)
      (B.sL (shoreSide v) m m) (B.sTag (shoreSide v) m m) (C.split (shoreSide v) m) [o + m, keepDual m o k,
        o + 2 * m - 1] r)
    have hb := boxStep_nodes banks (bankBase C x wt) 𝐍 (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1 ha.2.1 (by simp)
    have hj := juxtStep_nodes ops banks (bankBase C x wt) 𝐍 a.2 (r := a.1) hb ha.2.2.1 ha.2.2.2
    exact closeStep_nodes 𝐍 2 (o + m) ⟨ha.1.trans hj.1, hj.2⟩ (by omega)

theorem dartStep_nodes (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : ExprsOK 𝐍 r.exprs) : StepNodes 𝐍 r (dartStep C x wt ops B banks d r) :=
  sectorStep_nodes C x wt ops B banks (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd) r hr

theorem dartKeepDual_lt' (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    dartKeepDual x d < (entranceAt C x wt).program.length := by
  have h1 := halfDegree_pos x (dartSite x d)
  have h2 := ef_sectorIndex_lt x d hd
  have h3 := site_lt' C x wt (dartSite x d)
  rw [← ef_dartSite_eq] at h2
  unfold dartKeepDual keepDual nodesPerSite at *
  split_ifs <;> omega

theorem pairStep_nodes (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false)
    (r : Record) (hr : ExprsOK 𝐍 r.exprs) : StepNodes 𝐍 r (pairStep C x wt ops B banks dR dL r) := by
  have he := rotStep_nodes ops 𝐍 (dartKeepDual x dR) 1 (boxStep_nodes banks (bankBase C x wt) 𝐍 B.eR B.eL B.eTag
    C.edgeBox [dartKeep x dR, dartKeep x dL] r hr (by simp)) (dartKeepDual_lt' C x wt dR hR) rfl
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r)
  have hsR := dartStep_nodes C x wt ops B banks dR hR e.1 he.2.1
  have hj₁ := juxtStep_nodes ops banks (bankBase C x wt) 𝐍 e.2 (r := e.1) hsR he.2.2.1 he.2.2.2
  have hc₁ := closeStep_nodes 𝐍 1 (dartKeep x dR) ⟨he.1.trans hj₁.1, hj₁.2⟩ (dartKeep_lt' C x wt dR hR)
  have hr₁ := rotStep_nodes ops 𝐍 (dartKeepDual x dL) 1 hc₁ (dartKeepDual_lt' C x wt dL hL) rfl
  set r₁ := rotStep ops (dartKeepDual x dL) 1
    (closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 (dartStep C x wt ops B banks dR e.1)))
  have hsL := dartStep_nodes C x wt ops B banks dL hL r₁.1 hr₁.2.1
  have hj₂ := juxtStep_nodes ops banks (bankBase C x wt) 𝐍 r₁.2 (r := r₁.1) hsL hr₁.2.2.1 hr₁.2.2.2
  exact closeStep_nodes 𝐍 (dartItems x dR).length (dartKeep x dL) ⟨hr₁.1.trans hj₂.1, hj₂.2⟩
    (dartKeep_lt' C x wt dL hL)

theorem pairsRest_nodes : ∀ (l : List (Fin (board D x).dartCount)), (∀ d ∈ l, icol x d = false) →
    ∀ {r : Record} {rf : Record × BVForm}, StepNodes 𝐍 r rf →
      StepNodes 𝐍 r (pairsRest C x wt ops B banks l rf)
  | dR :: dL :: l, hl, r, rf, h => by
    have hP := pairStep_nodes C x wt ops B banks dR dL (hl dR (by simp)) (hl dL (by simp)) rf.1 h.2.1
    have hJ := juxtStep_nodes ops banks (bankBase C x wt) 𝐍 rf.2 (r := rf.1) hP h.2.2.1 h.2.2.2
    rw [pairsRest]
    exact pairsRest_nodes l (fun d hd => hl d (by simp [hd])) ⟨h.1.trans hJ.1, hJ.2⟩
  | [], _, _, _, h => h
  | [_], _, _, _, h => h

theorem faceStep_nodes (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : ExprsOK 𝐍 r.exprs) : StepNodes 𝐍 r (faceStep C x wt ops B banks d r) := by
  have hcol : ∀ e ∈ (faceWalk x d).reverse, icol x e = false :=
    fun e he => icol_faceWalk x d hd e (List.mem_reverse.mp he)
  unfold faceStep
  split
  next dR dL l heq =>
    rw [heq] at hcol
    exact pairsRest_nodes C x wt ops B banks l (fun e he => hcol e (by simp [he]))
      (pairStep_nodes C x wt ops B banks dR dL (hcol dR (by simp)) (hcol dL (by simp)) r hr)
  next => exact boxStep_nodes _ _ _ _ _ _ _ _ r hr (by simp)

theorem facesStep_nodes : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (∀ d ∈ ds, icol x d = false) → ExprsOK 𝐍 r.exprs →
    ExprsOK 𝐍 (facesStep C x wt ops B banks first ds r).1.exprs ∧
      ∀ f ∈ (facesStep C x wt ops B banks first ds r).2.2,
        f.node < (facesStep C x wt ops B banks first ds r).1.exprs.length ∧
          f.map < (facesStep C x wt ops B banks first ds r).1.exprs.length
  | _, [], _, _, hr => ⟨hr, fun f hf => by simp [facesStep] at hf⟩
  | first, d :: ds, r, hds, hr => by
    have hface := faceStep_nodes C x wt ops B banks d (hds d (by simp)) r hr
    simp only [facesStep]
    set rf := if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      else faceStep C x wt ops B banks d r with hrf
    have hrfn : StepNodes 𝐍 r rf := by
      rw [hrf]; split
      · exact scalarsStep_nodes 𝐍 _ hface
      · exact hface
    have ih := facesStep_nodes false ds rf.1 (fun d' hd' => hds d' (by simp [hd'])) hrfn.2.1
    have hext := (facesStep_val C x wt K ops B banks ds rf.1).1.length_le
    refine ⟨ih.1, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨lt_of_lt_of_le hrfn.2.2.1 hext, lt_of_lt_of_le hrfn.2.2.2 hext⟩
    · exact ih.2 f hf

/-- **The expressions of the record of `D₀` with forms are written by the steps.** -/
theorem entranceWithForms_exprsOK : ExprsOK 𝐍 (entranceWithForms C x wt ops B banks).exprs := by
  classical
  have h := facesStep_nodes C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
    (fun d hd => by
      simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hd
      exact hd.2.1) (fun i hi => by simp [entranceBase] at hi)
  exact h.1

end Instance

end SymPlGH.Paper.Section14Record
