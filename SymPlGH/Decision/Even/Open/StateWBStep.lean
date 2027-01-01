module

public import SymPlGH.Decision.Even.Open.StateWBMerge

/-!
# The white bigon as a transition of the open induction

The unshaded bigon (Theorem 14.10), on the open state. At a white bigon (`WBAt`, after
choosing the dart of the bigon on the shore `L`) the two root trees are cleared (`WBAt.clear`), the map of the disk is
split into the terms of its normal form (`OState.value_split_disk`), and for each term the vacuum of `L` leaves the
disk (`WBAt.vacTerm`), the deleted `Q` visits the face `F₁` (`WBAt.visitTerm`) and the bigon merges
(`WBAt.mergeTerm`), the map of the disk being natural (`term_natural`). The states after the merges live on the darts
of the cut of the bigon, have one black face fewer, and their values sum to `q` times the value
(`wbTransitions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **States, one for each term**, whose values times `c` are the values of the terms, give a list with the sum. -/
theorem exists_states_of_terms {ι E : Type} [Fintype E] [DecidableEq E] (Kt : OpenKit) (Inv : OState E → Prop)
    (P : OState E → Prop) (c : ℂ) (v : ι → ℕ → ℕ → ℂ) : ∀ l : List ι,
    (∀ τ ∈ l, ∃ s : OState E, Inv s ∧ P s ∧ ∀ m₁ m₂, v τ m₁ m₂ = c * s.value Kt m₁ m₂) →
    ∃ sts : List (OState E), (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, P s) ∧
      ∀ m₁ m₂, (l.map fun τ => v τ m₁ m₂).sum = c * (sts.map fun s => s.value Kt m₁ m₂).sum
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | τ :: l, h => by
      obtain ⟨s, hs, hp, hv⟩ := h τ List.mem_cons_self
      obtain ⟨sts, h₁, h₂, h₃⟩ := exists_states_of_terms Kt Inv P c v l fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ')
      refine ⟨s :: sts, fun s' hs' => ?_, fun s' hs' => ?_, fun m₁ m₂ => ?_⟩
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hs
        · exact h₁ s' hs'
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hp
        · exact h₂ s' hs'
      · simp only [List.map_cons, List.sum_cons]
        rw [hv, h₃, mul_add]

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The stack under a root COPY vertex** is well formed and reads its letters. -/
theorem StateInv.stack_first {r : D} {ds : List D} {ps : StripStack} {k : ℕ} {rest : List CTree}
    (hv : (⟨r, ds, .copy (CForest.ofList (stackOn ps (.leaf k) :: rest))⟩ : VRec D) ∈ st.verts) :
    StackWF letters ps ∧ StackRead st.ltr ps := by
  obtain ⟨hwf, hword, -⟩ := inv.tree_ok _ hv
  have hnr := (CTree.nodesRead_iff st.ltr _ hwf).mp hword.symm
  have hwf' := (CForest.WF_ofList _ _).mp hwf (stackOn ps (.leaf k)) List.mem_cons_self
  have hnr' := (CForest.nodesRead_ofList st.ltr _).mp hnr (stackOn ps (.leaf k)) List.mem_cons_self
  exact ⟨((wf_stackOn ps _).mp hwf').1, ((nodesRead_stackOn _ ps _).mp hnr').1⟩

end Facts

/-- The first sides of a stack reading its letters have the length of its word. -/
theorem length_stackFirst {ltr : ℕ → Letter} {ps : StripStack} (h : StackRead ltr ps) :
    (stackFirst ps).length = (stackWord ps).length := by
  have := congrArg List.length (stack_sides_read h).1
  rw [List.length_map, length_dualWord] at this
  exact this

/-- The word of a stack with one more strip is the new word followed by the old. -/
theorem stackWord_append_single (ps : StripStack) (x : Word × List ℕ × List ℕ) :
    stackWord (ps ++ [x]) = x.1 ++ stackWord ps := by
  simp [stackWord, List.map_append, List.reverse_append]

section TermDefs

namespace OState

/-- **The vacuum step of a term** at a cleared white bigon `c` (Theorem 14.10): the disk reads the state of the term
`τ`; with an `L` current `M` its vacuum leaves the disk (`OState.vacNext`, names `OState.vacNames`). The state, the
stack on the leaf of the deleted `Q`, and the map of the disk. -/
def wbVacStage (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) : OState D × StripStack × (List ℕ → ℂ) :=
  match τ.A with
  | none => ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)), psy, τ.state Kt.dim vac)
  | some M =>
      ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNext Kt.dim vac d dsy psy resty τ M ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1 ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2,
        psy ++ [([M], [((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1], [((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2])],
        insertLeg (stackFirst psx ++ stackFirst psy).length (wbVacMap Kt.dim vac τ))

/-- **The state after the host visit of a term** at a cleared white bigon (`OState.visitNext`). -/
def wbVisitState (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) : OState D :=
  (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.visitNext d dsy (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1 resty

/-- The map of the disk after the host visit of a term. -/
def wbVisitMap (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) : List ℕ → ℂ :=
  (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.visitDisk d dsy (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1 resty (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.2

/-- **The records after the host visit of a term**, for a choice `x`: the names `x.1` and the forest `x.2.1` of the
record of `d`, the forest `x.2.2.1` of the record of `φ d`, the face `F₁ = right d :: x.2.2.2.1`, and the face
`x.2.2.2.2` of `right (φ d)`. -/
def WBVisitDescOK (st : OState D) (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) (dsx : List D) (x : List ℕ × CForest × CForest × List D × List D) :
    Prop :=
    (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: dsx, .strip (stackWord (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1)
      (stackFirst (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1) x.1 (.copy (.cons (stackOn psx (.leaf ((OState.wbVisitState Kt vac c d dsy psx psy resty τ).cname
        (st.S.left⁻¹ (st.S.left⁻¹ d))))) x.2.1))⟩ : VRec D) ∈ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).verts ∧
    (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsy,
      .copy (.cons (.leaf ((OState.wbVisitState Kt vac c d dsy psx psy resty τ).cname (st.S.left⁻¹ (st.S.right d)))) x.2.2.1)⟩ : VRec D) ∈
      (OState.wbVisitState Kt vac c d dsy psx psy resty τ).verts ∧
    (st.S.right d :: x.2.2.2.1) ∈ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).blacks ∧ x.2.2.2.2 ∈ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).blacks ∧
    st.S.right (facePerm st.S d) ∈ x.2.2.2.2


/-- **One choice of the records after the host visit of a term** (`WBVisitDescOK`). -/
def wbVisitDesc (st : OState D) (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) (dsx : List D) : List ℕ × CForest × CForest × List D × List D :=
  @Classical.epsilon _ ⟨([], .nil, .nil, [], [])⟩ (st.WBVisitDescOK Kt vac c d dsy psx psy resty τ dsx)

/-- The merge of a term from a state whose disk is not outer. -/
def wbTermMerge (st : OState D) (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) (dsx : List D) (h : WBAt st d) (s : OState D) (hout : ¬ s.OuterP d) :
    OState (h.move.cut st.C).Dart :=
  OState.wbMergeNext Kt st s d dsx dsy psx (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1 (st.wbVisitDesc Kt vac c d dsy psx psy resty τ dsx).1
    (st.wbVisitDesc Kt vac c d dsy psx psy resty τ dsx).2.1 (st.wbVisitDesc Kt vac c d dsy psx psy resty τ dsx).2.2.1 (st.wbVisitDesc Kt vac c d dsy psx psy resty τ dsx).2.2.2.1
    (st.wbVisitDesc Kt vac c d dsy psx psy resty τ dsx).2.2.2.2 (OState.wbVisitMap Kt vac c d dsy psx psy resty τ) h hout

theorem not_outerP_nil (s : OState D) (d : D) : ¬ ({ s with pieces := [] } : OState D).OuterP d := by
  rintro ⟨L, hL, -⟩
  simp [facePieces] at hL

open Classical in
/-- **The state after one term of the disk of a cleared white bigon** (Theorem 14.10): the vacuum step, the host
visit and the merge (`wbVacStage`, `wbVisitState`, `wbMergeNext`), on the darts of the cut of the bigon of `st`.
(Under the invariant the disk is never outer, `OState.wbTermNext_eq`.) -/
def wbTermNext (st : OState D) (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) (dsx : List D) (h : WBAt st d) : OState (h.move.cut st.C).Dart :=
  if hout : ¬ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).OuterP d then st.wbTermMerge Kt vac c d dsy psx psy resty τ dsx h (OState.wbVisitState Kt vac c d dsy psx psy resty τ) hout
  else st.wbTermMerge Kt vac c d dsy psx psy resty τ dsx h { OState.wbVisitState Kt vac c d dsy psx psy resty τ with pieces := [] } (not_outerP_nil _ d)

open Classical in
theorem wbTermNext_eq (st : OState D) (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D) (dsy : List D) (psx psy : StripStack)
    (resty : List CTree) (τ : NFTerm) (dsx : List D) (h : WBAt st d)
    (hout : ¬ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).OuterP d) :
    st.wbTermNext Kt vac c d dsy psx psy resty τ dsx h = st.wbTermMerge Kt vac c d dsy psx psy resty τ dsx h (OState.wbVisitState Kt vac c d dsy psx psy resty τ) hout :=
  by
    unfold wbTermNext
    split
    · rfl
    · contradiction

end OState

end TermDefs

section Bigon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- A white face other than the outer face is an inner white face. -/
theorem StateInv.mem_whites_of_white {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}
    (hw : st.C.faceColour d = false) (hout : ¬ st.OuterP d) : ∃ w ∈ st.whites, d ∈ w.ds := by
  have cover := inv.records.face_cover d
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (hb | hw') | ho
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp hb
    have := (inv.records.blackCycle L hL).2 d hdL
    rw [hw] at this
    exact absurd this (by decide)
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp hw'
    obtain ⟨w, hw'', rfl⟩ := List.mem_map.mp hL
    exact ⟨w, hw'', hdL⟩
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp ho
    exact absurd ⟨L, hL, hdL⟩ hout

/-- **A white bigon has a dart on the shore `L`**: `d` or `φ d`. -/
theorem WBAt.exists_of_white {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}
    (hm : BigonAt st.S st.OuterP d) (hw : st.C.faceColour d = false) : ∃ d', WBAt st d' := by
  cases hs : st.C.shore d with
  | false => exact ⟨d, hm, hw, hs⟩
  | true =>
      obtain ⟨w, hwm, hdw⟩ := inv.mem_whites_of_white hw hm.2.1
      have cyc := (inv.records.whiteCycle w.ds (List.mem_map_of_mem hwm)).1
      have hφ : facePerm st.S d ∈ w.ds := cyc.apply_mem hdw
      have h2 : facePerm st.S (facePerm st.S d) = d := hm.1.second_to_first
      refine ⟨facePerm st.S d, ⟨hm.1.next, inv.not_outer_of_white hwm hφ, ?_⟩, ?_, ?_⟩
      · rw [h2]
        exact fun h' => hm.2.2 h'.symm
      · rw [st.C.colourAtFace, hw]
      · show st.C.shore (st.S.left (st.S.right d)) = false
        rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hs]
        rfl

/-- **One term of the disk of a cleared white bigon**: with the disk reading the state of a term
`J(ω_B ⊗ ω_A)` of its normal form, the vacuum step, the host visit and the merge give a state on the darts of the cut
of the bigon with the invariant, one black face fewer, and `q` times the value. -/
theorem WBAt.wbTermNext_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap) {st c : OState D}
    {d : D} (h : WBAt st d) (hc : OpenInv Kt letters decs PM c) (basec : c.base = st.base) {dsx dsy : List D}
    {psx psy : StripStack} {restx resty : List CTree} {R : List ℕ → ℂ}
    (hwc : (⟨[facePerm c.S d, d], R⟩ : WRec D) ∈ c.whites)
    (hxc : (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ c.verts)
    (hyc : (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ c.verts)
    (fr₁ : c.fringes (c.S.right d) = []) (fr₂ : c.fringes (c.S.left⁻¹ d) = []) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J)
    (hnat : ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J) :
    OpenInv Kt letters decs PM (st.wbTermNext Kt vac c d dsy psx psy resty τ dsx h) ∧
      (st.wbTermNext Kt vac c d dsy psx psy resty τ dsx h).blacks.length + 1 = c.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).value Kt m₁ m₂ =
        ((Kt.q : ℂ)⁻¹) * (st.wbTermNext Kt vac c d dsy psx psy resty τ dsx h).value Kt m₁ m₂ := by
  have hcw : WBAt c d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨sx, sy, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  obtain ⟨wfx, rx⟩ := hc.inv.stack_first hxc
  obtain ⟨wfy, ry⟩ := hc.inv.stack_first hyc
  -- the disk reading the state of the term
  have hR' : PM.mem (c.legWord (itemLegs (c.deco.reading [facePerm c.S d, d]))) (τ.state Kt.dim vac) := by
    rw [hread, itemLegs_map_inl]
    exact nfState_mem wl.emitL wl.vacPlane hgen hB hA
  have hs₀ := hc.withDisk hR'
  have hw₀ : (⟨[facePerm c.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈
      (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).whites := by
    exact List.mem_map.mpr ⟨⟨[facePerm c.S d, d], R⟩, hwc, by simp⟩
  have h₀ : WBAt (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)) d := ⟨hcw.move, hcw.white, hcw.shoreL⟩
  set n := (stackFirst psx ++ stackFirst psy).length with hn
  -- the vacuum step, when the term has an `L` current
  obtain ⟨s₅, psQ, D₅, e₅, hs₅, val₅, base₅, blacks₅, cname₅, fringes₅, hx₅, hy₅, hw₅, hD₅, hW⟩ :
      ∃ (s₅ : OState D) (psQ : StripStack) (D₅ : List ℕ → ℂ),
        (s₅, psQ, D₅) = OState.wbVacStage Kt vac c d dsy psx psy resty τ ∧ OpenInv Kt letters decs PM s₅ ∧
        (∀ m₁ m₂, (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).value Kt m₁ m₂ = s₅.value Kt m₁ m₂) ∧
        s₅.base = c.base ∧ s₅.blacks = c.blacks ∧ s₅.cname = c.cname ∧ s₅.fringes = c.fringes ∧
        (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
          (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s₅.verts ∧
        (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
          (stackOn psQ (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ s₅.verts ∧
        (⟨[facePerm c.S d, d], D₅⟩ : WRec D) ∈ s₅.whites ∧
        (∀ l : List ℕ, l.length = n + τ.A.toList.length → D₅ l = diskTerm Kt.dim vac τ n l) ∧
        stackWord psQ = τ.A.toList ++ stackWord psy := by
    rcases hτA : τ.A with _ | M
    · refine ⟨_, psy, τ.state Kt.dim vac, by simp only [OState.wbVacStage, hτA], hs₀, fun _ _ => rfl, rfl, rfl, rfl, rfl, hxc, hyc, hw₀, fun l hl => ?_, ?_⟩
      · rw [NFTerm.state_none τ hτA l]
        congr 1
      · simp
    · obtain ⟨s', D₅, es', eD₅, hs', val', base', blacks', cname', fringes', hx', hy', hw', hD'⟩ :=
        h₀.vacNext_spec laws wl hs₀ hτA hxc hyc fr₁ fr₂ hw₀ hgen hB hA (VacNames.of_supply hs₀.supply M)
      refine ⟨s', psy ++ [([M], [((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1],
        [((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2])], D₅,
        by rw [es', eD₅]; simp only [OState.wbVacStage, hτA], hs', val', base', blacks', cname', fringes', hx', hy', hw',
        fun l hl => hD' l (by rw [hl, hn]; rfl), ?_⟩
      rw [stackWord_append_single]
      rfl
  obtain ⟨-, rQ⟩ := hs₅.inv.stack_first hy₅
  have hS₅ : s₅.S = c.S := OState.S_of_base base₅
  have h₅ : WBAt s₅ d := hcw.of_base base₅ hs₅.inv ⟨_, hw₅, by simp⟩
  rw [← hS₅, ← cname₅] at hx₅ hy₅
  rw [← hS₅] at hw₅
  have fr₁₅ : s₅.fringes (s₅.S.right d) = [] := by rw [fringes₅, hS₅]; exact fr₁
  have fr₂₅ : s₅.fringes (s₅.S.left⁻¹ d) = [] := by rw [fringes₅, hS₅]; exact fr₂
  -- the host visit
  obtain ⟨s₆, ys, Tr, Ty, Fx, F₂, D₆, es₆, eD₆, hs₆, val₆, base₆, cname₆, blacks₆, hx₆, hy₆, hF₁, hF₂, heF₂, fr₁₆, fr₂₆,
    hw₆, -, segB₆, hD₆⟩ := h₅.visitNext_spec laws hs₅ hx₅ hy₅ fr₁₅ fr₂₅ hw₅
  have hSst : s₅.S = st.S := OState.S_of_base (base₅.trans basec)
  rw [hSst, ← cname₆] at hx₆ hy₆
  rw [hSst] at hF₁ heF₂ fr₁₆ fr₂₆ hw₆ segB₆
  -- the map of the disk is natural
  have hY : c.legWord (stackFirst psx ++ stackFirst psy) =
      WordNode.dualWord (stackWord psx) ++ WordNode.dualWord (stackWord psy) := by
    simp only [OState.legWord, List.map_append]
    rw [(stack_sides_read rx).1, (stack_sides_read ry).1]
  have natJ := hnat false
  rw [hY] at natJ
  have natB : IsNaturalState Kt.dim Kt.q (Kt.pass false) τ.B.toList (vacProd vac τ.B.toList) :=
    vacProd_natural vac τ.B fun N hN => by
      have := wl.vacOpp true N (hB N hN)
      simpa using this
  have oldy : MagicBlocks.OnWord letters (stackWord psy) := onWord_stackWord wfy
  have old : MagicBlocks.OnWord letters (WordNode.dualWord (stackWord psy)) := onWord_dualWord oldy
  have mate : ∀ x ∈ WordNode.dualWord (stackWord psy) ++ stackWord psy, ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a := fun x hx j i a b =>
    laws.mate false x (by
      rcases List.mem_append.mp hx with h' | h'
      · exact old x h'
      · exact oldy x h') j i a b
  have hlx : (stackFirst psx).length = (WordNode.dualWord (stackWord psx)).length := by
    rw [length_dualWord, length_stackFirst rx]
  have hly : (stackFirst psy).length = (stackWord psy).length := length_stackFirst ry
  have nat₀ := term_natural (laws.magic false) τ vac (WordNode.dualWord (stackWord psx)) (stackWord psy) natJ natB
    old mate (fun γ α => D₆ (α.reverse ++ γ)) fun γ α hγ hα => by
      have lγ : γ.length = (stackFirst psx).length := by rw [hγ.length, hlx]
      have lα : α.length = (stackFirst psQ).length := by
        rw [hα.length, ← hW, length_stackFirst rQ]
      show D₆ (α.reverse ++ γ) = _
      rw [hD₆ _ (by rw [List.length_append, List.length_reverse, lα, lγ]),
        List.drop_left' (by rw [List.length_reverse, lα]), List.take_left' (by rw [List.length_reverse, lα]),
        hD₅ _ (by
          rw [List.length_append, List.length_reverse, lα, lγ, length_stackFirst rQ, hW, List.length_append, hn,
            List.length_append, hly]
          omega)]
      congr 1
      rw [hn, List.length_append, hly, hlx]
  have nat : IsNaturalMap Kt.dim Kt.q (Kt.pass false) (stackWord psQ) (WordNode.dualWord (stackWord psx))
      fun γ α => D₆ (α.reverse ++ γ) := by
    rw [hW]
    exact nat₀
  -- the merge
  -- the stages are the definitions
  obtain ⟨rfl, rfl, rfl⟩ : s₅ = (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1 ∧ psQ = (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1 ∧
      D₅ = (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.2 := by
    rw [← e₅]
    exact ⟨rfl, rfl, rfl⟩
  have es₆' : s₆ = OState.wbVisitState Kt vac c d dsy psx psy resty τ := es₆
  have eD₆' : D₆ = OState.wbVisitMap Kt vac c d dsy psx psy resty τ := eD₆
  subst es₆' eD₆'
  have hout : ¬ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).OuterP d := hs₆.inv.not_outer_of_white hw₆ (by simp)
  obtain ⟨hxd, hyd, hF₁d, hF₂d, heF₂d⟩ := Classical.epsilon_spec (p := st.WBVisitDescOK Kt vac c d dsy psx psy resty τ dsx)
    ⟨(ys, Tr, Ty, Fx, F₂), hx₆, hy₆, hF₁, hF₂, heF₂⟩
  -- the merge
  rw [OState.wbTermNext_eq _ _ _ _ _ _ _ _ _ _ _ _ hout]
  obtain ⟨hsf, hbl, hval⟩ := h.wbMergeNext_spec laws (base₆.trans (base₅.trans basec)) hs₆ hxd hyd hF₁d hF₂d heF₂d
    fr₁₆ fr₂₆ hw₆ segB₆ nat hout
  refine ⟨hsf, ?_, fun m₁ m₂ => ?_⟩
  · rw [blacks₆, blacks₅] at hbl
    exact hbl
  · rw [val₅, val₆]
    exact hval m₁ m₂

/-- **One term of the disk of a cleared white bigon**: with the disk reading the state of a term
`J(ω_B ⊗ ω_A)` of its normal form, the vacuum step, the host visit and the merge give a state on the darts of the cut
of the bigon with the invariant, one black face fewer, and `q` times the value. -/
theorem WBAt.wbTerm (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap) {st c : OState D}
    {d : D} (h : WBAt st d) (hc : OpenInv Kt letters decs PM c) (basec : c.base = st.base) {dsx dsy : List D}
    {psx psy : StripStack} {restx resty : List CTree} {R : List ℕ → ℂ}
    (hwc : (⟨[facePerm c.S d, d], R⟩ : WRec D) ∈ c.whites)
    (hxc : (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ c.verts)
    (hyc : (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ c.verts)
    (fr₁ : c.fringes (c.S.right d) = []) (fr₂ : c.fringes (c.S.left⁻¹ d) = []) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J)
    (hnat : ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J) :
    ∃ sf : OState (h.move.cut st.C).Dart, OpenInv Kt letters decs PM sf ∧ sf.blacks.length + 1 = c.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).value Kt m₁ m₂ =
        ((Kt.q : ℂ)⁻¹) * sf.value Kt m₁ m₂ :=
  ⟨_, h.wbTermNext_spec laws wl hc basec hwc hxc hyc fr₁ fr₂ hB hA hgen hnat⟩

/-- **The terms of the unshaded bigon** (Theorem 14.10) at the dart `d` of `L`: one expansion in the normal form
(`nfTerms`) of the map of the disk of the cleared state `wbClear`, on the first sides of its two stacks. -/
def OState.wbUTerms (Kt : OpenKit) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (st : OState D) (d : D) : List NFTerm :=
  nfTerms Kt.dim Kt.q Kt.pass bank vac GenMap
    ((st.wbClear Kt d).legWord (stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d))) (st.wbClearR Kt d)

/-- **The state after the unshaded bigon for the term `τ`** (Theorem 14.10): the concrete pipeline on any state, with
no marks needed: the cleared state `wbClear`, the vacuum step `wbVacStage`, the host visit `wbVisitState` and the
merge (`wbTermNext`), on the darts of the cut of the bigon. -/
def OState.wbUNext (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (st : OState D) (d : D) (h : WBAt st d) (τ : NFTerm) :
    OState (h.move.cut st.C).Dart :=
  st.wbTermNext Kt vac (st.wbClear Kt d) d (st.wbRecY d).1 (st.wbPsX Kt d) (st.wbPsY Kt d) (st.wbPartsY d).2.2 τ
    (st.wbRecX d).1 h

/-- **The states after the unshaded bigon** (Theorem 14.10) at the dart `d` of `L`: the disk of the cleared state
`wbClear` is expanded in the normal form (`nfTerms`), and each term gives the state `wbTermNext` on the darts of the
cut of the bigon. -/
def WBAt.nextStates (Kt : OpenKit) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) {st : OState D} {d : D} (h : WBAt st d) :
    List (OState (h.move.cut st.C).Dart) :=
  (st.wbUTerms Kt bank vac GenMap d).map (st.wbUNext Kt vac d h)

/-- **The unshaded bigon with its next states** (Theorem 14.10): the states `WBAt.nextStates` have the invariant and
one black face fewer, and their values sum to `q` times the value. -/
theorem WBAt.nextStates_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WBAt st d) :
    (∀ s ∈ (h.nextStates Kt bank vac GenMap), OpenInv Kt letters decs PM s) ∧
      (∀ s ∈ (h.nextStates Kt bank vac GenMap), s.blacks.length + 1 = st.blacks.length) ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) * ((h.nextStates Kt bank vac GenMap).map fun s => s.value Kt m₁ m₂).sum := by
  obtain ⟨hc, valc, basec, blacksc, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hst
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  have hS : (st.wbClear Kt d).S = st.S := OState.S_of_base basec
  rw [← hS, ← cnamec] at hxc hyc
  rw [← hS] at hwc fr₁ fr₂
  have hcw : WBAt (st.wbClear Kt d) d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨-, -, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  have hRmem : PM.mem ((st.wbClear Kt d).legWord (stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d)))
      (st.wbClearR Kt d) := by
    have := hc.inv.region_mem _ hwc
    change PM.mem ((st.wbClear Kt d).legWord (itemLegs ((st.wbClear Kt d).deco.reading
      [facePerm (st.wbClear Kt d).S d, d]))) (st.wbClearR Kt d) at this
    rw [hread, itemLegs_map_inl] at this
    exact this
  obtain ⟨hsum, hterms⟩ := nfTerms_spec wl.nf hRmem
  set terms := nfTerms Kt.dim Kt.q Kt.pass bank vac GenMap
      ((st.wbClear Kt d).legWord (stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d))) (st.wbClearR Kt d)
    with hterms_def
  have hsplit := OState.value_split_disk hc.inv hwc (terms.map fun τ => τ.state Kt.dim vac) fun y hy => by
    rw [hread, itemLegs_map_inl] at hy
    rw [hsum y hy, List.map_map]
    rfl
  have key := fun τ (hτ : τ ∈ terms) =>
    let ⟨hB, hA, hgen, hnat⟩ := hterms τ hτ
    h.wbTermNext_spec laws wl hc basec hwc hxc hyc fr₁ fr₂ hB hA hgen hnat
  refine ⟨?_, ?_, fun m₁ m₂ => ?_⟩
  · intro s hs
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hs
    exact (key τ hτ).1
  · intro s hs
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hs
    have e := (key τ hτ).2.1
    rw [blacksc] at e
    exact e
  · have e₁ := hsplit m₁ m₂
    rw [List.map_map] at e₁
    rw [← valc m₁ m₂, e₁, WBAt.nextStates, OState.wbUTerms, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro τ hτ
    exact (key τ hτ).2.2 m₁ m₂

/-- **The white bigon at a dart of `L` as transitions**: the states after the merges of the
terms of the disk, on the darts of the cut of the bigon, with the invariant and one black face fewer, whose values
sum to `q` times the value. -/
theorem WBAt.transition (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WBAt st d) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  obtain ⟨h₁, h₂, h₃⟩ := h.nextStates_spec laws wl hst
  have hcard : Fintype.card (h.move.cut st.C).Dart < Fintype.card D := by
    have := (h.move.cut st.C).card
    omega
  exact ⟨(h.move.cut st.C).Dart, (h.move.cut st.C).fintype, (h.move.cut st.C).decEq, h.nextStates Kt bank vac GenMap,
    1, hcard, h₁, h₂, fun m₁ m₂ => by rw [pow_one]; exact h₃ m₁ m₂⟩

end Bigon

/-- **The white bigon is a transition of the open induction**: at a white bigon the merges
of the terms of the disk give states with the invariant on fewer darts, one black face fewer, whose values sum to
`q` times the value. -/
theorem wbTransitions {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
    (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap) :
    WBTransitions Kt letters decs PM := by
  intro D _ _ st hst d move
  obtain ⟨d', h⟩ := WBAt.exists_of_white hst.inv move.1 move.2
  exact h.transition laws wl hst

end SymPlGH.Decision.Even.Open
