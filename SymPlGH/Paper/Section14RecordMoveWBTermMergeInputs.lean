module

public import SymPlGH.Decision.Even.Open.StateWBStep

/-!
# The unshaded bigon: the state before the merge of one term (Theorem 14.10)

After the vacuum step and the host visit of a term, the state `wbVisitState` has the invariant, is not outer at the
disk, and carries the records the merge reads (`OState.WBVisitDescOK` for the chosen description `wbVisitDesc`): the
root strip of the visit above the stack of the deleted `P` at `d`, the bare deleted `Q` at `φ d`, the two black faces,
no fringes on the edges of the disk, the empty corner of the disk at the vertex of `φ d`, and the disk reading the
first sides of the stack `psQ` of `Q` and then of the stack `psx`. The state after the term is the merge
`wbMergeNext` of this state (`WBAt.wbMerge_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The state before the merge of one term** (proof of Theorem 14.10): from the cleared state `c` of `st` with the
records of the two vertices of the disk and a term of its map, the state after the host visit has the invariant, the
base of `st`, the records of the merge for its chosen description, no fringes on the edges of the disk, the disk with
its map, reading the first sides of `psQ` and `psx`, and the empty corner of the disk at `right d`; the disk is not
outer, and the state after the term is the merge of this state. -/
theorem WBAt.wbMerge_inputs (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st c : OState D} {d : D} (h : WBAt st d) (hc : OpenInv Kt letters decs PM c) (basec : c.base = st.base)
    {dsx dsy : List D} {psx psy : StripStack} {restx resty : List CTree} {R : List ℕ → ℂ}
    (hwc : (⟨[facePerm c.S d, d], R⟩ : WRec D) ∈ c.whites)
    (hxc : (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ c.verts)
    (hyc : (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ c.verts)
    (fr₁ : c.fringes (c.S.right d) = []) (fr₂ : c.fringes (c.S.left⁻¹ d) = []) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J) :
    ∃ hout : ¬ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).OuterP d,
      OpenInv Kt letters decs PM (OState.wbVisitState Kt vac c d dsy psx psy resty τ) ∧
      (OState.wbVisitState Kt vac c d dsy psx psy resty τ).base = st.base ∧
      st.WBVisitDescOK Kt vac c d dsy psx psy resty τ dsx (st.wbVisitDesc Kt vac c d dsy psx psy resty τ dsx) ∧
      (OState.wbVisitState Kt vac c d dsy psx psy resty τ).fringes (st.S.right d) = [] ∧
      (OState.wbVisitState Kt vac c d dsy psx psy resty τ).fringes (st.S.left⁻¹ d) = [] ∧
      (⟨[facePerm st.S d, d], OState.wbVisitMap Kt vac c d dsy psx psy resty τ⟩ : WRec D) ∈
        (OState.wbVisitState Kt vac c d dsy psx psy resty τ).whites ∧
      (OState.wbVisitState Kt vac c d dsy psx psy resty τ).seg (st.S.left⁻¹ d) =
        (stackFirst (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1 ++ stackFirst psx).map Sum.inl ∧
      (OState.wbVisitState Kt vac c d dsy psx psy resty τ).seg (st.S.right d) = [] ∧
      st.wbTermNext Kt vac c d dsy psx psy resty τ dsx h =
        st.wbTermMerge Kt vac c d dsy psx psy resty τ dsx h (OState.wbVisitState Kt vac c d dsy psx psy resty τ)
          hout := by
  have hcw : WBAt c d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨sx, sy, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  -- the disk reading the state of the term
  have hR' : PM.mem (c.legWord (itemLegs (c.deco.reading [facePerm c.S d, d]))) (τ.state Kt.dim vac) := by
    rw [hread, itemLegs_map_inl]
    exact nfState_mem wl.emitL wl.vacPlane hgen hB hA
  have hs₀ := hc.withDisk hR'
  have hw₀ : (⟨[facePerm c.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈
      (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).whites := by
    exact List.mem_map.mpr ⟨⟨[facePerm c.S d, d], R⟩, hwc, by simp⟩
  have h₀ : WBAt (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)) d := ⟨hcw.move, hcw.white, hcw.shoreL⟩
  -- the vacuum step
  obtain ⟨s₅, psQ, D₅, e₅, hs₅, base₅, cname₅, fringes₅, hx₅, hy₅, hw₅⟩ :
      ∃ (s₅ : OState D) (psQ : StripStack) (D₅ : List ℕ → ℂ),
        (s₅, psQ, D₅) = OState.wbVacStage Kt vac c d dsy psx psy resty τ ∧ OpenInv Kt letters decs PM s₅ ∧
        s₅.base = c.base ∧ s₅.cname = c.cname ∧ s₅.fringes = c.fringes ∧
        (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
          (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s₅.verts ∧
        (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
          (stackOn psQ (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ s₅.verts ∧
        (⟨[facePerm c.S d, d], D₅⟩ : WRec D) ∈ s₅.whites := by
    rcases hτA : τ.A with _ | M
    · exact ⟨_, psy, τ.state Kt.dim vac, by simp only [OState.wbVacStage, hτA], hs₀, rfl, rfl, rfl, hxc, hyc, hw₀⟩
    · obtain ⟨s', D₅, es', eD₅, hs', -, base', -, cname', fringes', hx', hy', hw', -⟩ :=
        h₀.vacNext_spec laws wl hs₀ hτA hxc hyc fr₁ fr₂ hw₀ hgen hB hA (VacNames.of_supply hs₀.supply M)
      exact ⟨s', psy ++ [([M], [((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1],
        [((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2])], D₅,
        by rw [es', eD₅]; simp only [OState.wbVacStage, hτA], hs', base', cname', fringes', hx', hy', hw'⟩
  have hS₅ : s₅.S = c.S := OState.S_of_base base₅
  have h₅ : WBAt s₅ d := hcw.of_base base₅ hs₅.inv ⟨_, hw₅, by simp⟩
  rw [← hS₅, ← cname₅] at hx₅ hy₅
  rw [← hS₅] at hw₅
  have fr₁₅ : s₅.fringes (s₅.S.right d) = [] := by rw [fringes₅, hS₅]; exact fr₁
  have fr₂₅ : s₅.fringes (s₅.S.left⁻¹ d) = [] := by rw [fringes₅, hS₅]; exact fr₂
  -- the host visit
  obtain ⟨s₆, ys, Tr, Ty, Fx, F₂, D₆, es₆, eD₆, hs₆, -, base₆, cname₆, -, hx₆, hy₆, hF₁, hF₂, heF₂, fr₁₆, fr₂₆,
    hw₆, segA₆, segB₆, -⟩ := h₅.visitNext_spec laws hs₅ hx₅ hy₅ fr₁₅ fr₂₅ hw₅
  have hSst : s₅.S = st.S := OState.S_of_base (base₅.trans basec)
  rw [hSst, ← cname₆] at hx₆ hy₆
  rw [hSst] at hF₁ heF₂ fr₁₆ fr₂₆ hw₆ segB₆ segA₆
  obtain ⟨rfl, rfl, rfl⟩ : s₅ = (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1 ∧
      psQ = (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.1 ∧
      D₅ = (OState.wbVacStage Kt vac c d dsy psx psy resty τ).2.2 := by
    rw [← e₅]
    exact ⟨rfl, rfl, rfl⟩
  have es₆' : s₆ = OState.wbVisitState Kt vac c d dsy psx psy resty τ := es₆
  have eD₆' : D₆ = OState.wbVisitMap Kt vac c d dsy psx psy resty τ := eD₆
  subst es₆' eD₆'
  have hout : ¬ (OState.wbVisitState Kt vac c d dsy psx psy resty τ).OuterP d :=
    hs₆.inv.not_outer_of_white hw₆ (by simp)
  have hdesc := Classical.epsilon_spec (p := st.WBVisitDescOK Kt vac c d dsy psx psy resty τ dsx)
    ⟨(ys, Tr, Ty, Fx, F₂), hx₆, hy₆, hF₁, hF₂, heF₂⟩
  exact ⟨hout, hs₆, base₆.trans (base₅.trans basec), hdesc, fr₁₆, fr₂₆, hw₆, segA₆, segB₆,
    OState.wbTermNext_eq _ _ _ _ _ _ _ _ _ _ _ _ hout⟩

end SymPlGH.Decision.Even.Open
