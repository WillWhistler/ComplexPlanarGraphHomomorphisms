module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanon
public import SymPlGH.Decision.Even.Open.StateWBStep

/-!
# The cleaned state after the vacuum step of a term (proof of Theorem 14.10)

At a cleared white bigon whose disk reads the state of a term `τ` of its normal form, the cleaning (`dropGhosts`
after `strip`) of the state after the vacuum step of `τ` (`OState.wbVacStage`) is similar to the vacuum step, read
by names, on the canonical cleaned state before it (`OState.vacNext_clean_similar`, `OState.wbVacStage_clean_some`);
without an `L` current the vacuum step only puts the map of the term on the disk, and the cleaning is similar to the
canonical cleaned state (`OState.wbVacStage_clean_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Stage

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
  {s : OState D} {d : D}

/-- **The spot of the vacuum step of a term** at a cleared white bigon. -/
theorem WBAt.vacSpot (hs : OpenInv Kt letters decs PM s) (h : WBAt s d) {dsy : List D} {psy : StripStack}
    {resty : List CTree} {τ : NFTerm}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (hw : (⟨[facePerm s.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈ s.whites) {M : Letter} {a₁ a₂ : ℕ}
    (hn : VacNames s M a₁ a₂) :
    VacSpot s (listSplit s.verts (s.wbRecQ d dsy psy resty)).1 (listSplit s.verts (s.wbRecQ d dsy psy resty)).2
      (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy) (s.wbRecQ d dsy psy resty).tree
      (s.S.left⁻¹ (s.S.right d)) a₁ a₂ := by
  have inv := hs.inv
  obtain ⟨ha₁, -, ha₂, -⟩ := hn
  have hdisk : ∀ wd ∈ s.whites, d ∈ wd.ds → wd = ⟨[facePerm s.S d, d], τ.state Kt.dim vac⟩ := fun wd hwd hd =>
    inv.white_eq_of_mem hwd hw hd (by simp)
  have hrl : s.S.right (s.S.left (s.S.left⁻¹ (s.S.right d))) = d := by
    rw [WBAt.left_left_inv, s.C.pairInvolutive]
  have hfr : ∀ (a : ℕ), a ∉ s.rootBareAvoid → ∀ e, a ∉ intervalLegs (s.fringes e) := fun a ha e hm =>
    ha (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hm⟩))
  exact {
    verts := listSplit_spec hy
    mem := by simp
    black := h.black_kb
    disk := ⟨_, hw, by rw [hrl]; simp⟩
    apart := fun wd hwd hd => by
      rw [hrl] at hd
      rw [hdisk wd hwd hd]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := congrArg (fun z => s.S.left (s.S.left z)) e
        simp only [WBAt.left_left_inv] at this
        rw [WBAt.right_eq s d, WBAt.left_left_inv] at this
        exact h.left_left_phi_ne this.symm
      · have := congrArg s.C.shore e
        rw [h.shore_kb, h.shoreL] at this
        exact absurd this (by decide)
    ne := fun e => ha₂ (e ▸ List.mem_cons_self)
    fresh₁ := fun hm => ha₁ (List.mem_append_left _ hm)
    fresh₂ := fun hm => ha₂ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
    fringe₁ := hfr a₁ ha₁
    fringe₂ := hfr a₂ fun hm => ha₂ (List.mem_cons_of_mem _ hm) }

/-- **The cleaning after the vacuum step of a term** is similar to the vacuum step, read by names, on the canonical
cleaned state before it, the disk `[φ d, d]` reading `J(ω_B ⊗ I_M)` capped at its ghosts. -/
theorem OState.vacNext_clean_similar (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    (hs : OpenInv Kt letters decs PM s) (h : WBAt s d) {dsx dsy : List D} {psx psy : StripStack}
    {restx resty : List CTree} {τ : NFTerm} {M : Letter} (hM : τ.A = some M)
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (fr₁ : s.fringes (s.S.right d) = []) (fr₂ : s.fringes (s.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm s.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈ s.whites)
    (hg : GenMap τ.word (s.legWord (stackFirst psx ++ stackFirst psy)) τ.J) (hB : ∀ N ∈ τ.B, bank true N)
    (hA : ∀ N ∈ τ.A, bank false N) {ds₀ : List D} (hp : s.pieces = [.face ds₀]) :
    ((s.vacNext Kt.dim vac d dsy psy resty τ M (s.vacNames M).1 (s.vacNames M).2).strip.dropGhosts Kt).Similar
      Kt.dim (s.vacCanon Kt (listSplit s.verts (s.wbRecQ d dsy psy resty)).1
        (listSplit s.verts (s.wbRecQ d dsy psy resty)).2 (facePerm s.S d)
        (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy) (s.wbRecQ d dsy psy resty).tree
        (s.S.left⁻¹ (s.S.right d)) M (s.vacNames M).1 (s.vacNames M).2 (wbVacMap Kt.dim vac τ) vac
        [facePerm s.S d, d]) := by
  have hn := VacNames.of_supply hs.supply M
  obtain ⟨s', -, hs', -, hinv', -⟩ := h.vacNext_spec laws wl hs hM hx hy fr₁ fr₂ hw hg hB hA hn
  subst hs'
  have hp' : (s.vacNext Kt.dim vac d dsy psy resty τ M (s.vacNames M).1 (s.vacNames M).2).pieces =
      [.face ds₀] := hp
  have c₁ := clean_similar_canon (OState.uinv_strip hinv'.inv hinv'.supply hp') hp'
  have sp := h.vacSpot hs hy hw hn
  have hrl : s.S.right (s.S.left (s.S.left⁻¹ (s.S.right d))) = d := by
    rw [WBAt.left_left_inv, s.C.pairInvolutive]
  have hLr : s.S.right (s.S.left (s.S.left⁻¹ (s.S.right d))) ∈ [facePerm s.S d, d] := by rw [hrl]; simp
  exact c₁.trans (OState.vacExit_canon_similar hs.inv sp hp (List.mem_map_of_mem hw) hLr)

/-- **The vacuum step of a term with an `L` current `M`** (`OState.wbVacStage`): its cleaning is similar to the
vacuum step, read by names, on the canonical cleaned state with the disk `[φ d, d]` holding the state of the term. -/
theorem OState.wbVacStage_clean_some (laws : KitLaws Kt letters decs)
    (wl : WhiteLaws Kt decs PM bank vac GenMap) {c : OState D} {dsx dsy : List D} {psx psy : StripStack}
    {restx resty : List CTree} {τ : NFTerm} {M : Letter} (hM : τ.A = some M)
    (hs : OpenInv Kt letters decs PM (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)))
    (h : WBAt (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)) d)
    (hx : (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ c.verts)
    (hy : (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ c.verts)
    (fr₁ : c.fringes (c.S.right d) = []) (fr₂ : c.fringes (c.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm c.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈
      (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).whites)
    (hg : GenMap τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J) (hB : ∀ N ∈ τ.B, bank true N)
    (hA : ∀ N ∈ τ.A, bank false N) {ds₀ : List D} (hp : c.pieces = [.face ds₀]) :
    ((OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.strip.dropGhosts Kt).Similar Kt.dim
      ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacCanon Kt
        (listSplit c.verts ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).wbRecQ d dsy psy resty)).1
        (listSplit c.verts ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).wbRecQ d dsy psy resty)).2
        (facePerm c.S d) (c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy)
        ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).wbRecQ d dsy psy resty).tree
        (c.S.left⁻¹ (c.S.right d)) M ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1
        ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2 (wbVacMap Kt.dim vac τ) vac
        [facePerm c.S d, d]) := by
  have e : (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1 =
      (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNext Kt.dim vac d dsy psy resty τ M
        ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1
        ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2 := by
    unfold OState.wbVacStage
    split <;> simp_all
  rw [e]
  exact OState.vacNext_clean_similar laws wl hs h hM hx hy fr₁ fr₂ hw hg hB hA hp

/-- **The vacuum step of a term without an `L` current** (`OState.wbVacStage`): its cleaning is similar to the
canonical cleaned state with the disk `[φ d, d]` holding the state of the term. -/
theorem OState.wbVacStage_clean_none {c : OState D} {dsy : List D}
    {psx psy : StripStack} {resty : List CTree} {τ : NFTerm} (hM : τ.A = none)
    (hs : OpenInv Kt letters decs PM (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac))) {ds₀ : List D}
    (hp : c.pieces = [.face ds₀]) :
    ((OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.strip.dropGhosts Kt).Similar Kt.dim
      ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).canon Kt) := by
  have e : (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1 =
      c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac) := by
    unfold OState.wbVacStage
    split <;> simp_all
  have hp' : (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).pieces = [.face ds₀] := hp
  rw [e]
  exact clean_similar_canon (OState.uinv_strip hs.inv hs.supply hp') hp'

end Stage

end SymPlGH.Decision.Even.Open
