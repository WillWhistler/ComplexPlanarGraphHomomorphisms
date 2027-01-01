module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubWhite

/-!
# The canonical state re-rooted with ghosts without legs (proof of Theorem 14.10, `Clearing`)

When re-rooting changes one record only, and the ghosts of its tree before and after, the marks made trivial, have
no legs, the canonical state of the re-rooted state is the canonical state with the records re-rooted
(`canon_reroot_legless`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem ghostCapMap_legless (ldim : ℕ → ℕ) (A E E' B : List CTree) (hE : ∀ g ∈ E, g.legs = [])
    (hE' : ∀ g ∈ E', g.legs = []) (N N' : List ℕ) (R : List ℕ → ℂ) :
    ghostCapMap ldim (A ++ (E ++ B)) N N' R = ghostCapMap ldim (A ++ (E' ++ B)) N N' R := by
  funext l
  unfold ghostCapMap
  rw [ghostCapV_legless ldim A E B hE, ghostCapV_legless ldim A E' B hE']

/-- **The canonical state re-rooted at one record whose ghosts have no legs.** -/
theorem canon_reroot_legless (Kt : OpenKit) (X : OState Dt) (ρ : VRec Dt → Dt) {A B : List (VRec Dt)}
    {v₀ v₁ : VRec Dt} (hA : X.verts = A ++ v₀ :: B) (hY : (X.reroot ρ).verts = A ++ v₁ :: B)
    (h₀ : ∀ g ∈ v₀.tree.stripMarks.ghosts, g.legs = []) (h₁ : ∀ g ∈ v₁.tree.stripMarks.ghosts, g.legs = []) :
    (X.reroot ρ).canon Kt = { X.canon Kt with verts := ((X.reroot ρ).verts.map fun v =>
      (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).map fun v => ⟨v.root, v.ds, v.tree.gclean⟩ } := by
  set gA := (A.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap fun v => v.tree.ghosts
  set gB := (B.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap fun v => v.tree.ghosts
  set gF := X.strip.blacks.flatten.flatMap fun e => fringeGhosts (X.strip.fringes e)
  have eX : X.strip.ghostList = gA ++ (v₀.tree.stripMarks.ghosts ++ (gB ++ gF)) := by
    unfold OState.ghostList
    show (X.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap
      (fun v => v.tree.ghosts) ++ gF = _
    rw [hA]
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rfl
  have eY : (X.reroot ρ).strip.ghostList = gA ++ (v₁.tree.stripMarks.ghosts ++ (gB ++ gF)) := by
    unfold OState.ghostList
    show ((X.reroot ρ).verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap
      (fun v => v.tree.ghosts) ++ gF = _
    rw [hY]
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rfl
  have hl₀ : v₀.tree.stripMarks.ghosts.flatMap CTree.legs = [] := List.flatMap_eq_nil_iff.mpr h₀
  have hl₁ : v₁.tree.stripMarks.ghosts.flatMap CTree.legs = [] := List.flatMap_eq_nil_iff.mpr h₁
  have hgl : (X.reroot ρ).strip.ghostLegsAll = X.strip.ghostLegsAll := by
    unfold OState.ghostLegsAll
    rw [eX, eY]
    simp only [List.flatMap_append, hl₀, hl₁]
  have hcap : ∀ (ldim : ℕ → ℕ) (N N' : List ℕ) (R : List ℕ → ℂ),
      ghostCapMap ldim (X.reroot ρ).strip.ghostList N N' R = ghostCapMap ldim X.strip.ghostList N N' R := by
    intro ldim N N' R
    rw [eX, eY]
    exact ghostCapMap_legless ldim gA _ _ (gB ++ gF) h₁ h₀ N N' R
  unfold OState.canon OState.canonU OState.canonBase
  simp only [hgl, hcap]
  rfl

end SymPlGH.Paper.Section14Record
