module

public import SymPlGH.Paper.Section14OpenUnmarkedWLPWith

/-!
# The data of the move for a term with a given datum (Lemma 14.11)

When the petal of a state with the data of the move reads the state of a term of the normal form of its map, and `x`
is a datum of the term, the state with the petal reading the term has the invariant of the open induction and the
data of the move for the plan of the term with the datum `x` (`LeafData.termDataWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The data of the move for a term with a given datum.** -/
theorem LeafData.termDataWith (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {c : OState D} (hc : OpenInv Kt letters decs PM c) {pl : LeafPlan D} (dat : LeafData Kt decs c pl)
    {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ.J)
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (hx : LeafTermOK Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
      (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ x) :
    OpenInv Kt letters decs PM (c.withDisk [c.lpR₂ pl, pl.d] (c.lpTermMap Kt vac pl τ)) ∧
      LeafData Kt decs (c.withDisk [c.lpR₂ pl, pl.d] (c.lpTermMap Kt vac pl τ)) (c.lpTermPlanWith Kt vac pl τ x) := by
  have inv := hc.inv
  obtain ⟨hst, nat_l, emit, hEm, hdec, hnd, hfr, hnl⟩ := hx
  set L := x.1 with hLdef
  set ω := x.2.1 with hωdef
  set Aw := x.2.2.1 with hAwdef
  set cc := x.2.2.2.1 with hccdef
  set dec := x.2.2.2.2.1 with hdecdef
  set Tdec := x.2.2.2.2.2.1 with hTdecdef
  set n := x.2.2.2.2.2.2 with hndef
  set k := (intervalLegs (c.lpInterval pl)).length with hk
  set Rτ : List ℕ → ℂ := fun l => τ.state Kt.dim vac (l.drop k ++ l.take k) with hRτ
  -- the petal reads the state of the term
  have hRmem : PM.mem (c.legWord (itemLegs (c.deco.reading [c.lpR₂ pl, pl.d]))) Rτ := by
    have hrot := PM.rot (nfState_mem wl.emitL wl.vacPlane hgen hB hA)
    rw [dat.intervalWord_length inv] at hrot
    rw [dat.petal_word inv]
    exact hrot
  have hs := hc.withDisk hRmem
  -- the plan of the term
  set plτ : LeafPlan D := { pl with
    petal := Rτ, restW := pl.restW.map (fun w => if w.ds = [c.lpR₂ pl, pl.d] then ⟨[c.lpR₂ pl, pl.d], Rτ⟩ else w),
    Tdec := Tdec, n := n, L := L, c := cc, Aw := Aw, ω := ω, dec := dec } with hplτ
  have datτ : LeafData Kt decs (c.withDisk [c.lpR₂ pl, pl.d] Rτ) plτ := {
    verts := dat.verts
    blacks := dat.blacks
    whites := by
      show c.whites.map (fun w => if w.ds = [c.lpR₂ pl, pl.d] then ⟨[c.lpR₂ pl, pl.d], Rτ⟩ else w) = _
      rw [dat.whites, List.map_cons, ite_eq_left rfl]
      rfl
    dec := hdec
    petal_eq := fun l => hst _
    nodup := hnd
    fresh := fun m hm h => by
      rcases List.mem_append.mp hm with hm | hm
      · exact dat.fresh m (List.mem_append_left _ hm) h
      · exact hfr m h hm
    letters_y := dat.letters_y }
  exact ⟨hs, datτ⟩

end SymPlGH.Decision.Even.Open
