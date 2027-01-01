module

public import SymPlGH.Paper.Section14OpenUnmarkedWLPWith

/-!
# The records of a white leaf petal listed as the move reads them (Lemma 14.11)

A state with the invariant of the open induction and a white leaf petal at `d`, whose hub is already cleared (the
record of the hub rooted at `P_j`, its root COPY vertex with the stack of `P_i` as first child, and the record of the
vertex `u` of the petal), has its records listed as the move reads them (`WLPAt.leafNorm`): the hub first, then `u`;
the black face `F` first, listed from `right d`; the petal first among the inner white faces, listed from
`right (left d)`. The listed state keeps the invariant and the value, and carries the data of the move for the bare
plan (no decoder, the petal read through itself).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

set_option maxHeartbeats 4000000 in
/-- **The records of a cleared white leaf petal listed as the move reads them.** -/
theorem WLPAt.leafNorm {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WLPAt st d)
    {dsH : List D} {ps : StripStack} {Th : List CTree} {Tu : CTree}
    (hH₁ : (⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsH, .copy (CForest.ofList
      (stackOn ps (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: Th))⟩ : VRec D) ∈ st.verts)
    (hU₁ : (⟨d, [st.S.left d], Tu⟩ : VRec D) ∈ st.verts) :
    ∃ (c : OState D) (pl : LeafPlan D), OpenInv Kt letters decs PM c ∧ LeafData Kt decs c pl ∧
      (∀ m₁ m₂, c.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ c.blacks.length = st.blacks.length ∧
      pl.d = d ∧ pl.dsH = dsH ∧ pl.ps = ps ∧ pl.Th = Th ∧ pl.Tu = Tu ∧ pl.n = [] ∧ pl.Tdec = [] ∧
      (∃ (vs : List (VRec D)) (bs : List (List D)) (ws : List (WRec D)) (kw : WRec D → ℕ),
        c = st.withRecords vs bs ws ∧ vs.Perm st.verts ∧ ws.Perm (st.whites.map fun w => w.rotate st.deco (kw w))) ∧
      LeafAt c.S c.OuterP c.markedP pl.d := by
  have hs₁ : OpenInv Kt letters decs PM st := hst
  have inv' := hs₁.inv
  -- the records of the hub and of `u` first
  set H : VRec D := ⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsH,
    .copy (CForest.ofList (stackOn ps (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: Th))⟩ with hH
  set U : VRec D := ⟨d, [st.S.left d], Tu⟩ with hU
  have hHU : H ≠ U := fun e => by
    have := congrArg (fun v => st.C.shore v.root) e
    simp only [hH, hU] at this
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  have hH' : H ∈ st.verts := hH₁
  have hAB₁ := listSplit_spec hH'
  set A₁ := (listSplit st.verts H).1 with hA₁
  set B₁ := (listSplit st.verts H).2 with hB₁
  have hU₁' : U ∈ A₁ ++ B₁ := by
    have hu : U ∈ st.verts := hU₁
    rw [hAB₁] at hu
    exact mem_of_mem_split hu hHU.symm
  have hAB₂ := listSplit_spec hU₁'
  set A₂ := (listSplit (A₁ ++ B₁) U).1 with hA₂
  set B₂ := (listSplit (A₁ ++ B₁) U).2 with hB₂
  have hvp : (H :: U :: (A₂ ++ B₂)).Perm st.verts := by
    rw [hAB₁]
    have p₁ : (A₁ ++ H :: B₁).Perm (H :: (A₁ ++ B₁)) := List.perm_middle
    have p₂ : (A₁ ++ B₁).Perm (U :: (A₂ ++ B₂)) := by
      rw [hAB₂]
      exact List.perm_middle
    exact (p₁.trans (p₂.cons H)).symm
  -- the black face `F`, listed from `right d`
  have hcol : st.C.faceColour (st.S.right d) = true := by
    show st.C.faceColour (st.S.right d) = true
    rw [st.C.colourAcrossEdge, h.white]
    rfl
  obtain ⟨L₀, hL₀, hrd⟩ := inv'.mem_blacks_of_colour hcol
  set rot : List D → ℕ := turnTo (st.S.right d) with hrot
  set Fx := (L₀.rotate (rot L₀)).tail with hFxdef
  have hFx : L₀.rotate (rot L₀) = st.S.right d :: Fx := by
    obtain ⟨Fx', hFx'⟩ := rotate_turnTo hrd
    rw [hFxdef, hFx']
    rfl
  have cycF : IsCycleList (facePerm st.S) (st.S.right d :: Fx) := by
    rw [← hFx]
    exact (inv'.records.blackCycle L₀ hL₀).1.rotate _
  have hφ : facePerm st.S (st.S.right d) = st.S.left d := by
    show st.S.left (st.S.right (st.S.right d)) = st.S.left d
    rw [st.C.pairInvolutive]
  have hne : st.S.left d ≠ st.S.right d := fun e => by
    have := congrArg st.C.shore e
    rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  set Fr := Fx.tail with hFrdef
  have hFr : Fx = st.S.left d :: Fr := by
    obtain ⟨Fr', hFr'⟩ := cycF.cons_next (by rw [hφ]; exact hne)
    rw [hφ] at hFr'
    rw [hFrdef, hFr']
    rfl
  have hmF : (st.S.right d :: st.S.left d :: Fr) ∈ st.blacks.map fun L => L.rotate (rot L) := by
    have := List.mem_map_of_mem (f := fun L => L.rotate (rot L)) hL₀
    rw [show L₀.rotate (rot L₀) = st.S.right d :: Fx from hFx, hFr] at this
    exact this
  have hAB₃ := listSplit_spec hmF
  set A₃ := (listSplit (st.blacks.map fun L => L.rotate (rot L)) (st.S.right d :: st.S.left d :: Fr)).1 with hA₃
  set B₃ := (listSplit (st.blacks.map fun L => L.rotate (rot L)) (st.S.right d :: st.S.left d :: Fr)).2 with hB₃
  set restB := A₃ ++ B₃ with hrestB
  have hbp : ((st.S.right d :: st.S.left d :: Fr) :: restB).Perm (st.blacks.map fun L => L.rotate (rot L)) := by
    rw [hAB₃]
    exact List.perm_middle.symm
  -- the petal, listed from `right (left d)`
  obtain ⟨w₁, hw₁, hds₀, -⟩ := h.petal hst.inv
  have hr₂d : st.S.right (st.S.left d) ≠ d := fun e => by
    have := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  set kw : WRec D → ℕ := fun w => turnTo (st.S.right (st.S.left d)) w.ds with hkw
  set petalW := w₁.rotate st.deco (kw w₁) with hpetalW
  have hpds : petalW.ds = [st.S.right (st.S.left d), d] := by
    show w₁.ds.drop (kw w₁) ++ w₁.ds.take (kw w₁) = [st.S.right (st.S.left d), d]
    rcases hds₀ with e | e
    · have hk : kw w₁ = 1 := by
        show turnTo (st.S.right (st.S.left d)) w₁.ds = 1
        rw [e]
        unfold turnTo
        rw [ite_eq_left (by simp), List.idxOf_cons_ne _ hr₂d.symm, List.idxOf_cons_self]
      rw [hk, e]
      rfl
    · have hk : kw w₁ = 0 := by
        show turnTo (st.S.right (st.S.left d)) w₁.ds = 0
        rw [e]
        unfold turnTo
        rw [ite_eq_left (by simp), List.idxOf_cons_self]
      rw [hk, e]
      rfl
  have hpm : petalW ∈ st.whites.map fun w => w.rotate st.deco (kw w) := List.mem_map_of_mem hw₁
  have hAB₄ := listSplit_spec hpm
  set A₄ := (listSplit (st.whites.map fun w => w.rotate st.deco (kw w)) petalW).1 with hA₄
  set B₄ := (listSplit (st.whites.map fun w => w.rotate st.deco (kw w)) petalW).2 with hB₄
  set restW := A₄ ++ B₄ with hrestW
  have hwp : (petalW :: restW).Perm (st.whites.map fun w => w.rotate st.deco (kw w)) := by
    rw [hAB₄]
    exact List.perm_middle.symm
  -- the normal form
  set c := st.withRecords (H :: U :: (A₂ ++ B₂)) ((st.S.right d :: st.S.left d :: Fr) :: restB)
    (petalW :: restW) with hc
  have invc : StateInv Kt letters decs PM c := inv'.withRecords hvp rot hbp kw hwp
  have hstc : OpenInv Kt letters decs PM c :=
    ⟨invc, hs₁.marks.withRecords _ _ _, hs₁.roots.withRecords _ _ _, hs₁.supply⟩
  have valc : ∀ m₁ m₂, c.value Kt m₁ m₂ = st.value Kt m₁ m₂ := fun m₁ m₂ => by
    rw [OState.value_withRecords _ Kt hvp rot hbp kw hwp m₁ m₂]
  have blc : c.blacks.length = st.blacks.length := by
    have hl := hbp.length_eq
    rw [List.length_map] at hl
    show ((st.S.right d :: st.S.left d :: Fr) :: restB).length = _
    rw [hl]
  -- the new names of the interval
  obtain ⟨y', hy'nd, hy'fr, hy'lt⟩ := hstc.supply.allocate c.legs
    (intervalWord Kt (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) :: c.fringes (c.S.left d))) [] List.nodup_nil
  set k₀ := (intervalLegs (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) :: c.fringes (c.S.left d))).length with hk₀
  -- the data of the move, the petal read through itself
  set pl₀ : LeafPlan D := ⟨d, dsH, ps, Th, Tu, A₂ ++ B₂, Fr, restB, petalW.R, restW, [], [], y',
    fun z _ => petalW.R (z.drop (z.length - k₀) ++ z.take (z.length - k₀)), 1, [], fun _ => 1, fun _ _ => 1⟩
    with hpl₀
  have dat₀ : LeafData Kt decs c pl₀ := {
    verts := rfl
    blacks := rfl
    whites := by
      show petalW :: restW = _
      rw [show petalW = ⟨petalW.ds, petalW.R⟩ from rfl, hpds]
      rfl
    dec := .inl ⟨rfl, rfl, fun _ _ => rfl⟩
    petal_eq := fun l => by
      show petalW.R l = petalW.R ((l.drop k₀ ++ l.take k₀).drop ((l.drop k₀ ++ l.take k₀).length - k₀) ++
        (l.drop k₀ ++ l.take k₀).take ((l.drop k₀ ++ l.take k₀).length - k₀)) * 1
      rw [mul_one, drop_take_rotate_back]
    nodup := by
      show (y' ++ []).Nodup
      simpa using hy'nd
    fresh := fun m hm hl => hy'fr m hl (by
      have hm' : m ∈ y' ++ [] := hm
      simpa using hm')
    letters_y := hy'lt }
  have movec : LeafAt c.S c.OuterP c.markedP pl₀.d := dat₀.leafAt invc h.move.1 h.move.2.2.1
  exact ⟨c, pl₀, hstc, dat₀, valc, blc, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨_, _, _, kw, rfl, hvp, hwp⟩, movec⟩

end SymPlGH.Decision.Even.Open
