module

public import SymPlGH.Paper.Section14OpenUnmarkedWLP

/-!
# The unshaded doubled leaf for one term with a given datum of the term (Lemma 14.11)

The move of the petal for a term `τ` (`OState.lpTermNext`) takes the datum of the term (the map `L`, the vector
`ω`, the string `A`, the scalar `c`, the decoder, its tree and its new legs) by choice. Every datum with the
properties `LeafTermOK` serves: `OState.lpTermNextWith` makes the move with a given datum, and the state after it has
the invariant, as many black faces and the value (`LeafData.lpTermNextWith_spec`). For the unshaded doubled leaf of a
state (`OState.wlpUNextWith`) the same holds for one term of the expansion of the petal (`WLPAt.termWith_spec`),
and on the unmarked state the state after the term, stripped of the marks and of every ghost, keeps the invariant and
the value (`wlpOneTermWith_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

section TermData

/-- **The plan of the move for the term `τ` with the datum `x`** of the term. -/
def OState.lpTermPlanWith (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (pl : LeafPlan D) (τ : NFTerm)
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ) : LeafPlan D :=
  { pl with
    petal := c.lpTermMap Kt vac pl τ
    restW := pl.restW.map (fun w => if w.ds = [c.lpR₂ pl, pl.d] then ⟨[c.lpR₂ pl, pl.d], c.lpTermMap Kt vac pl τ⟩
      else w)
    Tdec := x.2.2.2.2.2.1
    n := x.2.2.2.2.2.2
    L := x.1
    c := x.2.2.2.1
    Aw := x.2.2.1
    ω := x.2.1
    dec := x.2.2.2.2.1 }

/-- **The state after the move for the term `τ` with the datum `x`** of the term. -/
def OState.lpTermNextWith (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (pl : LeafPlan D) (τ : NFTerm)
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (move : LeafAt c.S c.OuterP c.markedP pl.d) : OState (move.cut c.C).Dart :=
  (c.withDisk [c.lpR₂ pl, pl.d] (c.lpTermMap Kt vac pl τ)).lpNext (pl := c.lpTermPlanWith Kt vac pl τ x) Kt move

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The state after the unshaded doubled leaf for the term `τ` with the datum `x`.** -/
def OState.wlpUNextWith (st : OState D) (d : D) (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (h : WLPAt st d) (τ : NFTerm)
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ) :
    OState (h.move.cut st.C).Dart :=
  if hm : LeafAt (st.wlpNorm d).S (st.wlpNorm d).OuterP (st.wlpNorm d).markedP d then
    (st.wlpNorm d).lpTermNextWith Kt vac (st.wlpPlan d Kt) τ x hm
  else (st.wlpJunk d).lpTermNextWith Kt vac (st.wlpPlan d Kt) τ x (st.wlpJunk_leafAt d h)

end TermData

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **One term of the petal with a given datum**: when the petal reads the state of a term `J(ω_B ⊗ ω_A)` of the
normal form of its map and `x` is a datum of the term, the state after the move has the invariant, as many black
faces, and the same value. -/
theorem LeafData.lpTermNextWith_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {c : OState D} (hc : OpenInv Kt letters decs PM c) {pl : LeafPlan D} (dat : LeafData Kt decs c pl)
    (move : LeafAt c.S c.OuterP c.markedP pl.d) {τ : NFTerm}
    (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N)
    (hgen : GenMap τ.word (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ.J)
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (hx : LeafTermOK Kt decs PM vac (c.lpS pl) c.ltr c.legs pl.y'
      (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) τ x) :
    OpenInv Kt letters decs PM (c.lpTermNextWith Kt vac pl τ x move) ∧ (c.lpTermNextWith Kt vac pl τ x move).blacks.length = c.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [c.lpR₂ pl, pl.d] (fun l => τ.state Kt.dim vac
        (l.drop (intervalLegs (c.lpInterval pl)).length ++ l.take (intervalLegs (c.lpInterval pl)).length))).value
          Kt m₁ m₂ = (c.lpTermNextWith Kt vac pl τ x move).value Kt m₁ m₂ := by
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
  -- the new legs of the decoder have the dimensions of the current
  have hnfst : plτ.n.map (fun m => ((c.withDisk [c.lpR₂ pl, pl.d] Rτ).ltr m).1) = plτ.Aw.map Prod.fst := by
    show n.map (fun m => (c.ltr m).1) = Aw.map Prod.fst
    have h₁ : n.map (fun m => (c.ltr m).1) = (n.map c.ltr).map Prod.fst := by rw [List.map_map]; rfl
    have h₂ : Aw.map Prod.fst = (Aw.map fun N => (N.1, !N.2)).map Prod.fst := by rw [List.map_map]; rfl
    rw [h₁, h₂, hnl]
  -- the emitted state is plane
  have hE : plτ.EmitMem (c.withDisk [c.lpR₂ pl, pl.d] Rτ) Kt PM := by
    show PM.mem (WordNode.dualWord (stackWord pl.ps) ++ c.legWord (pl.y' ++ n)) fun l =>
      cc * L (l.take ((stackWord pl.ps).length + pl.y'.length)) (l.drop ((stackWord pl.ps).length + pl.y'.length))
    have hY : (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)).length =
        (stackWord pl.ps).length + pl.y'.length := by
      rw [List.length_append, length_dualWord, ← dat.letters_y]
      simp [OState.legWord]
    rw [hY] at hEm
    have hw : c.legWord (pl.y' ++ n) = intervalWord Kt (c.lpInterval pl) ++ Aw.map fun N => (N.1, !N.2) := by
      rw [← dat.letters_y, ← hnl]
      simp only [OState.legWord, List.map_append]
    rw [hw, ← List.append_assoc]
    exact hEm
  have move' : LeafAt (c.withDisk [c.lpR₂ pl, pl.d] Rτ).S (c.withDisk [c.lpR₂ pl, pl.d] Rτ).OuterP
      (c.withDisk [c.lpR₂ pl, pl.d] Rτ).markedP plτ.d := move
  refine ⟨OpenInv.lpNext hs datτ move' hE, ?_,
    fun m₁ m₂ => OState.value_lpNext hs.inv datτ move' laws hnfst nat_l emit m₁ m₂⟩
  show ((plτ.Fr :: plτ.restB).map (pullList (move'.cut (c.withDisk [c.lpR₂ pl, pl.d] Rτ).C).flag)).length =
    c.blacks.length
  rw [dat.blacks]
  simp [hplτ]

set_option maxHeartbeats 4000000 in
/-- **The unshaded doubled leaf for one term with a given datum** (Lemma 14.11): for a one-term expansion of the map
of the petal, read from the cut just before the stack of `P_i`, and a datum `x` of the term, the state
`wlpUNextWith` has the invariant, as many black faces, and the value. -/
theorem WLPAt.termWith_spec (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WLPAt st d) (τ : NFTerm)
    (hT : PM.mem (WordNode.dualWord (stackWord (st.wlpPs d)) ++ intervalWord Kt (st.wlpInterval d))
        (fun l => (st.wlpPetal d).R (l.drop (WordNode.dualWord (stackWord (st.wlpPs d))).length ++
          l.take (WordNode.dualWord (stackWord (st.wlpPs d))).length)) →
      NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
        (WordNode.dualWord (stackWord (st.wlpPs d)) ++ intervalWord Kt (st.wlpInterval d))
        (fun l => (st.wlpPetal d).R (l.drop (WordNode.dualWord (stackWord (st.wlpPs d))).length ++
          l.take (WordNode.dualWord (stackWord (st.wlpPs d))).length)) [τ])
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (hx : LeafTermOK Kt decs PM vac ((st.wlpNorm d).lpS (st.wlpPlan d Kt)) (st.wlpNorm d).ltr (st.wlpNorm d).legs
      (st.wlpPlan d Kt).y' (WordNode.dualWord (stackWord (st.wlpPlan d Kt).ps) ++
        intervalWord Kt ((st.wlpNorm d).lpInterval (st.wlpPlan d Kt))) τ x) :
    OpenInv Kt letters decs PM (st.wlpUNextWith d Kt vac h τ x) ∧
      (st.wlpUNextWith d Kt vac h τ x).blacks.length = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (st.wlpUNextWith d Kt vac h τ x).value Kt m₁ m₂ := by
  obtain ⟨hst₁, val₁, base₁, blacks₁, cname₁, whites₁, hH₁, hU₁⟩ := h.wlpClear_spec laws hst
  set st₁ := st.wlpClear d with hst₁def
  set dsH := (st.wlpRecH d).1 with hdsH
  set ps := st.wlpPs d with hps
  set Th := (st.wlpParts d).2.2 with hTh
  set Tu := st.wlpTreeU d with hTu
  rw [OState.wlpDsH] at hH₁
  rw [← cname₁] at hH₁
  -- the cleared state on the map of `st`
  set s' := st₁.rebase st.base with hs'
  have e' : s' = st₁ := OState.rebase_eq base₁
  have hs₁ : OpenInv Kt letters decs PM s' := by rw [e']; exact hst₁
  have inv' := hs₁.inv
  -- the records of the hub and of `u` first
  set H : VRec D := ⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsH,
    .copy (CForest.ofList (stackOn ps (.leaf (st₁.cname (st.S.left⁻¹ (st.S.right d)))) :: Th))⟩ with hH
  set U : VRec D := ⟨d, [st.S.left d], Tu⟩ with hU
  have hHU : H ≠ U := fun e => by
    have := congrArg (fun v => st.C.shore v.root) e
    simp only [hH, hU] at this
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  have hH' : H ∈ s'.verts := hH₁
  have hAB₁ := listSplit_spec hH'
  set A₁ := (listSplit s'.verts H).1 with hA₁
  set B₁ := (listSplit s'.verts H).2 with hB₁
  have hU₁' : U ∈ A₁ ++ B₁ := by
    have hu : U ∈ s'.verts := hU₁
    rw [hAB₁] at hu
    exact mem_of_mem_split hu hHU.symm
  have hAB₂ := listSplit_spec hU₁'
  set A₂ := (listSplit (A₁ ++ B₁) U).1 with hA₂
  set B₂ := (listSplit (A₁ ++ B₁) U).2 with hB₂
  have hvp : (H :: U :: (A₂ ++ B₂)).Perm s'.verts := by
    rw [hAB₁]
    have p₁ : (A₁ ++ H :: B₁).Perm (H :: (A₁ ++ B₁)) := List.perm_middle
    have p₂ : (A₁ ++ B₁).Perm (U :: (A₂ ++ B₂)) := by
      rw [hAB₂]
      exact List.perm_middle
    exact (p₁.trans (p₂.cons H)).symm
  -- the black face `F`, listed from `right d`
  have hcol : s'.C.faceColour (st.S.right d) = true := by
    show st.C.faceColour (st.S.right d) = true
    rw [st.C.colourAcrossEdge, h.white]
    rfl
  obtain ⟨hL₀, hrd⟩ : st.wlpL₀ d ∈ s'.blacks ∧ st.S.right d ∈ st.wlpL₀ d := by
    obtain ⟨L, h₁, h₂⟩ := inv'.mem_blacks_of_colour hcol
    exact Classical.epsilon_spec (p := fun L : List D => L ∈ (st.wlpBase d).blacks ∧ st.S.right d ∈ L) ⟨L, h₁, h₂⟩
  set L₀ := st.wlpL₀ d with hL₀def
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
  have hmF : (st.S.right d :: st.S.left d :: Fr) ∈ s'.blacks.map fun L => L.rotate (rot L) := by
    have := List.mem_map_of_mem (f := fun L => L.rotate (rot L)) hL₀
    rw [show L₀.rotate (rot L₀) = st.S.right d :: Fx from hFx, hFr] at this
    exact this
  have hAB₃ := listSplit_spec hmF
  set A₃ := (listSplit (s'.blacks.map fun L => L.rotate (rot L)) (st.S.right d :: st.S.left d :: Fr)).1 with hA₃
  set B₃ := (listSplit (s'.blacks.map fun L => L.rotate (rot L)) (st.S.right d :: st.S.left d :: Fr)).2 with hB₃
  set restB := A₃ ++ B₃ with hrestB
  have hbp : ((st.S.right d :: st.S.left d :: Fr) :: restB).Perm (s'.blacks.map fun L => L.rotate (rot L)) := by
    rw [hAB₃]
    exact List.perm_middle.symm
  -- the petal, listed from `right (left d)`
  obtain ⟨hw₁, hds₀⟩ : st.wlpW₁ d ∈ s'.whites ∧
      ((st.wlpW₁ d).ds = [d, st.S.right (st.S.left d)] ∨ (st.wlpW₁ d).ds = [st.S.right (st.S.left d), d]) := by
    obtain ⟨w₀, hw₀, hds₀, -⟩ := h.petal hst.inv
    have hm : w₀.ds ∈ s'.whites.map (·.ds) := by
      show w₀.ds ∈ st₁.whites.map (·.ds)
      rw [whites₁]
      exact List.mem_map_of_mem hw₀
    obtain ⟨w₁, hw₁, e⟩ := List.mem_map.mp hm
    exact Classical.epsilon_spec (p := fun w : WRec D => w ∈ (st.wlpBase d).whites ∧
      (w.ds = [d, st.S.right (st.S.left d)] ∨ w.ds = [st.S.right (st.S.left d), d])) ⟨w₁, hw₁, e ▸ hds₀⟩
  set w₁ := st.wlpW₁ d with hw₁def
  have hr₂d : st.S.right (st.S.left d) ≠ d := fun e => by
    have := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  set kw : WRec D → ℕ := fun w => turnTo (st.S.right (st.S.left d)) w.ds with hkw
  set petalW := w₁.rotate s'.deco (kw w₁) with hpetalW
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
  have hpm : petalW ∈ s'.whites.map fun w => w.rotate s'.deco (kw w) := List.mem_map_of_mem hw₁
  have hAB₄ := listSplit_spec hpm
  set A₄ := (listSplit (s'.whites.map fun w => w.rotate s'.deco (kw w)) petalW).1 with hA₄
  set B₄ := (listSplit (s'.whites.map fun w => w.rotate s'.deco (kw w)) petalW).2 with hB₄
  set restW := A₄ ++ B₄ with hrestW
  have hwp : (petalW :: restW).Perm (s'.whites.map fun w => w.rotate s'.deco (kw w)) := by
    rw [hAB₄]
    exact List.perm_middle.symm
  -- the normal form
  set c := s'.withRecords (H :: U :: (A₂ ++ B₂)) ((st.S.right d :: st.S.left d :: Fr) :: restB)
    (petalW :: restW) with hc
  have invc : StateInv Kt letters decs PM c := inv'.withRecords hvp rot hbp kw hwp
  have hstc : OpenInv Kt letters decs PM c :=
    ⟨invc, hs₁.marks.withRecords _ _ _, hs₁.roots.withRecords _ _ _, hs₁.supply⟩
  have valc : ∀ m₁ m₂, c.value Kt m₁ m₂ = st.value Kt m₁ m₂ := fun m₁ m₂ => by
    rw [OState.value_withRecords _ Kt hvp rot hbp kw hwp m₁ m₂, e', val₁]
  have blc : c.blacks.length = st.blacks.length := by
    have hl := hbp.length_eq
    rw [List.length_map] at hl
    show ((st.S.right d :: st.S.left d :: Fr) :: restB).length = _
    rw [hl, ← blacks₁, e']
  -- the new names of the interval
  obtain ⟨hy'nd, hy'fr, hy'lt⟩ : ([] ++ st.wlpY' d Kt).Nodup ∧ (∀ x ∈ c.legs, x ∉ st.wlpY' d Kt) ∧
      (st.wlpY' d Kt).map c.ltr = intervalWord Kt (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) ::
        c.fringes (c.S.left d)) := by
    obtain ⟨y', h₁, h₂, h₃⟩ := hstc.supply.allocate c.legs
      (intervalWord Kt (c.fringes (c.S.right d) ++ (c.C.shore d, Tu) :: c.fringes (c.S.left d))) [] List.nodup_nil
    exact Classical.epsilon_spec (p := fun y' : List ℕ => ([] ++ y').Nodup ∧ (∀ x ∈ (st.wlpNorm d).legs, x ∉ y') ∧
      y'.map (st.wlpNorm d).ltr = intervalWord Kt (st.wlpInterval d)) ⟨y', h₁, h₂, h₃⟩
  set y' := st.wlpY' d Kt with hy'def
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
  -- the map of the petal from the cut before the stack, in its normal form
  have hw₀c : (⟨[c.lpR₂ pl₀, pl₀.d], petalW.R⟩ : WRec D) ∈ c.whites := by
    rw [dat₀.whites]
    exact List.mem_cons_self
  have hR₁ := invc.region_mem _ hw₀c
  change PM.mem (c.legWord (itemLegs (c.deco.reading [c.lpR₂ pl₀, pl₀.d]))) petalW.R at hR₁
  rw [dat₀.petal_word invc] at hR₁
  have hR' := PM.rot hR₁
  obtain ⟨hsum, hterms⟩ := hT hR'
  have hlen := dat₀.intervalWord_length invc
  have hsplit := OState.value_split_disk invc hw₀c
    ([τ].map fun τ l => τ.state Kt.dim vac (l.drop k₀ ++ l.take k₀)) fun y hy => by
      rw [dat₀.petal_word invc] at hy
      obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := valid_append_iff.mp hy
      have hl₁ : y₁.length = k₀ := by
        rw [← hy₁.length_eq, hlen]
        rfl
      have hl₂ : y₂.length = (WordNode.dualWord (stackWord pl₀.ps)).length := hy₂.length_eq.symm
      have e₂ := hsum (y₂ ++ y₁) (valid_append_iff.mpr ⟨y₂, y₁, rfl, hy₂, hy₁⟩)
      beta_reduce at e₂
      rw [List.drop_left' hl₂, List.take_left' hl₂] at e₂
      refine Eq.trans (e₂ : petalW.R (y₁ ++ y₂) = _) ?_
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun τ _ => ?_
      simp only [Function.comp_apply, List.drop_left' hl₁, List.take_left' hl₁]
  -- the move for the term
  obtain ⟨hB, hA, hgen, -⟩ := hterms τ (List.mem_singleton_self τ)
  have e : st.wlpUNextWith d Kt vac h τ x = c.lpTermNextWith Kt vac pl₀ τ x movec := by
    unfold OState.wlpUNextWith
    exact dif_pos movec
  obtain ⟨h₁, h₂, h₃⟩ := dat₀.lpTermNextWith_spec laws wl hstc movec hB hA hgen x hx
  rw [e]
  refine ⟨h₁, h₂.trans blc, fun m₁ m₂ => ?_⟩
  have e₁ := hsplit m₁ m₂
  rw [← valc m₁ m₂, e₁]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact h₃ m₁ m₂

end Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The unshaded doubled leaf for one term with a given datum, on the unmarked state** (Lemma 14.11): for a white
leaf petal of the lift at a spot of the outer face, a one-term expansion of the map of its petal and a datum of the
term, the state after the term, stripped of the marks and of every ghost, keeps the invariant and the number of black
faces, and has the value. -/
theorem wlpOneTermWith_clean (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (ds : List Dt) (c d : Dt) (τ : NFTerm)
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (h : WLPAt (st.liftAt c) d)
    (hτ : NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
      (WordNode.dualWord (stackWord ((st.liftAt c).wlpPs d)) ++ intervalWord Kt ((st.liftAt c).wlpInterval d))
      (fun l => ((st.liftAt c).wlpPetal d).R (l.drop (WordNode.dualWord (stackWord ((st.liftAt c).wlpPs d))).length ++
        l.take (WordNode.dualWord (stackWord ((st.liftAt c).wlpPs d))).length)) [τ])
    (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)
    (hx : LeafTermOK Kt decs PM vac (((st.liftAt c).wlpNorm d).lpS ((st.liftAt c).wlpPlan d Kt))
      ((st.liftAt c).wlpNorm d).ltr ((st.liftAt c).wlpNorm d).legs ((st.liftAt c).wlpPlan d Kt).y'
      (WordNode.dualWord (stackWord ((st.liftAt c).wlpPlan d Kt).ps) ++
        intervalWord Kt (((st.liftAt c).wlpNorm d).lpInterval ((st.liftAt c).wlpPlan d Kt))) τ x) :
    UInv Kt letters decs PM (((st.liftAt c).wlpUNextWith d Kt vac h τ x).strip.dropGhosts Kt) ∧
      (((st.liftAt c).wlpUNextWith d Kt vac h τ x).strip.dropGhosts Kt).blacks.length = st.blacks.length ∧
      st.value Kt 0 0 = (((st.liftAt c).wlpUNextWith d Kt vac h τ x).strip.dropGhosts Kt).value Kt 0 0 := by
  have hL : OpenInv Kt letters decs PM (st.liftAt c) := OState.openInv_liftAt hu hp spot
  obtain ⟨hs, hbl, h₂⟩ := h.termWith_spec laws wl hL τ (fun _ => hτ) x hx
  have hvalL : ∀ m₁ m₂, (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 0 * ((st.liftAt c).wlpUNextWith d Kt vac h τ x).value Kt m₁ m₂ := fun m₁ m₂ => by
    rw [h₂ m₁ m₂, pow_zero, one_mul]
  obtain ⟨ds', hds'⟩ : ∃ ds', ((st.liftAt c).wlpUNextWith d Kt vac h τ x).pieces = [.face ds'] := by
    have hm : LeafAt ((st.liftAt c).wlpNorm d).S ((st.liftAt c).wlpNorm d).OuterP
        ((st.liftAt c).wlpNorm d).markedP d ∨ ¬ LeafAt ((st.liftAt c).wlpNorm d).S ((st.liftAt c).wlpNorm d).OuterP
        ((st.liftAt c).wlpNorm d).markedP d := Classical.em _
    rcases hm with hm | hm
    · simp only [OState.wlpUNextWith, hm, ↓reduceDIte]
      dsimp only [OState.lpTermNextWith, OState.lpNext, OState.onCut, OState.lpData, OState.withDisk, OState.wlpNorm,
        OState.withRecords, OState.wlpBase, OState.rebase, OState.wlpClear, OState.graftOutNext, OState.graftOut,
        OState.wlpStage₂, OState.bigonRootNext, OState.rootBareNext, OState.vertCups, OState.vertCups₁,
        OState.wlpRooted, OState.reroot]
      exact pullTo_face _ hp
    · exfalso
      have hnil : ((st.liftAt c).wlpUNextWith d Kt vac h τ x).pieces = [] := by
        simp only [OState.wlpUNextWith, hm, ↓reduceDIte]
        rfl
      rcases hs.inv.pieces_shape with ⟨P, hP, -⟩ | ⟨P₁, P₂, hP, -⟩
      · exact absurd (hP.symm.trans hnil) (by simp)
      · exact absurd (hP.symm.trans hnil) (by simp)
  obtain ⟨hus, hvs⟩ := OState.step_strip hu hp spot hs hds' 0 fun m₁ m₂ _ _ => hvalL m₁ m₂
  obtain ⟨huc, hvc⟩ := uinv_dropGhosts laws hus
    (show ((st.liftAt c).wlpUNextWith d Kt vac h τ x).strip.pieces = _ from hds')
  refine ⟨huc, ?_, ?_⟩
  · rw [(dropGhosts_kept Kt _).2.1]
    exact hbl
  · rw [hvs 0 0, pow_zero, one_mul, hvc 0 0]

end SymPlGH.Decision.Even.Open
