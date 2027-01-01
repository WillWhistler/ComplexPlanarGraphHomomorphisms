module

public import SymPlGH.Decision.Even.Open.StateWBStep
public import SymPlGH.Decision.Even.Open.StateWLPStep

/-!
# Theorem 14.10 and Lemma 14.11 with the sum over the diagrams

The unshaded bigon (Theorem 14.10) and the unshaded doubled leaf (Lemma 14.11) on the open state: the move replaces the
diagram by finitely many diagrams `D_1, …, D_r` on the graph with the move done, and

* at an unshaded bigon, `Z(D) = n^{-1} Σ_{ν=1}^{r} Z(D_ν)` (`WBAt.transition_sum`);
* at an unshaded doubled leaf, `Z(D) = Σ_{ν=1}^{r} Z(D_ν)` (`WLPAt.transition_sum`);

where `r` is the number of terms of an expansion (B4) of the content: the map carried by the white face of the bigon,
in a state of the same value on the same map, is the sum of the terms of a list of base-vector forms of length `r`
(`IsContentExpansion`). In the doubled leaf the content is read from the other end of its string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **An expansion (B4) of a content**: a map `R` on the word `W` is, at every valid assignment, the sum of the terms
of the list, each a base-vector form whose vacua lie in the banks, with a generated map natural for the passages of
both strands. -/
def IsContentExpansion (Kt : OpenKit) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (W : Word) (R : List ℕ → ℂ) (terms : List NFTerm) : Prop :=
  (∀ y, Valid Kt.dim W y → R y = (terms.map fun τ => τ.state Kt.dim vac y).sum) ∧
    ∀ τ ∈ terms, (∀ M ∈ τ.B, bank true M) ∧ (∀ M ∈ τ.A, bank false M) ∧ GenMap τ.word W τ.J ∧
      ∀ sh, IsNaturalMap Kt.dim Kt.q (Kt.pass sh) τ.word W τ.J

/-- **States, one for each term, indexed by the positions of the list**: if the value of each term is `c` times the
value of a state, the sum of the values of the terms is `c` times the sum over the positions. -/
theorem exists_family_of_terms {ι E : Type} [Fintype E] [DecidableEq E] (Kt : OpenKit) (Inv P : OState E → Prop)
    (c : ℂ) (v : ι → ℕ → ℕ → ℂ) (l : List ι)
    (h : ∀ τ ∈ l, ∃ s : OState E, Inv s ∧ P s ∧ ∀ m₁ m₂, v τ m₁ m₂ = c * s.value Kt m₁ m₂) :
    ∃ Ds : Fin l.length → OState E, (∀ ν, Inv (Ds ν)) ∧ (∀ ν, P (Ds ν)) ∧
      ∀ m₁ m₂, (l.map fun τ => v τ m₁ m₂).sum = c * ∑ ν, (Ds ν).value Kt m₁ m₂ := by
  refine ⟨fun ν => Classical.choose (h l[ν.1] (List.getElem_mem ν.2)),
    fun ν => (Classical.choose_spec (h l[ν.1] (List.getElem_mem ν.2))).1,
    fun ν => (Classical.choose_spec (h l[ν.1] (List.getElem_mem ν.2))).2.1, fun m₁ m₂ => ?_⟩
  rw [← Fin.sum_univ_fun_getElem, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => (Classical.choose_spec (h l[ν.1] (List.getElem_mem ν.2))).2.2 m₁ m₂

section Bigon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **Theorem 14.10, the unshaded bigon**: at an unshaded bigon of the diagram, with the dart `d` of the bigon on the
shore `L`, there are diagrams `D_1, …, D_r` on the graph with the two edges deleted (on fewer darts, with one black
face fewer, each with the invariant) such that `Z(D) = n^{-1} Σ_{ν=1}^{r} Z(D_ν)`; the number `r` is the number of
terms of an expansion (B4) of the content of the bigon. -/
theorem WBAt.transition_sum_core (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WBAt st d) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (r : ℕ) (Ds : Fin r → OState E),
      Fintype.card E < Fintype.card D ∧ (∀ ν, OpenInv Kt letters decs PM (Ds ν)) ∧
        (∀ ν, (Ds ν).blacks.length + 1 = st.blacks.length) ∧
        (∃ (st' : OState D) (R : List ℕ → ℂ) (terms : List NFTerm),
          (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ st'.base = st.base ∧
          (⟨[facePerm st'.S d, d], R⟩ : WRec D) ∈ st'.whites ∧
          IsContentExpansion Kt bank vac GenMap (st'.legWord (itemLegs (st'.deco.reading [facePerm st'.S d, d]))) R
            terms ∧ r = terms.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * ∑ ν, (Ds ν).value Kt m₁ m₂ := by
  obtain ⟨c, dsx, dsy, psx, psy, restx, resty, R, hc, valc, basec, blacksc, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ :=
    h.clear laws hst
  have hS : c.S = st.S := OState.S_of_base basec
  rw [← hS, ← cnamec] at hxc hyc
  rw [← hS] at hwc fr₁ fr₂
  have hcw : WBAt c d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨-, -, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  have hRmem : PM.mem (c.legWord (stackFirst psx ++ stackFirst psy)) R := by
    have := hc.inv.region_mem _ hwc
    change PM.mem (c.legWord (itemLegs (c.deco.reading [facePerm c.S d, d]))) R at this
    rw [hread, itemLegs_map_inl] at this
    exact this
  obtain ⟨terms, hsum, hterms⟩ := wl.nf _ R hRmem
  have hsplit := OState.value_split_disk hc.inv hwc (terms.map fun τ => τ.state Kt.dim vac) fun y hy => by
    rw [hread, itemLegs_map_inl] at hy
    rw [hsum y hy, List.map_map]
    rfl
  have key : ∀ τ ∈ terms, ∃ sf : OState (h.move.cut st.C).Dart, OpenInv Kt letters decs PM sf ∧
      sf.blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).value Kt m₁ m₂ =
        ((Kt.q : ℂ)⁻¹) * sf.value Kt m₁ m₂ := by
    intro τ hτ
    obtain ⟨hB, hA, hgen, hnat⟩ := hterms τ hτ
    obtain ⟨sf, h₁, h₂, h₃⟩ := h.wbTerm laws wl hc basec hwc hxc hyc fr₁ fr₂ hB hA hgen hnat
    exact ⟨sf, h₁, by rw [h₂, blacksc], h₃⟩
  obtain ⟨Ds, h₁, h₂, h₃⟩ := @exists_family_of_terms NFTerm (h.move.cut st.C).Dart (h.move.cut st.C).fintype
    (h.move.cut st.C).decEq Kt (fun s => OpenInv Kt letters decs PM s)
    (fun s => s.blacks.length + 1 = st.blacks.length) ((Kt.q : ℂ)⁻¹)
    (fun τ m₁ m₂ => (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).value Kt m₁ m₂) terms key
  have hcard : Fintype.card (h.move.cut st.C).Dart < Fintype.card D := by
    have := (h.move.cut st.C).card
    omega
  have hW : c.legWord (itemLegs (c.deco.reading [facePerm c.S d, d])) =
      c.legWord (stackFirst psx ++ stackFirst psy) := by
    rw [hread, itemLegs_map_inl]
  refine ⟨(h.move.cut st.C).Dart, (h.move.cut st.C).fintype, (h.move.cut st.C).decEq, terms.length, Ds, hcard, h₁,
    h₂, ⟨c, R, terms, valc, basec, hwc, ?_, rfl⟩, fun m₁ m₂ => ?_⟩
  · rw [hW]
    exact ⟨hsum, hterms⟩
  · have e₁ := hsplit m₁ m₂
    have e₂ := h₃ m₁ m₂
    rw [List.map_map] at e₁
    rw [← valc m₁ m₂, ← e₂, e₁]
    rfl

end Bigon

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **Lemma 14.11, the unshaded doubled leaf**: at an unshaded doubled leaf of the diagram (a white leaf petal at the
dart `d`), there are diagrams `D_1, …, D_r` on the graph with the leaf deleted (on fewer darts, with as many black
faces, each with the invariant) such that `Z(D) = Σ_{ν=1}^{r} Z(D_ν)`; the number `r` is the number of terms of an
expansion (B4) of the content of the bigon, read from the other end of its string. -/
theorem WLPAt.transition_sum_core (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D} (h : WLPAt st d) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (r : ℕ) (Ds : Fin r → OState E),
      Fintype.card E < Fintype.card D ∧ (∀ ν, OpenInv Kt letters decs PM (Ds ν)) ∧
        (∀ ν, (Ds ν).blacks.length = st.blacks.length) ∧
        (∃ (st' : OState D) (ds : List D) (R : List ℕ → ℂ) (u v : Word) (terms : List NFTerm),
          (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ (⟨ds, R⟩ : WRec D) ∈ st'.whites ∧ d ∈ ds ∧
          st'.legWord (itemLegs (st'.deco.reading ds)) = u ++ v ∧
          IsContentExpansion Kt bank vac GenMap (v ++ u) (fun l => R (l.drop v.length ++ l.take v.length)) terms ∧
          r = terms.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ∑ ν, (Ds ν).value Kt m₁ m₂ := by
  obtain ⟨st₁, dsH, ps, Th, Tu, hst₁, val₁, base₁, blacks₁, cname₁, whites₁, hH₁, hU₁⟩ := h.clear laws hst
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
  obtain ⟨A₁, B₁, hAB₁⟩ := List.append_of_mem hH'
  have hU₁' : U ∈ A₁ ++ B₁ := by
    have hu : U ∈ s'.verts := hU₁
    rw [hAB₁] at hu
    exact mem_of_mem_split hu hHU.symm
  obtain ⟨A₂, B₂, hAB₂⟩ := List.append_of_mem hU₁'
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
  obtain ⟨L₀, hL₀, hrd⟩ := inv'.mem_blacks_of_colour hcol
  set rot : List D → ℕ := turnTo (st.S.right d) with hrot
  obtain ⟨Fx, hFx⟩ := rotate_turnTo hrd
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
  obtain ⟨Fr, hFr⟩ := cycF.cons_next (by rw [hφ]; exact hne)
  rw [hφ] at hFr
  have hmF : (st.S.right d :: st.S.left d :: Fr) ∈ s'.blacks.map fun L => L.rotate (rot L) := by
    have := List.mem_map_of_mem (f := fun L => L.rotate (rot L)) hL₀
    rw [show L₀.rotate (rot L₀) = st.S.right d :: Fx from hFx, hFr] at this
    exact this
  obtain ⟨A₃, B₃, hAB₃⟩ := List.append_of_mem hmF
  set restB := A₃ ++ B₃ with hrestB
  have hbp : ((st.S.right d :: st.S.left d :: Fr) :: restB).Perm (s'.blacks.map fun L => L.rotate (rot L)) := by
    rw [hAB₃]
    exact List.perm_middle.symm
  -- the petal, listed from `right (left d)`
  obtain ⟨w₀, hw₀, hds₀, -⟩ := h.petal hst.inv
  obtain ⟨w₁, hw₁, hds₁⟩ : ∃ w₁ ∈ s'.whites, w₁.ds = w₀.ds := by
    have hm : w₀.ds ∈ s'.whites.map (·.ds) := by
      show w₀.ds ∈ st₁.whites.map (·.ds)
      rw [whites₁]
      exact List.mem_map_of_mem hw₀
    obtain ⟨w₁, hw₁, e⟩ := List.mem_map.mp hm
    exact ⟨w₁, hw₁, e⟩
  have hr₂d : st.S.right (st.S.left d) ≠ d := fun e => by
    have := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hc : st.C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
  set kw : WRec D → ℕ := fun w => turnTo (st.S.right (st.S.left d)) w.ds with hkw
  set petalW := w₁.rotate s'.deco (kw w₁) with hpetalW
  have hpds : petalW.ds = [st.S.right (st.S.left d), d] := by
    show w₁.ds.drop (kw w₁) ++ w₁.ds.take (kw w₁) = [st.S.right (st.S.left d), d]
    rcases hds₀ with e | e <;> rw [← hds₁] at e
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
  obtain ⟨A₄, B₄, hAB₄⟩ := List.append_of_mem hpm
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
  -- the map of the petal from the cut before the stack, in its normal form
  have hw₀c : (⟨[c.lpR₂ pl₀, pl₀.d], petalW.R⟩ : WRec D) ∈ c.whites := by
    rw [dat₀.whites]
    exact List.mem_cons_self
  have hR₁ := invc.region_mem _ hw₀c
  change PM.mem (c.legWord (itemLegs (c.deco.reading [c.lpR₂ pl₀, pl₀.d]))) petalW.R at hR₁
  rw [dat₀.petal_word invc] at hR₁
  have hR' := PM.rot hR₁
  obtain ⟨terms, hsum, hterms⟩ := wl.nf _ _ hR'
  have hlen := dat₀.intervalWord_length invc
  have hsplit := OState.value_split_disk invc hw₀c
    (terms.map fun τ l => τ.state Kt.dim vac (l.drop k₀ ++ l.take k₀)) fun y hy => by
      rw [dat₀.petal_word invc] at hy
      obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := valid_append_iff.mp hy
      have hl₁ : y₁.length = k₀ := by
        rw [← hy₁.length_eq, hlen]
        rfl
      have hl₂ : y₂.length = (WordNode.dualWord (stackWord pl₀.ps)).length := hy₂.length_eq.symm
      have e₂ := hsum (y₂ ++ y₁) (valid_append_iff.mpr ⟨y₂, y₁, rfl, hy₂, hy₁⟩)
      rw [List.drop_left' hl₂, List.take_left' hl₂] at e₂
      rw [e₂, List.map_map]
      congr 1
      refine List.map_congr_left fun τ _ => ?_
      simp only [Function.comp_apply, List.drop_left' hl₁, List.take_left' hl₁]
  -- the move for each term
  have key : ∀ τ ∈ terms, ∃ sf : OState (h.move.cut st.C).Dart, OpenInv Kt letters decs PM sf ∧
      sf.blacks.length + 0 = st.blacks.length ∧
      ∀ m₁ m₂, (c.withDisk [c.lpR₂ pl₀, pl₀.d] (fun l => τ.state Kt.dim vac (l.drop k₀ ++ l.take k₀))).value
        Kt m₁ m₂ = 1 * sf.value Kt m₁ m₂ := by
    intro τ hτ
    obtain ⟨hB, hA, hgen, hnat⟩ := hterms τ hτ
    obtain ⟨sf, h₁, h₂, h₃⟩ := dat₀.termNext laws wl hstc rfl movec hB hA hgen hnat
    exact ⟨sf, h₁, by rw [Nat.add_zero]; exact h₂.trans blc, fun m₁ m₂ => by rw [one_mul]; exact h₃ m₁ m₂⟩
  obtain ⟨Ds, h₁, h₂, h₃⟩ := @exists_family_of_terms NFTerm (h.move.cut st.C).Dart (h.move.cut st.C).fintype
    (h.move.cut st.C).decEq Kt (fun s => OpenInv Kt letters decs PM s)
    (fun s => s.blacks.length + 0 = st.blacks.length) 1
    (fun τ m₁ m₂ => (c.withDisk [c.lpR₂ pl₀, pl₀.d] (fun l => τ.state Kt.dim vac (l.drop k₀ ++ l.take k₀))).value
      Kt m₁ m₂) terms key
  have hcard : Fintype.card (h.move.cut st.C).Dart < Fintype.card D := by
    have := (h.move.cut st.C).card
    omega
  refine ⟨(h.move.cut st.C).Dart, (h.move.cut st.C).fintype, (h.move.cut st.C).decEq, terms.length, Ds, hcard, h₁,
    fun ν => h₂ ν, ⟨c, [c.lpR₂ pl₀, pl₀.d], petalW.R, _, _, terms, valc, hw₀c,
      List.mem_cons_of_mem _ List.mem_cons_self, dat₀.petal_word invc, ⟨hsum, hterms⟩, rfl⟩, fun m₁ m₂ => ?_⟩
  have e₁ := hsplit m₁ m₂
  have e₂ := h₃ m₁ m₂
  rw [List.map_map] at e₁
  rw [one_mul] at e₂
  rw [← valc m₁ m₂, ← e₂, e₁]
  rfl

end Step

end SymPlGH.Decision.Even.Open
