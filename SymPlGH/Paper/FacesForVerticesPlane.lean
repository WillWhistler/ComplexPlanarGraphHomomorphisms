module

public import SymPlGH.Paper.FacesForVertices
public import SymPlGH.Problem.Public.PublicComputedCheckerboard
public import SymPlGH.Problem.Numbered.NumberedCheckerboardPortOrder

/-!
# The shaded faces of a plane Eulerian graph

Every plane multigraph whose degrees are all even has a shading: its faces can be
coloured in two colours so that every edge occurrence has one shaded side, and the
shaded faces, read as closed walks, use every edge occurrence exactly once
(`exists_shading`). Hence the closed formula of faces for vertices holds for every
plane Eulerian multigraph (`partitionFunction_twinned_eq_of_plane`).

The shading is read from a checkerboard colouring of the darts of a rotation
system of the graph: a colouring constant along the face permutation and opposite
on the two darts of each edge occurrence (`nonempty_shading_of_checkerboard`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FacesForVertices

open PlanarCounting.Statement SymPlGH.Paper.Example
open scoped BigOperators Classical

/-! ## Shadings from checkerboard colourings of darts -/

section Checkerboard

variable {V E : Type} [Fintype E] (G : MultiGraph V E)

/-- The vertex at which the dart `(e, b)` starts: the source of `e` for `b = false`,
its target for `b = true`. -/
def dartStart (d : E × Bool) : V := if d.2 then G.dst d.1 else G.src d.1

variable {G} (φ : Equiv.Perm (E × Bool))
  (hφ : ∀ d, dartStart G (φ d) = dartStart G (d.1, !d.2))
  (black : E × Bool → Prop)
  (hblack : ∀ d, black (φ d) ↔ black d)
  (hpair : ∀ e, black (e, true) ↔ ¬ black (e, false))

/-- The representative of the face orbit of a dart. -/
def faceRep (d : E × Bool) : E × Bool :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) d).out

omit [Fintype E] in
theorem sameCycle_faceRep (d : E × Bool) : φ.SameCycle (faceRep φ d) d :=
  Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid φ) d

omit [Fintype E] in
theorem faceRep_eq_of_sameCycle {d d' : E × Bool} (h : φ.SameCycle d d') :
    faceRep φ d = faceRep φ d' := by
  unfold faceRep
  rw [Quotient.sound (s := Equiv.Perm.SameCycle.setoid φ) h]

/-- The shaded faces: one representative dart for each orbit of shaded darts. -/
abbrev ShadedFace := {d : E × Bool // black d ∧ faceRep φ d = d}

/-- The number of corners of a face: the length of its orbit. -/
def faceLength (d : E × Bool) : ℕ := Function.minimalPeriod φ d

theorem faceLength_pos (d : E × Bool) : 0 < faceLength φ d := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf φ, orderOf_pos φ, ?_⟩
  change (⇑φ)^[orderOf φ] d = d
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

omit [Fintype E] in
include hblack in
theorem black_iterate (n : ℕ) (d : E × Bool) : black ((⇑φ)^[n] d) ↔ black d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, hblack]

include hblack in
theorem black_of_sameCycle {d d' : E × Bool} (h : φ.SameCycle d d') : black d ↔ black d' := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn, ← Equiv.Perm.iterate_eq_pow]
  exact (black_iterate φ black hblack n d).symm

/-- The edge occurrence of the `i`-th dart of a face. -/
def faceEdge (x : Σ f : ShadedFace φ black, Fin (faceLength φ f.1)) : E :=
  ((⇑φ)^[x.2] x.1.1).1

include hblack hpair in
theorem faceEdge_bijective : Function.Bijective (faceEdge φ black) := by
  constructor
  · rintro ⟨f, i⟩ ⟨f', j⟩ h
    simp only [faceEdge] at h
    set a := (⇑φ)^[i] f.1
    set b := (⇑φ)^[j] f'.1
    have ha : black a := (black_iterate φ black hblack i f.1).mpr f.2.1
    have hb : black b := (black_iterate φ black hblack j f'.1).mpr f'.2.1
    have hab : a = b := by
      obtain ⟨ea, ba⟩ := a
      obtain ⟨eb, bb⟩ := b
      simp only at h
      subst h
      by_contra hne
      have hbb : bb = !ba := by cases ba <;> cases bb <;> simp_all
      subst hbb
      cases ba
      · exact (hpair ea).mp hb ha
      · exact (hpair ea).mp ha hb
    have hcyc : φ.SameCycle f.1 f'.1 := by
      have h1 : φ.SameCycle f.1 a := ⟨i, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
      have h2 : φ.SameCycle f'.1 b := ⟨j, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
      exact h1.trans (hab ▸ h2.symm)
    have hff : f = f' := by
      apply Subtype.ext
      rw [← f.2.2, ← f'.2.2]
      exact faceRep_eq_of_sameCycle φ hcyc
    subst hff
    have hij : i = j := by
      apply Fin.ext
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hab
    subst hij
    rfl
  · intro e
    have hd : ∃ d : E × Bool, d.1 = e ∧ black d := by
      by_cases h : black (e, false)
      · exact ⟨(e, false), rfl, h⟩
      · exact ⟨(e, true), rfl, (hpair e).mpr h⟩
    obtain ⟨d, rfl, hbd⟩ := hd
    let r := faceRep φ d
    have hr : φ.SameCycle r d := sameCycle_faceRep φ d
    have hrb : black r := (black_of_sameCycle φ black hblack hr).mpr hbd
    have hrr : faceRep φ r = r := faceRep_eq_of_sameCycle φ hr
    obtain ⟨n, hn⟩ := hr.exists_nat_pow_eq
    refine ⟨⟨⟨r, hrb, hrr⟩, ⟨n % faceLength φ r, Nat.mod_lt _ (faceLength_pos φ r)⟩⟩, ?_⟩
    simp only [faceEdge, faceLength]
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]

/-- The corners of the face with representative `d`, after the root. -/
def faceTail (d : E × Bool) : List V :=
  (List.range (faceLength φ d - 1)).map fun i => dartStart G ((⇑φ)^[i + 1] d)

theorem walkCorner_faceTail (d : E × Bool) {j : ℕ} (hj : j ≤ faceLength φ d) :
    walkCorner (dartStart G d) (faceTail (G := G) φ d) j = dartStart G ((⇑φ)^[j] d) := by
  have hpos := faceLength_pos φ d
  have hlen : (faceTail (G := G) φ d).length = faceLength φ d - 1 := by simp [faceTail]
  unfold walkCorner
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j (faceLength φ d) with hlt | hge
  · rcases j with _ | j
    · simp
    · rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
      simp [faceTail, List.getElem?_map, List.getElem?_range (show j < faceLength φ d - 1 by omega)]
  · have hjk : j = faceLength φ d := le_antisymm hj hge
    subst hjk
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, hlen]
    rw [show faceLength φ d - (faceLength φ d - 1 + 1) = 0 by omega]
    simp only [List.getElem?_singleton]
    exact congrArg (dartStart G) (Function.iterate_minimalPeriod).symm

include hφ hblack hpair in
/-- **A checkerboard colouring of the darts gives a shading.** If `φ` sends each
dart to a dart starting at the end of the first, and `black` is constant along `φ`
and opposite on the two darts of each edge occurrence, then the orbits of black
darts are closed walks using every edge occurrence exactly once. -/
theorem nonempty_shading_of_checkerboard : Nonempty (Shading G) := by
  let F := ShadedFace φ black
  let bij := Equiv.ofBijective (faceEdge φ black) (faceEdge_bijective φ black hblack hpair)
  have hlenT : ∀ d, faceLength φ d = (faceTail (G := G) φ d).length + 1 := by
    intro d
    simp only [faceTail, List.length_map, List.length_range]
    exact (Nat.sub_add_cancel (faceLength_pos φ d)).symm
  refine ⟨{
    F := F
    root := fun f => dartStart G f.1
    tail := fun f => faceTail (G := G) φ f.1
    step := bij.symm.trans (Equiv.sigmaCongrRight fun f => finCongr (hlenT f.1))
    joins := ?_ }⟩
  intro e
  obtain ⟨⟨f, i⟩, rfl⟩ := bij.surjective e
  have key : Joins G (bij ⟨f, i⟩) (walkCorner (dartStart G f.1) (faceTail (G := G) φ f.1) i)
      (walkCorner (dartStart G f.1) (faceTail (G := G) φ f.1) (i + 1)) := by
    rw [walkCorner_faceTail φ f.1 i.isLt.le, walkCorner_faceTail φ f.1 i.isLt,
      Function.iterate_succ_apply', hφ]
    change Joins G ((⇑φ)^[(i : ℕ)] f.1).1 _ _
    generalize (⇑φ)^[(i : ℕ)] f.1 = a
    obtain ⟨a, b⟩ := a
    cases b
    · left; simp [dartStart]
    · right; simp [dartStart]
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact key

end Checkerboard

/-! ## Transport along relabelling -/

section Transport

variable {V V' E E' : Type} {G : MultiGraph V E}

theorem walkCorner_map (f : V' → V) (c : V') (tail : List V') (j : ℕ) :
    walkCorner (f c) (tail.map f) j = f (walkCorner c tail j) := by
  unfold walkCorner
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    show (f c :: List.map f tail) ++ [f c] = ((c :: tail) ++ [c]).map f by simp,
    List.getElem?_map]
  cases ((c :: tail) ++ [c])[j]? <;> rfl

/-- A shading of a relabelled graph is a shading of the graph. -/
theorem nonempty_shading_of_relabel (ev : V ≃ V') (ee : E ≃ E')
    (h : Nonempty (Shading (G.relabel ev ee))) : Nonempty (Shading G) := by
  obtain ⟨S⟩ := h
  refine ⟨{
    F := S.F
    root := fun f => ev.symm (S.root f)
    tail := fun f => (S.tail f).map ev.symm
    step := ee.trans (S.step.trans (Equiv.sigmaCongrRight fun f => finCongr (by simp)))
    joins := ?_ }⟩
  intro e
  have hj := S.joins (ee e)
  simp only [Equiv.trans_apply]
  rw [walkCorner_map, walkCorner_map]
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp only [MultiGraph.relabel, Equiv.symm_apply_apply] at h1 h2
    exact ⟨(ev.symm_apply_eq.mpr h1.symm).symm, (ev.symm_apply_eq.mpr h2.symm).symm⟩
  · right
    simp only [MultiGraph.relabel, Equiv.symm_apply_apply] at h1 h2
    exact ⟨(ev.symm_apply_eq.mpr h1.symm).symm, (ev.symm_apply_eq.mpr h2.symm).symm⟩

end Transport

/-! ## Plane Eulerian graphs -/

section Plane

open SymPlGH.Source SymPlGH.Medial PlanarHom.Complexity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] in
/-- Degrees are kept by relabelling. -/
theorem degree_relabel {V' E' : Type} [Fintype E'] (G : MultiGraph V E) (ev : V ≃ V') (ee : E ≃ E')
    (w : V) : (G.relabel ev ee).degree (ev w) = degree G w := by
  classical
  simp only [MultiGraph.degree, degree, MultiGraph.relabel]
  congr 1 <;>
  · apply Finset.card_bij' (fun e' _ => ee.symm e') (fun e _ => ee e) <;> simp

omit [Fintype V] in
theorem degree_of_eq {V' E' : Type} [Fintype E'] {G : MultiGraph V E} {G' : MultiGraph V' E'}
    {ev : V ≃ V'} {ee : E ≃ E'} (hG : G' = G.relabel ev ee) (w : V) :
    G'.degree (ev w) = degree G w := by
  subst hG
  exact degree_relabel G ev ee w

/-- A plane public code whose degrees are all even has a shading. -/
theorem nonempty_shading_of_code (g : PlanarCounting.Statement.GraphCode) (h : g.Valid)
    (hplane : (g.toGraph h).IsPlane) (heven : SymPlGH.GHStatement.GraphCode.EvenDegree g h) :
    Nonempty (Shading (g.toGraph h)) := by
  obtain ⟨checker, hface, hdelta⟩ := g.computedMap_exists_checkerboard h hplane heven
  let ι := g.originalDartToComputedMap h
  let host := computedRotationDartHost g.toPlanarHomMixedCode (g.toPlanarHomMixedCode_valid h)
  let φ : Equiv.Perm (Fin g.edges.length × Bool) :=
    ι.symm.permCongr ((g.computedMap h).facePermutation (g.computedMap_isPlanar h hplane).1)
  have hφι : ∀ d, ι (φ d) =
      (g.computedMap h).facePermutation (g.computedMap_isPlanar h hplane).1 (ι d) := by
    intro d
    simp only [φ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  -- the start of a dart is the host of its map dart
  have hhost : ∀ d, host (ι d) = dartStart (g.toGraph h) d := by
    intro d
    exact GraphCode.originalDartToComputedMap_host g h d
  have hrot : ∀ x, host ((g.computedMap h).rotation x) = host x := by
    intro x
    have hs : ((computedRotationMap g.toPlanarHomMixedCode
        (g.toPlanarHomMixedCode_valid h)).rotationPermutation
        (computedRotationMap_wellFormed _ _)).SameCycle x ((g.computedMap h).rotation x) :=
      ⟨1, by simp [MapCode.rotationPermutation]; rfl⟩
    exact ((computedRotationMap_rotation_sameCycle_iff_host_eq _ _ x _).mp hs).symm
  refine nonempty_shading_of_checkerboard φ ?_ (fun d => checker (ι d) = 1) ?_ ?_
  · intro d
    rw [← hhost, hφι, MapCode.facePermutation_apply]
    change host ((g.computedMap h).rotation ((g.computedMap h).pairing (ι d))) = _
    rw [hrot]
    exact (congrArg host (GraphCode.originalDartToComputedMap_pairing g h d)).trans (hhost _)
  · intro d
    show checker (ι (φ d)) = 1 ↔ checker (ι d) = 1
    rw [hφι, SymPlGH.Source.Permutation.mem_invariantModTwoSubmodule.mp hface]
  · intro e
    have hd := congrFun hdelta (ι (e, false))
    simp only [SymPlGH.Source.MapCode.modTwoDelta, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.one_apply] at hd
    rw [GraphCode.originalDartToComputedMap_pairing] at hd
    simp only [Bool.not_false] at hd
    show checker (ι (e, true)) = 1 ↔ ¬ checker (ι (e, false)) = 1
    generalize checker (ι (e, true)) = a at hd ⊢
    generalize checker (ι (e, false)) = b at hd ⊢
    revert a b
    decide

/-- **Shaded faces.** Every plane multigraph with all degrees even has a shading:
its edge occurrences split into closed walks, the shaded faces of a
checkerboard colouring of its faces. -/
theorem exists_shading {G : MultiGraph V E} (hplane : G.IsPlane)
    (heven : ∀ v, Even (degree G v)) : Nonempty (Shading G) := by
  have hcode : (G.finiteCode.toGraph G.finiteCode_valid).IsPlane := by
    rw [G.finiteCode_toGraph]
    exact hplane.relabel _ _
  have hev : SymPlGH.GHStatement.GraphCode.EvenDegree G.finiteCode G.finiteCode_valid := by
    intro v
    obtain ⟨w, rfl⟩ := (Fintype.equivFin V).surjective v
    have hdeg := degree_of_eq (G' := G.finiteCode.toGraph G.finiteCode_valid)
      (ev := Fintype.equivFin V) (ee := G.finiteCodeEdgeEquiv) G.finiteCode_toGraph w
    have hw := heven w
    rw [← hdeg] at hw
    exact hw
  apply nonempty_shading_of_relabel (Fintype.equivFin V) G.finiteCodeEdgeEquiv
  rw [← G.finiteCode_toGraph]
  exact nonempty_shading_of_code G.finiteCode G.finiteCode_valid hcode hev

/-- **Faces for vertices on plane Eulerian graphs** (Section 16, the reverse
construction). For a symmetric complex Hadamard matrix `H` with a torsion dual,
phases `θ` whose squares are `N`-th roots of unity, and a plane multigraph `G` with
all degrees even, the shaded faces of `G` give a face instance `G•` with
`Z_D(G) = m^{-(s+t)/2} κ^{f+t} Z_B(G•)`. -/
theorem partitionFunction_twinned_eq_of_plane {m q : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (T : TorsionDual H) (cls : Fin q → Fin m) (θ : Fin q → ℂ) {N : ℕ} (hN : 0 < N)
    (hθ : ∀ x, (θ x ^ 2) ^ N = 1) {G : MultiGraph V E} (hplane : G.IsPlane)
    (heven : ∀ v, Even (degree G v)) :
    ∃ S : Shading G, partitionFunction G (twinned H cls θ) =
      (sqrtOrder m)⁻¹ ^ (S.pieceCount + S.leafTotal T.p N) *
        T.κ ^ (S.faceCount + S.leafTotal T.p N) *
          bipartiteValue (S.faceInstance T.p N) (dualBipartite T cls θ) :=
  let ⟨S⟩ := exists_shading hplane heven
  ⟨S, partitionFunction_twinned_eq T cls θ hN hθ heven S⟩

end Plane

end SymPlGH.Paper.FacesForVertices
