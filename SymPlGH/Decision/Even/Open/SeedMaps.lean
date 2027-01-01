module

public import SymPlGH.Decision.Even.Open.SeedBuildSel
public import SymPlGH.Decision.Even.Open.SeedGadgetMap
public import SymPlGH.Decision.Even.Open.SeedColour
public import SymPlGH.Decision.Even.Open.SeedReduction

/-!
# The seed maps of the gadgets

See Section 42. A connected gadget with even positive degrees
and two left ports has a seed map (`seedMapsAt`): the plane rotation of its darts with both ports on one face
(`exists_gadgetRot`), coloured with that face white (`exists_faceColouring_white`), gives the data of a seed map, whose
seed map has its laws, the half-degrees and shores of the gadget, its ports, the selector data of its states, and the
colour sum of the gadget, every edge read once at its black dart (`SeedMap.prod_blacks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.TwoSorted SymPlGH.Source
open scoped BigOperators

/-- **The black darts of a seed map**: the product along its listed black faces is the product over its black darts. -/
theorem SeedMap.prod_blacks {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (hG : SM.Good) (g : SM.D → ℂ) :
    (SM.blacks.flatten.map g).prod = ∏ d ∈ Finset.univ.filter (fun d => SM.colour d = true), g d := by
  have hnd : SM.blacks.flatten.Nodup := by
    have := hG.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  rw [← List.prod_toFinset g hnd]
  congr 1
  ext d
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hd
    obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp hd
    exact (hG.records.blackCycle L hL).2 d hdL
  · intro hd
    have hc := hG.records.face_cover d
    rw [List.flatten_append, List.flatten_append] at hc
    rcases List.mem_append.mp hc with h | h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp h
        have := (hG.records.whiteCycle L hL).2 d hdL
        change SM.colour d = false at this
        rw [hd] at this
        exact absurd this (by decide)
    · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp h
      have := (hG.records.outerCycle L hL).2 d hdL
      change SM.colour d = false at this
      rw [hd] at this
      exact absurd this (by decide)

section Gadget

variable (P : PlaneInput)

/-- The host of the first end of an edge is its left vertex. -/
theorem gadgetHost_false (e : Fin P.val.edges.length) :
    gadgetHost P (e, false) = Sum.inl ⟨(P.val.edges.get e).1, (Classical.choose P.property e).1⟩ := rfl

/-- The host of the second end of an edge is its right vertex. -/
theorem gadgetHost_true (e : Fin P.val.edges.length) :
    gadgetHost P (e, true) = Sum.inr ⟨(P.val.edges.get e).2, (Classical.choose P.property e).2⟩ := rfl

/-- **A vertex of `L` has as many darts as its degree.** -/
theorem card_gadgetHost_inl (a : Fin P.val.leftVertices) :
    (Finset.univ.filter fun x => gadgetHost P x = Sum.inl a).card = P.val.leftDegree a := by
  unfold SymPlGH.TwoSorted.GraphCode.leftDegree
  refine Finset.card_bij' (fun x _ => x.1) (fun e _ => (e, false)) (fun x hx => ?_) (fun e he => ?_)
    (fun x hx => ?_) (fun e _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases x with ⟨e, _ | _⟩
    · rw [gadgetHost_false] at hx
      exact congrArg Fin.val (Sum.inl.inj hx)
    · rw [gadgetHost_true] at hx
      exact absurd hx (by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [gadgetHost_false]
    exact congrArg Sum.inl (Fin.ext he)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases x with ⟨e, _ | _⟩
    · rfl
    · rw [gadgetHost_true] at hx
      exact absurd hx (by simp)

/-- **A vertex of `R` has as many darts as its degree.** -/
theorem card_gadgetHost_inr (b : Fin P.val.rightVertices) :
    (Finset.univ.filter fun x => gadgetHost P x = Sum.inr b).card = P.val.rightDegree b := by
  unfold SymPlGH.TwoSorted.GraphCode.rightDegree
  refine Finset.card_bij' (fun x _ => x.1) (fun e _ => (e, true)) (fun x hx => ?_) (fun e he => ?_)
    (fun x hx => ?_) (fun e _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases x with ⟨e, _ | _⟩
    · rw [gadgetHost_false] at hx
      exact absurd hx (by simp)
    · rw [gadgetHost_true] at hx
      exact congrArg Fin.val (Sum.inr.inj hx)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [gadgetHost_true]
    exact congrArg Sum.inr (Fin.ext he)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases x with ⟨e, _ | _⟩
    · rw [gadgetHost_false] at hx
      exact absurd hx (by simp)
    · rfl

end Gadget

/-- The number of darts listed at a vertex is the number of darts hosted there. -/
theorem SeedData.length_vlist {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : SeedData V A) (v : V) : (D.vlist v).length = (Finset.univ.filter fun y => D.host y = v).card := by
  rw [SeedData.vlist, length_orbitList]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.sameCycle_inv, D.sameCycle, D.host_root]
  exact eq_comm

section Main

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {period : ℕ}

/-- In a connected gadget every two vertices are joined by a path. -/
theorem gadget_all (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (hconn : CyclicBoundaryGadget.Connected R period G) :
    ∀ u v : ShoreVertices G.graph.val, Relation.EqvGen (GadgetStep G.graph) u v := by
  obtain ⟨hreach, hpp⟩ := hconn
  have h0 : ∀ u, Relation.EqvGen (GadgetStep G.graph) u (G.ports 0) := by
    intro u
    obtain ⟨t, ⟨i, rfl⟩, hu⟩ := hreach u
    fin_cases i
    · exact hu
    · exact Relation.EqvGen.trans _ _ _ hu (Relation.EqvGen.symm _ _ hpp)
  intro u v
  exact Relation.EqvGen.trans _ _ _ (h0 u) (Relation.EqvGen.symm _ _ (h0 v))

/-- In a gadget with positive degrees every vertex has a dart. -/
theorem gadget_dart (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (hL : ∀ v, Even (G.graph.val.leftDegree v) ∧ 0 < G.graph.val.leftDegree v)
    (hR : ∀ v, Even (G.graph.val.rightDegree v) ∧ 0 < G.graph.val.rightDegree v) :
    ∀ v : ShoreVertices G.graph.val, ∃ x, gadgetHost G.graph x = v := by
  rintro (a | b)
  · have h := (hL a).2
    rw [← card_gadgetHost_inl] at h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · have h := (hR b).2
    rw [← card_gadgetHost_inr] at h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- The two ends of the edge of every dart of the seed map of a gadget. -/
theorem lEnd_gadget (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (D : SeedData (ShoreVertices G.graph.val) (Fin G.graph.val.edges.length × Bool))
    (hhost : D.host = gadgetHost G.graph) (hshore : D.shore = Sum.isRight) (hpair : D.pair = gadgetFlip G.graph)
    (d : D.seedMap.D) : D.seedMap.lEnd d = gadgetL G (D.sdart d).1 ∧ D.seedMap.rEnd d = gadgetR G (D.sdart d).1 := by
  have h1 : d.1 = gadgetHost G.graph (D.sdart d) := by rw [← hhost, D.host_sdart]
  have h2 : (D.seedMap.right d).1 = gadgetHost G.graph (gadgetFlip G.graph (D.sdart d)) := by
    rw [← hpair, ← D.sdart_seedRight, ← hhost, D.host_sdart]
  unfold SeedMap.lEnd SeedMap.rEnd
  rw [SeedData.shore_seedMap, hshore, h1, h2]
  generalize D.sdart d = z
  rcases z with ⟨e, _ | _⟩ <;> exact ⟨rfl, rfl⟩

/-- **The seed maps of the gadgets** (for Theorem 42.1): every connected gadget with even positive degrees and
two left ports has a seed map with its laws, its half-degrees, shores and ports, the selector data of its states, and
the colour sum of the gadget. -/
theorem seedMapsAt : SeedMapsAt := by
  intro n Pr R period G hconn hL hR
  have hall := gadget_all G hconn
  have hdart := gadget_dart G hL hR
  obtain ⟨hcyc, hplane, x₀, y₀, hx₀, hy₀, hface⟩ := exists_gadgetRot G.graph G.ports G.ordered hall hdart
  have hinv : Function.Involutive (gadgetFlip G.graph) := fun x => by
    rw [gadgetFlip_apply, gadgetFlip_apply, Bool.not_not]
  have hfree : ∀ x, gadgetFlip G.graph x ≠ x := fun x h => by
    have := congrArg Prod.snd h
    rw [gadgetFlip_apply] at this
    exact Bool.not_ne_self _ this
  have hfib : ∀ v, Even (Finset.univ.filter fun y => gadgetHost G.graph y = v).card := by
    rintro (a | b)
    · rw [card_gadgetHost_inl]
      exact (hL a).1
    · rw [card_gadgetHost_inr]
      exact (hR b).1
  have heven : ∀ x, Even (Finset.univ.filter ((gadgetRot G.graph G.ports).SameCycle x)).card := fun x => by
    have hs : (Finset.univ.filter ((gadgetRot G.graph G.ports).SameCycle x)) =
        Finset.univ.filter fun y => gadgetHost G.graph y = gadgetHost G.graph x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcyc x y]
      exact eq_comm
    rw [hs]
    exact hfib _
  obtain ⟨col, hcf, hcp, hc₀⟩ :=
    exists_faceColouring_white (gadgetRot G.graph G.ports) (gadgetFlip G.graph) hinv hfree hplane heven x₀
  have hshoreSide : ∀ i : Fin 2, Sum.isRight (G.ports i) = false := fun i => by
    have h := G.typed i
    rcases hp : G.ports i with a | b
    · rfl
    · rw [hp] at h
      exact absurd h (by simp [shoreSide])
  let D : SeedData (ShoreVertices G.graph.val) (Fin G.graph.val.edges.length × Bool) :=
    { rot := gadgetRot G.graph G.ports
      pair := gadgetFlip G.graph
      host := gadgetHost G.graph
      col := col
      shore := Sum.isRight
      port₁ := G.ports 0
      port₂ := G.ports 1
      x₀ := x₀
      y₀ := y₀
      sameCycle := hcyc
      pair_invol := hinv
      pair_free := hfree
      shore_pair := fun x => by rcases x with ⟨e, _ | _⟩ <;> rfl
      col_face := hcf
      col_pair := hcp
      dart := hdart
      host_x₀ := hx₀
      host_y₀ := hy₀
      face₀ := hface
      col₀ := hc₀
      ports_ne := G.ports.injective.ne (by decide)
      port₁_L := hshoreSide 0
      port₂_L := hshoreSide 1 }
  have hconn' : ∀ x y, (⟨D.rot, D.pair⟩ : PermutationSystem _).Connected x y := fun x y => by
    refine connected_of_hosts (⟨D.rot, D.pair⟩ : PermutationSystem _) (gadgetHost G.graph)
      (fun x y h => (hcyc x y).mpr h) hdart ((hall _ _).mono ?_) x y rfl rfl
    rintro u v ⟨e, rfl, rfl⟩
    exact ⟨(e, false), rfl, rfl⟩
  refine ⟨D.seedMap, D.good, fun v => ?_, fun v => ?_, fun v => rfl, rfl, rfl,
    fun Kt EK vcp => D.selData hplane hconn' EK vcp, ?_⟩
  · change 2 * D.half (Sum.inl v) = _
    rw [D.two_mul_half, D.length_vlist]
    exact card_gadgetHost_inl G.graph v
  · change 2 * D.half (Sum.inr v) = _
    rw [D.two_mul_half, D.length_vlist]
    exact card_gadgetHost_inr G.graph v
  · intro q Bq Fv a b
    unfold SeedMap.mapSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [SeedMap.prod_blacks _ D.good]
    congr 1
    let blackDart : Fin G.graph.val.edges.length → Fin G.graph.val.edges.length × Bool :=
      fun e => if col (e, false) = true then (e, false) else (e, true)
    have hblack : ∀ e, col (blackDart e) = true := fun e => by
      simp only [blackDart]
      split_ifs with h
      · exact h
      · have := hcp (e, false)
        rw [gadgetFlip_apply] at this
        simp only [Bool.not_false] at this
        rw [this]
        simpa using h
    have hbfst : ∀ e, (blackDart e).1 = e := fun e => by
      simp only [blackDart]
      split_ifs <;> rfl
    refine Finset.prod_bij' (fun d _ => (D.sdart d).1) (fun e _ => D.sdart.symm (blackDart e))
      (fun d _ => Finset.mem_univ _) (fun e _ => ?_) (fun d hd => ?_) (fun e _ => ?_) (fun d _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change D.col (D.sdart (D.sdart.symm (blackDart e))) = true
      rw [Equiv.apply_symm_apply]
      exact hblack e
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      change D.col (D.sdart d) = true at hd
      apply D.sdart.injective
      rw [Equiv.apply_symm_apply]
      generalize hz : D.sdart d = z at hd
      rcases z with ⟨e, _ | _⟩
      · simp only [blackDart]
        rw [ite_eq_left hd]
      · simp only [blackDart]
        have hf : col (e, false) = false := by
          have := hcp (e, true)
          rw [gadgetFlip_apply] at this
          change col (e, false) = !col (e, true) at this
          have hd' : col (e, true) = true := hd
          rw [this, hd']
          rfl
        rw [ite_eq_right (by rw [hf]; decide)]
    · rw [Equiv.apply_symm_apply]
      exact hbfst e
    · obtain ⟨h₁, h₂⟩ := lEnd_gadget G D rfl rfl rfl d
      rw [h₁, h₂]

end Main

end SymPlGH.Decision.Even.Open
