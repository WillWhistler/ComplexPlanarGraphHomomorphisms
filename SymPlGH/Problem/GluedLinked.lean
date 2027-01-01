module

public import SymPlGH.Problem.GluedGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# Linkage of the glued gadget on a core with bare ports

A gadget is linked on a set of marked ports when its interior vertices and the
marked ports lie in one component (`LinkedOn`); the operations of the gadget
language move the marks (`rot_linkedOn`, `bare_linkedOn`, `sum0_linkedOn`, and
`adj_linkedOn_join` when an edge meets a marked port). A four-port core with
bare ports at `k_b`, `k_c` (`liftCore`) is linked on `k₀ k₁ k₂ k₃`, and the
glued gadget of such a core is linked (`gluedGadget_linked_of_linkedOn`,
`gluedGadget_liftCore_linked`).
-/

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 510000
set_option maxRecDepth 4000

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher
open scoped BigOperators

variable {b : ℕ}
variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

section LinkedOn

open SymPlGH.HolantNetwork

/-- The vertices that a port set marks: the interior vertices and the marked ports. -/
def marked {n : ℕ} {V : Type} (P : Fin n → Bool) : Fin n ⊕ V → Bool := Sum.elim P fun _ => true

/-- **Linked on marked ports**: the interior vertices and the marked ports lie in one
component. -/
def LinkedOn {n : ℕ} (g : Gadget b n) (P : Fin n → Bool) : Prop :=
  ∀ x y : Fin n ⊕ g.V, marked P x = true → marked P y = true → Conn g.graph x y

/-- Linkage on a predicate respects equality of predicates. -/
theorem LinkedOn.congr {n : ℕ} {g : Gadget b n} {P : Fin n → Bool} (h : LinkedOn g P) {P' : Fin n → Bool}
    (e : P = P') : LinkedOn g P' := e ▸ h

/-- A linked gadget is linked on every port set. -/
theorem linkedOn_of_linked {n : ℕ} (g : Gadget b (n + 1)) (h : Linked g) (P : Fin (n + 1) → Bool) :
    LinkedOn g P := fun x y _ _ => (h x).trans' (h y).symm'

/-- A gadget linked on all ports is linked. -/
theorem linked_of_linkedOn {n : ℕ} (g : Gadget b (n + 1)) (h : LinkedOn g fun _ => true) : Linked g :=
  fun x => h x (.inl 0) (by cases x <;> rfl) rfl

/-- Rotation keeps a gadget linked on the rotated port set. -/
theorem rot_linkedOn {n : ℕ} (g : Gadget b (n + 2)) {P : Fin (n + 2) → Bool} (h : LinkedOn g P)
    {P' : Fin (n + 2) → Bool} (hP : ∀ j, P' (finRotate (n + 2) j) = P j) : LinkedOn (rot g) P' := by
  let vtx : Fin (n + 2) ⊕ g.V ≃ Fin (n + 2) ⊕ g.V := (finRotate (n + 2)).sumCongr (Equiv.refl _)
  have mk : ∀ z, marked P' (vtx z) = marked P z := by
    rintro (j | v)
    · exact hP j
    · rfl
  intro x y hx hy
  obtain ⟨z, rfl⟩ := vtx.surjective x
  obtain ⟨z', rfl⟩ := vtx.surjective y
  exact Conn.reindex vtx (Equiv.refl _) (h z z' ((mk z).symm.trans hx) ((mk z').symm.trans hy))

/-- Adding a bare port keeps a gadget linked on the old ports. -/
theorem bare_linkedOn {n : ℕ} (g : Gadget b (n + 1)) {P : Fin (n + 1) → Bool} (h : LinkedOn g P) :
    LinkedOn (bare g) (Fin.cons false P) := by
  have im : ∀ y y' : Fin (n + 1) ⊕ g.V, marked P y = true → marked P y' = true →
      Conn (bare g).graph (Sum.map Fin.succ id y) (Sum.map Fin.succ id y') := fun y y' hy hy' =>
    Conn.map (H := (bare g).graph) (Sum.map Fin.succ id) (fun e => ⟨e, rfl, rfl⟩) (h y y' hy hy')
  have pre : ∀ x : Fin (n + 2) ⊕ g.V, marked (Fin.cons false P) x = true →
      ∃ y, marked P y = true ∧ Sum.map Fin.succ id y = x := by
    rintro (i | v) hx
    · refine Fin.cases (fun h0 => ?_) (fun j hj => ⟨.inl j, hj, rfl⟩) i hx
      exact absurd h0 (by simp [marked])
    · exact ⟨.inr v, rfl, rfl⟩
  intro x y hx hy
  obtain ⟨z, hz, rfl⟩ := pre x hx
  obtain ⟨z', hz', rfl⟩ := pre y hy
  exact im z z' hz hz'

/-- Summing out a linked port keeps the gadget linked on the remaining ports. -/
theorem sum0_linkedOn {n : ℕ} (g : Gadget b (n + 2)) {P : Fin (n + 2) → Bool} (h : LinkedOn g P)
    (h0 : P 0 = true) : LinkedOn (sum0 g) (P ∘ Fin.succ) := by
  have mk : ∀ z : Fin (n + 2) ⊕ g.V, marked (P ∘ Fin.succ) (hideFirstPortIndex z) = marked P z := by
    rintro (j | v)
    · refine Fin.cases ?_ (fun j => rfl) j
      show true = P 0
      exact h0.symm
    · rfl
  intro x y hx hy
  obtain ⟨z, rfl⟩ := hideFirstPortIndex.surjective x
  obtain ⟨z', rfl⟩ := hideFirstPortIndex.surjective y
  exact Conn.reindex hideFirstPortIndex (Equiv.refl _) (h z z' ((mk z).symm.trans hx) ((mk z').symm.trans hy))

/-- Adding an edge from a linked source port links the new port set. -/
theorem adj_linkedOn_join {n : ℕ} (g : Gadget b n) (i : Fin (n - 1)) (k : Fin b) {P : Fin n → Bool}
    (h : LinkedOn g P) (hs : P (pathSource i) = true) {P' : Fin n → Bool}
    (hP : ∀ j, P' j = (P j || decide (j = pathSource i) || decide (j = pathTarget i))) :
    LinkedOn (adj g i k) P' := by
  have base : ∀ x y, marked P x = true → marked P y = true → Conn (adj g i k).graph x y :=
    fun x y hx hy => conn_withEdge _ _ (h x y hx hy)
  have new : Conn (adj g i k).graph (.inl (pathSource i)) (.inl (pathTarget i)) :=
    Conn.edge (adj g i k).graph (.inr ())
  have toS : ∀ x, marked P' x = true → Conn (adj g i k).graph x (.inl (pathSource i)) := by
    rintro (j | v) hx
    · simp only [marked, Sum.elim_inl, hP, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (hj | rfl) | rfl
      · exact base _ _ hj hs
      · exact Relation.EqvGen.refl _
      · exact new.symm'
    · exact base _ _ rfl hs
  intro x y hx hy
  exact (toS x hx).trans' (toS y hy).symm'

/-- Adding an edge to a linked target port links the new port set. -/
theorem adj_linkedOn_join' {n : ℕ} (g : Gadget b n) (i : Fin (n - 1)) (k : Fin b) {P : Fin n → Bool}
    (h : LinkedOn g P) (ht : P (pathTarget i) = true) {P' : Fin n → Bool}
    (hP : ∀ j, P' j = (P j || decide (j = pathSource i) || decide (j = pathTarget i))) :
    LinkedOn (adj g i k) P' := by
  have base : ∀ x y, marked P x = true → marked P y = true → Conn (adj g i k).graph x y :=
    fun x y hx hy => conn_withEdge _ _ (h x y hx hy)
  have new : Conn (adj g i k).graph (.inl (pathSource i)) (.inl (pathTarget i)) :=
    Conn.edge (adj g i k).graph (.inr ())
  have toT : ∀ x, marked P' x = true → Conn (adj g i k).graph x (.inl (pathTarget i)) := by
    rintro (j | v) hx
    · simp only [marked, Sum.elim_inl, hP, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (hj | rfl) | rfl
      · exact base _ _ hj ht
      · exact new
      · exact Relation.EqvGen.refl _
    · exact base _ _ rfl ht
  intro x y hx hy
  exact (toT x hx).trans' (toT y hy).symm'

/-- **A four-port core with bare ports at the positions `1` and `4`**: the ports
`k₀ k_b k₁ k₂ k_c k₃` with `k_b`, `k_c` bare. -/
def liftCore (q : Gadget b 4) : Gadget b 6 := rot (bare (rot (rot (bare (rot q)))))

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Closes the evaluation goals of a chain of marked port sets. -/
local macro "link_tac" : tactic => `(tactic| first | (simp [pathSource, pathTarget,
  finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue, Fin.cons_zero, Fin.cons_succ]; done) | rfl)

/-- The lifted core at `x` has the value of `q` at `![x 0, x 2, x 3, x 5]`. -/
theorem liftCore_value (q : Gadget b 4) (x : Fin 6 → C) :
    (liftCore q).value M x = q.value M ![x 0, x 2, x 3, x 5] := by
  simp only [liftCore, rot_value, bare_value]
  congr 1
  funext i
  fin_cases i <;> first | rfl | simp [finRotate_apply]

/-- The lifted core is linked. -/
theorem liftCore_linkedOn (q : Gadget b 4) (h : Linked q) :
    LinkedOn (liftCore q) ![true, false, true, true, false, true] := by
  unfold liftCore
  have h0 := rot_linkedOn _ (linkedOn_of_linked q h fun _ => true) (P' := ![true, true, true, true])
    (by intro j; fin_cases j <;> link_tac)
  have h1 := (bare_linkedOn _ h0).congr (P' := ![false, true, true, true, true])
    (by funext p; fin_cases p <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := (bare_linkedOn _ h3).congr (P' := ![false, true, true, false, true, true])
    (by funext p; fin_cases p <;> link_tac)
  exact rot_linkedOn _ h4 (by intro j; fin_cases j <;> link_tac)

/-- The first square stage is linked on its prescribed ports. -/
theorem gluedS0_linkedOn (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, false, true, true, false, true]) :
    LinkedOn (gluedS0 g hp hpT hmT hmc lx lxT le leT) ![true, true, false, true, true, false, true, true] := by
  unfold gluedS0
  have h0 := rot_linkedOn _ h (P' := ![true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h4 := (bare_linkedOn _ h3).congr (P' := ![false, true, true, false, true, true, false]) (by funext p; fin_cases p <;> link_tac)
  have h5 := adj_linkedOn_join' _ ⟨0, by omega⟩ leT h4 (by link_tac) (P' := ![true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h6 := rot_linkedOn _ h5 (P' := ![false, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h7 := rot_linkedOn _ h6 (P' := ![true, false, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h8 := rot_linkedOn _ h7 (P' := ![true, true, false, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h9 := rot_linkedOn _ h8 (P' := ![false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h10 := rot_linkedOn _ h9 (P' := ![true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h11 := rot_linkedOn _ h10 (P' := ![true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h12 := (sum0_linkedOn _ h11 (by link_tac)).congr (P' := ![true, false, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h13 := (bare_linkedOn _ h12).congr (P' := ![false, true, false, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, false, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h15 := adj_linkedOn_join _ ⟨0, by omega⟩ hpT h14 (by link_tac) (P' := ![true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h16 := (bare_linkedOn _ h15).congr (P' := ![false, true, true, true, false, true, true, false]) (by funext p; fin_cases p <;> link_tac)
  have h17 := adj_linkedOn_join' _ ⟨0, by omega⟩ hmc h16 (by link_tac) (P' := ![true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h18 := rot_linkedOn _ h17 (P' := ![false, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h19 := rot_linkedOn _ h18 (P' := ![true, false, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h20 := rot_linkedOn _ h19 (P' := ![true, true, false, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h21 := rot_linkedOn _ h20 (P' := ![false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h22 := rot_linkedOn _ h21 (P' := ![true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h23 := rot_linkedOn _ h22 (P' := ![true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h24 := rot_linkedOn _ h23 (P' := ![true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h25 := (bare_linkedOn _ h24).congr (P' := ![false, true, true, true, false, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h26 := rot_linkedOn _ h25 (P' := ![true, false, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h27 := adj_linkedOn_join _ ⟨0, by omega⟩ hp h26 (by link_tac) (P' := ![true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h28 := rot_linkedOn _ h27 (P' := ![false, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h29 := rot_linkedOn _ h28 (P' := ![true, false, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h30 := rot_linkedOn _ h29 (P' := ![true, true, false, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h31 := rot_linkedOn _ h30 (P' := ![false, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h32 := rot_linkedOn _ h31 (P' := ![true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h33 := rot_linkedOn _ h32 (P' := ![true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h34 := rot_linkedOn _ h33 (P' := ![true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h35 := (sum0_linkedOn _ h34 (by link_tac)).congr (P' := ![true, true, false, true, true, false, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h36 := rot_linkedOn _ h35 (P' := ![true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h37 := adj_linkedOn_join _ ⟨0, by omega⟩ hmT h36 (by link_tac) (P' := ![true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h38 := (bare_linkedOn _ h37).congr (P' := ![false, true, true, true, false, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h39 := adj_linkedOn_join' _ ⟨0, by omega⟩ le h38 (by link_tac) (P' := ![true, true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h40 := rot_linkedOn _ h39 (P' := ![true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h41 := rot_linkedOn _ h40 (P' := ![false, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h42 := rot_linkedOn _ h41 (P' := ![true, false, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h43 := rot_linkedOn _ h42 (P' := ![true, true, false, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h44 := rot_linkedOn _ h43 (P' := ![false, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h45 := rot_linkedOn _ h44 (P' := ![true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h46 := rot_linkedOn _ h45 (P' := ![true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h47 := rot_linkedOn _ h46 (P' := ![true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h48 := (sum0_linkedOn _ h47 (by link_tac)).congr (P' := ![true, true, false, true, true, false, true, true]) (by funext p; fin_cases p <;> link_tac)
  exact h48

/-- The second square stage is linked on its prescribed ports. -/
theorem gluedS1_linkedOn (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, true, false, true, true, false, true, true]) :
    LinkedOn (gluedS1 g hp hpT hmT hmc lx lxT le leT) ![true, false, true, true, false, true, true, true, true, true] := by
  unfold gluedS1
  have h0 := rot_linkedOn _ h (P' := ![true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![false, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, false, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := rot_linkedOn _ h3 (P' := ![true, true, false, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h5 := rot_linkedOn _ h4 (P' := ![false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h6 := rot_linkedOn _ h5 (P' := ![true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h7 := (bare_linkedOn _ h6).congr (P' := ![false, true, false, true, true, false, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h8 := adj_linkedOn_join' _ ⟨0, by omega⟩ leT h7 (by link_tac) (P' := ![true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h9 := rot_linkedOn _ h8 (P' := ![true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h10 := rot_linkedOn _ h9 (P' := ![true, true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h11 := rot_linkedOn _ h10 (P' := ![true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h12 := rot_linkedOn _ h11 (P' := ![false, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h13 := rot_linkedOn _ h12 (P' := ![true, false, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, true, false, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h15 := rot_linkedOn _ h14 (P' := ![false, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h16 := rot_linkedOn _ h15 (P' := ![true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h17 := (sum0_linkedOn _ h16 (by link_tac)).congr (P' := ![false, true, true, false, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h18 := (bare_linkedOn _ h17).congr (P' := ![false, false, true, true, false, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h19 := rot_linkedOn _ h18 (P' := ![true, false, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h20 := adj_linkedOn_join _ ⟨0, by omega⟩ hpT h19 (by link_tac) (P' := ![true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h21 := (bare_linkedOn _ h20).congr (P' := ![false, true, true, false, true, true, false, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h22 := adj_linkedOn_join' _ ⟨0, by omega⟩ hmc h21 (by link_tac) (P' := ![true, true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h23 := rot_linkedOn _ h22 (P' := ![true, true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h24 := rot_linkedOn _ h23 (P' := ![true, true, true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h25 := rot_linkedOn _ h24 (P' := ![true, true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h26 := rot_linkedOn _ h25 (P' := ![false, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h27 := rot_linkedOn _ h26 (P' := ![true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h28 := rot_linkedOn _ h27 (P' := ![true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h29 := rot_linkedOn _ h28 (P' := ![false, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h30 := rot_linkedOn _ h29 (P' := ![true, false, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h31 := rot_linkedOn _ h30 (P' := ![true, true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h32 := (bare_linkedOn _ h31).congr (P' := ![false, true, true, false, true, true, false, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h33 := rot_linkedOn _ h32 (P' := ![true, false, true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h34 := adj_linkedOn_join _ ⟨0, by omega⟩ hp h33 (by link_tac) (P' := ![true, true, true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h35 := rot_linkedOn _ h34 (P' := ![true, true, true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h36 := rot_linkedOn _ h35 (P' := ![true, true, true, true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h37 := rot_linkedOn _ h36 (P' := ![true, true, true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h38 := rot_linkedOn _ h37 (P' := ![false, true, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h39 := rot_linkedOn _ h38 (P' := ![true, false, true, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h40 := rot_linkedOn _ h39 (P' := ![true, true, false, true, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h41 := rot_linkedOn _ h40 (P' := ![false, true, true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h42 := rot_linkedOn _ h41 (P' := ![true, false, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h43 := rot_linkedOn _ h42 (P' := ![true, true, false, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h44 := (sum0_linkedOn _ h43 (by link_tac)).congr (P' := ![true, false, true, true, false, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h45 := rot_linkedOn _ h44 (P' := ![true, true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h46 := adj_linkedOn_join _ ⟨0, by omega⟩ hmT h45 (by link_tac) (P' := ![true, true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h47 := (bare_linkedOn _ h46).congr (P' := ![false, true, true, false, true, true, false, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h48 := adj_linkedOn_join' _ ⟨0, by omega⟩ le h47 (by link_tac) (P' := ![true, true, true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h49 := rot_linkedOn _ h48 (P' := ![true, true, true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h50 := rot_linkedOn _ h49 (P' := ![true, true, true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h51 := rot_linkedOn _ h50 (P' := ![true, true, true, true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h52 := rot_linkedOn _ h51 (P' := ![true, true, true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h53 := rot_linkedOn _ h52 (P' := ![false, true, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h54 := rot_linkedOn _ h53 (P' := ![true, false, true, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h55 := rot_linkedOn _ h54 (P' := ![true, true, false, true, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h56 := rot_linkedOn _ h55 (P' := ![false, true, true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h57 := rot_linkedOn _ h56 (P' := ![true, false, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h58 := rot_linkedOn _ h57 (P' := ![true, true, false, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h59 := (sum0_linkedOn _ h58 (by link_tac)).congr (P' := ![true, false, true, true, false, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  exact h59

/-- The third square stage is linked on its prescribed ports. -/
theorem gluedS2_linkedOn (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, false, true, true, false, true, true, true, true, true]) :
    LinkedOn (gluedS2 g hp hpT hmT hmc lx lxT le leT) ![true, true, false, true, true, true, true, true, true, false, true, true] := by
  unfold gluedS2
  have h0 := rot_linkedOn _ h (P' := ![true, true, false, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![true, true, true, false, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![true, true, true, true, false, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, true, true, true, true, false, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := rot_linkedOn _ h3 (P' := ![true, true, true, true, true, true, false, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h5 := rot_linkedOn _ h4 (P' := ![false, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h6 := rot_linkedOn _ h5 (P' := ![true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h7 := rot_linkedOn _ h6 (P' := ![true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h8 := (bare_linkedOn _ h7).congr (P' := ![false, true, true, false, true, true, true, true, true, true, false]) (by funext p; fin_cases p <;> link_tac)
  have h9 := adj_linkedOn_join' _ ⟨0, by omega⟩ leT h8 (by link_tac) (P' := ![true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h10 := rot_linkedOn _ h9 (P' := ![false, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h11 := rot_linkedOn _ h10 (P' := ![true, false, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h12 := rot_linkedOn _ h11 (P' := ![true, true, false, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h13 := rot_linkedOn _ h12 (P' := ![true, true, true, false, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, true, true, true, false, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h15 := rot_linkedOn _ h14 (P' := ![true, true, true, true, true, false, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h16 := rot_linkedOn _ h15 (P' := ![true, true, true, true, true, true, false, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h17 := rot_linkedOn _ h16 (P' := ![false, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h18 := rot_linkedOn _ h17 (P' := ![true, false, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h19 := rot_linkedOn _ h18 (P' := ![true, true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h20 := (sum0_linkedOn _ h19 (by link_tac)).congr (P' := ![true, false, true, true, true, true, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h21 := (bare_linkedOn _ h20).congr (P' := ![false, true, false, true, true, true, true, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h22 := rot_linkedOn _ h21 (P' := ![true, false, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h23 := adj_linkedOn_join _ ⟨0, by omega⟩ hpT h22 (by link_tac) (P' := ![true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h24 := (bare_linkedOn _ h23).congr (P' := ![false, true, true, true, false, true, true, true, true, true, true, false]) (by funext p; fin_cases p <;> link_tac)
  have h25 := adj_linkedOn_join' _ ⟨0, by omega⟩ hmc h24 (by link_tac) (P' := ![true, true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h26 := rot_linkedOn _ h25 (P' := ![false, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h27 := rot_linkedOn _ h26 (P' := ![true, false, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h28 := rot_linkedOn _ h27 (P' := ![true, true, false, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h29 := rot_linkedOn _ h28 (P' := ![true, true, true, false, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h30 := rot_linkedOn _ h29 (P' := ![true, true, true, true, false, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h31 := rot_linkedOn _ h30 (P' := ![true, true, true, true, true, false, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h32 := rot_linkedOn _ h31 (P' := ![true, true, true, true, true, true, false, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h33 := rot_linkedOn _ h32 (P' := ![false, true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h34 := rot_linkedOn _ h33 (P' := ![true, false, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h35 := rot_linkedOn _ h34 (P' := ![true, true, false, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h36 := rot_linkedOn _ h35 (P' := ![true, true, true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h37 := (bare_linkedOn _ h36).congr (P' := ![false, true, true, true, false, true, true, true, true, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h38 := rot_linkedOn _ h37 (P' := ![true, false, true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h39 := adj_linkedOn_join _ ⟨0, by omega⟩ hp h38 (by link_tac) (P' := ![true, true, true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h40 := rot_linkedOn _ h39 (P' := ![false, true, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h41 := rot_linkedOn _ h40 (P' := ![true, false, true, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h42 := rot_linkedOn _ h41 (P' := ![true, true, false, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h43 := rot_linkedOn _ h42 (P' := ![true, true, true, false, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h44 := rot_linkedOn _ h43 (P' := ![true, true, true, true, false, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h45 := rot_linkedOn _ h44 (P' := ![true, true, true, true, true, false, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h46 := rot_linkedOn _ h45 (P' := ![true, true, true, true, true, true, false, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h47 := rot_linkedOn _ h46 (P' := ![false, true, true, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h48 := rot_linkedOn _ h47 (P' := ![true, false, true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h49 := rot_linkedOn _ h48 (P' := ![true, true, false, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h50 := rot_linkedOn _ h49 (P' := ![true, true, true, false, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h51 := (sum0_linkedOn _ h50 (by link_tac)).congr (P' := ![true, true, false, true, true, true, true, true, true, false, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h52 := rot_linkedOn _ h51 (P' := ![true, true, true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h53 := adj_linkedOn_join _ ⟨0, by omega⟩ hmT h52 (by link_tac) (P' := ![true, true, true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h54 := (bare_linkedOn _ h53).congr (P' := ![false, true, true, true, false, true, true, true, true, true, true, false, true]) (by funext p; fin_cases p <;> link_tac)
  have h55 := adj_linkedOn_join' _ ⟨0, by omega⟩ le h54 (by link_tac) (P' := ![true, true, true, true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h56 := rot_linkedOn _ h55 (P' := ![true, true, true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h57 := rot_linkedOn _ h56 (P' := ![false, true, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h58 := rot_linkedOn _ h57 (P' := ![true, false, true, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h59 := rot_linkedOn _ h58 (P' := ![true, true, false, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h60 := rot_linkedOn _ h59 (P' := ![true, true, true, false, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h61 := rot_linkedOn _ h60 (P' := ![true, true, true, true, false, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h62 := rot_linkedOn _ h61 (P' := ![true, true, true, true, true, false, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h63 := rot_linkedOn _ h62 (P' := ![true, true, true, true, true, true, false, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h64 := rot_linkedOn _ h63 (P' := ![false, true, true, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h65 := rot_linkedOn _ h64 (P' := ![true, false, true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h66 := rot_linkedOn _ h65 (P' := ![true, true, false, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h67 := rot_linkedOn _ h66 (P' := ![true, true, true, false, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h68 := (sum0_linkedOn _ h67 (by link_tac)).congr (P' := ![true, true, false, true, true, true, true, true, true, false, true, true]) (by funext p; fin_cases p <;> link_tac)
  exact h68

/-- The first base stage is linked on its prescribed ports. -/
theorem gluedB0_linkedOn (g : Gadget b 12) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, true, false, true, true, true, true, true, true, false, true, true]) :
    LinkedOn (gluedB0 g hp hpT hmT hmc lx lxT le leT) ![true, true, true, true, true, false, true, true, true, true, true] := by
  unfold gluedB0
  have h0 := rot_linkedOn _ h (P' := ![true, true, true, false, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![true, true, true, true, false, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![false, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, false, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := rot_linkedOn _ h3 (P' := ![true, true, false, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h5 := rot_linkedOn _ h4 (P' := ![true, true, true, false, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h6 := rot_linkedOn _ h5 (P' := ![true, true, true, true, false, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h7 := rot_linkedOn _ h6 (P' := ![true, true, true, true, true, false, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h8 := rot_linkedOn _ h7 (P' := ![true, true, true, true, true, true, false, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h9 := rot_linkedOn _ h8 (P' := ![false, true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h10 := adj_linkedOn_join' _ ⟨0, by omega⟩ lx h9 (by link_tac) (P' := ![true, true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h11 := rot_linkedOn _ h10 (P' := ![true, true, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h12 := rot_linkedOn _ h11 (P' := ![true, true, true, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h13 := rot_linkedOn _ h12 (P' := ![true, true, true, true, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, true, true, true, true, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h15 := rot_linkedOn _ h14 (P' := ![false, true, true, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h16 := rot_linkedOn _ h15 (P' := ![true, false, true, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h17 := rot_linkedOn _ h16 (P' := ![true, true, false, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h18 := rot_linkedOn _ h17 (P' := ![true, true, true, false, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h19 := rot_linkedOn _ h18 (P' := ![true, true, true, true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h20 := rot_linkedOn _ h19 (P' := ![true, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h21 := rot_linkedOn _ h20 (P' := ![true, true, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h22 := (sum0_linkedOn _ h21 (by link_tac)).congr (P' := ![true, true, true, true, true, false, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  exact h22

/-- The second base stage is linked on its prescribed ports. -/
theorem gluedB1_linkedOn (g : Gadget b 11) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, true, true, true, true, false, true, true, true, true, true]) :
    LinkedOn (gluedB1 g hp hpT hmT hmc lx lxT le leT) ![true, true, false, true, true, true, true, true, true, true] := by
  unfold gluedB1
  have h0 := rot_linkedOn _ h (P' := ![true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![true, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![true, true, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, true, true, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := rot_linkedOn _ h3 (P' := ![true, true, true, true, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h5 := rot_linkedOn _ h4 (P' := ![false, true, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h6 := rot_linkedOn _ h5 (P' := ![true, false, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h7 := rot_linkedOn _ h6 (P' := ![true, true, false, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h8 := rot_linkedOn _ h7 (P' := ![true, true, true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h9 := (bare_linkedOn _ h8).congr (P' := ![false, true, true, true, false, true, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h10 := adj_linkedOn_join' _ ⟨0, by omega⟩ lx h9 (by link_tac) (P' := ![true, true, true, true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h11 := rot_linkedOn _ h10 (P' := ![true, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h12 := adj_linkedOn_join _ ⟨0, by omega⟩ lxT h11 (by link_tac) (P' := ![true, true, true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h13 := (sum0_linkedOn _ h12 (by link_tac)).congr (P' := ![true, true, true, true, false, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h15 := rot_linkedOn _ h14 (P' := ![true, true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h16 := rot_linkedOn _ h15 (P' := ![true, true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h17 := rot_linkedOn _ h16 (P' := ![true, true, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h18 := rot_linkedOn _ h17 (P' := ![true, true, true, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h19 := rot_linkedOn _ h18 (P' := ![true, true, true, true, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h20 := rot_linkedOn _ h19 (P' := ![false, true, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h21 := rot_linkedOn _ h20 (P' := ![true, false, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h22 := rot_linkedOn _ h21 (P' := ![true, true, false, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h23 := rot_linkedOn _ h22 (P' := ![true, true, true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h24 := (sum0_linkedOn _ h23 (by link_tac)).congr (P' := ![true, true, false, true, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  exact h24

/-- The third base stage is linked on all its ports. -/
theorem gluedB2_linkedOn (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, true, false, true, true, true, true, true, true, true]) :
    LinkedOn (gluedB2 g hp hpT hmT hmc lx lxT le leT) ![true, true, true, true, true, true, true, true] := by
  unfold gluedB2
  have h0 := rot_linkedOn _ h (P' := ![true, true, true, false, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![true, true, true, true, false, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![true, true, true, true, true, false, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, true, true, true, true, true, false, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := rot_linkedOn _ h3 (P' := ![true, true, true, true, true, true, true, false, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h5 := rot_linkedOn _ h4 (P' := ![true, true, true, true, true, true, true, true, false, true]) (by intro j; fin_cases j <;> link_tac)
  have h6 := rot_linkedOn _ h5 (P' := ![true, true, true, true, true, true, true, true, true, false]) (by intro j; fin_cases j <;> link_tac)
  have h7 := rot_linkedOn _ h6 (P' := ![false, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h8 := rot_linkedOn _ h7 (P' := ![true, false, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h9 := adj_linkedOn_join _ ⟨0, by omega⟩ lxT h8 (by link_tac) (P' := ![true, true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h10 := (sum0_linkedOn _ h9 (by link_tac)).congr (P' := ![true, true, true, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h11 := adj_linkedOn_join _ ⟨0, by omega⟩ lx h10 (by link_tac) (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h12 := rot_linkedOn _ h11 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h13 := rot_linkedOn _ h12 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h15 := rot_linkedOn _ h14 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h16 := rot_linkedOn _ h15 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h17 := rot_linkedOn _ h16 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h18 := rot_linkedOn _ h17 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h19 := rot_linkedOn _ h18 (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h20 := (sum0_linkedOn _ h19 (by link_tac)).congr (P' := ![true, true, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  exact h20

/-- The fourth base stage is linked on all its ports. -/
theorem gluedB3_linkedOn (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, true, true, true, true, true, true, true]) :
    LinkedOn (gluedB3 g hp hpT hmT hmc lx lxT le leT) ![true, true, true, true, true, true, true, true] := by
  unfold gluedB3
  have h0 := rot_linkedOn _ h (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h1 := rot_linkedOn _ h0 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h2 := rot_linkedOn _ h1 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h3 := rot_linkedOn _ h2 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h4 := rot_linkedOn _ h3 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h5 := rot_linkedOn _ h4 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h6 := (bare_linkedOn _ h5).congr (P' := ![false, true, true, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h7 := rot_linkedOn _ h6 (P' := ![true, false, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h8 := adj_linkedOn_join _ ⟨0, by omega⟩ lxT h7 (by link_tac) (P' := ![true, true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h9 := (sum0_linkedOn _ h8 (by link_tac)).congr (P' := ![true, true, true, true, true, true, true, true]) (by funext p; fin_cases p <;> link_tac)
  have h10 := rot_linkedOn _ h9 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h11 := rot_linkedOn _ h10 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h12 := rot_linkedOn _ h11 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h13 := rot_linkedOn _ h12 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h14 := rot_linkedOn _ h13 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h15 := rot_linkedOn _ h14 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  have h16 := rot_linkedOn _ h15 (P' := ![true, true, true, true, true, true, true, true]) (by intro j; fin_cases j <;> link_tac)
  exact h16


/-- **The glued gadget is linked** once the core is linked on its ports
`k₀ k₁ k₂ k₃` (the ports `k_b`, `k_c` may be bare). -/
theorem gluedGadget_linked_of_linkedOn (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (h : LinkedOn g ![true, false, true, true, false, true]) :
    Linked (gluedGadget g hp hpT hmT hmc lx lxT le leT) := by
  unfold gluedGadget
  refine linked_of_linkedOn _ ((gluedB3_linkedOn _ hp hpT hmT hmc lx lxT le leT (gluedB2_linkedOn _ hp hpT hmT hmc lx lxT le leT
    (gluedB1_linkedOn _ hp hpT hmT hmc lx lxT le leT (gluedB0_linkedOn _ hp hpT hmT hmc lx lxT le leT
    (gluedS2_linkedOn _ hp hpT hmT hmc lx lxT le leT (gluedS1_linkedOn _ hp hpT hmT hmc lx lxT le leT
    (gluedS0_linkedOn _ hp hpT hmT hmc lx lxT le leT h))))))).congr ?_)
  funext p; fin_cases p <;> rfl

end LinkedOn

end SymPlGH.Drawn
