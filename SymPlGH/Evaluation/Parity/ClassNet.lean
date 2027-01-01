module

public import SymPlGH.FiniteType.DegreeTensors
public import SymPlGH.FiniteType.TwoMarkGadgets
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# Class networks of an ordinary sheet realized by physical graphs

See Lemma 6.1: every such tensor is read physically, and at distinct terminal vertices the physical tensor equals the
class tensor pulled back along the class map times `∏ β_{x_j}^{d_j}`; these are the class networks needed in
Section 16. A class network has named marks in a
cyclic order `w` and a class value `g`, a function of the classes at
the names. It is realized when some physical ordered boundary graph
with the same marks has, through the complex embedding, the value
`κ ∏ β_{x_i}^{d_i} g(classes of x)` with `κ ≠ 0`, `d_i` the physical
degree of mark `i`.

Realized networks are closed under: a base edge of multiplicity `k`
between two marks; a new isolated first mark; an edge of multiplicity
`k` between the first two marks (class factor `S^k`); moving the first
mark to the end; and closing the first mark when its degree is a
multiple of the period (summing its class with the factor `t`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The class at each name of a marked word. -/
def assign {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) (w : List ℕ) (x : Fin w.length → Fin q) : ℕ → Fin L.order := fun nm =>
  if h : w.idxOf nm < w.length then L.rowClass (x ⟨_, h⟩) else ⟨0, L.order_pos⟩

/-- The assignment sends the name at position `i` of `w` to the row class of `x i`. -/
theorem assign_get {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) {w : List ℕ} (hw : w.Nodup) (x : Fin w.length → Fin q) (i : Fin w.length) :
    assign L w x (w.get i) = L.rowClass (x i) := by
  have hi : w.idxOf (w.get i) = i := by
    rw [List.get_eq_getElem]
    exact hw.idxOf_getElem i.val i.isLt
  unfold assign
  split
  · congr 2
    exact Fin.ext hi
  · rename_i h
    exact absurd (by rw [hi]; exact i.isLt) h

/-- A realized class network (see the module docstring). -/
structure ClassNet (w : List ℕ) (d : ℕ → ℕ) (g : (ℕ → Fin L.order) → ℂ) : Prop where
  nodup : w.Nodup
  local' : ∀ v v' : ℕ → Fin L.order, (∀ nm ∈ w, v nm = v' nm) → g v = g v'
  real : ∃ f ∈ degTensors M w.length (fun i => d (w.get i)), ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ x, ι (f x) = κ * (∏ i, L.rowPhase (x i) ^ d (w.get i)) * g (assign L w x)

variable {ι L}

/-- Changing the class value on names outside the word. -/
theorem ClassNet.congr {w : List ℕ} {d : ℕ → ℕ} {g g' : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L w d g) (hg : ∀ v, g v = g' v) : ClassNet ι L w d g' := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  refine ⟨hw, fun v v' hv => ?_, f, hf, κ, hκ, fun x => ?_⟩
  · rw [← hg, ← hg]; exact hl v v' hv
  · rw [hval, hg]

/-- Changing degrees on names outside the word. -/
theorem ClassNet.congr_deg {w : List ℕ} {d d' : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L w d g) (hd : ∀ nm ∈ w, d nm = d' nm) : ClassNet ι L w d' g := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have e : (fun i : Fin w.length => d (w.get i)) = fun i => d' (w.get i) :=
    funext fun i => hd _ (List.get_mem w i)
  refine ⟨hw, hl, f, e ▸ hf, κ, hκ, fun x => ?_⟩
  rw [hval]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [hd _ (List.get_mem w i)]


/-- **A base edge** of multiplicity `k` between two marks. -/
theorem ClassNet.base {n0 n1 : ℕ} (hne : n0 ≠ n1) (k : ℕ) {d : ℕ → ℕ} (h0 : d n0 = k)
    (h1 : d n1 = k) :
    ClassNet ι L [n0, n1] d (fun v => L.core (v n0) (v n1) ^ k) := by
  refine ⟨by simp [hne], fun v v' hv => ?_, ?_⟩
  · rw [hv n0 (by simp), hv n1 (by simp)]
  · let A := Gad.edges k
    refine ⟨boundaryGraphValue A.toGraph (fun _ => M) (fun _ => 1),
      ⟨_, _, inferInstance, inferInstance, A.toGraph, A.toGraph_drawing, fun i => ?_, rfl⟩,
      L.scale ^ k, pow_ne_zero _ L.scale_ne_zero, fun x => ?_⟩
    · rw [Gad.toGraph_degree, Gad.deg_edges]
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    · rw [Gad.toGraph_value, Gad.sig_edges, map_pow, L.entry']
      have hw : ([n0, n1] : List ℕ).Nodup := by simp [hne]
      have a0 : assign L [n0, n1] x n0 = L.rowClass (x 0) := assign_get L hw x 0
      have a1 : assign L [n0, n1] x n1 = L.rowClass (x 1) := assign_get L hw x 1
      have p2 : ∀ F : Fin ([n0, n1] : List ℕ).length → ℂ, ∏ i, F i = F 0 * F 1 :=
        fun F => Fin.prod_univ_two F
      rw [a0, a1, p2]
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ, h0, h1]
      ring

/-- **A new isolated first mark.** -/
theorem ClassNet.prepend {u n0 : ℕ} {rest : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L (n0 :: rest) d g) (hu : u ∉ n0 :: rest) (hdu : d u = 0) :
    ClassNet ι L (u :: n0 :: rest) d g := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hw' : (u :: n0 :: rest).Nodup := List.nodup_cons.mpr ⟨hu, hw⟩
  refine ⟨hw', fun v v' hv => hl v v' fun nm hnm => hv nm (List.mem_cons_of_mem _ hnm), ?_⟩
  have hf' := degTensors_prepend hf
  refine ⟨_, degTensors_congr hf' ?_ rfl, κ, hκ, fun x => ?_⟩
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hdu]
    · simp
  · have ps : ∀ F : Fin (u :: n0 :: rest).length → ℂ, ∏ i, F i = F 0 * ∏ i : Fin (n0 :: rest).length, F i.succ :=
      fun F => Fin.prod_univ_succ F
    rw [hval, ps]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, hdu, pow_zero, one_mul,
      Fin.val_succ, List.getElem_cons_succ]
    congr 1
    apply hl
    intro nm hnm
    obtain ⟨i, rfl⟩ := List.get_of_mem hnm
    rw [assign_get L hw]
    have := assign_get L hw' x i.succ
    simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at this ⊢
    rw [this]
    rfl


/-- `if` with a true condition. -/
theorem ite_t {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- `if` with a false condition. -/
theorem ite_f {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- Degrees after adding `k` edges between two names. -/
def addDeg (d : ℕ → ℕ) (n0 n1 k : ℕ) : ℕ → ℕ := fun nm =>
  d nm + (if nm = n0 then k else 0) + (if nm = n1 then k else 0)

/-- **An edge of multiplicity `k` between the first two marks.** -/
theorem ClassNet.edge {n0 n1 : ℕ} {rest : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L (n0 :: n1 :: rest) d g) (k : ℕ) :
    ClassNet ι L (n0 :: n1 :: rest) (addDeg d n0 n1 k)
      (fun v => g v * L.core (v n0) (v n1) ^ k) := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hne : n0 ≠ n1 := by
    intro e; subst e; simp at hw
  refine ⟨hw, fun v v' hv => ?_, ?_⟩
  · rw [hl v v' hv, hv n0 (by simp), hv n1 (by simp)]
  have hf' := degTensors_edge01_pow (n := rest.length) hf k
  refine ⟨_, degTensors_congr hf' ?_ rfl, κ * L.scale ^ k,
    mul_ne_zero hκ (pow_ne_zero _ L.scale_ne_zero), fun x => ?_⟩
  · funext j
    have e0 : (n0 :: n1 :: rest).get j = n0 ↔ j = 0 := by
      constructor
      · intro hj
        have : (n0 :: n1 :: rest).get j = (n0 :: n1 :: rest).get 0 := hj
        exact List.Nodup.get_inj_iff hw |>.mp this
      · rintro rfl; rfl
    have e1 : (n0 :: n1 :: rest).get j = n1 ↔ j = 1 := by
      constructor
      · intro hj
        have : (n0 :: n1 :: rest).get j = (n0 :: n1 :: rest).get 1 := hj
        exact List.Nodup.get_inj_iff hw |>.mp this
      · rintro rfl; rfl
    simp only [addDeg]
    by_cases h0 : j = 0
    · have : ¬ (j = 1) := by subst h0; exact fun e => by simpa using congrArg Fin.val e
      simp [h0, (e0.mpr h0), hne]
    · by_cases h1 : j = 1
      · simp [h1, (e1.mpr h1), Ne.symm hne]
      · rw [ite_f (fun e => h0 (e0.mp e)), ite_f (fun e => h1 (e1.mp e))]
        simp [h0, h1]
  · rw [map_mul, map_pow, hval, L.entry']
    have a0 : assign L (n0 :: n1 :: rest) x n0 = L.rowClass (x 0) := assign_get L hw x 0
    have a1 : assign L (n0 :: n1 :: rest) x n1 = L.rowClass (x 1) := assign_get L hw x 1
    rw [a0, a1]
    have hprod : ∏ i, L.rowPhase (x i) ^ addDeg d n0 n1 k ((n0 :: n1 :: rest).get i) =
        (∏ i, L.rowPhase (x i) ^ d ((n0 :: n1 :: rest).get i)) *
          (L.rowPhase (x 0) ^ k * L.rowPhase (x 1) ^ k) := by
      have split : ∀ i, L.rowPhase (x i) ^ addDeg d n0 n1 k ((n0 :: n1 :: rest).get i) =
          L.rowPhase (x i) ^ d ((n0 :: n1 :: rest).get i) *
            ((if i = 0 then L.rowPhase (x i) ^ k else 1) *
              (if i = 1 then L.rowPhase (x i) ^ k else 1)) := by
        intro i
        unfold addDeg
        rw [pow_add, pow_add, mul_assoc]
        congr 1
        have e0 : (n0 :: n1 :: rest).get i = n0 ↔ i = 0 := by
          constructor
          · intro hj
            exact List.Nodup.get_inj_iff hw |>.mp (hj.trans rfl)
          · rintro rfl; rfl
        have e1 : (n0 :: n1 :: rest).get i = n1 ↔ i = 1 := by
          constructor
          · intro hj
            exact List.Nodup.get_inj_iff hw |>.mp (hj.trans rfl)
          · rintro rfl; rfl
        by_cases c0 : i = 0
        · rw [ite_t (e0.mpr c0), ite_t c0, ite_f (fun e => hne ((e0.mpr c0).symm.trans e))]
          have : ¬ i = 1 := by subst c0; exact fun e => by simpa using congrArg Fin.val e
          rw [ite_f this]; ring
        · rw [ite_f (fun e => c0 (e0.mp e)), ite_f c0]
          by_cases c1 : i = 1
          · rw [ite_t (e1.mpr c1), ite_t c1]; ring
          · rw [ite_f (fun e => c1 (e1.mp e)), ite_f c1]; ring
      rw [Finset.prod_congr rfl fun i _ => split i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ (0 : Fin _),
        Finset.prod_ite_eq' Finset.univ (1 : Fin _)]
      simp
    rw [hprod]
    ring


/-- The reindexing of marks moving the first mark to the end. -/
def rotEquiv (n0 : ℕ) (rest : List ℕ) : Fin (n0 :: rest).length ≃ Fin (rest ++ [n0]).length :=
  (finCongr (Nat.add_comm rest.length 1)).trans
    ((finAddFlip (m := 1) (n := rest.length)).trans (finCongr (by simp)))

/-- The rotation sends position `0` to the last position and every other position `i` to `i - 1`. -/
theorem rotEquiv_val (n0 : ℕ) (rest : List ℕ) (i : Fin (n0 :: rest).length) :
    (rotEquiv n0 rest i).val = if i.val = 0 then rest.length else i.val - 1 := by
  unfold rotEquiv
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  have hi : i.val < 1 + rest.length := by have := i.isLt; simp at this; omega
  show (finAddFlip (⟨i.val, hi⟩ : Fin (1 + rest.length))).val = _
  split_ifs with h0
  · rw [finAddFlip_apply_mk_left (by omega : i.val < 1)]
    simp [h0]
  · rw [finAddFlip_apply_mk_right (by omega : 1 ≤ i.val) hi]

/-- Rotating a list of names moves its head to the end: the rotated list at the rotated position is
    the original entry. -/
theorem rotEquiv_get (n0 : ℕ) (rest : List ℕ) (i : Fin (n0 :: rest).length) :
    (rest ++ [n0]).get (rotEquiv n0 rest i) = (n0 :: rest).get i := by
  have hv := rotEquiv_val n0 rest i
  simp only [List.get_eq_getElem]
  refine Fin.cases ?_ (fun j => ?_) i
  · have : (rotEquiv n0 rest 0).val = rest.length := by
      rw [rotEquiv_val]; simp
    simp [this]
  · have : (rotEquiv n0 rest j.succ).val = j.val := by
      rw [rotEquiv_val]; simp
    have hj : j.val < rest.length := by have := j.isLt; simp at this; omega
    simp [this, List.getElem_append_left hj]

/-- **Moving the first mark to the end.** -/
theorem ClassNet.rotate {n0 : ℕ} {rest : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L (n0 :: rest) d g) : ClassNet ι L (rest ++ [n0]) d g := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hperm : (rest ++ [n0]).Perm (n0 :: rest) := List.perm_append_singleton n0 rest
  have hw' : (rest ++ [n0]).Nodup := hperm.nodup_iff.mpr hw
  have hmem : ∀ nm, nm ∈ rest ++ [n0] ↔ nm ∈ n0 :: rest := fun nm => hperm.mem_iff
  refine ⟨hw', fun v v' hv => hl v v' fun nm hnm => hv nm ((hmem nm).mpr hnm), ?_⟩
  set σ := rotEquiv n0 rest
  have h1 := degTensors_cast hf (Nat.add_comm rest.length 1)
  have h2 := degTensors_rotateBlocks h1
  have h3 := degTensors_cast h2 (by simp : rest.length + 1 = (rest ++ [n0]).length)
  refine ⟨fun y => f (y ∘ σ), degTensors_congr h3 ?_ ?_, κ, hκ, fun y => ?_⟩
  · funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [rotEquiv_get]
    simp only [Function.comp_apply]
    congr 2
    exact σ.symm_apply_apply i
  · funext y
    simp only [Function.comp_def]
    congr 1
  · rw [hval]
    congr 1
    · congr 1
      rw [← σ.prod_comp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [rotEquiv_get]
      rfl
    · apply hl
      intro nm hnm
      obtain ⟨i, rfl⟩ := List.get_of_mem hnm
      rw [assign_get L hw, ← rotEquiv_get n0 rest i, assign_get L hw']
      rfl

/-- **Closing the first mark**, of degree a multiple of the period: its
class is summed. -/
theorem ClassNet.hide {u n1 : ℕ} {rest : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L (u :: n1 :: rest) d g) (hd : L.period ∣ d u) :
    ClassNet ι L (n1 :: rest) d (fun v => ∑ a, g (Function.update v u a)) := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hw1 : (n1 :: rest).Nodup := (List.nodup_cons.mp hw).2
  have hu : u ∉ n1 :: rest := (List.nodup_cons.mp hw).1
  refine ⟨hw1, fun v v' hv => Finset.sum_congr rfl fun a _ => hl _ _ fun nm hnm => ?_, ?_⟩
  · rcases List.mem_cons.mp hnm with rfl | hnm
    · simp
    · have : nm ≠ u := fun e => hu (e ▸ hnm)
      rw [Function.update_of_ne this, Function.update_of_ne this]
      exact hv nm hnm
  have hf' := degTensors_hide (n := rest.length) hf
  refine ⟨_, hf', κ * L.rowSize, mul_ne_zero hκ (by exact_mod_cast L.rowSize_pos.ne'),
    fun p => ?_⟩
  have ps : ∀ F : Fin (u :: n1 :: rest).length → ℂ,
      ∏ i, F i = F 0 * ∏ i : Fin (n1 :: rest).length, F i.succ := fun F => Fin.prod_univ_succ F
  have key : ∀ c : Fin q, ι (f (Fin.cons c p)) =
      κ * (∏ i, L.rowPhase (p i) ^ d ((n1 :: rest).get i)) *
        g (Function.update (assign L (n1 :: rest) p) u (L.rowClass c)) := by
    intro c
    rw [hval, ps]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [L.toPeriodicLift.period_dvd_rowPhase c hd, one_mul]
    congr 1
    apply hl
    intro nm hnm
    obtain ⟨i, rfl⟩ := List.get_of_mem hnm
    rw [assign_get L hw]
    refine Fin.cases ?_ (fun j => ?_) i
    · show L.rowClass c = Function.update (assign L (n1 :: rest) p) u (L.rowClass c) u
      rw [Function.update_self]
    · have hne : (n1 :: rest).get j ≠ u := fun e => hu (e ▸ List.get_mem _ j)
      have := Function.update_of_ne hne (L.rowClass c) (assign L (n1 :: rest) p)
      simp only [List.get_eq_getElem] at this hne ⊢
      rw [show (u :: n1 :: rest)[(Fin.succ j : Fin (u :: n1 :: rest).length).val] =
        (n1 :: rest)[j.val] from rfl, this, ← List.get_eq_getElem, assign_get L hw1]
      rfl
  simp only [map_sum, key]
  rw [L.toPeriodicLift.sum_rowClass (fun a => κ * (∏ i, L.rowPhase (p i) ^ d ((n1 :: rest).get i)) *
    g (Function.update (assign L (n1 :: rest) p) u a)), nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end SymPlGH.Evaluation.Parity
