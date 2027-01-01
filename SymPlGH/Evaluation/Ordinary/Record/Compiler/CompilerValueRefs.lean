module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueInv

/-!
# The state of the scan: one step of each factor

See Section 17. How the factors of the coefficient of a configuration change
over one step of the walk, and which classes they read: before the step `k` they read only the
classes of the vertices already entered (`vertexAt_lt_next`, `childAt_lt_next`, `key_lt_next`,
`centre_mem_stack`) and of the positions before `k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {𝕜 : Type} [CommRing 𝕜] {n : ℕ} {steps : List WalkStep} (c₀ : Fin n)

/-! ## Updates of a configuration -/

/-- A configuration with the class of one vertex changed. -/
def updV (x : Cfg steps n) (v : Fin (vertexCountN steps)) (z : Fin n) : Cfg steps n :=
  (Function.update x.1 v z, x.2)

/-- A configuration with the class of one position changed. -/
def updP (x : Cfg steps n) (p : Fin steps.length) (z : Fin n) : Cfg steps n :=
  (x.1, Function.update x.2 p z)

/-- Updating the colour of vertex `v` leaves the colour of every other vertex unchanged. -/
theorem colAt_updV (x : Cfg steps n) (v : Fin (vertexCountN steps)) (z : Fin n) (w : ℕ)
    (h : w ≠ v.val) : colAt c₀ (updV x v z) w = colAt c₀ x w := by
  unfold colAt updV
  split_ifs with hw
  · simp only
    rw [Function.update_of_ne (fun e => h (congrArg Fin.val e))]
  · rfl

/-- The colour of a vertex is its configuration entry. -/
theorem colAt_self (x : Cfg steps n) (v : Fin (vertexCountN steps)) : colAt c₀ x v.val = x.1 v := by
  simp [colAt]

/-- Updating a free position does not change vertex colours. -/
theorem colAt_updP (x : Cfg steps n) (p : Fin steps.length) (z : Fin n) (w : ℕ) :
    colAt c₀ (updP x p z) w = colAt c₀ x w := rfl

/-- Updating a vertex does not change free colours. -/
theorem freeAt_updV (x : Cfg steps n) (v : Fin (vertexCountN steps)) (z : Fin n) (j : ℕ) :
    freeAt c₀ (updV x v z) j = freeAt c₀ x j := rfl

/-- Updating one free position leaves the others unchanged. -/
theorem freeAt_updP (x : Cfg steps n) (p : Fin steps.length) (z : Fin n) (j : ℕ)
    (h : j ≠ p.val) : freeAt c₀ (updP x p z) j = freeAt c₀ x j := by
  unfold freeAt updP
  split_ifs with hj
  · simp only
    rw [Function.update_of_ne (fun e => h (congrArg Fin.val e))]
  · rfl

/-- The free colour at a position is its configuration entry. -/
theorem freeAt_self (x : Cfg steps n) (p : Fin steps.length) : freeAt c₀ x p.val = x.2 p := by
  simp [freeAt]

/-- The item classes depend only on the colours of the centres among the items. -/
theorem itemCls_congr (f g : ℕ → Fin n) : ∀ I : List Item,
    (∀ w, Item.centre w ∈ I → f w = g w) → itemCls c₀ f I = itemCls c₀ g I
  | [], _ => rfl
  | .centre u :: rest, h => by
    simp only [itemCls, h u List.mem_cons_self,
      itemCls_congr f g rest (fun w hw => h w (List.mem_cons_of_mem _ hw))]
  | .leg _ :: rest, h => by
    simp only [itemCls, itemCls_congr f g rest (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-! ## Releasing on configurations -/

/-- **Releasing the class of a vertex** in a sum over configurations. -/
theorem cfg_release_vertex (v : Fin (vertexCountN steps)) (F : Cfg steps n → Fin n → 𝕜)
    (hF : ∀ x y z, F (updV x v z) y = F x y) :
    ∑ p : Cfg steps n × Fin n, (if p.1.1 v = c₀ then (1 : 𝕜) else 0) * F p.1 p.2 =
      ∑ x : Cfg steps n, F x (x.1 v) := by
  have h1 : ∑ p : Cfg steps n × Fin n, (if p.1.1 v = c₀ then (1 : 𝕜) else 0) * F p.1 p.2 =
      ∑ x : Cfg steps n, (if x.1 v = c₀ then (1 : 𝕜) else 0) * ∑ y, F x y := by
    rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]
  have h2 : ∀ G : Cfg steps n → 𝕜, ∑ x : Cfg steps n, G x = ∑ cf, ∑ σ, G (σ, cf) := fun G => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, h2, h2]
  refine Finset.sum_congr rfl fun cf _ => ?_
  exact sum_release_fun v c₀ (fun σ y => F (σ, cf) y) (fun σ y z => hF (σ, cf) y z)

/-- **Releasing the class of a position** in a sum over configurations. -/
theorem cfg_release_pos (p : Fin steps.length) (F : Cfg steps n → Fin n → 𝕜)
    (hF : ∀ x y z, F (updP x p z) y = F x y) :
    ∑ q : Cfg steps n × Fin n, (if q.1.2 p = c₀ then (1 : 𝕜) else 0) * F q.1 q.2 =
      ∑ x : Cfg steps n, F x (x.2 p) := by
  have h1 : ∑ q : Cfg steps n × Fin n, (if q.1.2 p = c₀ then (1 : 𝕜) else 0) * F q.1 q.2 =
      ∑ x : Cfg steps n, (if x.2 p = c₀ then (1 : 𝕜) else 0) * ∑ y, F x y := by
    rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]
  have h2 : ∀ G : Cfg steps n → 𝕜, ∑ x : Cfg steps n, G x = ∑ σ, ∑ cf, G (σ, cf) := fun G => by
    rw [Fintype.sum_prod_type]
  rw [h1, h2, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact sum_release_fun p c₀ (fun cf y => F (σ, cf) y) (fun cf y z => hF (σ, cf) y z)

/-! ## One step of each factor -/

section Factors

variable (hN : 0 < N) (U : Fin n → Fin n → 𝕜) (wt : LineLetter N → Fin n → 𝕜)

/-- At a down step, the entry indicator before the step is the indicator after it times the
    indicator that the new child has colour `c₀`. -/
theorem entInd_succ_down {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 0)
    (hc : (stackState steps k).2 < vertexCountN steps) (x : Cfg steps n) :
    entInd (𝕜 := 𝕜) c₀ k x = entInd c₀ (k + 1) x *
      (if x.1 ⟨(stackState steps k).2, hc⟩ = c₀ then 1 else 0) := by
  have key : (∀ v : Fin (vertexCountN steps), (stackState steps k).2 ≤ v.val → x.1 v = c₀) ↔
      (∀ v : Fin (vertexCountN steps), (stackState steps k).2 + 1 ≤ v.val → x.1 v = c₀) ∧
        x.1 ⟨(stackState steps k).2, hc⟩ = c₀ := by
    constructor
    · intro h'
      exact ⟨fun v hv => h' v (by omega), h' _ le_rfl⟩
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.eq_or_lt_of_le hv with e | e
      · have : v = ⟨(stackState steps k).2, hc⟩ := Fin.ext e.symm
        rw [this]; exact h2
      · exact h1 v e
  unfold entInd
  rw [stackState_succ_down hk h]
  simp only [key]
  by_cases h1 : ∀ v : Fin (vertexCountN steps), (stackState steps k).2 + 1 ≤ v.val → x.1 v = c₀ <;>
    by_cases h2 : x.1 ⟨(stackState steps k).2, hc⟩ = c₀ <;>
    simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, mul_one,
      mul_zero]

/-- The entry indicator after an up step is unchanged. -/
theorem entInd_succ_up {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 1) (x : Cfg steps n) :
    entInd (𝕜 := 𝕜) c₀ (k + 1) x = entInd c₀ k x := by
  unfold entInd; rw [stackState_succ_up hk h]

/-- The entry indicator after a leg step is unchanged. -/
theorem entInd_succ_leg {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 2) (x : Cfg steps n) :
    entInd (𝕜 := 𝕜) c₀ (k + 1) x = entInd c₀ k x := by
  unfold entInd; rw [stackState_succ_leg hk h]

/-- The entry indicator is unchanged by updating a vertex not yet created. -/
theorem entInd_updV {k : ℕ} (x : Cfg steps n) (v : Fin (vertexCountN steps)) (z : Fin n)
    (hv : v.val < (stackState steps k).2) :
    entInd (𝕜 := 𝕜) c₀ k (updV x v z) = entInd c₀ k x := by
  unfold entInd updV
  congr 1
  refine propext (forall_congr' fun w => imp_congr_right fun hw => ?_)
  simp only
  rw [Function.update_of_ne (fun e => by rw [e] at hw; omega)]

/-- At an outgoing leg, the free indicator before the step is the indicator after it times the
    indicator that the leg has colour `c₀`. -/
theorem freeInd_succ_out {k : ℕ} (hk : k < steps.length) (x : Cfg steps n) :
    freeInd (𝕜 := 𝕜) c₀ k x = freeInd c₀ (k + 1) x * (if x.2 ⟨k, hk⟩ = c₀ then 1 else 0) := by
  have key : (∀ j : Fin steps.length, ¬ (j.val < k ∧ OutLeg steps j) → x.2 j = c₀) ↔
      (∀ j : Fin steps.length, ¬ (j.val < k + 1 ∧ OutLeg steps j) → x.2 j = c₀) ∧
        x.2 ⟨k, hk⟩ = c₀ := by
    constructor
    · intro h'
      exact ⟨fun j hj => h' j fun ⟨a, b⟩ => hj ⟨by omega, b⟩, h' _ (by simp)⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases e : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext e
        rw [this]; exact h2
      · exact h1 j fun ⟨a, b⟩ => hj ⟨by omega, b⟩
  unfold freeInd
  simp only [key]
  by_cases h1 : ∀ j : Fin steps.length, ¬ (j.val < k + 1 ∧ OutLeg steps j) → x.2 j = c₀ <;>
    by_cases h2 : x.2 ⟨k, hk⟩ = c₀ <;>
    simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, mul_one,
      mul_zero]

/-- The free indicator is unchanged by a step that is not an outgoing leg. -/
theorem freeInd_succ_not {k : ℕ} (h : ¬ OutLeg steps k) (x : Cfg steps n) :
    freeInd (𝕜 := 𝕜) c₀ (k + 1) x = freeInd c₀ k x := by
  unfold freeInd
  congr 1
  refine propext (forall_congr' fun j => imp_congr_left ?_)
  refine not_congr ⟨fun ⟨a, b⟩ => ⟨?_, b⟩, fun ⟨a, b⟩ => ⟨by omega, b⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp a with e | e
  · exact e
  · exact absurd (e ▸ b) h

/-- The free indicator is unchanged by updating a position not yet reached. -/
theorem freeInd_updP {k : ℕ} (hk : k < steps.length) (h : OutLeg steps k) (x : Cfg steps n)
    (z : Fin n) : freeInd (𝕜 := 𝕜) c₀ (k + 1) (updP x ⟨k, hk⟩ z) = freeInd c₀ (k + 1) x := by
  unfold freeInd updP
  congr 1
  refine propext (forall_congr' fun j => imp_congr_right fun hj => ?_)
  simp only
  rw [Function.update_of_ne]
  intro e
  apply hj
  rw [e]
  exact ⟨by simp, h⟩

/-- The weights below key `T + 1` are those below `T` times the weights of the vertices with key
    `T`. -/
theorem wtsBelow_succ (T : ℕ) (x : Cfg steps n) :
    wtsBelow hN wt (T + 1) x = wtsBelow hN wt T x *
      ∏ v : Fin (vertexCountN steps),
        if vertexKey steps v = T then wt (vertexLine hN steps v) (x.1 v) else 1 := by
  unfold wtsBelow
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h1 : vertexKey steps v < T
  · simp [h1, show vertexKey steps v < T + 1 by omega, show vertexKey steps v ≠ T by omega]
  · by_cases h2 : vertexKey steps v = T
    · simp [h2]
    · simp [h1, h2, show ¬ vertexKey steps v < T + 1 by omega]

/-- A product over vertices restricted to key `T` is the factor of the unique vertex with that key. -/
theorem prod_key_single {T u : ℕ} (hu : u < vertexCountN steps) (hT : vertexKey steps u = T)
    (hinj : ∀ v : Fin (vertexCountN steps), vertexKey steps v = T → v.val = u)
    (g : Fin (vertexCountN steps) → 𝕜) :
    (∏ v : Fin (vertexCountN steps), if vertexKey steps v = T then g v else 1) = g ⟨u, hu⟩ := by
  rw [Finset.prod_eq_single ⟨u, hu⟩]
  · simp [hT]
  · intro b _ hb
    have : ¬ vertexKey steps b = T := fun e => hb (Fin.ext (hinj b e))
    simp [this]
  · simp

/-- A product over vertices restricted to an unused key is `1`. -/
theorem prod_key_none {T : ℕ} (h : ∀ v : Fin (vertexCountN steps), vertexKey steps v ≠ T)
    (g : Fin (vertexCountN steps) → 𝕜) :
    (∏ v : Fin (vertexCountN steps), if vertexKey steps v = T then g v else 1) = 1 :=
  Finset.prod_eq_one fun v _ => by simp [h v]

/-- The weights below key `T` are unchanged by updating a vertex whose key is at least `T`. -/
theorem wtsBelow_updV {T : ℕ} (x : Cfg steps n) (c : Fin (vertexCountN steps)) (z : Fin n)
    (h : ∀ v : Fin (vertexCountN steps), vertexKey steps v < T → v ≠ c) :
    wtsBelow hN wt T (updV x c z) = wtsBelow hN wt T x := by
  unfold wtsBelow updV
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : vertexKey steps v < T
  · simp [hv, Function.update_of_ne (h v hv)]
  · simp [hv]

/-- The tree weight after step `k` acquires the factor of the new tree edge at a down step. -/
theorem treeW_succ (k : ℕ) (x : Cfg steps n) :
    treeW c₀ U (k + 1) x = treeW c₀ U k x *
      (if tagAt steps k = 0 then U (colAt c₀ x (childAt steps k)) (colAt c₀ x (vertexAt steps k))
       else 1) := Finset.prod_range_succ _ _

/-- The outgoing weight after step `k` acquires the factor of the leg at an outgoing leg. -/
theorem outW_succ (k : ℕ) (x : Cfg steps n) :
    outW c₀ U (k + 1) x = outW c₀ U k x *
      (if OutLeg steps k then U (freeAt c₀ x k) (colAt c₀ x (vertexAt steps k)) else 1) :=
  Finset.prod_range_succ _ _

/-- The tree weight is unchanged by updating a vertex not involved in the earlier steps. -/
theorem treeW_updV {k : ℕ} (x : Cfg steps n) (c : Fin (vertexCountN steps)) (z : Fin n)
    (h : ∀ j < k, tagAt steps j = 0 → childAt steps j ≠ c.val ∧ vertexAt steps j ≠ c.val) :
    treeW c₀ U k (updV x c z) = treeW c₀ U k x := by
  unfold treeW
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases ht : tagAt steps j = 0
  · simp only [ht, ↓reduceIte, colAt_updV c₀ x c z _ (h j hj' ht).1,
      colAt_updV c₀ x c z _ (h j hj' ht).2]
  · simp [ht]

/-- The outgoing weight is unchanged by updating a vertex not visited in the earlier steps. -/
theorem outW_updV {k : ℕ} (x : Cfg steps n) (c : Fin (vertexCountN steps)) (z : Fin n)
    (h : ∀ j < k, vertexAt steps j ≠ c.val) :
    outW c₀ U k (updV x c z) = outW c₀ U k x := by
  unfold outW
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [freeAt_updV, colAt_updV c₀ x c z _ (h j (Finset.mem_range.mp hj))]

/-- The outgoing weight is unchanged by updating a position not yet reached. -/
theorem outW_updP {k : ℕ} (x : Cfg steps n) (p : Fin steps.length) (z : Fin n) (hp : k ≤ p.val) :
    outW c₀ U k (updP x p z) = outW c₀ U k x := by
  unfold outW
  refine Finset.prod_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  simp only [colAt_updP, freeAt_updP c₀ x p z j (by omega)]

/-- The done classes after step `k` acquire the class of the leg at a leg step. -/
theorem doneCls_succ (k : ℕ) (x : Cfg steps n) :
    doneCls c₀ (k + 1) x = doneCls c₀ k x ++
      (if tagAt steps k = 2 then
        [if outN steps k then freeAt c₀ x k else colAt c₀ x (vertexAt steps k)] else []) := by
  unfold doneCls
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : tagAt steps k = 2 <;> simp [h]

/-- The done classes are unchanged by updating a vertex not visited in the earlier steps. -/
theorem doneCls_updV {k : ℕ} (x : Cfg steps n) (c : Fin (vertexCountN steps)) (z : Fin n)
    (h : ∀ j < k, vertexAt steps j ≠ c.val) :
    doneCls c₀ k (updV x c z) = doneCls c₀ k x := by
  unfold doneCls
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only [freeAt_updV, colAt_updV c₀ x c z _ (h j this)]

/-- The done classes are unchanged by updating a position not yet reached. -/
theorem doneCls_updP {k : ℕ} (x : Cfg steps n) (p : Fin steps.length) (z : Fin n) (hp : k ≤ p.val) :
    doneCls c₀ k (updP x p z) = doneCls c₀ k x := by
  unfold doneCls
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only [colAt_updP, freeAt_updP c₀ x p z j (by omega)]

end Factors

/-! ## What the state reads -/

section Walk

variable (hv : ValidWalk steps)
include hv

/-- Children created before step `k` are below the next vertex counter. -/
theorem childAt_lt_next {j k : ℕ} (hjk : j < k) (hk : k ≤ steps.length) (h : tagAt steps j = 0) :
    childAt steps j < (stackState steps k).2 := by
  rw [next_eq_childAt hv k hk]
  unfold childAt
  have := filter_range_length_lt (fun i => tagAt steps i = 0) hjk h
  omega

/-- A vertex whose key is below `2k` was created before step `k`. -/
theorem key_lt_next (hm : 0 < steps.length) {v k : ℕ} (hv' : v < vertexCountN steps)
    (hk : k ≤ steps.length) (h : vertexKey steps v < 2 * k) : v < (stackState steps k).2 := by
  rcases vertexKey_cases hv hm hv' with ⟨p, hp, hvp, hkey⟩ | ⟨-, -, hd, hd0, hc, hkey⟩
  · rw [← hvp]; exact vertexAt_lt_next hv (by omega) hk
  · rw [← hc]; exact childAt_lt_next hv (by omega) hk hd0

/-- Every vertex on the stack is below the next vertex counter. -/
theorem stack_lt_next {k : ℕ} (hk : k ≤ steps.length) {w : ℕ} (hw : w ∈ (stackState steps k).1) :
    w < (stackState steps k).2 :=
  (stackGood_stackState hv k hk).2.2.2 w hw

omit hv in
/-- The only centre item of the frame of `u` is `u`. -/
theorem centre_mem_frameItems {u i w : ℕ} (h : Item.centre w ∈ frameItems steps u i) : w = u := by
  unfold frameItems at h
  split_ifs at h <;> simp_all

omit hv in
/-- The centre items of a list of frames belong to the listed vertices. -/
theorem centre_mem_frames {Ls : List ℕ} {g : ℕ → ℕ} {w : ℕ}
    (h : Item.centre w ∈ Ls.flatMap fun w' => frameItems steps w' (g w')) : w ∈ Ls := by
  obtain ⟨w', hw', hm⟩ := List.mem_flatMap.mp h
  rw [centre_mem_frameItems hm]; exact hw'

end Walk

end SymPlGH.Evaluation.Ordinary.TypedRecord
