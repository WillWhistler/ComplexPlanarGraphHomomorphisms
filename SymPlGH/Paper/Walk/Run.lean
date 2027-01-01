module

public import SymPlGH.Paper.Walk.Start

/-!
# The walk on the plane map: the invariant along the walk, and the end

`walk_runInv`: after every number of moves the invariant of the walk holds,
and as long as the walk has not ended, the number of moves made plus the
weight of the future is at most the weight of the future at the start.

The weight of a transition is `1` for a pass and `3` otherwise; at the start
the future has `nRet G` transitions, at most one for each row dart of the
gadget, that is, for each edge. So the walk ends after at most `3 |E|`
moves (`walk_ends`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO tauP tauPath)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf)

variable {D₀ : Type} [DecidableEq D₀]

/-- The invariant of the walk, with its bookkeeping data, and the weight of
the future; the future ends at `d₂` exactly when `L` holds. -/
def InvW (L : Prop) (s : State D₀) (n : ℕ) : Prop :=
  ∃ (base r0i rEnd nx : ℕ) (vc rowIdx : s.D → ℕ) (VL : List (s.D × Thread.Part Unit ℕ)) (R : List s.D)
    (Hist : ℕ → List (Thread.Part Unit ℕ)) (fs ts : ℕ → Thread.Edge) (aD : List s.D),
    RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD ∧ weight s.T s.o (s.d :: R) = n ∧
    ((s.d :: R).getLast (List.cons_ne_nil _ _) = s.d2 ↔ L) ∧ s.d0 ≠ s.d2

theorem move_ended {s : State D₀} (h : s.Ended) : s.move = s := by
  simp [State.move, h]

/-- **One move keeps the invariant**, and lowers the weight before the end. -/
theorem InvW.move {L : Prop} {s : State D₀} {n : ℕ} (I : InvW L s n) :
    ∃ n', InvW L s.move n' ∧ (¬ s.Ended → n' < n) := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, hn, hL, h02⟩ := I
  by_cases hE : s.Ended
  · rw [move_ended hE]
    exact ⟨n, ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, hn, hL, h02⟩,
      fun h => absurd hE h⟩
  · obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
      cases hR : R with
      | nil => exact absurd (I.ended_iff.mpr hR) hE
      | cons w R0 => exact ⟨w, R0, rfl⟩
    by_cases hp : s.IsPass
    · have hm : s.move = s.pass := by simp [State.move, hE, hp]
      obtain ⟨I', hlt⟩ := I.pass_spec hp
      rw [hm]
      have hd : s.pass.d = w := by
        show s.e = w
        rw [I.e_eq, ← I.w_eq, I.isPass_iff.mp hp]; exact (I.W.inv.inv _).symm
      refine ⟨_, ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I', rfl, ?_, h02⟩, fun _ => ?_⟩
      · show (s.pass.d :: R).getLast _ = s.d2 ↔ L
        rw [← hL]; simp only [hd]; rw [List.getLast_cons (List.cons_ne_nil w R)]; rfl
      rw [← hn]
      show weight s.T s.o (s.pass.d :: R) < _
      rw [hd]; exact hlt
    · have hm : s.move = s.step := by simp [State.move, hE, hp]
      obtain ⟨R', VL', I', hlt, hE'⟩ := I.step_spec hp
      rw [hm]
      have hd : s.step.d = .inl w := by
        show Sum.inl (s.T.right s.f) = _; rw [I.f_eq, I.w_eq]
      refine ⟨_, ⟨_, _, _, _, _, _, VL', R', _, _, _, _, I', rfl, ?_, ?_⟩, fun _ => ?_⟩
      · have e := ThreadRun.getLast?_expandAll Sum.inl (ins s.T s.d) w R
        rw [hE', List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
        have e' := Option.some_injective _ e
        show ((Sum.inl (s.T.right s.f) : s.D ⊕ (Fin 6 × Bool)) :: R').getLast (List.cons_ne_nil _ _) =
          Sum.inl s.d2 ↔ L
        simp only [I.f_eq, I.w_eq]
        rw [e', ← hL, List.getLast_cons (List.cons_ne_nil w R)]
        exact ⟨fun h => Sum.inl_injective h, fun h => by rw [h]⟩
      · show (Sum.inl s.d0 : s.D ⊕ (Fin 6 × Bool)) ≠ Sum.inl s.d2
        exact fun h => h02 (Sum.inl_injective h)
      rw [← hn]
      show weight (stage s.T s.d s.bm) (newO s.T s.d s.o) (s.step.d :: R') < _
      rw [hd]; exact hlt

variable (G : Gadget)

/-- The weight of the future at the start. -/
def weight0 : ℕ := weight G.T id (G.d0 :: tauPath G.T G.d0 (nRet G))

/-- **The invariant along the walk.** -/
theorem walk_runInv (n : ℕ) :
    ∃ m, InvW ((tauP G.T ^ nRet G) G.d0 = G.d2) (walk G n) m ∧ ((∀ k < n, ¬ (walk G k).Ended) → n + m ≤ weight0 G) := by
  induction n with
  | zero =>
    refine ⟨weight0 G, ⟨_, _, _, _, _, _, _, _, _, _, _, _, start_runInv G, rfl, ?_, ?_⟩, fun _ => by simp⟩
    · show (G.d0 :: tauPath G.T G.d0 (nRet G)).getLast (List.cons_ne_nil _ _) = G.d2 ↔ _
      rw [ThreadStart.getLast_tauPath G.T G.d0 (one_le_nRet G)]
    · intro h
      have h' : G.d0 = G.d2 := h
      exact G.hx (h' ▸ Equiv.Perm.SameCycle.refl _ _)
  | succ n ih =>
    obtain ⟨m, I, hm⟩ := ih
    obtain ⟨m', I', hlt⟩ := I.move
    refine ⟨m', ?_, fun hk => ?_⟩
    · show InvW _ (State.move^[n + 1] (start G)) m'
      rw [Function.iterate_succ_apply']; exact I'
    · have h1 := hm fun k hk' => hk k (by omega)
      have h2 := hlt (hk n (by omega))
      omega

/-- Before the end the walk is in the invariant, and the walk is constant
after its end. -/
theorem walk_succ (n : ℕ) : walk G (n + 1) = (walk G n).move := by
  unfold walk; rw [Function.iterate_succ_apply']

/-- The weight of a future is at most three for each of its transitions. -/
theorem weight_le {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]
    (T : PermutationSystem D) (o : D → β) : ∀ L : List D, weight T o L ≤ 3 * (L.length - 1)
  | [] => by simp [ThreadWalk.weight]
  | [_] => by simp [ThreadWalk.weight]
  | a :: b :: L => by
    rw [ThreadWalk.weight_cons_cons]
    have h1 := weight_le T o (b :: L)
    have h2 : ThreadWalk.wt T o (a, b) ≤ 3 := by unfold ThreadWalk.wt; split_ifs <;> omega
    simp only [List.length_cons] at h1 ⊢
    omega

/-- The number of edges of the gadget. -/
def numEdges : ℕ := Fintype.card G.D / 2

/-- The row darts of the gadget are as many as its edges. -/
theorem card_rows : 2 * (Finset.univ.filter fun z => G.row z = true).card = Fintype.card G.D := by
  classical
  set S := Finset.univ.filter fun z => G.row z = true
  have himg : S.image G.T.right = Finset.univ.filter fun z => G.row z = false := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [G.hbip, hy]; rfl
    · intro hz; refine ⟨G.T.right z, ?_, G.inv z⟩; rw [G.hbip, hz]; rfl
  have hc : (S.image G.T.right).card = S.card := Finset.card_image_of_injective _ G.T.right.injective
  rw [himg] at hc
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G.D))
    (p := fun z => G.row z = true)
  have hf : (Finset.univ.filter fun a => ¬ (G.row a = true)) = Finset.univ.filter fun z => G.row z = false := by
    ext z; simp
  rw [hf, Finset.card_univ, ← hc] at this
  omega

theorem nRet_le : nRet G ≤ numEdges G := by
  classical
  have I0 : ThreadWalk.Inv G.T G.row (id : G.D → G.D) none G.d0 (tauPath G.T G.d0 (nRet G)) :=
    ThreadWalk.inv_start G.T G.plane G.inv G.fix G.row G.hrow G.hbip id Function.injective_id G.hd0
      fun i hi hin => (nRet_min G hi hin).1
  have hsub : (tauPath G.T G.d0 (nRet G)).toFinset ⊆ Finset.univ.filter fun z => G.row z = true := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact I0.rowL z (List.mem_cons_of_mem _ (List.mem_toFinset.mp hz))
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup I0.nodup] at h1
  have h2 := card_rows G
  have hl : (tauPath G.T G.d0 (nRet G)).length = nRet G := by simp [tauPath]
  unfold numEdges
  omega

theorem weight0_le : weight0 G ≤ 3 * numEdges G := by
  have h := weight_le G.T (id : G.D → G.D) (G.d0 :: tauPath G.T G.d0 (nRet G))
  have hl : (tauPath G.T G.d0 (nRet G)).length = nRet G := by simp [tauPath]
  simp only [List.length_cons, hl, Nat.add_sub_cancel] at h
  unfold weight0
  have := nRet_le G
  omega

/-- **The walk ends after at most `3 |E|` moves.** -/
theorem walk_ends : ∃ N ≤ 3 * numEdges G, (walk G N).Ended ∧ ∀ k < N, ¬ (walk G k).Ended := by
  classical
  have hex : ∃ N, (walk G N).Ended := by
    by_contra h
    push Not at h
    obtain ⟨m, -, hm⟩ := walk_runInv G (weight0 G + 1)
    have := hm fun k _ => h k
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m, -, hm⟩ := walk_runInv G (Nat.find hex)
  have := hm fun k hk => Nat.find_min hex hk
  have := weight0_le G
  omega

end SymPlGH.Paper.Walk
