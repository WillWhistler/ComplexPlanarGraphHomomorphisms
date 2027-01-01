module

public import PlanarHom.PlanarStretch
public import PlanarHom.PlanarTransport
public import PlanarHom.RankOne

/-!
# Degrees under edge stretching

Each old vertex keeps its incidence degree. Each new vertex lies inside
one path and has one incoming and one outgoing edge occurrence.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {V E : Type*} [Fintype E]

omit [Fintype E] in
private theorem stretchSrc_eq_old_iff
    (G : MultiGraph V E) (n : ℕ) (v : V)
    (p : E × Fin (n+1)) :
    G.stretchSrc n p = Sum.inl v ↔
      p.2 = 0 ∧ G.src p.1 = v := by
  by_cases hk : p.2.val = 0
  · have hk' : p.2 = 0 := Fin.ext hk
    simp [stretchSrc, hk']
  · have hk' : p.2 ≠ 0 := by
      intro h
      exact hk (congrArg Fin.val h)
    simp [stretchSrc, hk, hk']

omit [Fintype E] in
private theorem stretchDst_eq_old_iff
    (G : MultiGraph V E) (n : ℕ) (v : V)
    (p : E × Fin (n+1)) :
    G.stretchDst n p = Sum.inl v ↔
      p.2 = Fin.last n ∧ G.dst p.1 = v := by
  by_cases hk : p.2.val = n
  · have hk' : p.2 = Fin.last n := Fin.ext hk
    simp [stretchDst, hk']
  · have hk' : p.2 ≠ Fin.last n := by
      intro h
      exact hk (congrArg Fin.val h)
    simp [stretchDst, hk, hk']

omit [Fintype E] in
private theorem stretchSrc_eq_private_iff
    (G : MultiGraph V E) (n : ℕ) (e : E) (k : Fin n)
    (p : E × Fin (n+1)) :
    G.stretchSrc n p = Sum.inr (e, k) ↔
      p.1 = e ∧ p.2 = k.succ := by
  by_cases hzero : p.2.val = 0
  · have hne : p.2 ≠ k.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [stretchSrc, hzero, hne]
  · constructor
    · intro h
      have hp : (p.1, (⟨p.2.val - 1, by omega⟩ : Fin n)) =
          (e, k) := by
        simpa [stretchSrc, hzero] using h
      refine ⟨congrArg Prod.fst hp, Fin.ext ?_⟩
      have hk := congrArg (fun x : E × Fin n => x.2.val) hp
      simp only [Fin.val_succ] at hk ⊢
      omega
    · rintro ⟨rfl, hp⟩
      rcases p with ⟨pe, pi⟩
      cases hp
      simp [stretchSrc]

omit [Fintype E] in
private theorem stretchDst_eq_private_iff
    (G : MultiGraph V E) (n : ℕ) (e : E) (k : Fin n)
    (p : E × Fin (n+1)) :
    G.stretchDst n p = Sum.inr (e, k) ↔
      p.1 = e ∧ p.2 = k.castSucc := by
  by_cases hlast : p.2.val = n
  · have hne : p.2 ≠ k.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [stretchDst, hlast, hne]
  · constructor
    · intro h
      have hp : (p.1, (⟨p.2.val, by omega⟩ : Fin n)) =
          (e, k) := by
        simpa [stretchDst, hlast] using h
      refine ⟨congrArg Prod.fst hp, Fin.ext ?_⟩
      exact congrArg (fun x : E × Fin n => x.2.val) hp
    · rintro ⟨rfl, hp⟩
      rcases p with ⟨pe, pi⟩
      cases hp
      simp [stretchDst, Nat.ne_of_lt k.isLt]

theorem stretch_degree_old (G : MultiGraph V E) (n : ℕ) (v : V) :
    (G.stretch n).degree (Sum.inl v) = G.degree v := by
  classical
  unfold degree
  apply congrArg₂ Nat.add
  ·
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact ((stretchSrc_eq_old_iff G n v p).mp hp).2
    · intro p hp q hq h
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp hq
      have hp0 := ((stretchSrc_eq_old_iff G n v p).mp
        hp).1
      have hq0 := ((stretchSrc_eq_old_iff G n v q).mp
        hq).1
      exact Prod.ext h (hp0.trans hq0.symm)
    · intro e he
      refine ⟨(e, 0), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at he ⊢
      simpa [stretch, stretchSrc] using he
  ·
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact ((stretchDst_eq_old_iff G n v p).mp hp).2
    · intro p hp q hq h
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp hq
      have hp0 := ((stretchDst_eq_old_iff G n v p).mp
        hp).1
      have hq0 := ((stretchDst_eq_old_iff G n v q).mp
        hq).1
      exact Prod.ext h (hp0.trans hq0.symm)
    · intro e he
      refine ⟨(e, Fin.last n), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at he ⊢
      simpa [stretch, stretchDst, Fin.val_last] using he

theorem stretch_degree_private (G : MultiGraph V E)
    (n : ℕ) (e : E) (k : Fin n) :
    (G.stretch n).degree (Sum.inr (e, k)) = 2 := by
  classical
  unfold degree
  rw [show (2 : ℕ) = 1 + 1 by norm_num]
  apply congrArg₂ Nat.add
  · apply Finset.card_eq_one.mpr
    refine ⟨(e, k.succ), ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    change G.stretchSrc n p = Sum.inr (e, k) ↔
      p = (e, k.succ)
    rw [stretchSrc_eq_private_iff]
    exact ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

  · apply Finset.card_eq_one.mpr
    refine ⟨(e, k.castSucc), ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    change G.stretchDst n p = Sum.inr (e, k) ↔
      p = (e, k.castSucc)
    rw [stretchDst_eq_private_iff]
    exact ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem stretch_evenDegree (G : MultiGraph V E) (n : ℕ)
    (h : ∀ v : V, Even (G.degree v)) :
    ∀ v : V ⊕ (E × Fin n), Even ((G.stretch n).degree v) := by
  intro v
  cases v with
  | inl old => simpa [stretch_degree_old] using h old
  | inr p =>
      rcases p with ⟨e, k⟩
      rw [stretch_degree_private]
      exact even_two

theorem IncidenceEquiv.degree_eq {W F : Type*}
    [Fintype F] {G : MultiGraph V E} {H : MultiGraph W F}
    (i : IncidenceEquiv G H) (v : V) :
    H.degree (i.vertex v) = G.degree v := by
  classical
  unfold degree
  apply congrArg₂ Nat.add
  · apply Finset.card_bij (fun f _ => i.edge.symm f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have h := i.src_eq (i.edge.symm f)
      rw [i.edge.apply_symm_apply] at h
      exact i.vertex.injective (h.symm.trans hf)
    · intro f hf g hg h
      exact i.edge.symm.injective h
    · intro e he
      refine ⟨i.edge e, ?_, i.edge.symm_apply_apply e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa [i.src_eq] using congrArg i.vertex he
  · apply Finset.card_bij (fun f _ => i.edge.symm f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have h := i.dst_eq (i.edge.symm f)
      rw [i.edge.apply_symm_apply] at h
      exact i.vertex.injective (h.symm.trans hf)
    · intro f hf g hg h
      exact i.edge.symm.injective h
    · intro e he
      refine ⟨i.edge e, ?_, i.edge.symm_apply_apply e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa [i.dst_eq] using congrArg i.vertex he

end PlanarHom.MultiGraph
