module

public import PlanarHom.PlanarRibbons
public import PlanarHom.RankOne
public import PlanarHom.TwoTerminalParallelDegree

/-!
# Incidence degrees after two-terminal insertion

Every host edge receives a private copy of the inserted gadget's
internal vertices and edges. The degree of such a private vertex is
exactly its degree inside the original gadget.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {V E I F : Type*} [Fintype E] [Fintype F]

noncomputable section

local instance (priority := 10000) (α : Type*) : DecidableEq α :=
  Classical.decEq α

private theorem degree_eq_endpoint_sum {W T : Type*}
    [Fintype T] (G : MultiGraph W T) (v : W) :
    G.degree v =
      ∑ e : T, ((if G.src e = v then 1 else 0) +
        (if G.dst e = v then 1 else 0)) := by
  classical
  rw [degree, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_add_distrib).symm

omit [Fintype E] [Fintype F] in
private theorem insertVertex_indicator (G : MultiGraph V E)
    (e : E) (x : Bool ⊕ I) (v : V) :
    (if G.insertVertex e x = Sum.inl v then 1 else 0) =
      (if G.src e = v ∧ x = Sum.inl false then 1 else 0) +
      (if G.dst e = v ∧ x = Sum.inl true then 1 else 0) := by
  cases x with
  | inl b => cases b <;> simp [insertVertex]
  | inr i => simp [insertVertex]

omit [Fintype E] in
private theorem insertVertex_end_sum (G : MultiGraph V E)
    (K : TwoTerminal I F) (e : E) (v : V) :
    (∑ f : F,
      ((if G.insertVertex e (K.src f) = Sum.inl v then 1 else 0) +
       (if G.insertVertex e (K.dst f) = Sum.inl v then 1 else 0))) =
      (if G.src e = v then K.degree (Sum.inl false) else 0) +
      (if G.dst e = v then K.degree (Sum.inl true) else 0) := by
  classical
  rw [degree_eq_endpoint_sum K (Sum.inl false),
    degree_eq_endpoint_sum K (Sum.inl true)]
  simp_rw [insertVertex_indicator]
  by_cases hs : G.src e = v
  · by_cases ht : G.dst e = v
    · simp [hs, ht, Finset.sum_add_distrib,
        Nat.add_assoc, Nat.add_left_comm]
    · simp [hs, ht, Finset.sum_add_distrib]
  · by_cases ht : G.dst e = v
    · simp [hs, ht, Finset.sum_add_distrib]
    · simp [hs, ht]

omit [Fintype E] [Fintype F] in
private theorem insert_src_eq_private_iff
    (G : MultiGraph V E) (K : TwoTerminal I F)
    (e : E) (i : I) (p : E × F) :
    (G.insert K).src p = Sum.inr (e, i) ↔
      p.1 = e ∧ K.src p.2 = Sum.inr i := by
  cases h : K.src p.2 with
  | inl b => cases b <;> simp [insert, insertVertex, h]
  | inr j => simp [insert, insertVertex, h, Prod.mk.injEq]

omit [Fintype E] [Fintype F] in
private theorem insert_dst_eq_private_iff
    (G : MultiGraph V E) (K : TwoTerminal I F)
    (e : E) (i : I) (p : E × F) :
    (G.insert K).dst p = Sum.inr (e, i) ↔
      p.1 = e ∧ K.dst p.2 = Sum.inr i := by
  cases h : K.dst p.2 with
  | inl b => cases b <;> simp [insert, insertVertex, h]
  | inr j => simp [insert, insertVertex, h, Prod.mk.injEq]

theorem insert_degree_private (G : MultiGraph V E)
    (K : TwoTerminal I F) (e : E) (i : I) :
    (G.insert K).degree (Sum.inr (e, i)) =
      K.degree (Sum.inr i) := by
  classical
  unfold degree
  apply congrArg₂ Nat.add
  · apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact ((insert_src_eq_private_iff G K e i p).mp hp).2
    · intro p hp q hq h
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp hq
      have hp0 := ((insert_src_eq_private_iff G K e i p).mp hp).1
      have hq0 := ((insert_src_eq_private_iff G K e i q).mp hq).1
      exact Prod.ext (hp0.trans hq0.symm) h
    · intro f hf
      refine ⟨(e, f), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hf ⊢
      exact (insert_src_eq_private_iff G K e i (e, f)).mpr ⟨rfl, hf⟩
  · apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact ((insert_dst_eq_private_iff G K e i p).mp hp).2
    · intro p hp q hq h
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hp hq
      have hp0 := ((insert_dst_eq_private_iff G K e i p).mp hp).1
      have hq0 := ((insert_dst_eq_private_iff G K e i q).mp hq).1
      exact Prod.ext (hp0.trans hq0.symm) h
    · intro f hf
      refine ⟨(e, f), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hf ⊢
      exact (insert_dst_eq_private_iff G K e i (e, f)).mpr ⟨rfl, hf⟩

theorem insert_degree_old (G : MultiGraph V E)
    (K : TwoTerminal I F) (v : V) :
    (G.insert K).degree (Sum.inl v) =
      ∑ e : E,
        ((if G.src e = v then K.degree (Sum.inl false) else 0) +
         (if G.dst e = v then K.degree (Sum.inl true) else 0)) := by
  classical
  rw [degree_eq_endpoint_sum (G.insert K) (Sum.inl v),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ f : F,
    ((if G.insertVertex e (K.src f) = Sum.inl v then 1 else 0) +
     (if G.insertVertex e (K.dst f) = Sum.inl v then 1 else 0))) = _
  exact insertVertex_end_sum G K e v

theorem insert_evenDegree_of_oddType
    (G : MultiGraph V E) (K : TwoTerminal I F)
    (hG : ∀ v : V, Even (G.degree v))
    (hK : TwoTerminal.OddType K) :
    ∀ v : V ⊕ (E × I),
      Even ((G.insert K).degree v) := by
  intro v
  cases v with
  | inl old =>
      rw [insert_degree_old]
      let kterm (e : E) : ℕ :=
        (if G.src e = old then K.degree (Sum.inl false) else 0) +
        (if G.dst e = old then K.degree (Sum.inl true) else 0)
      let gterm (e : E) : ℕ :=
        (if G.src e = old then 1 else 0) +
        (if G.dst e = old then 1 else 0)
      have hleft : K.degree (Sum.inl false) % 2 = 1 :=
        Nat.odd_iff.mp (hK.1 false)
      have hright : K.degree (Sum.inl true) % 2 = 1 :=
        Nat.odd_iff.mp (hK.1 true)
      have hterm (e : E) : kterm e % 2 = gterm e % 2 := by
        by_cases hs : G.src e = old <;>
          by_cases ht : G.dst e = old <;>
          simp [kterm, gterm, hs, ht, Nat.add_mod,
            hleft, hright]
      have hsum : (∑ e : E, kterm e) % 2 =
          (∑ e : E, gterm e) % 2 := by
        calc
          _ = (∑ e : E, kterm e % 2) % 2 :=
            Finset.sum_nat_mod _ _ _
          _ = (∑ e : E, gterm e % 2) % 2 := by
            congr 1
            apply Finset.sum_congr rfl
            intro e _
            exact hterm e
          _ = _ := (Finset.sum_nat_mod _ _ _).symm
      have hhost : Even (∑ e : E, gterm e) := by
        simpa only [degree_eq_endpoint_sum G old] using hG old
      exact Nat.even_iff.mpr (hsum.trans (Nat.even_iff.mp hhost))
  | inr fresh =>
      rcases fresh with ⟨e, i⟩
      rw [insert_degree_private]
      exact hK.2 i

theorem insert_evenDegree_of_evenType
    (G : MultiGraph V E) (K : TwoTerminal I F)
    (hK : ∀ v : Bool ⊕ I, Even (K.degree v)) :
    ∀ v : V ⊕ (E × I),
      Even ((G.insert K).degree v) := by
  intro v
  cases v with
  | inl old =>
      rw [insert_degree_old]
      apply Finset.even_sum
      intro e _
      have hs : Even (if G.src e = old then
          K.degree (Sum.inl false) else 0) := by
        by_cases h : G.src e = old <;> simp [h, hK]
      have ht : Even (if G.dst e = old then
          K.degree (Sum.inl true) else 0) := by
        by_cases h : G.dst e = old <;> simp [h, hK]
      exact hs.add ht
  | inr fresh =>
      rcases fresh with ⟨e, i⟩
      rw [insert_degree_private]
      exact hK (Sum.inr i)

theorem insert_parallel_odd_gadgets_evenDegree
    {J H : Type*} [Fintype H]
    (G : MultiGraph V E)
    (K : TwoTerminal I F) (L : TwoTerminal J H)
    (hK : TwoTerminal.OddType K)
    (hL : TwoTerminal.OddType L) :
    ∀ v : V ⊕ (E × (I ⊕ J)),
      Even ((G.insert (K.parallel L)).degree v) :=
  G.insert_evenDegree_of_evenType (K.parallel L)
    (TwoTerminal.parallel_evenDegree_of_oddType K L hK hL)

end
end PlanarHom.MultiGraph
