module

public import SymPlGH.Decision.Negative.Candidate

/-!
# The finite check of a candidate is primitive recursive

See Lemma 39.6. Every clause of `Cand.Valid` is a bounded test on lists and numbers;
the Euler test is `MapTables.planar_primrec`.
-/

@[expose] public section

namespace SymPlGH.Decision.Negative

open SymPlGH.Decision.MapTables Primrec

namespace Cand

theorem k_primrec : Primrec Cand.k := Primrec.fst
theorem edges_primrec : Primrec Cand.edges := Primrec.fst.comp Primrec.snd
theorem sorts_primrec : Primrec Cand.sorts := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
theorem rot_primrec : Primrec Cand.rot :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
theorem cols_primrec : Primrec Cand.cols :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem m_primrec : Primrec Cand.m := list_length.comp edges_primrec

theorem D_primrec : Primrec Cand.D :=
  (nat_mul.comp (const 2) (nat_add.comp m_primrec (const 2))).of_eq fun _ => rfl

theorem pairN_primrec : Primrec pairN :=
  (Primrec.ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
    (nat_add.comp .id (const 1)) (nat_sub.comp .id (const 1))).of_eq fun _ => rfl

theorem pairTable_primrec : Primrec Cand.pairTable :=
  (list_map (list_range.comp D_primrec) (pairN_primrec.comp snd).to₂).of_eq fun _ => rfl

theorem hostN_primrec : Primrec₂ Cand.hostN := by
  have e : Primrec fun p : Cand × ℕ => p.1.edges.getD (p.2 / 2) (0, 0) :=
    (list_getD (0, 0)).comp (edges_primrec.comp fst) (nat_div.comp snd (const 2))
  have even : PrimrecPred fun p : Cand × ℕ => p.2 % 2 = 0 :=
    Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0)
  have inner : PrimrecPred fun p : Cand × ℕ => p.2 / 2 < p.1.m :=
    nat_lt.comp (nat_div.comp snd (const 2)) (m_primrec.comp fst)
  have a : Primrec fun p : Cand × ℕ => if p.2 % 2 = 0 then (p.1.edges.getD (p.2 / 2) (0, 0)).1
      else (p.1.edges.getD (p.2 / 2) (0, 0)).2 := Primrec.ite even (fst.comp e) (snd.comp e)
  have b : Primrec fun p : Cand × ℕ => if p.2 % 2 = 0 then p.1.k + 2 else p.2 / 2 - p.1.m :=
    Primrec.ite even (nat_add.comp (k_primrec.comp fst) (const 2))
      (nat_sub.comp (nat_div.comp snd (const 2)) (m_primrec.comp fst))
  exact (Primrec.ite inner a b).of_eq fun p => by simp only [Cand.hostN]

theorem orbitList_primrec : Primrec₂ Cand.orbitList := by
  have it : Primrec₂ fun (p : Cand × ℕ) (i : ℕ) => (entry p.1.rot)^[i] p.2 :=
    nat_iterate (f := fun q : (Cand × ℕ) × ℕ => q.2) (g := fun q => q.1.2)
      (h := fun q x => entry q.1.1.rot x) snd (snd.comp fst)
      (entry_primrec.comp (rot_primrec.comp (fst.comp (fst.comp fst))) snd).to₂
  exact (list_map (list_range.comp (D_primrec.comp fst)) it).of_eq fun _ => rfl

/-- **The finite check is primitive recursive.** -/
theorem valid_primrec : PrimrecPred Cand.Valid := by
  have c1 : PrimrecPred fun c : Cand => ∀ p ∈ c.edges, p.1 < c.k + 2 ∧ p.2 < c.k + 2 := by
    have r : PrimrecRel fun (p : ℕ × ℕ) (c : Cand) => p.1 < c.k + 2 ∧ p.2 < c.k + 2 :=
      (nat_lt.comp (fst.comp fst) (nat_add.comp (k_primrec.comp snd) (const 2))).and
        (nat_lt.comp (snd.comp fst) (nat_add.comp (k_primrec.comp snd) (const 2)))
    exact (r.forall_mem_list.comp edges_primrec .id).of_eq fun _ => Iff.rfl
  have c2 : PrimrecPred fun c : Cand => c.rot.length = c.D :=
    Primrec.eq.comp (list_length.comp rot_primrec) D_primrec
  have c3 : PrimrecPred fun c : Cand => ∀ d < c.D, entry c.rot d < c.D := by
    have r : PrimrecRel fun (d : ℕ) (c : Cand) => entry c.rot d < c.D :=
      nat_lt.comp (entry_primrec.comp (rot_primrec.comp snd) fst) (D_primrec.comp snd)
    exact ((allBelow r).comp D_primrec .id).of_eq fun _ => Iff.rfl
  have c4 : PrimrecPred fun c : Cand =>
      ∀ d < c.D, ∀ d' < c.D, entry c.rot d = entry c.rot d' → d = d' := by
    have r0 : PrimrecRel fun (d' : ℕ) (p : ℕ × Cand) =>
        entry p.2.rot p.1 = entry p.2.rot d' → p.1 = d' := by
      have h1 : PrimrecPred fun q : ℕ × (ℕ × Cand) =>
          entry q.2.2.rot q.2.1 = entry q.2.2.rot q.1 :=
        Primrec.eq.comp (entry_primrec.comp (rot_primrec.comp (snd.comp snd)) (fst.comp snd))
          (entry_primrec.comp (rot_primrec.comp (snd.comp snd)) fst)
      have h2 : PrimrecPred fun q : ℕ × (ℕ × Cand) => q.2.1 = q.1 :=
        Primrec.eq.comp (fst.comp snd) fst
      exact (h1.not.or h2).of_eq fun q => by
        constructor
        · rintro (h | h) e
          · exact absurd e h
          · exact h
        · intro h
          by_cases e : entry q.2.2.rot q.2.1 = entry q.2.2.rot q.1
          · exact .inr (h e)
          · exact .inl e
    have r1 : PrimrecRel fun (d : ℕ) (c : Cand) =>
        ∀ d' < c.D, entry c.rot d = entry c.rot d' → d = d' :=
      ((allBelow r0).comp (D_primrec.comp snd) (fst.pair snd)).of_eq fun _ => Iff.rfl
    exact ((allBelow r1).comp D_primrec .id).of_eq fun _ => Iff.rfl
  have c5 : PrimrecPred fun c : Cand =>
      ∀ a < c.D, ∀ b < c.D, b ∈ c.orbitList a ↔ c.hostN a = c.hostN b := by
    have mem : PrimrecRel fun (n : ℕ) (xs : List ℕ) => n ∈ xs :=
      (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun _ => by simp
    have r0 : PrimrecRel fun (b : ℕ) (p : ℕ × Cand) =>
        (b ∈ p.2.orbitList p.1 ↔ p.2.hostN p.1 = p.2.hostN b) := by
      have h1 := (primrecPred_iff_primrec_decide.mp
        (mem.comp fst (orbitList_primrec.comp (snd.comp snd) (fst.comp snd))))
      have h2 := (primrecPred_iff_primrec_decide.mp
        (Primrec.eq.comp (hostN_primrec.comp (snd.comp snd) (fst.comp snd))
          (hostN_primrec.comp (snd.comp snd) fst) : PrimrecPred fun q : ℕ × (ℕ × Cand) =>
            q.2.2.hostN q.2.1 = q.2.2.hostN q.1))
      exact (Primrec.eq.comp h1 h2).of_eq fun q => by simp only [decide_eq_decide]
    have r1 : PrimrecRel fun (a : ℕ) (c : Cand) =>
        ∀ b < c.D, (b ∈ c.orbitList a ↔ c.hostN a = c.hostN b) :=
      ((allBelow r0).comp (D_primrec.comp snd) (fst.pair snd)).of_eq fun _ => Iff.rfl
    exact ((allBelow r1).comp D_primrec .id).of_eq fun _ => Iff.rfl
  have c6 : PrimrecPred fun c : Cand => Planar c.D c.rot c.pairTable :=
    planar_primrec.comp (D_primrec.pair (rot_primrec.pair pairTable_primrec))
  exact (c1.and (c2.and (c3.and (c4.and (c5.and c6))))).of_eq fun _ => Iff.rfl

end Cand

end SymPlGH.Decision.Negative
