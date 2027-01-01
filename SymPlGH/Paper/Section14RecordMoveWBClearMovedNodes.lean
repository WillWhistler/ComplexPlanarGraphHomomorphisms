module

public import SymPlGH.Paper.Section14RecordMoveWBClearHang

/-!
# The trees moved by the two passes of the clearing of a white bigon (proof of Theorem 14.10, `Clearing`)

A pass moves the stretch of `L k` onto the edge of `R k` and keeps every other stretch (`passRec_stretchOf_other`).
When the second pass moves a stretch on an edge other than these two, it moves trees of the record before the first
pass, on another edge than the first, so the nodes of the two moved stretches are at most the nodes of all hanging
trees (`wbPasses_moved_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The nodes of a list of hanging trees. -/
def hangNodes (l : List (Bool × RTree)) : ℕ := (l.map fun t => t.2.nodes).sum

/-- The nodes of all hanging trees of a record. -/
def Record.stretchNodes (r : Record) : ℕ := (r.stretches.map fun s => hangNodes s.2).sum

/-- **Two stretches on distinct edges hold at most all the nodes.** -/
theorem lookup_two_nodes : ∀ (ss : List (ℕ × List (Bool × RTree))), (ss.map Prod.fst).Nodup → ∀ {a b : ℕ}, a ≠ b →
    hangNodes ((ss.lookup a).getD []) + hangNodes ((ss.lookup b).getD []) ≤ (ss.map fun s => hangNodes s.2).sum
  | [], _, _, _, _ => by simp [hangNodes]
  | ⟨k, l⟩ :: ss, hnd, a, b, hab => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := lookup_two_nodes ss hnd.2 hab
    have hnone : ∀ c, c = k → ss.lookup c = none := by
      intro c hc
      cases hl : ss.lookup c with
      | none => rfl
      | some m =>
        exfalso; apply hnd.1
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
        rw [← hc, e]; simp
    have hone : ∀ c, hangNodes ((ss.lookup c).getD []) ≤ (ss.map fun s => hangNodes s.2).sum := by
      intro c
      cases hl : ss.lookup c with
      | none => simp [hangNodes]
      | some m =>
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
        rw [e]; simp; omega
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = k
    · have hb : b ≠ k := fun h => hab (ha.trans h.symm)
      have hba : (b == k) = false := by simp [hb]
      have haa : (a == k) = true := by simp [ha]
      simp only [List.lookup, haa, hba, Option.getD_some]
      have := hone b
      omega
    · have hab' : (a == k) = false := by simp [ha]
      by_cases hb : b = k
      · have hbb : (b == k) = true := by simp [hb]
        simp only [List.lookup, hab', hbb, Option.getD_some]
        have := hone a
        omega
      · have hbb : (b == k) = false := by simp [hb]
        simp only [List.lookup, hab', hbb]
        omega

/-- Moving one stretch keeps the stretches on the other edges. -/
theorem moveStretch_lookup_other (ss : List (ℕ × List (Bool × RTree))) {src dst c : ℕ} (hs : c ≠ src) (hd : c ≠ dst) :
    (moveStretch ss src dst).lookup c = ss.lookup c := by
  unfold moveStretch
  have key : ∀ (l : List (ℕ × List (Bool × RTree))) (M : List (ℕ × List (Bool × RTree))),
      M.lookup c = none →
      (l.map (fun s => (s.1, if s.1 = src then [] else s.2 ++
          if s.1 = dst then (ss.lookup src).getD [] else [])) ++ M).lookup c = l.lookup c := by
    intro l M hM
    induction l with
    | nil => simpa using hM
    | cons a l ih =>
      obtain ⟨k, v⟩ := a
      by_cases hk : c = k
      · subst hk
        have hcc : (c == c) = true := by simp
        simp only [List.map_cons, List.cons_append, List.lookup, hcc, if_neg hs, if_neg hd, List.append_nil]
      · have hcc : (c == k) = false := by simp [hk]
        simp only [List.map_cons, List.cons_append, List.lookup, hcc]
        exact ih
  apply key
  split_ifs
  · rfl
  · have hcd : (c == dst) = false := by simp [hd]
    simp [List.lookup, hcd]

/-- **A pass keeps the stretches on the edges other than `L k` and `R k`.** -/
theorem passRec_stretchOf_other (r : Record) (k c : ℕ) (h₁ : c ≠ r.graph.L k) (h₂ : c ≠ r.graph.R k) :
    (r.passRec k).stretchOf c = r.stretchOf c := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]
  · unfold Record.stretchOf
    rw [passRec_stretches h, moveStretch_lookup_other _ h₁ h₂]

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem passAuto_stretchOf_other (r : Record) (k i c : ℕ) (h₁ : c ≠ r.graph.L k) (h₂ : c ≠ r.graph.R k) :
    (r.passAuto ops k i).stretchOf c = r.stretchOf c := by
  unfold Record.passAuto
  split
  · exact passRec_stretchOf_other r k c h₁ h₂
  · exact passRec_stretchOf_other (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))) k c h₁ h₂

theorem wbPassFirst_stretchOf_other (r : Record) (k i c : ℕ) (h₁ : c ≠ r.graph.L k) (h₂ : c ≠ r.graph.R k) :
    (r.wbPassFirst ops k i).stretchOf c = r.stretchOf c := by
  unfold Record.wbPassFirst
  split
  · rfl
  · exact passAuto_stretchOf_other ops r k i c h₁ h₂

/-- **The two moved stretches hold at most all the nodes of the hanging trees** when the second moves the stretch
of an edge other than the two edges of the first. -/
theorem wbPasses_moved_nodes (r : Record) (k₁ k₂ i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup)
    (h₁ : r.graph.L k₂ ≠ r.graph.L k₁) (h₂ : r.graph.L k₂ ≠ r.graph.R k₁)
    (hg : (r.wbPassFirst ops k₁ i).graph = r.graph) :
    hangNodes (r.passFz k₁) + hangNodes ((r.wbPassFirst ops k₁ i).passFz k₂) ≤ r.stretchNodes := by
  have e : (r.wbPassFirst ops k₁ i).passFz k₂ = r.passFz k₂ := by
    show (r.wbPassFirst ops k₁ i).stretchOf ((r.wbPassFirst ops k₁ i).graph.L k₂) = r.stretchOf (r.graph.L k₂)
    rw [hg]
    exact wbPassFirst_stretchOf_other ops r k₁ i _ h₁ h₂
  rw [e]
  exact lookup_two_nodes r.stretches hnd h₁.symm

end Ops

end SymPlGH.Paper.Section14Record
