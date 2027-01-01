module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStringOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsNormPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreMerge

/-!
# The port of a written string carries the occurrences of an old node to the ports of its items (proof of
Lemma 14.23, Lemma 14.40, the occurrences)

The node of the string of a list of items written by `pushAll` has the occurrences of the nodes before it in its
pieces, each moved by the letters of the pieces before it (`StrInv`); a piece is the node of its item, or the dual
written for an item read against its node, whose port carries the occurrences to the dual port of the node
(`portEq_dualNode`). So the port of the string and the ports of the items carry the occurrences of an old node to
each other, with as many letters (`portEq_pushAll`). Along a stretch whose trees of the left side get the nodes of
their strings (`leftNodes`), the near sides of their crossings with the items of the trees of the right side carry the
occurrences to the contour of the stretch (`portEq_stretchNear`), and the far sides to the dual of the contour of the
trees of the left side (`portEq_stretchFar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **Port relations of lists of as many ports, port by port.** -/
theorem portEq_of_pointwise {q : ℕ} : ∀ (A B : List (ℕ × Bool)) (hl : A.length = B.length),
    (∀ j (hj : j < A.length), PortEq Cat ws q [A[j]] [B[j]'(hl ▸ hj)]) → PortEq Cat ws q A B
  | [], [], _, _ => PortEq.refl _ _
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)
  | a :: A, b :: B, hl, h => by
    have h0 := h 0 (by simp)
    have ih := portEq_of_pointwise A B (by simpa using hl) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      simpa only [List.getElem_cons_succ] using this
    simpa using h0.append ih

/-- The port of a string and the ports of its pieces carry the occurrences of an old node to each other. -/
theorem StrInv.portEq_pieces {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} {off : ℕ → ℕ}
    (I : StrInv Cat ws n₀ s Dn C off) {q : ℕ} (hq : q < n₀) (hqw : q < ws.length) :
    PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws s.2, false)] (piecePorts Cat ws Dn) := by
  have hnC : q ∉ C := fun h => by have := (I.cLt q h).1; omega
  have hlen : Cat.pLen ws [(Cat.flatAddr ws s.2, false)] = Cat.pLen ws (piecePorts Cat ws Dn) := by
    rw [pLen_one]; exact I.plen
  refine ⟨⟨fun L w R kd hW hk => ?_, hlen⟩, ⟨fun L w R kd hW hk => ?_, hlen.symm⟩⟩
  · have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons _ t => simp at hW
    subst hL
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, -⟩ := hW
    rcases (I.char q hqw kd).mp hk with ⟨h, -⟩ | ⟨L₀, w', R₀, kd', hW', hk', rfl⟩
    · exact absurd h hnC
    · refine ⟨L₀, w', R₀, kd', hW', hk', fun p _ => ?_⟩
      simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, PlusCatalogue.occPos]
      split <;> simp <;> omega
  · refine ⟨[], (Cat.flatAddr ws s.2, false), [], (Cat.pLen ws L + kd.1, kd.2),
      by simp, (I.char q hqw _).mpr (.inr ⟨L, w, R, kd, hW, hk, rfl⟩), fun p _ => ?_⟩
    simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, PlusCatalogue.occPos]
    split <;> simp <;> omega

/-- **The port of a written string carries the occurrences of an old node to the ports of its items**, and back,
with as many letters (see the head of the file). -/
theorem portEq_pushAll (hF : Cat.FlatCat) (hB : Backward ws) {ws₀ : WordProgram} (hB₀ : Backward ws₀)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < ws₀.length) (hext : ∃ more, ws = (pushAll ws₀ l).2 ++ more)
    {Pn : ℕ} (hP : (pushAll ws₀ l).1 = some Pn) {q : ℕ} (hq : q < ws₀.length) :
    PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws Pn, false)] (l.map fun x => (Cat.flatAddr ws x.1, x.2)) := by
  obtain ⟨C, off, I⟩ := pushAll_strInv (Cat := Cat) hF hB hB₀ l hl hext Pn hP
  obtain ⟨more, hmore⟩ := hext
  obtain ⟨⟨m₁, hm₁⟩, -, -, -, -⟩ := pushAll_spec hB₀ l hl
  have hqw : q < ws.length := by rw [hmore, hm₁]; simp; omega
  refine (I.portEq_pieces hq hqw).trans ?_
  obtain ⟨hpl, hspec⟩ := pushAllPieces_spec hB₀ l hl
  refine portEq_of_pointwise _ _ (by simp [piecePorts, hpl]) fun j hj => ?_
  have hj' : j < l.length := by simpa [piecePorts, hpl] using hj
  obtain ⟨hf, ht, -, -⟩ := hspec j hj'
  have e1 : (piecePorts Cat ws (pushAllPieces ws₀ l))[j] =
      (Cat.flatAddr ws ((pushAllPieces ws₀ l).getD j 0), false) := by
    rw [List.getD_eq_getElem _ _ (show j < (pushAllPieces ws₀ l).length by rw [hpl]; exact hj')]
    simp [piecePorts]
  have e2 : (l.map fun x => (Cat.flatAddr ws x.1, x.2))[j]'(by simpa using hj') =
      (Cat.flatAddr ws (l.getD j (0, false)).1, (l.getD j (0, false)).2) := by
    rw [List.getD_eq_getElem _ _ hj']
    simp
  rw [e1, e2]
  cases hb : (l.getD j (0, false)).2 with
  | false => rw [hf hb]; exact PortEq.refl _ _
  | true =>
    obtain ⟨h1, h2, h3⟩ := ht hb
    have hx : (l.getD j (0, false)).1 < ws₀.length := by
      apply hl; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
    have h3' : ws.getD ((pushAllPieces ws₀ l).getD j 0) .empty = .dual (l.getD j (0, false)).1 := by
      rw [hmore, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, ← List.getD_eq_getElem?_getD, h3]
    exact portEq_dualNode hF hB hqw (by rw [hmore, List.length_append]; omega) (by omega) h3' (by omega)

theorem pushAll_none {ws₀ : WordProgram} {l : List (ℕ × Bool)} (h : (pushAll ws₀ l).1 = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => simp [pushAll] at h

/-! ## Along a stretch -/

theorem sbStretchCross_right_rg {f : Bool × RTree} {fs : List (Bool × RTree)} {keys : List ℕ} {ns : List (Option ℕ)}
    (h : f.1 = true) : sbStretchCross (f :: fs) keys ns = sbStretchCross fs keys ns := by
  simp [sbStretchCross, h]

theorem sbStretchCross_left_tail_rg {f : Bool × RTree} {fs : List (Bool × RTree)} {keys : List ℕ} {n : Option ℕ}
    {ns : List (Option ℕ)} {x : ℕ × RTree} (h : f.1 = false) (hx : x ∈ sbStretchCross fs keys.tail ns) :
    x ∈ sbStretchCross (f :: fs) keys (n :: ns) := by
  unfold sbStretchCross
  simp only [h, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
  cases n with
  | none => exact hx
  | some p => exact List.mem_cons_of_mem _ hx

theorem sbStretchCross_left_head_rg {f : Bool × RTree} {fs : List (Bool × RTree)} {keys : List ℕ} {n : Option ℕ}
    {ns : List (Option ℕ)} {p : ℕ} (h : f.1 = false) (hn : n = some p) :
    (0, RTree.crossing (keys.headD 0) p true (.equality .nil)) ∈ sbStretchCross (f :: fs) keys (n :: ns) := by
  subst hn
  simp [sbStretchCross, h]

section Stretch

variable (hF : Cat.FlatCat) (hB : Backward ws) (pt : RItem → ℕ × Bool)
include hF hB

/-- **The near sides along a stretch carry the occurrences of an old node to its contour** (see the head of the
file). -/
theorem portEq_stretchNear : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) →
    (fs.filter fun f => !f.1).length ≤ keys.length →
    (∀ f ∈ fs, f.1 = true → f.2.ritems.map pt = f.2.contour.map fun x => (Cat.flatAddr ws x.1, x.2)) →
    (∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys (leftNodes ws₀ fs).1 →
      pt ⟨k, some false, p⟩ = (Cat.flatAddr ws p, false)) →
    ∀ q < ws₀.length, PortEq Cat ws (Cat.flatAddr ws q) ((sbStretchNear fs keys (leftNodes ws₀ fs).1).map pt)
      ((stretchContour fs).map fun x => (Cat.flatAddr ws x.1, x.2))
  | [], _, _, _, _, _, _, _, _, q, _ => by simpa [sbStretchNear, stretchContour] using PortEq.refl (Cat := Cat) (ws := ws) _ []
  | f :: fs, keys, ws₀, hB₀, hlt, hext, hk, hR, hN, q, hq => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    have hR' := fun g (hg : g ∈ fs) => hR g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hext ⊢
      have ih := portEq_stretchNear fs keys ws₀ hB₀ hlt' hext (by simpa [h1] using hk) hR' (fun k p hk => hN k p (by rw [e1, sbStretchCross_right_rg h1]; exact hk)) q hq
      simp only [sbStretchNear, h1, ↓reduceIte, List.map_append, stretchContour, List.flatMap_cons] at ih ⊢
      rw [hR f List.mem_cons_self h1]
      exact (PortEq.refl _ _).append ih
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := hlt f List.mem_cons_self
      obtain ⟨⟨m₁, hm₁⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e1] at hext ⊢
      obtain ⟨more, hmore⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [hf] at hk; simp; omega
      have hkeys : keys ≠ [] := by intro h; simp [h, hf] at hk
      have hhd : keys.headD 0 ∈ keys := by
        cases keys with
        | nil => exact absurd rfl hkeys
        | cons k t => simp
      have hN' : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross fs keys.tail (leftNodes (pushAll ws₀ c).2 fs).1 →
          pt ⟨k, some false, p⟩ = (Cat.flatAddr ws p, false) :=
        fun k p hk => hN k p (by rw [e1]; exact sbStretchCross_left_tail_rg hf hk)
      have ih := portEq_stretchNear fs keys.tail (pushAll ws₀ c).2 hB₁
        (fun g hg x hx => lt_of_lt_of_le (hlt' g hg x hx) hlen₁) ⟨more, hmore⟩ hk' hR' hN' q (by omega)
      simp only [sbStretchNear, hf, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        stretchContour, List.flatMap_cons, List.map_append] at ih ⊢
      cases hP : (pushAll ws₀ c).1 with
      | none =>
        have hc0 : c = [] := pushAll_none hP
        have e : c.map (fun x => (Cat.flatAddr ws x.1, x.2)) = [] := by rw [hc0]; rfl
        rw [e, List.nil_append]
        exact ih
      | some Pn =>
        simp only [List.map_cons]
        rw [hN (keys.headD 0) Pn (by rw [e1]; exact sbStretchCross_left_head_rg hf hP)]
        have hP' := portEq_pushAll (Cat := Cat) hF hB hB₀ c hcl ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩
          hP hq
        have := hP'.append ih
        simpa [← hc] using this

/-- **The far sides along a stretch carry the occurrences of an old node to the dual of the contour of the trees of
its left side** (see the head of the file). -/
theorem portEq_stretchFar : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) →
    (fs.filter fun f => !f.1).length ≤ keys.length →
    (∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys (leftNodes ws₀ fs).1 →
      pt ⟨k, some true, p⟩ = (Cat.flatAddr ws p, true)) →
    ∀ q < ws₀.length, PortEq Cat ws (Cat.flatAddr ws q) ((sbStretchFar fs keys (leftNodes ws₀ fs).1).map pt)
      (dualPorts ((stretchContour (fs.filter fun f => !f.1)).map fun x => (Cat.flatAddr ws x.1, x.2)))
  | [], _, _, _, _, _, _, _, q, _ => by
    simpa [sbStretchFar, stretchContour, dualPorts] using PortEq.refl (Cat := Cat) (ws := ws) _ []
  | f :: fs, keys, ws₀, hB₀, hlt, hext, hk, hN, q, hq => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hext ⊢
      have ih := portEq_stretchFar fs keys ws₀ hB₀ hlt' hext (by simpa [h1] using hk) (fun k p hk => hN k p (by rw [e1, sbStretchCross_right_rg h1]; exact hk)) q hq
      simpa [sbStretchFar, h1] using ih
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := hlt f List.mem_cons_self
      obtain ⟨⟨m₁, hm₁⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e1] at hext ⊢
      obtain ⟨more, hmore⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [hf] at hk; simp; omega
      have hkeys : keys ≠ [] := by intro h; simp [h, hf] at hk
      have hhd : keys.headD 0 ∈ keys := by
        cases keys with
        | nil => exact absurd rfl hkeys
        | cons k t => simp
      have hN' : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross fs keys.tail (leftNodes (pushAll ws₀ c).2 fs).1 →
          pt ⟨k, some true, p⟩ = (Cat.flatAddr ws p, true) :=
        fun k p hk => hN k p (by rw [e1]; exact sbStretchCross_left_tail_rg hf hk)
      have ih := portEq_stretchFar fs keys.tail (pushAll ws₀ c).2 hB₁
        (fun g hg x hx => lt_of_lt_of_le (hlt' g hg x hx) hlen₁) ⟨more, hmore⟩ hk' hN' q (by omega)
      have ef : (f :: fs).filter (fun f => !f.1) = f :: fs.filter fun f => !f.1 := by simp [hf]
      rw [ef]
      simp only [sbStretchFar, hf, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        stretchContour, List.flatMap_cons, List.map_append] at ih ⊢
      have hdp : ∀ A B : List (ℕ × Bool), dualPorts (A ++ B) = dualPorts B ++ dualPorts A := by
        intro A B; simp [dualPorts]
      rw [hdp]
      cases hP : (pushAll ws₀ c).1 with
      | none =>
        have hc0 : c = [] := pushAll_none hP
        have e : c.map (fun x => (Cat.flatAddr ws x.1, x.2)) = [] := by rw [hc0]; rfl
        rw [e]
        simpa [dualPorts] using ih
      | some Pn =>
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [hN (keys.headD 0) Pn (by rw [e1]; exact sbStretchCross_left_head_rg hf hP)]
        have hP' := (portEq_pushAll (Cat := Cat) hF hB hB₀ c hcl ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩
          hP hq).dual
        have e2 : dualPorts [(Cat.flatAddr ws Pn, false)] = [(Cat.flatAddr ws Pn, true)] := by simp [dualPorts]
        rw [e2] at hP'
        exact ih.append hP'

omit hF hB in
theorem pLen_cons_sp (w : ℕ × Bool) (R : List (ℕ × Bool)) : Cat.pLen ws (w :: R) = Cat.plen ws w + Cat.pLen ws R := by
  simp [PlusCatalogue.pLen]

/-- The port of a written string has as many letters as the ports of its items. -/
theorem plen_pushAll {ws₀ : WordProgram} (hB₀ : Backward ws₀)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < ws₀.length) (hext : ∃ more, ws = (pushAll ws₀ l).2 ++ more)
    {Pn : ℕ} (hP : (pushAll ws₀ l).1 = some Pn) :
    Cat.plen ws (Cat.flatAddr ws Pn, false) = Cat.pLen ws (l.map fun x => (Cat.flatAddr ws x.1, x.2)) := by
  cases l with
  | nil => simp [pushAll] at hP
  | cons x xs =>
    have h0 : 0 < ws₀.length := by have := hl x List.mem_cons_self; omega
    have := (portEq_pushAll (Cat := Cat) hF hB hB₀ (x :: xs) hl hext hP h0).1.2
    rwa [pLen_one] at this

/-- The near sides along a stretch have as many letters as its contour. -/
theorem pLen_stretchNear : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) →
    (fs.filter fun f => !f.1).length ≤ keys.length →
    (∀ f ∈ fs, f.1 = true → f.2.ritems.map pt = f.2.contour.map fun x => (Cat.flatAddr ws x.1, x.2)) →
    (∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys (leftNodes ws₀ fs).1 →
      pt ⟨k, some false, p⟩ = (Cat.flatAddr ws p, false)) →
    Cat.pLen ws ((sbStretchNear fs keys (leftNodes ws₀ fs).1).map pt) =
      Cat.pLen ws ((stretchContour fs).map fun x => (Cat.flatAddr ws x.1, x.2))
  | [], _, _, _, _, _, _, _, _ => by simp [sbStretchNear, stretchContour]
  | f :: fs, keys, ws₀, hB₀, hlt, hext, hk, hR, hN => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    have hR' := fun g (hg : g ∈ fs) => hR g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hext ⊢
      have ih := pLen_stretchNear fs keys ws₀ hB₀ hlt' hext (by simpa [h1] using hk) hR' (fun k p hk => hN k p (by rw [e1, sbStretchCross_right_rg h1]; exact hk))
      simp only [sbStretchNear, h1, ↓reduceIte, List.map_append, stretchContour, List.flatMap_cons] at ih ⊢
      rw [hR f List.mem_cons_self h1, pLen_append, pLen_append, ih]
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := hlt f List.mem_cons_self
      obtain ⟨⟨m₁, hm₁⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e1] at hext ⊢
      obtain ⟨more, hmore⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [hf] at hk; simp; omega
      have hkeys : keys ≠ [] := by intro h; simp [h, hf] at hk
      have hhd : keys.headD 0 ∈ keys := by
        cases keys with
        | nil => exact absurd rfl hkeys
        | cons k t => simp
      have hN' : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross fs keys.tail (leftNodes (pushAll ws₀ c).2 fs).1 →
          pt ⟨k, some false, p⟩ = (Cat.flatAddr ws p, false) :=
        fun k p hk => hN k p (by rw [e1]; exact sbStretchCross_left_tail_rg hf hk)
      have ih := pLen_stretchNear fs keys.tail (pushAll ws₀ c).2 hB₁
        (fun g hg x hx => lt_of_lt_of_le (hlt' g hg x hx) hlen₁) ⟨more, hmore⟩ hk' hR' hN'
      simp only [sbStretchNear, hf, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        stretchContour, List.flatMap_cons, List.map_append] at ih ⊢
      cases hP : (pushAll ws₀ c).1 with
      | none =>
        have hc0 : c = [] := pushAll_none hP
        have e : c.map (fun x => (Cat.flatAddr ws x.1, x.2)) = [] := by rw [hc0]; rfl
        rw [e, List.nil_append]
        exact ih
      | some Pn =>
        simp only [List.map_cons]
        rw [hN (keys.headD 0) Pn (by rw [e1]; exact sbStretchCross_left_head_rg hf hP), pLen_cons_sp, pLen_append, ih,
          plen_pushAll hF hB hB₀ c hcl ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩ hP]

/-- The far sides along a stretch have as many letters as the contour of the trees of its left side. -/
theorem pLen_stretchFar : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) →
    (fs.filter fun f => !f.1).length ≤ keys.length →
    (∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys (leftNodes ws₀ fs).1 →
      pt ⟨k, some true, p⟩ = (Cat.flatAddr ws p, true)) →
    Cat.pLen ws ((sbStretchFar fs keys (leftNodes ws₀ fs).1).map pt) =
      Cat.pLen ws ((stretchContour (fs.filter fun f => !f.1)).map fun x => (Cat.flatAddr ws x.1, x.2))
  | [], _, _, _, _, _, _, _ => by simp [sbStretchFar, stretchContour]
  | f :: fs, keys, ws₀, hB₀, hlt, hext, hk, hN => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hext ⊢
      have ih := pLen_stretchFar fs keys ws₀ hB₀ hlt' hext (by simpa [h1] using hk) (fun k p hk => hN k p (by rw [e1, sbStretchCross_right_rg h1]; exact hk))
      simpa [sbStretchFar, h1] using ih
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := hlt f List.mem_cons_self
      obtain ⟨⟨m₁, hm₁⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e1] at hext ⊢
      obtain ⟨more, hmore⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [hf] at hk; simp; omega
      have hkeys : keys ≠ [] := by intro h; simp [h, hf] at hk
      have hhd : keys.headD 0 ∈ keys := by
        cases keys with
        | nil => exact absurd rfl hkeys
        | cons k t => simp
      have hN' : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross fs keys.tail (leftNodes (pushAll ws₀ c).2 fs).1 →
          pt ⟨k, some true, p⟩ = (Cat.flatAddr ws p, true) :=
        fun k p hk => hN k p (by rw [e1]; exact sbStretchCross_left_tail_rg hf hk)
      have ih := pLen_stretchFar fs keys.tail (pushAll ws₀ c).2 hB₁
        (fun g hg x hx => lt_of_lt_of_le (hlt' g hg x hx) hlen₁) ⟨more, hmore⟩ hk' hN'
      have ef : (f :: fs).filter (fun f => !f.1) = f :: fs.filter fun f => !f.1 := by simp [hf]
      rw [ef]
      simp only [sbStretchFar, hf, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        stretchContour, List.flatMap_cons, List.map_append] at ih ⊢
      cases hP : (pushAll ws₀ c).1 with
      | none =>
        have hc0 : c = [] := pushAll_none hP
        have e : c.map (fun x => (Cat.flatAddr ws x.1, x.2)) = [] := by rw [hc0]; rfl
        rw [e, List.nil_append]
        exact ih
      | some Pn =>
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [hN (keys.headD 0) Pn (by rw [e1]; exact sbStretchCross_left_head_rg hf hP), pLen_append, pLen_append, ih, pLen_one, Nat.add_comm]
        congr 1
        have h2 := plen_pushAll hF hB hB₀ c hcl ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩ hP
        rw [plen_eq Cat ws] at h2 ⊢
        exact h2

/-- **A written string has no occurrence of a node between its items and its writing**: a node written before the
string, after every node of its items, does not occur in its port. -/
theorem pushAll_noMid {ws₀ : WordProgram} (hB₀ : Backward ws₀) {a : ℕ}
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < a) (hext : ∃ more, ws = (pushAll ws₀ l).2 ++ more)
    {Pn : ℕ} (hP : (pushAll ws₀ l).1 = some Pn) {q : ℕ} (hqa : a ≤ q) (hq : q < ws₀.length) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws Pn, b) = [] := by
  have hl' : ∀ x ∈ l, x.1 < ws₀.length := fun x hx => by have := hl x hx; omega
  obtain ⟨C, off, I⟩ := pushAll_strInv (Cat := Cat) hF hB hB₀ l hl' hext Pn hP
  obtain ⟨more, hmore⟩ := hext
  obtain ⟨⟨m₁, hm₁⟩, -, -, -, -⟩ := pushAll_spec hB₀ l hl'
  have hqw : q < ws.length := by rw [hmore, hm₁]; simp; omega
  have hfalse : portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws Pn, false) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun kd hk => ?_
    rcases (I.char q hqw kd).mp hk with ⟨h, -⟩ | ⟨L₀, w, R₀, kd', hW, hk', -⟩
    · have := (I.cLt q h).1; omega
    · have hw : w ∈ piecePorts Cat ws (pushAllPieces ws₀ l) := by rw [hW]; simp
      obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpc
      obtain ⟨hpl, hspec⟩ := pushAllPieces_spec hB₀ l hl'
      have hj' : j < l.length := by rw [← hpl]; exact hj
      obtain ⟨hf, ht, hlt, -⟩ := hspec j hj'
      have hg : (pushAllPieces ws₀ l).getD j 0 = (pushAllPieces ws₀ l)[j] := List.getD_eq_getElem _ _ hj
      have hxa : (l.getD j (0, false)).1 < a := by
        apply hl; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
      have hpw : (pushAllPieces ws₀ l)[j] < ws.length := by rw [← hg, hmore, List.length_append]; omega
      cases hb : (l.getD j (0, false)).2 with
      | false =>
        rw [← hg, hf hb, portOccs_of_lt _ ((hF ws hB _ (by omega) q hqw).2.2 (by omega))] at hk'
        simp at hk'
      | true =>
        obtain ⟨h1, h2, h3⟩ := ht hb
        have h3' : ws.getD (pushAllPieces ws₀ l)[j] .empty = .dual (l.getD j (0, false)).1 := by
          rw [← hg, hmore, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, ← List.getD_eq_getElem?_getD, h3]
        rw [(hF ws hB _ hpw q hqw).2.1 _ h3',
          portOccs_of_lt _ (p := (Cat.flatAddr ws _, true)) ((hF ws hB _ (by omega) q hqw).2.2 (by omega))] at hk'
        rw [← hg] at hk'
        split_ifs at hk' with he
        · omega
        · simp at hk'
  cases b with
  | false => exact hfalse
  | true => rw [portOccs_true_map, hfalse]; rfl

/-- **The strings of the trees of the left side have no occurrence of a node between the stretch and their
writing.** -/
theorem leftNodes_noMid {a q : ℕ} (hqa : a ≤ q) : ∀ (fs : List (Bool × RTree)) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < a) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) → q < ws₀.length →
    ∀ p, some p ∈ (leftNodes ws₀ fs).1 → ∀ b,
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, b) = []
  | [], _, _, _, _, _, p, hp, _ => by simp [leftNodes] at hp
  | f :: fs, ws₀, hB₀, hlt, hext, hq, p, hp, b => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < a := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hext hp
      exact leftNodes_noMid hqa fs ws₀ hB₀ hlt' hext hq p hp b
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := fun x hx => by have := hlt f List.mem_cons_self x hx; omega
      obtain ⟨⟨m₁, hm₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e1] at hext hp
      obtain ⟨more, hmore⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      rcases List.mem_cons.mp hp with hp | hp
      · exact pushAll_noMid hF hB hB₀ c (hlt f List.mem_cons_self)
          ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩ hp.symm hqa hq b
      · exact leftNodes_noMid hqa fs _ hB₁ hlt' ⟨more, hmore⟩ (by omega) p hp b

/-- The near sides along a stretch have no occurrence of a node between the stretch and the writing of its strings. -/
theorem stretchNear_noMid {a q : ℕ} (hqa : a ≤ q) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ws₀ : WordProgram),
    Backward ws₀ → (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < a) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) →
    (fs.filter fun f => !f.1).length ≤ keys.length →
    (∀ f ∈ fs, f.1 = true → f.2.ritems.map pt = f.2.contour.map fun x => (Cat.flatAddr ws x.1, x.2)) →
    (∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys (leftNodes ws₀ fs).1 →
      pt ⟨k, some false, p⟩ = (Cat.flatAddr ws p, false)) → q < ws₀.length →
    ∀ w ∈ (sbStretchNear fs keys (leftNodes ws₀ fs).1).map pt,
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []
  | [], _, _, _, _, _, _, _, _, _, w, hw => by simp [sbStretchNear] at hw
  | f :: fs, keys, ws₀, hB₀, hlt, hext, hk, hR, hN, hq, w, hw => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < a := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    have hR' := fun g (hg : g ∈ fs) => hR g (List.mem_cons_of_mem _ hg)
    obtain ⟨more₀, hmore₀⟩ := hext
    obtain ⟨m₀, hm₀⟩ := leftNodes_prefix ws₀ (f :: fs)
    have hqw : q < ws.length := by rw [hmore₀, hm₀]; simp; omega
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hmore₀ hw
      simp only [sbStretchNear, h1, ↓reduceIte, List.map_append, List.mem_append] at hw
      rcases hw with hw | hw
      · rw [hR f List.mem_cons_self h1] at hw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        have := hlt f List.mem_cons_self x hx
        exact portOccs_of_lt _ ((hF ws hB _ (by omega) q hqw).2.2 (by omega))
      · exact stretchNear_noMid hqa fs keys ws₀ hB₀ hlt' ⟨more₀, hmore₀⟩ (by simpa [h1] using hk) hR'
          (fun k p hk => hN k p (by rw [e1, sbStretchCross_right_rg h1]; exact hk)) hq w hw
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := fun x hx => by have := hlt f List.mem_cons_self x hx; omega
      obtain ⟨⟨m₁, hm₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      have hext' : ∃ more, ws = (leftNodes (pushAll ws₀ c).2 fs).2 ++ more := by
        rw [e1] at hmore₀; exact ⟨more₀, hmore₀⟩
      obtain ⟨more, hmore⟩ := hext'
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [hf] at hk; simp; omega
      have hkeys : keys ≠ [] := by intro h; simp [h, hf] at hk
      have hhd : keys.headD 0 ∈ keys := by
        cases keys with
        | nil => exact absurd rfl hkeys
        | cons k t => simp
      have hN' : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross fs keys.tail (leftNodes (pushAll ws₀ c).2 fs).1 →
          pt ⟨k, some false, p⟩ = (Cat.flatAddr ws p, false) :=
        fun k p hk => hN k p (by rw [e1]; exact sbStretchCross_left_tail_rg hf hk)
      have ih := stretchNear_noMid hqa fs keys.tail (pushAll ws₀ c).2 hB₁ hlt' ⟨more, hmore⟩ hk' hR' hN' (by omega)
      rw [e1] at hw
      simp only [sbStretchNear, hf, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons] at hw
      cases hP : (pushAll ws₀ c).1 with
      | none => rw [hP] at hw; exact ih w hw
      | some Pn =>
        rw [hP] at hw
        simp only [List.map_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [hN (keys.headD 0) Pn (by rw [e1]; exact sbStretchCross_left_head_rg hf hP)]
          exact pushAll_noMid hF hB hB₀ c (hlt f List.mem_cons_self)
            ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩ hP hqa hq false
        · exact ih w hw

/-- The far sides along a stretch have no occurrence of a node between the stretch and the writing of its strings. -/
theorem stretchFar_noMid {a q : ℕ} (hqa : a ≤ q) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ws₀ : WordProgram),
    Backward ws₀ → (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < a) → (∃ more, ws = (leftNodes ws₀ fs).2 ++ more) →
    (fs.filter fun f => !f.1).length ≤ keys.length →
    (∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys (leftNodes ws₀ fs).1 →
      pt ⟨k, some true, p⟩ = (Cat.flatAddr ws p, true)) → q < ws₀.length →
    ∀ w ∈ (sbStretchFar fs keys (leftNodes ws₀ fs).1).map pt,
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []
  | [], _, _, _, _, _, _, _, _, w, hw => by simp [sbStretchFar] at hw
  | f :: fs, keys, ws₀, hB₀, hlt, hext, hk, hN, hq, w, hw => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < a := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    obtain ⟨more₀, hmore₀⟩ := hext
    by_cases h1 : f.1 = true
    · have e1 : leftNodes ws₀ (f :: fs) = leftNodes ws₀ fs := by simp [leftNodes, h1]
      rw [e1] at hmore₀ hw
      simp only [sbStretchFar, h1, ↓reduceIte] at hw
      exact stretchFar_noMid hqa fs keys ws₀ hB₀ hlt' ⟨more₀, hmore₀⟩ (by simpa [h1] using hk)
        (fun k p hk => hN k p (by rw [e1, sbStretchCross_right_rg h1]; exact hk)) hq w hw
    · have hf : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have hcl : ∀ x ∈ c, x.1 < ws₀.length := fun x hx => by have := hlt f List.mem_cons_self x hx; omega
      obtain ⟨⟨m₁, hm₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB₀ c hcl
      have e1 : leftNodes ws₀ (f :: fs) = ((pushAll ws₀ c).1 :: (leftNodes (pushAll ws₀ c).2 fs).1,
          (leftNodes (pushAll ws₀ c).2 fs).2) := by
        simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      have hext' : ∃ more, ws = (leftNodes (pushAll ws₀ c).2 fs).2 ++ more := by
        rw [e1] at hmore₀; exact ⟨more₀, hmore₀⟩
      obtain ⟨more, hmore⟩ := hext'
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ c).2 fs
      have hlen₁ : ws₀.length ≤ (pushAll ws₀ c).2.length := by rw [hm₁]; simp
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp [hf] at hk; simp; omega
      have hkeys : keys ≠ [] := by intro h; simp [h, hf] at hk
      have hhd : keys.headD 0 ∈ keys := by
        cases keys with
        | nil => exact absurd rfl hkeys
        | cons k t => simp
      have hN' : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross fs keys.tail (leftNodes (pushAll ws₀ c).2 fs).1 →
          pt ⟨k, some true, p⟩ = (Cat.flatAddr ws p, true) :=
        fun k p hk => hN k p (by rw [e1]; exact sbStretchCross_left_tail_rg hf hk)
      have ih := stretchFar_noMid hqa fs keys.tail (pushAll ws₀ c).2 hB₁ hlt' ⟨more, hmore⟩ hk' hN' (by omega)
      rw [e1] at hw
      simp only [sbStretchFar, hf, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons] at hw
      cases hP : (pushAll ws₀ c).1 with
      | none => rw [hP] at hw; exact ih w hw
      | some Pn =>
        rw [hP] at hw
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact ih w hw
        · rw [hN (keys.headD 0) Pn (by rw [e1]; exact sbStretchCross_left_head_rg hf hP)]
          exact pushAll_noMid hF hB hB₀ c (hlt f List.mem_cons_self)
            ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩ hP hqa hq true

end Stretch

end SymPlGH.Paper.Section14Record
