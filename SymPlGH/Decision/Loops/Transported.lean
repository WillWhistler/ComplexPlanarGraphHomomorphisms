module

public import SymPlGH.Decision.Loops.Abelian

/-!
# Transported letters as arrow words; the loop groups are abelian (Theorem 44.3)

Theorem 44.3: `w_(lr,ij) = a_(ri) b_(lj) w_(00,ij)`, and `w_(ij,ij)` is trivial, so the
transport of every edge is a word of four arrows. Every loop is conjugate by the transport edge `tr` to the
transport of its letters (`StepLe.transport`), hence to an arrow word; arrow loops commute (`WEq.loops_comm`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} (hc : g.Checks) (hL : 0 < g.hL) (hR : 0 < g.hR)

/-- **Reading off an arrow word**: a path that is a concatenation of arrow realizations is the realization of
the word of those arrows from its start. -/
theorem realizeW_of_path : ∀ (L : List (SArr g × Fin g.nv)) {p t : Fin g.nv}, g.part p = base hL hR →
    (∀ e ∈ L, g.part e.2 = base hL hR) →
    g.Path p t (L.map (fun e => e.1.ar hc hL hR e.2)).flatten →
    (L.map (fun e => e.1.ar hc hL hR e.2)).flatten = realizeW hc hL hR p (L.map Prod.fst)
  | [], _, _, _, _, _ => rfl
  | (x, q') :: L, p, t, hp, hL', hpath => by
    simp only [List.map_cons, List.flatten_cons] at hpath ⊢
    obtain ⟨y, h1, h2⟩ := Path.split hpath
    have hq' : g.part q' = base hL hR := hL' (x, q') (by simp)
    have h0 := path_ar hc hL hR x hq'
    have hs : q' = p := Path.start_unique h0 h1 (by
      intro h; have := congrArg List.length h; rw [length_ar] at this; simp at this)
    subst hs
    have hy : y = x.next hc hL hR q' := Path.unique h1 h0
    subst hy
    rw [realizeW_of_path L (part_next hc hL hR x q') (fun e he => hL' e (by simp [he])) h2]
    rfl

/-- A positive arrow realizes as the transported arrow of its indices. -/
theorem SArr.ar_pos (x : SArr g) (hx : x.sign = true) (q : Fin g.nv) :
    x.ar hc hL hR q = α hc hL hR (x.c hL hR) (x.d hL hR) q := by
  simp [SArr.ar, hx]

/-- A negative arrow realizes at a transported base vertex as the inverse transported arrow. -/
theorem SArr.ar_neg (x : SArr g) (hx : x.sign = false) {s : Fin g.nv} (hs : g.part s = base hL hR) :
    x.ar hc hL hR (σ hc hL hR (x.c hL hR) (x.d hL hR) s) = g.inv (α hc hL hR (x.c hL hR) (x.d hL hR) s) := by
  simp [SArr.ar, hx, σinv_σ hc hL hR _ _ hs]

/-- The base transported arrow `w_(00,ij)` is `a_(ji)⁻¹ b_(ij)⁻¹`... read as an arrow word from `p`, in at most
`88` steps (from `w_(ij,ij) = a_(ji) b_(ij) w_(00,ij)` and the triviality of `w_(ij,ij)`). -/
theorem StepLe.α_baseArr (i : Fin g.hL) (j : Fin g.hR) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    ∃ e, g.StepLe p e 88 (α hc hL hR (base hL hR) (i, j) p)
      (realizeW hc hL hR p [SArr.mk true i j false, SArr.mk false i j false]) := by
  have h1 := StepLe.rect_ba hc hL hR i j i j hp
  have h2 := α_diag hc hL hR (c := (i, j)) hp
  have he : σ hc hL hR (i, j) (i, j) p = p := Path.unique h1.path_left h2.path_left
  rw [he] at h1
  have h3 := h1.symm.trans h2
  -- `X Y ≈ []` with `X = w_(00,ij)`, `Y = b a`
  set m := σ hc hL hR (base hL hR) (i, j) p
  set s2 := σ hc hL hR (i, (base hL hR).2) (i, j) p
  have hm : g.part m = base hL hR := part_σ _ _ _ _ _ _
  have hs2 : g.part s2 = base hL hR := part_σ _ _ _ _ _ _
  have hX := path_α hc hL hR (c := base hL hR) (d := (i, j)) hp
  have hpath := h3.path_left
  rw [List.append_assoc] at hpath
  obtain ⟨y, hX', hY⟩ := Path.split hpath
  have hy : y = m := Path.unique hX' hX
  subst hy
  have c1 := (StepLe.mul_inv _ hY).symm.context hX (Path.nil m)
  simp only [List.append_nil] at c1
  have c2 := h3.context (Path.nil p) (Path.inv hY)
  simp only [List.nil_append, List.append_assoc] at c2
  have c3 := c1.trans (by simpa [List.append_assoc] using c2)
  -- read off `Y⁻¹`
  have hYi := Path.inv hY
  simp only [inv_append] at hYi c3
  have ea := SArr.ar_neg hc hL hR (SArr.mk true i j false) rfl hs2
  have eb := SArr.ar_neg hc hL hR (SArr.mk false i j false) rfl hm
  simp only [SArr.c, SArr.d, ite_true, Bool.false_eq_true, ite_false] at ea eb
  have hread := realizeW_of_path hc hL hR
    [(SArr.mk true i j false, σ hc hL hR ((base hL hR).1, j) (i, (base hL hR).2) s2),
      (SArr.mk false i j false, σ hc hL hR (i, (base hL hR).2) ((base hL hR).1, j) m)] hp
    (by simp [part_σ]) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, ea, eb]
      simpa [List.append_assoc] using hYi)
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, ea, eb] at hread
  refine ⟨m, ?_⟩
  rw [← hread]
  exact c3.mono (by simp [length_α])

/-- The four arrows of the transported edge `w_(lr,ij)`: `a_(ji)⁻¹ b_(ij)⁻¹ b_(lj) a_(ri)` in traversal order. -/
def arr4 (c d : g.Pos) : List (SArr g) :=
  [SArr.mk true d.1 d.2 false, SArr.mk false d.1 d.2 false, SArr.mk false c.1 d.2 true, SArr.mk true d.1 c.2 true]

/-- The arrow word of a position pair has four arrows. -/
@[simp] theorem length_arr4 (c d : g.Pos) : (arr4 (g := g) c d).length = 4 := rfl

/-- **A transported arrow is a word of four arrows** (Theorem 44.3), in at most `168` steps. -/
theorem StepLe.α_arr4 (c d : g.Pos) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    g.StepLe p (σ hc hL hR c d p) 168 (α hc hL hR c d p) (realizeW hc hL hR p (arr4 c d)) := by
  obtain ⟨l, r⟩ := c
  obtain ⟨i, j⟩ := d
  have h1 := StepLe.rect_ba hc hL hR l r i j hp
  obtain ⟨e, hA⟩ := StepLe.α_baseArr hc hL hR i j hp
  set m := σ hc hL hR (base hL hR) (i, j) p
  set s3 := σ hc hL hR (l, (base hL hR).2) (i, j) p
  have hm : g.part m = base hL hR := part_σ _ _ _ _ _ _
  have hs3 : g.part s3 = base hL hR := part_σ _ _ _ _ _ _
  have he : e = m := Path.unique hA.path_left (path_α hc hL hR hp)
  subst he
  have hpath := h1.path_right
  rw [List.append_assoc] at hpath
  obtain ⟨y, hX, hY⟩ := Path.split hpath
  have hy : y = m := Path.unique hX (path_α hc hL hR hp)
  subst hy
  have c1 := hA.context (Path.nil p) hY
  simp only [List.nil_append] at c1
  have c2 := (h1.trans (by simpa [List.append_assoc] using c1))
  set a1 := SArr.mk true i j false
  set b1 := SArr.mk false i j false
  have hread := realizeW_of_path hc hL hR
    [(a1, p), (b1, a1.next hc hL hR p), (SArr.mk false l j true, m), (SArr.mk true i r true, s3)] hp
    (by simp [hp, hm, hs3, part_next]) (by
      have := c2.path_right
      simpa [realizeW_pair, SArr.ar_pos, SArr.c, SArr.d, List.append_assoc] using this)
  have e2 : realizeW hc hL hR p [a1, b1] ++ (bA hc hL hR l j m ++ aA hc hL hR r i s3) =
      realizeW hc hL hR p (arr4 (l, r) (i, j)) := by
    have ea : arr4 (l, r) (i, j) = [a1, b1, SArr.mk false l j true, SArr.mk true i r true] := rfl
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hread
    rw [ea, ← hread, realizeW_pair]
    rfl
  rw [← e2]
  exact c2.mono (by omega)

/-- The arrow word of a letter: the four arrows of its edge, inverted for a reversed edge. -/
def arrL (a : g.Letter) : List (SArr g) :=
  if a.2.2 then arr4 a.2.1 (g.part a.1) else revInv (arr4 a.2.1 (g.part a.1))

/-- The arrow word of a letter has four arrows. -/
@[simp] theorem length_arrL (a : g.Letter) : (arrL (g := g) a).length = 4 := by
  unfold arrL; split_ifs <;> simp

/-- **A transported letter is its arrow word**, in at most `168` steps. -/
theorem StepLe.tl_arr (a : g.Letter) :
    g.StepLe (hat hc hL hR (g.src a)) (hat hc hL hR (g.tgt a)) 168 (tl hc hL hR a)
      (realizeW hc hL hR (hat hc hL hR (g.src a)) (arrL a)) := by
  obtain ⟨x, c, s⟩ := a
  have hp := part_hat hc hL hR x
  have hB := StepLe.α_arr4 hc hL hR c (g.part x) hp
  have hα : α hc hL hR c (g.part x) (hat hc hL hR x) = tl hc hL hR (x, c, true) := by
    unfold α; rw [edge_hat]
  cases s
  · have hr : tl hc hL hR (x, c, false) = g.inv (α hc hL hR c (g.part x) (hat hc hL hR x)) := by
      have h1 := tl_rev hc hL hR (c := c) (d := g.part x) (p := hat hc hL hR x)
      rw [edge_hat] at h1
      exact h1
    have hi := StepLe.inv hc.inv_rel hB
    have hE : σ hc hL hR c (g.part x) (hat hc hL hR x) = endW hc hL hR (hat hc hL hR x) (arr4 c (g.part x)) :=
      Path.unique hB.path_right (path_realizeW hc hL hR _ hp)
    have hR' := (realizeW_revInv hc hL hR (arr4 c (g.part x)) hp).1
    rw [hE, ← hR'] at hi
    rw [← hE] at hi
    rw [← hr] at hi
    have hs : σ hc hL hR c (g.part x) (hat hc hL hR x) = hat hc hL hR (g.src (x, c, false)) :=
      Path.start_unique hi.path_left (path_tl hc hL hR _) (by simp [tl])
    have ht : hat hc hL hR x = hat hc hL hR (g.tgt (x, c, false)) := by simp [tgt]
    rw [hs, ht] at hi
    simp only [arrL, Bool.false_eq_true, ite_false]
    rw [← hs]; rw [hs]
    exact hi
  · rw [hα] at hB
    have ht : σ hc hL hR c (g.part x) (hat hc hL hR x) = hat hc hL hR (g.tgt (x, c, true)) :=
      Path.unique hB.path_left (path_tl hc hL hR _)
    rw [ht] at hB
    simp only [arrL, ite_true]
    exact hB

/-- **A transported path is its arrow word**, in at most `168` steps a letter. -/
theorem StepLe.tw_arr : ∀ (w : List g.Letter) {s t : Fin g.nv}, g.Path s t w →
    g.StepLe (hat hc hL hR s) (hat hc hL hR t) (168 * w.length) (tw hc hL hR w)
      (realizeW hc hL hR (hat hc hL hR s) (w.flatMap arrL))
  | [], s, t, h => by
    have h' : s = t := h
    subst h'
    exact StepLe.refl (Path.nil _) _
  | a :: w, s, t, h => by
    obtain ⟨h1, h2⟩ := h
    subst h1
    have ha := StepLe.tl_arr hc hL hR a
    have hw := StepLe.tw_arr w h2
    have hE : endW hc hL hR (hat hc hL hR (g.src a)) (arrL a) = hat hc hL hR (g.tgt a) :=
      Path.unique (path_realizeW hc hL hR _ (part_hat _ _ _ _)) ha.path_right
    rw [tw_cons, List.flatMap_cons, realizeW_append, hE]
    exact (ha.append hw).mono (by simp only [List.length_cons]; omega)

/-- The arrow word of a word has four arrows per letter. -/
theorem length_flatMap_arrL (w : List g.Letter) : (w.flatMap (arrL (g := g))).length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.flatMap_cons, List.length_append, length_arrL, ih, List.length_cons]; omega

/-- **A loop conjugated to the base is an arrow loop**, in at most `169 |u| + 1` steps. -/
theorem StepLe.conj_arr {b : Fin g.nv} {u : List g.Letter} (hu : g.Path b b u) :
    g.StepLe (hat hc hL hR b) (hat hc hL hR b) (169 * u.length + 1)
      ([g.inv1 (tr hc hL hR b)] ++ u ++ [tr hc hL hR b])
      (realizeW hc hL hR (hat hc hL hR b) (u.flatMap arrL)) := by
  by_cases h0 : u = []
  · subst h0
    have := StepLe.inv_mul [tr hc hL hR b] (path_tr hc hL hR b)
    simpa [LoopGraph.inv, realizeW] using this
  · have h1 := (StepLe.transport hc hL hR u b b hu h0).symm
    have h2 := StepLe.tw_arr hc hL hR u hu
    exact (h1.trans h2).mono (by omega)

/-- The arrow word of a loop at `b` ends at the transported base. -/
theorem endW_flatMap_arrL {b : Fin g.nv} {u : List g.Letter} (hu : g.Path b b u) :
    endW hc hL hR (hat hc hL hR b) (u.flatMap arrL) = hat hc hL hR b :=
  Path.unique (path_realizeW hc hL hR _ (part_hat _ _ _ _)) (StepLe.tw_arr hc hL hR u hu).path_right

/-- The commutation cost of two loops of lengths `n` and `m`. -/
def loopCost (n m : ℕ) : ℕ := 1602 * (n + m) + 3200 * n * m + 10

include hc hL hR in
/-- **The loop groups are abelian** (Theorem 44.3): two loops at one vertex commute, in at most
`loopCost |u| |v|` steps. -/
theorem StepLe.loops_comm {b : Fin g.nv} {u v : List g.Letter} (hu : g.Path b b u) (hv : g.Path b b v) :
    g.StepLe b b (loopCost u.length v.length) (u ++ v) (v ++ u) := by
  set q := hat hc hL hR b
  have hq : g.part q = base hL hR := part_hat _ _ _ _
  set T := [tr hc hL hR b]
  set Ti := [g.inv1 (tr hc hL hR b)]
  have hT : g.Path b q T := path_tr hc hL hR b
  have hTi : g.Path q b Ti := path_tr_inv hc hL hR b
  have cu := StepLe.conj_arr hc hL hR hu
  have cv := StepLe.conj_arr hc hL hR hv
  have eU := endW_flatMap_arrL hc hL hR hu
  have eV := endW_flatMap_arrL hc hL hR hv
  set U := u.flatMap arrL
  set V := v.flatMap arrL
  -- the arrow loops commute
  have hc1 := WEq.loops_comm hc hL hR hq eU eV
  unfold WEq at hc1
  rw [realizeW_append, realizeW_append, endW_append, eU, eV] at hc1
  have m1 := cu.append cv
  have m2 := (cv.append cu).symm
  have core := (m1.trans hc1).trans m2
  -- conjugating back by `tr`
  have k := core.context hT hTi
  have cancel : ∀ {s t : Fin g.nv} {P S : List g.Letter}, g.Path s b P → g.Path b t S →
      g.StepLe s t 1 (P ++ (T ++ Ti) ++ S) (P ++ [] ++ S) := fun hP hS => by
    have := StepLe.mul_inv T hT
    have e : g.inv T = Ti := rfl
    rw [e] at this
    exact this.context hP hS
  have x1 := cancel (Path.nil b) (Path.append hu (Path.append hT (Path.append hTi (Path.append hv
    (Path.append hT hTi)))))
  have x2 := cancel hu (Path.append hv (Path.append hT hTi))
  have x3 := cancel (Path.append hu hv) (Path.nil b)
  have y1 := cancel (Path.nil b) (Path.append hv (Path.append hT (Path.append hTi (Path.append hu
    (Path.append hT hTi)))))
  have y2 := cancel hv (Path.append hu (Path.append hT hTi))
  have y3 := cancel (Path.append hv hu) (Path.nil b)
  simp only [List.nil_append, List.append_nil, List.append_assoc] at x1 x2 x3 y1 y2 y3 k
  have := ((((x3.symm.trans x2.symm).trans x1.symm).trans k).trans y1).trans y2 |>.trans y3
  refine this.mono ?_
  have lU : U.length = 4 * u.length := length_flatMap_arrL u
  have lV : V.length = 4 * v.length := length_flatMap_arrL v
  simp only [loopCost, lU, lV]
  have e1 : 200 * (4 * u.length) * (4 * v.length) = 3200 * (u.length * v.length) := by
    calc 200 * (4 * u.length) * (4 * v.length) = (200 * 4 * 4) * (u.length * v.length) := by ac_rfl
      _ = 3200 * (u.length * v.length) := rfl
  have e2 : 3200 * u.length * v.length = 3200 * (u.length * v.length) := Nat.mul_assoc _ _ _
  rw [e1, e2]
  generalize u.length * v.length = t
  omega

end LoopGraph

end SymPlGH.Decision.Loops
