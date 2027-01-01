module

public import SymPlGH.Decision.Loops.Arrows

/-!
# The transported bisections (Theorem 44.3, first part)

Theorem 44.3, Step 6. The transported arrow `α c d p` of the bisection `w_(c,d)` at a
vertex `p` under the base position `o` (`α`). Diagonal bisections and bisections from `o` are trivial
(`α_diag`, `α_base`, two steps each). A difference of two paths listed by the checks moves, after
transport, into a derivation between the transported words (`StepLe.transport_agree`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} (hc : g.Checks) (hL : 0 < g.hL) (hR : 0 < g.hR)

/-- The transport of an inverse letter is the inverse transport. -/
theorem tl_inv1 (a : g.Letter) : tl hc hL hR (g.inv1 a) = g.inv (tl hc hL hR a) := by
  simp [tl, inv, src_inv1, tgt_inv1, inv1_inv1]

/-- The transfer word of `a :: w` is the transfer of `a` followed by the transfer word of `w`. -/
theorem tw_cons (a : g.Letter) (w : List g.Letter) :
    tw hc hL hR (a :: w) = tl hc hL hR a ++ tw hc hL hR w := by simp [tw]

/-- **The transported arrow** of `w_(c,d)` at `p`. -/
def α (c d : g.Pos) (p : Fin g.nv) : List g.Letter := tl hc hL hR (g.edge d p, c, true)

/-- The commutation word `α` has three letters. -/
theorem length_α (c d : g.Pos) (p : Fin g.nv) : (α hc hL hR c d p).length = 3 := rfl

/-- The transport of a diagonal edge is trivial in two steps. -/
theorem StepLe.tl_diag (y : Fin g.nv) :
    g.StepLe (hat hc hL hR y) (hat hc hL hR y) 2 (tl hc hL hR (y, g.part y, true)) [] := by
  have e1 : g.tgt (y, g.part y, true) = y := by simp [tgt, hc.diag]
  have e2 : g.src (y, g.part y, true) = y := by simp [src]
  have hy : g.Path y y [(y, g.part y, true)] := by
    have := Path.single (a := (y, g.part y, true)); rwa [e1, e2] at this
  have h1 : g.StepLe (hat hc hL hR y) (hat hc hL hR y) 1
      ([g.inv1 (tr hc hL hR y)] ++ [(y, g.part y, true)] ++ [tr hc hL hR y])
      ([g.inv1 (tr hc hL hR y)] ++ [] ++ [tr hc hL hR y]) :=
    (StepLe.rel (hc.diag_rel y) hy).context (path_tr_inv hc hL hR y) (path_tr hc hL hR y)
  have h2 : g.StepLe (hat hc hL hR y) (hat hc hL hR y) 1
      ([] ++ [g.inv1 (tr hc hL hR y), g.inv1 (g.inv1 (tr hc hL hR y))] ++ []) ([] ++ []) := by
    refine (StepIn.single (Step.delPair [] [] (g.inv1 (tr hc hL hR y))) ?_ (Path.nil _)).le
    have := Path.append (path_tr_inv hc hL hR y) (path_tr hc hL hR y)
    simpa [inv1_inv1] using this
  rw [inv1_inv1] at h2
  have := h1.trans (by simpa using h2)
  simpa [tl, e1, e2] using this

/-- The transported arrow from a position to itself reduces to the empty word in two steps. -/
theorem α_diag {c : g.Pos} {p : Fin g.nv} (hp : g.part p = base hL hR) :
    g.StepLe p p 2 (α hc hL hR c c p) [] := by
  have h := StepLe.tl_diag hc hL hR (g.edge c p)
  rw [hc.structural.2.1 c p, hat_edge hc hL hR hp] at h
  exact h

/-- The transported arrow to the base reduces to the empty word in two steps. -/
theorem α_base (c : g.Pos) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    g.StepLe p p 2 (α hc hL hR c (base hL hR) p) [] := by
  have hd : g.edge (base hL hR) p = p := by rw [← hp]; exact hc.diag p
  have htr : tr hc hL hR p = (p, base hL hR, false) := by simp [tr, hat_of_base hc hL hR hp, hp]
  have htr' : tr hc hL hR (g.edge c p) = (p, c, false) := by
    simp [tr, hat_edge hc hL hR hp, hc.structural.2.1 c p]
  have hw : α hc hL hR c (base hL hR) p = [(p, base hL hR, true), (p, c, true), (p, c, false)] := by
    simp [α, tl, src, tgt, hd, htr, htr', inv1]
  rw [hw]
  have hrel : [(p, base hL hR, true)] ∈ g.rels := by simpa [hp] using hc.diag_rel p
  have hpp : g.Path p p [(p, base hL hR, true)] := by
    show g.src (p, base hL hR, true) = p ∧ g.tgt (p, base hL hR, true) = p
    simp [src, tgt, hd]
  have hpc : g.Path p p [(p, c, true), (p, c, false)] := by
    show g.src (p, c, true) = p ∧ g.src (p, c, false) = g.tgt (p, c, true) ∧ g.tgt (p, c, false) = p
    simp [src, tgt]
  have h1 : g.StepLe p p 1 ([] ++ [(p, base hL hR, true)] ++ [(p, c, true), (p, c, false)])
      ([] ++ [] ++ [(p, c, true), (p, c, false)]) := (StepLe.rel hrel hpp).context (Path.nil p) hpc
  have h2 : g.StepLe p p 1 ([] ++ [(p, c, true), g.inv1 (p, c, true)] ++ []) ([] ++ []) :=
    (StepIn.single (Step.delPair [] [] (p, c, true)) (by simpa [inv1] using hpc) (Path.nil p)).le
  have := h1.trans h2
  simpa [inv1] using this

/-- **A listed difference after transport**: two paths `A`, `B` from `x` to `z` whose difference `B⁻¹ A`
is a relator have transports differing by at most `|A| + 2|B| + 1` steps. -/
theorem StepLe.transport_agree {A B : List g.Letter} {x z : Fin g.nv} (hA : g.Path x z A) (hB : g.Path x z B)
    (hA0 : A ≠ []) (hB0 : B ≠ []) (hrel : g.inv B ++ A ∈ g.rels) :
    g.StepLe (hat hc hL hR x) (hat hc hL hR z) (A.length + 2 * B.length + 1) (tw hc hL hR A) (tw hc hL hR B) := by
  have h1 := StepLe.transport hc hL hR A x z hA hA0
  have h2 := StepLe.transport hc hL hR B x z hB hB0
  have h3 : g.StepLe x z (B.length + 1) A B := StepLe.subst' hA hB hrel
  have h4 := h3.context (path_tr_inv hc hL hR x) (path_tr hc hL hR z)
  refine ((h1.trans h4).trans h2.symm).mono (by omega)

/-! ### Reading the checks -/

omit hc hL hR in
/-- A word that can be followed from `x` to `y` is a path. -/
theorem path_of_follow : ∀ {x y : Fin g.nv} {w : List g.Letter}, g.follow x w = some y → g.Path x y w
  | x, y, [], h => by simp only [follow, Option.some.injEq] at h; exact h
  | x, y, a :: w, h => by
    simp only [follow] at h
    split_ifs at h with ha
    exact ⟨ha, path_of_follow h⟩

omit hc hL hR in
/-- Agreeing optional words are paths with the same ends whose combination is a listed relation. -/
theorem Agree.paths {A B : List g.Letter} {x : Fin g.nv} (h : g.Agree (some A) (some B) x) :
    ∃ z, g.Path x z A ∧ g.Path x z B ∧ g.inv B ++ A ∈ g.rels := by
  obtain ⟨a, b, ha, hb, hf, hs, hr⟩ := h
  cases ha; cases hb
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨z, path_of_follow hz, path_of_follow (hf ▸ hz), hr⟩

omit hL hR in
/-- At a vertex of part `c`, the predecessor lookup returns its predecessor. -/
theorem pre_eq {c d : g.Pos} {y : Fin g.nv} (hy : g.part y = c) :
    g.pre c d y = some (g.preV hc.structural c d y hy) :=
  (Option.some_get _).symm

omit hL hR in
/-- The positive horizontal ratio is the two-letter word through the preimage vertex. -/
theorem hRatio_true (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    g.hRatio true r i j x = some [(g.preV hc.structural (g.part x) (i, j) x rfl, g.part x, false),
      (g.preV hc.structural (g.part x) (i, j) x rfl, ((g.part x).1, r), true)] := by
  simp [hRatio, pre_eq hc rfl]

omit hL hR in
/-- The positive vertical ratio is the two-letter word through the preimage vertex. -/
theorem vRatio_true (l : Fin g.hL) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    g.vRatio true l i j x = some [(g.preV hc.structural (g.part x) (i, j) x rfl, g.part x, false),
      (g.preV hc.structural (g.part x) (i, j) x rfl, (l, (g.part x).2), true)] := by
  simp [vRatio, pre_eq hc rfl]

/-! ### Paths of the transported arrows -/

/-- The end of the transported arrow of `w_(c,d)` at `p`. -/
def σ (c d : g.Pos) (p : Fin g.nv) : Fin g.nv := hat hc hL hR (g.edge c (g.edge d p))

/-- The commutation word `α` from a base vertex is a path to `σ`. -/
theorem path_α {c d : g.Pos} {p : Fin g.nv} (hp : g.part p = base hL hR) :
    g.Path p (σ hc hL hR c d p) (α hc hL hR c d p) := by
  have h := path_tl hc hL hR (g.edge d p, c, true)
  simp only [src, tgt, ite_true] at h
  rwa [hat_edge hc hL hR hp] at h

/-- The vertex `σ` lies in the base part. -/
theorem part_σ (c d : g.Pos) (p : Fin g.nv) : g.part (σ hc hL hR c d p) = base hL hR := part_hat _ _ _ _

/-- The transport of a reversed edge is the inverse transported arrow. -/
theorem tl_rev {c d : g.Pos} {p : Fin g.nv} :
    tl hc hL hR (g.edge d p, c, false) = g.inv (α hc hL hR c d p) := by
  rw [α, ← tl_inv1]; rfl

/-- **Row independence of the transported horizontal edges** (Theorem 44.3: by the relations of
length four at `i = 0` and
`j = 0`, `w_(lr,i0)` does not depend on `l`). -/
theorem StepLe.α_row (l : Fin g.hL) (r : Fin g.hR) (i : Fin g.hL) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    g.StepLe q (σ hc hL hR ((base hL hR).1, r) (i, (base hL hR).2) q) 14
      (α hc hL hR (l, r) (i, (base hL hR).2) q) (α hc hL hR ((base hL hR).1, r) (i, (base hL hR).2) q) := by
  set o := base hL hR with ho
  set y := g.edge (i, o.2) q with hy
  set x := g.edge (o.1, r) y with hx
  have hpx : g.part x = (o.1, r) := hc.structural.2.1 _ _
  have hpy : g.part y = (i, o.2) := hc.structural.2.1 _ _
  have hV := hc.2.2.2.1 true l i o.1 o.2 x
  rw [vRatio_true hc, vRatio_true hc] at hV
  obtain ⟨z, hz1, hz0, hrel⟩ := Agree.paths hV
  have hy1 : g.preV hc.structural (g.part x) (i, o.2) x rfl = y :=
    preV_unique _ _ hpy (by rw [hpx])
  have hy0 : g.preV hc.structural (g.part x) (o.1, o.2) x rfl = hat hc hL hR x := rfl
  rw [hy1] at hz1 hrel
  rw [hy0] at hz0 hrel
  have hT := StepLe.transport_agree hc hL hR hz1 hz0 (by simp) (by simp) hrel
  -- the transported words
  have e1 : tw hc hL hR [(y, g.part x, false), (y, (l, (g.part x).2), true)] =
      g.inv (α hc hL hR (o.1, r) (i, o.2) q) ++ α hc hL hR (l, r) (i, o.2) q := by
    simp only [tw, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hpx]
    rw [hy, tl_rev]; rfl
  have hho : g.part (hat hc hL hR x) = o := part_hat _ _ _ _
  have hdo : g.edge o (hat hc hL hR x) = hat hc hL hR x := by rw [← hho]; exact hc.diag _
  have e0 : tw hc hL hR [(hat hc hL hR x, g.part x, false), (hat hc hL hR x, (l, (g.part x).2), true)] =
      g.inv (α hc hL hR (o.1, r) o (hat hc hL hR x)) ++ α hc hL hR (l, r) o (hat hc hL hR x) := by
    simp only [tw, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hpx]
    have h1 := (tl_rev hc hL hR (c := (o.1, r)) (d := o) (p := hat hc hL hR x))
    rw [hdo] at h1
    rw [h1]
    simp only [α, hdo]
  rw [e1, e0] at hT
  have hσ : σ hc hL hR (o.1, r) (i, o.2) q = hat hc hL hR x := rfl
  -- the trivial side
  have hb1 := α_base hc hL hR (o.1, r) hho
  have hb2 := α_base hc hL hR (l, r) hho
  have hb : g.StepLe (hat hc hL hR x) (hat hc hL hR x) 4
      (g.inv (α hc hL hR (o.1, r) o (hat hc hL hR x)) ++ α hc hL hR (l, r) o (hat hc hL hR x)) [] := by
    have := (hb1.inv hc.inv_rel).append hb2
    simpa [inv_nil] using this
  -- the endpoint of `α (l,r)`
  have hzx : hat hc hL hR z = hat hc hL hR x := Path.unique hT.path_right hb.path_left
  rw [hzx] at hT
  have h11 := hT.trans hb
  have hA := path_α hc hL hR (c := (o.1, r)) (d := (i, o.2)) hq
  rw [hσ] at hA ⊢
  obtain ⟨w, hw1, hw2⟩ := Path.split h11.path_left
  have hwq : w = q := Path.unique hw1 (Path.inv hA)
  rw [hwq] at hw2
  have h1 := h11.context hA (Path.nil (hat hc hL hR x))
  have h2 := (StepLe.mul_inv _ hA).context (Path.nil q) hw2
  simp only [List.append_nil, List.nil_append] at h1 h2
  have := h2.symm.trans (by simpa [List.append_assoc] using h1)
  exact this.mono (by rw [length_α])

/-- The transport of a ratio word `[(y, c₁)⁻¹, (y, c₂)]`. -/
theorem tw_ratio (y : Fin g.nv) (c₁ c₂ : g.Pos) :
    tw hc hL hR [(y, c₁, false), (y, c₂, true)] =
      g.inv (α hc hL hR c₁ (g.part y) (hat hc hL hR y)) ++ α hc hL hR c₂ (g.part y) (hat hc hL hR y) := by
  have e := edge_hat hc hL hR y
  simp only [tw, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have h1 := tl_rev hc hL hR (c := c₁) (d := g.part y) (p := hat hc hL hR y)
  rw [e] at h1
  rw [h1]
  simp only [α, e]

/-- **Independence of the middle from a listed ratio** (the pattern of Theorem 44.3): if the ratio from
`c₁` to `c₂` through `m` agrees with the ratio through `o` at the source `x = edge c₁ (edge m q)`, then the
transported arrows of `w_(c₂,m)` and `w_(c₁,m)` at `q` agree in 14 steps. -/
theorem StepLe.α_indep {c₁ c₂ m : g.Pos} {q : Fin g.nv} (hq : g.part q = base hL hR)
    (hag : g.Agree (some [(g.edge m q, c₁, false), (g.edge m q, c₂, true)])
      (some [(hat hc hL hR (g.edge c₁ (g.edge m q)), c₁, false),
        (hat hc hL hR (g.edge c₁ (g.edge m q)), c₂, true)]) (g.edge c₁ (g.edge m q))) :
    g.StepLe q (σ hc hL hR c₁ m q) 14 (α hc hL hR c₂ m q) (α hc hL hR c₁ m q) := by
  set o := base hL hR with ho
  set y := g.edge m q with hy
  set x := g.edge c₁ y with hx
  obtain ⟨z, hz1, hz0, hrel⟩ := Agree.paths hag
  have hT := StepLe.transport_agree hc hL hR hz1 hz0 (by simp) (by simp) hrel
  have hpy : g.part y = m := hc.structural.2.1 _ _
  have hho : g.part (hat hc hL hR x) = o := part_hat _ _ _ _
  rw [tw_ratio, tw_ratio, hpy, hho, hy, hat_edge hc hL hR hq, hat_of_base hc hL hR hho] at hT
  have hσ : σ hc hL hR c₁ m q = hat hc hL hR x := rfl
  have hb1 := α_base hc hL hR c₁ hho
  have hb2 := α_base hc hL hR c₂ hho
  have hb : g.StepLe (hat hc hL hR x) (hat hc hL hR x) 4
      (g.inv (α hc hL hR c₁ o (hat hc hL hR x)) ++ α hc hL hR c₂ o (hat hc hL hR x)) [] := by
    have := (hb1.inv hc.inv_rel).append hb2
    simpa [inv_nil] using this
  have hzx : hat hc hL hR z = hat hc hL hR x := Path.unique hT.path_right hb.path_left
  rw [hzx] at hT
  have h11 := hT.trans hb
  have hA := path_α hc hL hR (c := c₁) (d := m) hq
  rw [hσ] at hA ⊢
  obtain ⟨w, hw1, hw2⟩ := Path.split h11.path_left
  have hwq : w = q := Path.unique hw1 (Path.inv hA)
  rw [hwq] at hw2
  have h1 := h11.context hA (Path.nil (hat hc hL hR x))
  have h2 := (StepLe.mul_inv _ hA).context (Path.nil q) hw2
  simp only [List.append_nil, List.nil_append] at h1 h2
  have := h2.symm.trans (by simpa [List.append_assoc] using h1)
  exact this.mono (by rw [length_α])

/-- **Column independence of the transported vertical edges** (Theorem 44.3: `w_(lr,0j)` does not
depend on `r`). -/
theorem StepLe.α_col (l : Fin g.hL) (r : Fin g.hR) (j : Fin g.hR) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    g.StepLe q (σ hc hL hR (l, (base hL hR).2) ((base hL hR).1, j) q) 14
      (α hc hL hR (l, r) ((base hL hR).1, j) q) (α hc hL hR (l, (base hL hR).2) ((base hL hR).1, j) q) := by
  set o := base hL hR with ho
  set x := g.edge (l, o.2) (g.edge (o.1, j) q) with hx
  have hpx : g.part x = (l, o.2) := hc.structural.2.1 _ _
  have hpy : g.part (g.edge (o.1, j) q) = (o.1, j) := hc.structural.2.1 _ _
  have hH := hc.2.2.1 true r o.1 j o.2 x
  rw [hRatio_true hc, hRatio_true hc] at hH
  have hy1 : g.preV hc.structural (g.part x) (o.1, j) x rfl = g.edge (o.1, j) q :=
    preV_unique _ _ hpy (by rw [hpx])
  have hy0 : g.preV hc.structural (g.part x) (o.1, o.2) x rfl = hat hc hL hR x := rfl
  rw [hy1, hy0, hpx] at hH
  exact StepLe.α_indep hc hL hR hq hH

omit hc hL hR in
/-- A word reducing to the empty word is a loop. -/
theorem StepLe.eq_of_nil {s t : Fin g.nv} {N : ℕ} {u : List g.Letter} (h : g.StepLe s t N u []) : s = t :=
  h.path_right

/-- `a_(0i)` is trivial (Theorem 44.3: it is `1` when a subscript is `0`). -/
theorem StepLe.α_oRow (i : Fin g.hL) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    g.StepLe q q 16 (α hc hL hR (base hL hR) (i, (base hL hR).2) q) [] := by
  have h1 := StepLe.α_row hc hL hR i (base hL hR).2 i hq
  have h2 := α_diag hc hL hR (c := (i, (base hL hR).2)) hq
  have e := Path.unique h1.path_left h2.path_left
  rw [e] at h1
  exact (h1.symm.trans h2).mono (by omega)

/-- `b_(0j)` is trivial. -/
theorem StepLe.α_oCol (j : Fin g.hR) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    g.StepLe q q 16 (α hc hL hR (base hL hR) ((base hL hR).1, j) q) [] := by
  have h1 := StepLe.α_col hc hL hR (base hL hR).1 j j hq
  have h2 := α_diag hc hL hR (c := ((base hL hR).1, j)) hq
  have e := Path.unique h1.path_left h2.path_left
  rw [e] at h1
  exact (h1.symm.trans h2).mono (by omega)

/-- **A listed ratio difference after transport.** -/
theorem StepLe.ratio {y₁ y₀ x : Fin g.nv} {c₁ c₂ : g.Pos}
    (hag : g.Agree (some [(y₁, c₁, false), (y₁, c₂, true)]) (some [(y₀, c₁, false), (y₀, c₂, true)]) x) :
    ∃ z, g.StepLe (hat hc hL hR x) (hat hc hL hR z) 7
      (g.inv (α hc hL hR c₁ (g.part y₁) (hat hc hL hR y₁)) ++ α hc hL hR c₂ (g.part y₁) (hat hc hL hR y₁))
      (g.inv (α hc hL hR c₁ (g.part y₀) (hat hc hL hR y₀)) ++ α hc hL hR c₂ (g.part y₀) (hat hc hL hR y₀)) := by
  obtain ⟨z, hz1, hz0, hrel⟩ := Agree.paths hag
  have hT := StepLe.transport_agree hc hL hR hz1 hz0 (by simp) (by simp) hrel
  rw [tw_ratio, tw_ratio] at hT
  exact ⟨z, hT⟩

omit hc hL hR in
/-- A nonempty word determines the start of any path along it. -/
theorem Path.start_unique {s s' t t' : Fin g.nv} {w : List g.Letter} (h : g.Path s t w) (h' : g.Path s' t' w)
    (hw : w ≠ []) : s = s' := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w => exact h.1.symm.trans h'.1

/-- Every transported arrow is nonempty. -/
theorem α_ne_nil (c d : g.Pos) (p : Fin g.nv) : α hc hL hR c d p ≠ [] := by simp [α, tl]

/-- The arrow `a_(ri)` at `q`: the transported edge of `w_(0r,i0)`. -/
abbrev aA (r : Fin g.hR) (i : Fin g.hL) (q : Fin g.nv) : List g.Letter :=
  α hc hL hR ((base hL hR).1, r) (i, (base hL hR).2) q

/-- The arrow `b_(lj)` at `q`: the transported edge of `w_(l0,0j)`. -/
abbrev bA (l : Fin g.hL) (j : Fin g.hR) (q : Fin g.nv) : List g.Letter :=
  α hc hL hR (l, (base hL hR).2) ((base hL hR).1, j) q

/-- **A vertical ratio from the base is a `b`** (Theorem 44.3: the horizontal bisections are
`a_(ri) a_(si)⁻¹`, the vertical ones `b_(lj) b_(kj)⁻¹`, at `k = 0`). -/
theorem StepLe.vert_b (l i : Fin g.hL) (j : Fin g.hR) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    ∃ e, g.StepLe (σ hc hL hR (base hL hR) (i, j) p) e 23
      (g.inv (α hc hL hR (base hL hR) (i, j) p) ++ α hc hL hR (l, (base hL hR).2) (i, j) p)
      (bA hc hL hR l j (σ hc hL hR (base hL hR) (i, j) p)) := by
  set o := base hL hR with ho
  set x := g.edge o (g.edge (i, j) p) with hx
  have hpx : g.part x = o := hc.structural.2.1 _ _
  have hpy : g.part (g.edge (i, j) p) = (i, j) := hc.structural.2.1 _ _
  have hV := hc.2.2.2.1 true l i o.1 j x
  rw [vRatio_true hc, vRatio_true hc] at hV
  have hy1 : g.preV hc.structural (g.part x) (i, j) x rfl = g.edge (i, j) p :=
    preV_unique _ _ hpy (by rw [hpx])
  rw [hy1] at hV
  set y₀ := g.preV hc.structural (g.part x) (o.1, j) x rfl with hy₀
  have hpy₀ : g.part y₀ = (o.1, j) := (preV_spec _ _).1
  rw [hpx] at hV
  obtain ⟨z, hT⟩ := StepLe.ratio hc hL hR hV
  rw [hpy, hat_edge hc hL hR hp, hpy₀] at hT
  have hσ : σ hc hL hR o (i, j) p = hat hc hL hR x := rfl
  set p₀ := hat hc hL hR y₀
  have hp₀ : g.part p₀ = o := part_hat _ _ _ _
  have h16 := (StepLe.α_oCol hc hL hR j hp₀).inv hc.inv_rel
  simp only [inv_nil] at h16
  -- the start of the right side is `p₀`
  obtain ⟨w, hw1, hw2⟩ := Path.split hT.path_right
  have hs : hat hc hL hR x = p₀ := Path.start_unique hw1 h16.path_left (by
    intro h; have := congrArg List.length h; rw [length_inv, length_α] at this; simp at this)
  rw [hs] at hw1 hT
  have hw : w = p₀ := Path.unique hw1 h16.path_left
  rw [hw] at hw2
  have hctx := h16.context (Path.nil p₀) hw2
  simp only [List.nil_append] at hctx
  refine ⟨hat hc hL hR z, ?_⟩
  rw [hσ, hs]
  exact (hT.trans hctx).mono (by omega)

/-- The inverse of the commutation word is nonempty. -/
theorem inv_α_ne_nil (c d : g.Pos) (p : Fin g.nv) : g.inv (α hc hL hR c d p) ≠ [] := by
  intro h; have := congrArg List.length h; rw [length_inv, length_α] at this; simp at this

/-- **A horizontal ratio from the first column is an `a`** (Theorem 44.3: the horizontal bisections are
`a_(ri) a_(si)⁻¹`, at `s = 0`). -/
theorem StepLe.horiz_a (l : Fin g.hL) (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) {p : Fin g.nv}
    (hp : g.part p = base hL hR) :
    ∃ e, g.StepLe (σ hc hL hR (l, (base hL hR).2) (i, j) p) e 51
      (g.inv (α hc hL hR (l, (base hL hR).2) (i, j) p) ++ α hc hL hR (l, r) (i, j) p)
      (aA hc hL hR r i (σ hc hL hR (l, (base hL hR).2) (i, j) p)) := by
  set o := base hL hR with ho
  set x := g.edge (l, o.2) (g.edge (i, j) p) with hx
  have hpx : g.part x = (l, o.2) := hc.structural.2.1 _ _
  have hpy : g.part (g.edge (i, j) p) = (i, j) := hc.structural.2.1 _ _
  have hH := hc.2.2.1 true r i j o.2 x
  rw [hRatio_true hc, hRatio_true hc] at hH
  have hy1 : g.preV hc.structural (g.part x) (i, j) x rfl = g.edge (i, j) p :=
    preV_unique _ _ hpy (by rw [hpx])
  rw [hy1] at hH
  set y₀ := g.preV hc.structural (g.part x) (i, o.2) x rfl with hy₀
  have hpy₀ : g.part y₀ = (i, o.2) := (preV_spec _ _).1
  rw [hpx] at hH
  obtain ⟨z, hT⟩ := StepLe.ratio hc hL hR hH
  rw [hpy, hat_edge hc hL hR hp, hpy₀] at hT
  have hσ : σ hc hL hR (l, o.2) (i, j) p = hat hc hL hR x := rfl
  set p₀ := hat hc hL hR y₀
  have hp₀ : g.part p₀ = o := part_hat _ _ _ _
  -- the trivial part `α((l,0),(i,0))`
  have h1 := StepLe.α_row hc hL hR l o.2 i hp₀
  have h2 := StepLe.α_oRow hc hL hR i hp₀
  have e1 := Path.unique h1.path_right h2.path_left
  rw [e1] at h1
  have h30 := ((h1.trans h2).inv hc.inv_rel)
  simp only [inv_nil] at h30
  obtain ⟨w, hw1, hw2⟩ := Path.split hT.path_right
  have hs : hat hc hL hR x = p₀ := Path.start_unique hw1 h30.path_left (inv_α_ne_nil hc hL hR _ _ _)
  rw [hs] at hw1 hT
  have hw : w = p₀ := Path.unique hw1 h30.path_left
  rw [hw] at hw2
  have hctx := h30.context (Path.nil p₀) hw2
  simp only [List.nil_append] at hctx
  have h3 := StepLe.α_row hc hL hR l r i hp₀
  have e3 := Path.unique hw2 h3.path_left
  rw [← e3] at h3
  refine ⟨hat hc hL hR z, ?_⟩
  rw [hσ, hs]
  exact ((hT.trans hctx).trans h3).mono (by omega)

/-- **A vertical ratio from the first row is a `b`.** -/
theorem StepLe.vert_b' (l i : Fin g.hL) (r : Fin g.hR) (j : Fin g.hR) {p : Fin g.nv}
    (hp : g.part p = base hL hR) :
    ∃ e, g.StepLe (σ hc hL hR ((base hL hR).1, r) (i, j) p) e 51
      (g.inv (α hc hL hR ((base hL hR).1, r) (i, j) p) ++ α hc hL hR (l, r) (i, j) p)
      (bA hc hL hR l j (σ hc hL hR ((base hL hR).1, r) (i, j) p)) := by
  set o := base hL hR with ho
  set x := g.edge (o.1, r) (g.edge (i, j) p) with hx
  have hpx : g.part x = (o.1, r) := hc.structural.2.1 _ _
  have hpy : g.part (g.edge (i, j) p) = (i, j) := hc.structural.2.1 _ _
  have hV := hc.2.2.2.1 true l i o.1 j x
  rw [vRatio_true hc, vRatio_true hc] at hV
  have hy1 : g.preV hc.structural (g.part x) (i, j) x rfl = g.edge (i, j) p :=
    preV_unique _ _ hpy (by rw [hpx])
  rw [hy1] at hV
  set y₀ := g.preV hc.structural (g.part x) (o.1, j) x rfl with hy₀
  have hpy₀ : g.part y₀ = (o.1, j) := (preV_spec _ _).1
  rw [hpx] at hV
  obtain ⟨z, hT⟩ := StepLe.ratio hc hL hR hV
  rw [hpy, hat_edge hc hL hR hp, hpy₀] at hT
  have hσ : σ hc hL hR (o.1, r) (i, j) p = hat hc hL hR x := rfl
  set p₀ := hat hc hL hR y₀
  have hp₀ : g.part p₀ = o := part_hat _ _ _ _
  have h1 := StepLe.α_col hc hL hR o.1 r j hp₀
  have h2 := StepLe.α_oCol hc hL hR j hp₀
  have e1 := Path.unique h1.path_right h2.path_left
  rw [e1] at h1
  have h30 := ((h1.trans h2).inv hc.inv_rel)
  simp only [inv_nil] at h30
  obtain ⟨w, hw1, hw2⟩ := Path.split hT.path_right
  have hs : hat hc hL hR x = p₀ := Path.start_unique hw1 h30.path_left (inv_α_ne_nil hc hL hR _ _ _)
  rw [hs] at hw1 hT
  have hw : w = p₀ := Path.unique hw1 h30.path_left
  rw [hw] at hw2
  have hctx := h30.context (Path.nil p₀) hw2
  simp only [List.nil_append] at hctx
  have h3 := StepLe.α_col hc hL hR l r j hp₀
  have e3 := Path.unique hw2 h3.path_left
  rw [← e3] at h3
  refine ⟨hat hc hL hR z, ?_⟩
  rw [hσ, hs]
  exact ((hT.trans hctx).trans h3).mono (by omega)

omit hc hL hR in
/-- Cancelling two adjacent inverse pairs. -/
theorem StepLe.cancel₂ {p q₁ q₂ q₃ : Fin g.nv} {X Y Z : List g.Letter} (hX : g.Path p q₁ X)
    (hY : g.Path p q₂ Y) (hZ : g.Path p q₃ Z) :
    g.StepLe p q₃ (X.length + Y.length) (X ++ (g.inv X ++ Y) ++ (g.inv Y ++ Z)) Z := by
  have h1 := (StepLe.mul_inv X hX).context (Path.nil p) (Path.append hY (Path.append (Path.inv hY) hZ))
  have h2 := (StepLe.mul_inv Y hY).context (Path.nil p) hZ
  simp only [List.nil_append, List.append_assoc] at h1 h2
  have := h1.trans h2
  simpa [List.append_assoc] using this

/-- **The rectangle, vertical first** (Theorem 44.3: `w_(lr,ij) = a_(ri) b_(lj) w_(00,ij)`). -/
theorem StepLe.rect_ba (l : Fin g.hL) (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) {p : Fin g.nv}
    (hp : g.part p = base hL hR) :
    g.StepLe p (σ hc hL hR (l, r) (i, j) p) 80 (α hc hL hR (l, r) (i, j) p)
      (α hc hL hR (base hL hR) (i, j) p ++ bA hc hL hR l j (σ hc hL hR (base hL hR) (i, j) p) ++
        aA hc hL hR r i (σ hc hL hR (l, (base hL hR).2) (i, j) p)) := by
  have hX := path_α hc hL hR (c := base hL hR) (d := (i, j)) hp
  have hY := path_α hc hL hR (c := (l, (base hL hR).2)) (d := (i, j)) hp
  have hZ := path_α hc hL hR (c := (l, r)) (d := (i, j)) hp
  have hc6 := StepLe.cancel₂ hX hY hZ
  obtain ⟨e₁, hb⟩ := StepLe.vert_b hc hL hR l i j hp
  obtain ⟨e₂, ha⟩ := StepLe.horiz_a hc hL hR l r i j hp
  have he₁ : e₁ = σ hc hL hR (l, (base hL hR).2) (i, j) p :=
    Path.unique hb.path_left (Path.append (Path.inv hX) hY)
  have he₂ : e₂ = σ hc hL hR (l, r) (i, j) p := Path.unique ha.path_left (Path.append (Path.inv hY) hZ)
  rw [he₁] at hb
  rw [he₂] at ha
  have h1 := (hb.append ha).context hX (Path.nil _)
  simp only [List.append_nil] at h1
  rw [length_α, length_α] at hc6
  have := hc6.symm.trans (by simpa [List.append_assoc] using h1)
  exact this.mono (by omega)

/-- **The rectangle, horizontal first** (`w_(lr,ij) = b_(lj) a_(ri) w_(00,ij)`). -/
theorem StepLe.rect_ab (l : Fin g.hL) (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) {p : Fin g.nv}
    (hp : g.part p = base hL hR) :
    g.StepLe p (σ hc hL hR (l, r) (i, j) p) 108 (α hc hL hR (l, r) (i, j) p)
      (α hc hL hR (base hL hR) (i, j) p ++ aA hc hL hR r i (σ hc hL hR (base hL hR) (i, j) p) ++
        bA hc hL hR l j (σ hc hL hR ((base hL hR).1, r) (i, j) p)) := by
  have hX := path_α hc hL hR (c := base hL hR) (d := (i, j)) hp
  have hY := path_α hc hL hR (c := ((base hL hR).1, r)) (d := (i, j)) hp
  have hZ := path_α hc hL hR (c := (l, r)) (d := (i, j)) hp
  have hc6 := StepLe.cancel₂ hX hY hZ
  obtain ⟨e₁, ha⟩ := StepLe.horiz_a hc hL hR (base hL hR).1 r i j hp
  obtain ⟨e₂, hb⟩ := StepLe.vert_b' hc hL hR l i r j hp
  have he₁ : e₁ = σ hc hL hR ((base hL hR).1, r) (i, j) p :=
    Path.unique ha.path_left (Path.append (Path.inv hX) hY)
  have he₂ : e₂ = σ hc hL hR (l, r) (i, j) p := Path.unique hb.path_left (Path.append (Path.inv hY) hZ)
  rw [he₁] at ha
  rw [he₂] at hb
  have h1 := (ha.append hb).context hX (Path.nil _)
  simp only [List.append_nil] at h1
  rw [length_α, length_α] at hc6
  have := hc6.symm.trans (by simpa [List.append_assoc] using h1)
  exact this.mono (by omega)

/-- Every vertex under the base is the end of the transported arrow of `w_(00,m)` at some vertex. -/
theorem exists_σ_base (m : g.Pos) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    ∃ p, g.part p = base hL hR ∧ σ hc hL hR (base hL hR) m p = q := by
  set y := g.preV hc.structural (base hL hR) m q hq
  obtain ⟨hy1, hy2⟩ := preV_spec hc.structural (c := base hL hR) (d := m) hq
  refine ⟨hat hc hL hR y, part_hat _ _ _ _, ?_⟩
  have e : g.edge m (hat hc hL hR y) = y := by
    have := edge_hat hc hL hR y; rwa [hy1] at this
  simp only [σ, e]
  exact (congrArg (hat hc hL hR) hy2).trans (hat_of_base hc hL hR hq)

/-- **The exchange of `a` and `b`** (Theorem 44.3: the `a`'s commute with the `b`'s): at every vertex
under the base, `b_(lj)` followed by `a_(ri)` and `a_(ri)` followed by `b_(lj)` differ by at most 194 steps. -/
theorem StepLe.exchange (l : Fin g.hL) (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) {q : Fin g.nv}
    (hq : g.part q = base hL hR) :
    ∃ e, g.StepLe q e 194
      (bA hc hL hR l j q ++ aA hc hL hR r i (σ hc hL hR (l, (base hL hR).2) ((base hL hR).1, j) q))
      (aA hc hL hR r i q ++ bA hc hL hR l j (σ hc hL hR ((base hL hR).1, r) (i, (base hL hR).2) q)) := by
  obtain ⟨p, hp, hpq⟩ := exists_σ_base hc hL hR (i, j) hq
  have h1 := StepLe.rect_ba hc hL hR l r i j hp
  have h2 := StepLe.rect_ab hc hL hR l r i j hp
  rw [hpq] at h1 h2
  have h3 := h1.symm.trans h2
  have hX := path_α hc hL hR (c := base hL hR) (d := (i, j)) hp
  rw [hpq] at hX
  -- the ends of the middle arrows
  have hl := h3.path_left
  rw [List.append_assoc] at hl
  obtain ⟨w₁, hw₁, hw₁'⟩ := Path.split hl
  obtain ⟨w₁', hb₁, ha₁⟩ := Path.split hw₁'
  have eq₁ : w₁ = q := Path.unique hw₁ hX
  rw [eq₁] at hb₁
  have eb := Path.unique hb₁ (path_α hc hL hR (c := (l, (base hL hR).2)) (d := ((base hL hR).1, j)) hq)
  have hr' := h3.path_right
  rw [List.append_assoc] at hr'
  obtain ⟨w₂, hw₂, hw₂'⟩ := Path.split hr'
  obtain ⟨w₂', ha₂, hb₂⟩ := Path.split hw₂'
  have eq₂ : w₂ = q := Path.unique hw₂ hX
  rw [eq₂] at ha₂
  have ea := Path.unique ha₂ (path_α hc hL hR (c := ((base hL hR).1, r)) (d := (i, (base hL hR).2)) hq)
  -- the starts of the second arrows
  have hX₁ := path_α hc hL hR (c := (base hL hR).1 |> fun _ => ((base hL hR).1, r)) (d := (i, (base hL hR).2))
    (part_σ hc hL hR (l, (base hL hR).2) (i, j) p)
  have hs₁ := Path.start_unique ha₁ hX₁ (α_ne_nil hc hL hR _ _ _)
  have hX₂ := path_α hc hL hR (c := (l, (base hL hR).2)) (d := ((base hL hR).1, j))
    (part_σ hc hL hR ((base hL hR).1, r) (i, j) p)
  have hs₂ := Path.start_unique hb₂ hX₂ (α_ne_nil hc hL hR _ _ _)
  have e₁ : σ hc hL hR (l, (base hL hR).2) (i, j) p = σ hc hL hR (l, (base hL hR).2) ((base hL hR).1, j) q :=
    hs₁.symm.trans eb
  have e₂ : σ hc hL hR ((base hL hR).1, r) (i, j) p = σ hc hL hR ((base hL hR).1, r) (i, (base hL hR).2) q :=
    hs₂.symm.trans ea
  -- cancel the common first arrow
  have hW₁ := eq₁ ▸ hw₁'
  have hW₂ := eq₂ ▸ hw₂'
  have hc1 := (StepLe.inv_mul _ hX).context (Path.nil q) hW₁
  have hc2 := (StepLe.inv_mul _ hX).context (Path.nil q) hW₂
  simp only [List.nil_append] at hc1 hc2
  have h4 := h3.context (Path.inv hX) (Path.nil _)
  simp only [List.append_nil] at h4
  have h5 := (hc1.symm.trans (by simpa [List.append_assoc] using h4)).trans hc2
  rw [e₁, e₂] at h5
  exact ⟨_, h5.mono (by simp [length_α])⟩

omit hL hR in
/-- The negative horizontal ratio is the two-letter word through the edge preimage. -/
theorem hRatio_false (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    g.hRatio false r i j x = some [(x, (i, j), true),
      (g.preV hc.structural (i, j) ((g.part x).1, r) (g.edge (i, j) x) (hc.structural.2.1 _ _), (i, j), false)] := by
  simp [hRatio, pre_eq hc (hc.structural.2.1 (i, j) x)]

omit hL hR in
/-- The negative vertical ratio is the two-letter word through the edge preimage. -/
theorem vRatio_false (l : Fin g.hL) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    g.vRatio false l i j x = some [(x, (i, j), true),
      (g.preV hc.structural (i, j) (l, (g.part x).2) (g.edge (i, j) x) (hc.structural.2.1 _ _), (i, j), false)] := by
  simp [vRatio, pre_eq hc (hc.structural.2.1 (i, j) x)]

/-- The transport of a dual ratio word `[(x, c), (z, c)⁻¹]`. -/
theorem tw_dual (x z : Fin g.nv) (c : g.Pos) :
    tw hc hL hR [(x, c, true), (z, c, false)] =
      α hc hL hR c (g.part x) (hat hc hL hR x) ++ g.inv (α hc hL hR c (g.part z) (hat hc hL hR z)) := by
  have ex := edge_hat hc hL hR x
  have ez := edge_hat hc hL hR z
  simp only [tw, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have h1 := tl_rev hc hL hR (c := c) (d := g.part z) (p := hat hc hL hR z)
  rw [ez] at h1
  rw [h1]
  simp only [α, ex]

/-- `w_(ij, 0r)` transported is `b_(ir)` (rectangle at a source in the first row, Theorem 44.3). -/
theorem StepLe.α_firstRow (i : Fin g.hL) (j r : Fin g.hR) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    g.StepLe p (σ hc hL hR (i, j) ((base hL hR).1, r) p) 98 (α hc hL hR (i, j) ((base hL hR).1, r) p)
      (bA hc hL hR i r p) := by
  have h1 := StepLe.rect_ba hc hL hR i j (base hL hR).1 r hp
  have h16 := StepLe.α_oCol hc hL hR r hp
  have hp1 : g.part (σ hc hL hR (i, (base hL hR).2) ((base hL hR).1, r) p) = base hL hR := part_σ _ _ _ _ _ _
  have h2 : g.StepLe _ _ 2 (aA hc hL hR j (base hL hR).1 (σ hc hL hR (i, (base hL hR).2) ((base hL hR).1, r) p)) [] :=
    α_base hc hL hR ((base hL hR).1, j) hp1
  have hb := path_α hc hL hR (c := (i, (base hL hR).2)) (d := ((base hL hR).1, r)) hp
  have e1 : σ hc hL hR (base hL hR) ((base hL hR).1, r) p = p :=
    Path.unique (path_α hc hL hR (c := base hL hR) (d := ((base hL hR).1, r)) hp) h16.path_left
  rw [e1] at h1
  have hct := ((h16.append (StepLe.refl hb 0)).append h2)
  simp only [List.nil_append, List.append_nil, Nat.add_zero] at hct
  have e2 : σ hc hL hR (i, j) ((base hL hR).1, r) p = σ hc hL hR (i, (base hL hR).2) ((base hL hR).1, r) p :=
    Path.unique h1.path_right (by simpa [List.append_assoc] using hct.path_left)
  rw [e2] at h1 ⊢
  have := h1.trans (by simpa [List.append_assoc] using hct)
  exact this.mono (by omega)

/-- `w_(ij, l0)` transported is `a_(jl)`. -/
theorem StepLe.α_firstCol (i l : Fin g.hL) (j : Fin g.hR) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    g.StepLe p (σ hc hL hR (i, j) (l, (base hL hR).2) p) 126 (α hc hL hR (i, j) (l, (base hL hR).2) p)
      (aA hc hL hR j l p) := by
  have h1 := StepLe.rect_ab hc hL hR i j l (base hL hR).2 hp
  have h16 := StepLe.α_oRow hc hL hR l hp
  have hp1 : g.part (σ hc hL hR ((base hL hR).1, j) (l, (base hL hR).2) p) = base hL hR := part_σ _ _ _ _ _ _
  have h2 : g.StepLe _ _ 2 (bA hc hL hR i (base hL hR).2 (σ hc hL hR ((base hL hR).1, j) (l, (base hL hR).2) p))
      [] := α_base hc hL hR (i, (base hL hR).2) hp1
  have hb := path_α hc hL hR (c := ((base hL hR).1, j)) (d := (l, (base hL hR).2)) hp
  have e1 : σ hc hL hR (base hL hR) (l, (base hL hR).2) p = p :=
    Path.unique (path_α hc hL hR (c := base hL hR) (d := (l, (base hL hR).2)) hp) h16.path_left
  rw [e1] at h1
  have hct := ((h16.append (StepLe.refl hb 0)).append h2)
  simp only [List.nil_append, List.append_nil, Nat.add_zero] at hct
  have e2 : σ hc hL hR (i, j) (l, (base hL hR).2) p = σ hc hL hR ((base hL hR).1, j) (l, (base hL hR).2) p :=
    Path.unique h1.path_right (by simpa [List.append_assoc] using hct.path_left)
  rw [e2] at h1 ⊢
  have := h1.trans (by simpa [List.append_assoc] using hct)
  exact this.mono (by omega)

/-- **The inverse of a `b` is pointwise an `a`** (Theorem 44.3: the dual horizontal bisection from `00` to
`0r` through `ij` is `b_(ir)⁻¹`, and its arrow at every source is the arrow of some `a_(rk)`). -/
theorem StepLe.dual_h (i : Fin g.hL) (r : Fin g.hR) {x : Fin g.nv} (hx : g.part x = base hL hR) :
    ∃ p k e, g.part p = base hL hR ∧ g.StepLe x e 158 (g.inv (bA hc hL hR i r p)) (aA hc hL hR r k x) := by
  set o := base hL hR with ho
  obtain ⟨k, j', hag⟩ := hc.2.2.2.2.1 false r i o.2 x
  have hag' : g.Agree (g.hRatio false r i o.2 x) (g.hRatio true r k j' x) x := hag
  rw [hRatio_false hc, hRatio_true hc] at hag'
  clear hag
  obtain ⟨z, hz1, hz0, hrel⟩ := Agree.paths hag'
  have hT := StepLe.transport_agree hc hL hR hz1 hz0 (by simp) (by simp) hrel
  rw [tw_dual, tw_ratio] at hT
  set zz := g.preV hc.structural (i, o.2) ((g.part x).1, r) (g.edge (i, o.2) x) (hc.structural.2.1 _ _)
    with hzz
  set y' := g.preV hc.structural (g.part x) (k, j') x rfl with hy'
  have hpz : g.part zz = (o.1, r) := by rw [hzz, (preV_spec _ _).1, hx]
  have hpy' : g.part y' = (k, j') := (preV_spec _ _).1
  rw [hpz, hpy'] at hT
  simp only [hx] at hT
  rw [hat_of_base hc hL hR hx] at hT
  set p := hat hc hL hR zz
  have hp : g.part p = o := part_hat _ _ _ _
  -- the left side: `α((i,o.2), o, x)` is trivial and the rest is `b⁻¹`
  have hl1 := α_base hc hL hR (i, o.2) hx
  have hl2 := (StepLe.α_firstRow hc hL hR i o.2 r hp).inv hc.inv_rel
  obtain ⟨w, hw1, hw2⟩ := Path.split hT.path_left
  have hw : w = x := Path.unique hw1 hl1.path_left
  rw [hw] at hw2
  have ew := Path.start_unique hw2 hl2.path_left (inv_α_ne_nil hc hL hR _ _ _)
  rw [← ew] at hl2
  have hleft := hl1.append hl2
  simp only [List.nil_append] at hleft
  -- the right side: a horizontal ratio from the base, an `a`
  set p' := hat hc hL hR y'
  have hp' : g.part p' = o := part_hat _ _ _ _
  obtain ⟨e₃, ha⟩ := StepLe.horiz_a hc hL hR o.1 r k j' hp'
  have es := Path.start_unique hT.path_right ha.path_left (by simp [inv_α_ne_nil])
  rw [← es] at ha
  have he₃ := Path.unique hT.path_right ha.path_left
  have ep : p = hat hc hL hR z := Path.unique hleft.path_left hT.path_left
  rw [← ep] at hT he₃
  rw [← he₃] at ha
  have hT7 := hT.mono (N' := 7) (by simp)
  exact ⟨p, k, p, hp, ((hleft.symm.trans hT7).trans ha).mono (by omega)⟩

/-- **The inverse of an `a` is pointwise a `b`** (Theorem 44.3: likewise every `a_(jl)⁻¹` is pointwise
some `b_(lk)`). -/
theorem StepLe.dual_v (j : Fin g.hR) (l : Fin g.hL) {x : Fin g.nv} (hx : g.part x = base hL hR) :
    ∃ p k e, g.part p = base hL hR ∧ g.StepLe x e 158 (g.inv (aA hc hL hR j l p)) (bA hc hL hR l k x) := by
  set o := base hL hR with ho
  obtain ⟨i', k, hag⟩ := hc.2.2.2.2.2.1 false l o.1 j x
  have hag' : g.Agree (g.vRatio false l o.1 j x) (g.vRatio true l i' k x) x := hag
  rw [vRatio_false hc, vRatio_true hc] at hag'
  clear hag
  obtain ⟨z, hz1, hz0, hrel⟩ := Agree.paths hag'
  have hT := StepLe.transport_agree hc hL hR hz1 hz0 (by simp) (by simp) hrel
  rw [tw_dual, tw_ratio] at hT
  set zz := g.preV hc.structural (o.1, j) (l, (g.part x).2) (g.edge (o.1, j) x) (hc.structural.2.1 _ _)
    with hzz
  set y' := g.preV hc.structural (g.part x) (i', k) x rfl with hy'
  have hpz : g.part zz = (l, o.2) := by rw [hzz, (preV_spec _ _).1, hx]
  have hpy' : g.part y' = (i', k) := (preV_spec _ _).1
  rw [hpz, hpy'] at hT
  simp only [hx] at hT
  rw [hat_of_base hc hL hR hx] at hT
  set p := hat hc hL hR zz
  have hp : g.part p = o := part_hat _ _ _ _
  have hl1 := α_base hc hL hR (o.1, j) hx
  have hl2 := (StepLe.α_firstCol hc hL hR o.1 l j hp).inv hc.inv_rel
  obtain ⟨w, hw1, hw2⟩ := Path.split hT.path_left
  have hw : w = x := Path.unique hw1 hl1.path_left
  rw [hw] at hw2
  have ew := Path.start_unique hw2 hl2.path_left (inv_α_ne_nil hc hL hR _ _ _)
  rw [← ew] at hl2
  have hleft := hl1.append hl2
  simp only [List.nil_append] at hleft
  set p' := hat hc hL hR y'
  have hp' : g.part p' = o := part_hat _ _ _ _
  obtain ⟨e₃, hb⟩ := StepLe.vert_b hc hL hR l i' k hp'
  have es := Path.start_unique hT.path_right hb.path_left (by simp [inv_α_ne_nil])
  rw [← es] at hb
  have he₃ := Path.unique hT.path_right hb.path_left
  have ep : p = hat hc hL hR z := Path.unique hleft.path_left hT.path_left
  rw [← ep] at hT he₃
  rw [← he₃] at hb
  have hT7 := hT.mono (N' := 7) (by simp)
  exact ⟨p, k, p, hp, ((hleft.symm.trans hT7).trans hb).mono (by omega)⟩

end LoopGraph

end SymPlGH.Decision.Loops
