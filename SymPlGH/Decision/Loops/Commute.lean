module

public import SymPlGH.Decision.Loops.Step6

/-!
# The loop groups are abelian (Theorem 44.3, conclusion)

Theorem 44.3: of two loops at one vertex, the first is written as an a-word and the second
as a b-word; their bisections commute and fix the vertex, so the loops commute. Signed arrows `a_(ri)^{±1}`,
`b_(lj)^{±1}` (`SArr`) are realized from a start vertex under the base position (`ar`, `realizeW`); the
inverse of an arrow at `q` is the inverse of the arrow ending at `q` (`σinv`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} (hc : g.Checks) (hL : 0 < g.hL) (hR : 0 < g.hR)

/-- The start of the transported arrow of `w_(c,d)` ending at `q`. -/
def σinv (c d : g.Pos) (q : Fin g.nv) : Fin g.nv :=
  hat hc hL hR (g.preV hc.structural c d (g.edge c q) (hc.structural.2.1 _ _))

/-- The inverse transport lands in the base part. -/
theorem part_σinv (c d : g.Pos) (q : Fin g.nv) : g.part (σinv hc hL hR c d q) = base hL hR :=
  part_hat _ _ _ _

/-- The transport undoes the inverse transport on the base part. -/
theorem σ_σinv (c d : g.Pos) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    σ hc hL hR c d (σinv hc hL hR c d q) = q := by
  set y := g.preV hc.structural c d (g.edge c q) (hc.structural.2.1 _ _)
  obtain ⟨hy1, hy2⟩ := preV_spec hc.structural (c := c) (d := d) (hc.structural.2.1 c q)
  have e : g.edge d (hat hc hL hR y) = y := by
    have := edge_hat hc hL hR y; rwa [hy1] at this
  show hat hc hL hR (g.edge c (g.edge d (hat hc hL hR y))) = q
  rw [e, show g.edge c y = g.edge c q from hy2, hat_edge hc hL hR hq]

/-- The inverse transport undoes the transport on the base part. -/
theorem σinv_σ (c d : g.Pos) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    σinv hc hL hR c d (σ hc hL hR c d p) = p := by
  have hY : g.part (g.edge c (g.edge d p)) = c := hc.structural.2.1 _ _
  have e1 : g.edge c (σ hc hL hR c d p) = g.edge c (g.edge d p) := by
    have := edge_hat hc hL hR (g.edge c (g.edge d p)); rwa [hY] at this
  have e2 : g.preV hc.structural c d (g.edge c (σ hc hL hR c d p)) (hc.structural.2.1 _ _) = g.edge d p :=
    preV_unique _ _ (hc.structural.2.1 _ _) e1.symm
  simp only [σinv, e2, hat_edge hc hL hR hp]

/-- A signed arrow: `a` (`isA`) or `b`, its indices (row, column), its sign. -/
structure SArr (g : LoopGraph) where
  isA : Bool
  row : Fin g.hL
  col : Fin g.hR
  sign : Bool

/-- The target position of the bisection of an arrow: `(0, r)` for `a_(ri)`, `(l, 0)` for `b_(lj)`. -/
def SArr.c (x : SArr g) : g.Pos := if x.isA then ((base hL hR).1, x.col) else (x.row, (base hL hR).2)

/-- The source position of the bisection of an arrow: `(i, 0)` for `a_(ri)`, `(0, j)` for `b_(lj)`. -/
def SArr.d (x : SArr g) : g.Pos := if x.isA then (x.row, (base hL hR).2) else ((base hL hR).1, x.col)

/-- The end of a signed arrow from `q`. -/
def SArr.next (x : SArr g) (q : Fin g.nv) : Fin g.nv :=
  if x.sign then σ hc hL hR (x.c hL hR) (x.d hL hR) q else σinv hc hL hR (x.c hL hR) (x.d hL hR) q

/-- The word of a signed arrow from `q`. -/
def SArr.ar (x : SArr g) (q : Fin g.nv) : List g.Letter :=
  if x.sign then α hc hL hR (x.c hL hR) (x.d hL hR) q
  else g.inv (α hc hL hR (x.c hL hR) (x.d hL hR) (σinv hc hL hR (x.c hL hR) (x.d hL hR) q))

/-- The next base vertex of a symmetric arrow lies in the base part. -/
theorem part_next (x : SArr g) (q : Fin g.nv) : g.part (x.next hc hL hR q) = base hL hR := by
  unfold SArr.next; split_ifs
  · exact part_σ _ _ _ _ _ _
  · exact part_σinv _ _ _ _ _ _

/-- The word of a symmetric arrow is a path from a base vertex to its next base vertex. -/
theorem path_ar (x : SArr g) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    g.Path q (x.next hc hL hR q) (x.ar hc hL hR q) := by
  unfold SArr.ar SArr.next
  split_ifs
  · exact path_α hc hL hR hq
  · have h := Path.inv (path_α hc hL hR (c := x.c hL hR) (d := x.d hL hR) (part_σinv hc hL hR (x.c hL hR) (x.d hL hR) q))
    rwa [σ_σinv hc hL hR _ _ hq] at h

/-- The word of a symmetric arrow has three letters. -/
theorem length_ar (x : SArr g) (q : Fin g.nv) : (x.ar hc hL hR q).length = 3 := by
  unfold SArr.ar; split_ifs <;> simp [length_inv, length_α]

/-- The end of a word of signed arrows. -/
def endW : Fin g.nv → List (SArr g) → Fin g.nv
  | q, [] => q
  | q, x :: xs => endW (x.next hc hL hR q) xs

/-- **The realization of a word of signed arrows** from `q`. -/
def realizeW : Fin g.nv → List (SArr g) → List g.Letter
  | _, [] => []
  | q, x :: xs => x.ar hc hL hR q ++ realizeW (x.next hc hL hR q) xs

/-- The end vertex of a word of symmetric arrows from a base vertex lies in the base part. -/
theorem part_endW : ∀ (q : Fin g.nv) (U : List (SArr g)), g.part q = base hL hR →
    g.part (endW hc hL hR q U) = base hL hR
  | _, [], h => h
  | q, x :: xs, _ => part_endW (x.next hc hL hR q) xs (part_next hc hL hR x q)

/-- The realized word of a list of symmetric arrows is a path from a base vertex to its end vertex. -/
theorem path_realizeW : ∀ {q : Fin g.nv} (U : List (SArr g)), g.part q = base hL hR →
    g.Path q (endW hc hL hR q U) (realizeW hc hL hR q U)
  | q, [], _ => Path.nil q
  | q, x :: xs, hq => Path.append (path_ar hc hL hR x hq) (path_realizeW xs (part_next hc hL hR x q))

/-- Realizing a concatenation realizes the first part and then the second from its end vertex. -/
theorem realizeW_append : ∀ (q : Fin g.nv) (U V : List (SArr g)),
    realizeW hc hL hR q (U ++ V) = realizeW hc hL hR q U ++ realizeW hc hL hR (endW hc hL hR q U) V
  | _, [], V => rfl
  | q, x :: xs, V => by
    simp only [List.cons_append, realizeW, endW, realizeW_append _ xs V, List.append_assoc]

/-- The end vertex of a concatenation is reached through the end vertex of the first part. -/
theorem endW_append : ∀ (q : Fin g.nv) (U V : List (SArr g)),
    endW hc hL hR q (U ++ V) = endW hc hL hR (endW hc hL hR q U) V
  | _, [], _ => rfl
  | q, x :: xs, V => endW_append (x.next hc hL hR q) xs V

/-! ### Exchanging an `a` and a `b` -/

/-- Realizing two arrows is concatenating their words. -/
theorem realizeW_pair (x y : SArr g) (q : Fin g.nv) :
    realizeW hc hL hR q [x, y] = x.ar hc hL hR q ++ y.ar hc hL hR (x.next hc hL hR q) := by
  simp [realizeW]

/-- Two words related by a derivation between paths from `q` have the same end. -/
theorem endW_eq_of_stepLe {q e : Fin g.nv} {N : ℕ} {U V : List (SArr g)} (hq : g.part q = base hL hR)
    (h : g.StepLe q e N (realizeW hc hL hR q U) (realizeW hc hL hR q V)) :
    endW hc hL hR q U = endW hc hL hR q V :=
  (Path.unique (path_realizeW hc hL hR U hq) h.path_left).trans
    (Path.unique h.path_right (path_realizeW hc hL hR V hq))

omit hc hL hR in
/-- **Conjugating a commutation**: from `B A ≈ A' B''` follows `B⁻¹ A' ≈ A B''⁻¹`. -/
theorem StepLe.conj {q' q t m : Fin g.nv} {N : ℕ} {A B A' B'' : List g.Letter} (hB : g.Path q' q B)
    (hA : g.Path q t A) (hA' : g.Path q' m A') (hB'' : g.Path m t B'')
    (h : g.StepLe q' t N (B ++ A) (A' ++ B'')) :
    g.StepLe q m (N + B.length + B''.length) (g.inv B ++ A') (A ++ g.inv B'') := by
  have h1 := (StepLe.mul_inv B'' hB'').symm.context (Path.append (Path.inv hB) hA') (Path.nil m)
  simp only [List.append_nil] at h1
  have h2 := h.symm.context (Path.inv hB) (Path.inv hB'')
  have h3 := (StepLe.inv_mul B hB).context (Path.nil q) (Path.append hA (Path.inv hB''))
  simp only [List.nil_append] at h3
  have := (h1.trans (by simpa [List.append_assoc] using h2)).trans (by simpa [List.append_assoc] using h3)
  exact this.mono (by omega)

/-- The positions of an `a`-arrow. -/
theorem SArr.c_a (i : Fin g.hL) (r : Fin g.hR) (s : Bool) :
    (SArr.mk true i r s).c hL hR = ((base hL hR).1, r) := rfl
/-- The second position of an `a` arrow is the left index with the base column. -/
theorem SArr.d_a (i : Fin g.hL) (r : Fin g.hR) (s : Bool) :
    (SArr.mk true i r s).d hL hR = (i, (base hL hR).2) := rfl
/-- The first position of a `b` arrow is the left index with the base column. -/
theorem SArr.c_b (l : Fin g.hL) (j : Fin g.hR) (s : Bool) :
    (SArr.mk false l j s).c hL hR = (l, (base hL hR).2) := rfl
/-- The second position of a `b` arrow is the base row with the right index. -/
theorem SArr.d_b (l : Fin g.hL) (j : Fin g.hR) (s : Bool) :
    (SArr.mk false l j s).d hL hR = ((base hL hR).1, j) := rfl

/-- A commutation of transported arrows at every base vertex. -/
def ArrComm (c d c' d' : g.Pos) (N : ℕ) : Prop :=
  ∀ q₀ : Fin g.nv, g.part q₀ = base hL hR → ∃ e, g.StepLe q₀ e N
    (α hc hL hR c d q₀ ++ α hc hL hR c' d' (σ hc hL hR c d q₀))
    (α hc hL hR c' d' q₀ ++ α hc hL hR c d (σ hc hL hR c' d' q₀))

/-- Arrow commutation is symmetric. -/
theorem ArrComm.symm {c d c' d' : g.Pos} {N : ℕ} (h : ArrComm hc hL hR c d c' d' N) :
    ArrComm hc hL hR c' d' c d N := fun q₀ h₀ => by
  obtain ⟨e, h⟩ := h q₀ h₀
  exact ⟨e, h.symm⟩

/-- The two ends of a commutation agree. -/
theorem ArrComm.ends {c d c' d' : g.Pos} {N : ℕ} (h : ArrComm hc hL hR c d c' d' N) {q₀ : Fin g.nv}
    (h₀ : g.part q₀ = base hL hR) :
    σ hc hL hR c' d' (σ hc hL hR c d q₀) = σ hc hL hR c d (σ hc hL hR c' d' q₀) := by
  obtain ⟨e, h⟩ := h q₀ h₀
  exact (Path.unique (Path.append (path_α hc hL hR h₀) (path_α hc hL hR (part_σ hc hL hR _ _ _)))
    h.path_left).trans
    (Path.unique h.path_right (Path.append (path_α hc hL hR h₀) (path_α hc hL hR (part_σ hc hL hR _ _ _))))

/-- **Conjugated commutation**: `x⁻¹ y ≈ y x⁻¹` for transported arrows. -/
theorem ArrComm.conj {c d c' d' : g.Pos} {N : ℕ} (h : ArrComm hc hL hR c d c' d' N) {q : Fin g.nv}
    (hq : g.part q = base hL hR) :
    ∃ e, g.StepLe q e (N + 6)
      (g.inv (α hc hL hR c d (σinv hc hL hR c d q)) ++ α hc hL hR c' d' (σinv hc hL hR c d q))
      (α hc hL hR c' d' q ++ g.inv (α hc hL hR c d (σinv hc hL hR c d (σ hc hL hR c' d' q)))) := by
  set q' := σinv hc hL hR c d q
  have hq' : g.part q' = base hL hR := part_σinv hc hL hR _ _ _
  have h1 : σ hc hL hR c d q' = q := σ_σinv hc hL hR _ _ hq
  have hE := ArrComm.ends hc hL hR h hq'
  rw [h1] at hE
  have h2 : σinv hc hL hR c d (σ hc hL hR c' d' q) = σ hc hL hR c' d' q' := by
    rw [hE, σinv_σ hc hL hR _ _ (part_σ hc hL hR _ _ _)]
  obtain ⟨e, h⟩ := h q' hq'
  rw [h1] at h
  have hB := path_α hc hL hR (c := c) (d := d) hq'
  rw [h1] at hB
  have hA := path_α hc hL hR (c := c') (d := d') hq
  have hA' := path_α hc hL hR (c := c') (d := d') hq'
  have hB'' := path_α hc hL hR (c := c) (d := d) (part_σ hc hL hR c' d' q')
  rw [← hE] at hB''
  have he : e = σ hc hL hR c' d' q := Path.unique h.path_left (Path.append hB (path_α hc hL hR hq))
  rw [he] at h
  have := StepLe.conj hB hA hA' hB'' h
  rw [h2]
  exact ⟨_, this.mono (by simp [length_α])⟩

/-- **Inverted commutation**: `y⁻¹ x⁻¹ ≈ x⁻¹ y⁻¹` for transported arrows. -/
theorem ArrComm.inv {c d c' d' : g.Pos} {N : ℕ} (h : ArrComm hc hL hR c d c' d' N) {q : Fin g.nv}
    (hq : g.part q = base hL hR) :
    ∃ e, g.StepLe q e N
      (g.inv (α hc hL hR c d (σinv hc hL hR c d q)) ++
        g.inv (α hc hL hR c' d' (σinv hc hL hR c' d' (σinv hc hL hR c d q))))
      (g.inv (α hc hL hR c' d' (σinv hc hL hR c' d' q)) ++
        g.inv (α hc hL hR c d (σinv hc hL hR c d (σinv hc hL hR c' d' q)))) := by
  set q₀ := σinv hc hL hR c' d' (σinv hc hL hR c d q)
  have h₀ : g.part q₀ = base hL hR := part_σinv hc hL hR _ _ _
  have h1 : σ hc hL hR c' d' q₀ = σinv hc hL hR c d q := σ_σinv hc hL hR _ _ (part_σinv hc hL hR _ _ _)
  have hE := ArrComm.ends hc hL hR h h₀
  rw [h1, σ_σinv hc hL hR _ _ hq] at hE
  have h2 : σ hc hL hR c d q₀ = σinv hc hL hR c' d' q := by
    rw [← hE, σinv_σ hc hL hR _ _ (part_σ hc hL hR _ _ _)]
  have h3 : σinv hc hL hR c d (σinv hc hL hR c' d' q) = q₀ := by
    rw [← h2, σinv_σ hc hL hR _ _ h₀]
  obtain ⟨e, h⟩ := h q₀ h₀
  have he : e = q := by
    have := Path.unique h.path_left
      (Path.append (path_α hc hL hR h₀) (path_α hc hL hR (c := c') (d := d') (part_σ hc hL hR c d q₀)))
    rw [this, h2, σ_σinv hc hL hR _ _ hq]
  subst he
  have hinv := (h.inv hc.inv_rel).symm
  simp only [inv_append] at hinv
  rw [h1, h2] at hinv
  rw [h3]
  exact ⟨q₀, hinv⟩

/-- **Exchanging an `a` and a `b`**, for all signs Theorem 44.3, in at most 200 steps. -/
theorem StepLe.exch (i l : Fin g.hL) (r j : Fin g.hR) (sa sb : Bool) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    ∃ e, g.StepLe q e 200 (realizeW hc hL hR q [SArr.mk false l j sb, SArr.mk true i r sa])
      (realizeW hc hL hR q [SArr.mk true i r sa, SArr.mk false l j sb]) := by
  have core : ArrComm hc hL hR (l, (base hL hR).2) ((base hL hR).1, j) ((base hL hR).1, r) (i, (base hL hR).2) 194 :=
    fun q₀ h₀ => StepLe.exchange hc hL hR l r i j h₀
  simp only [realizeW_pair, SArr.ar, SArr.next, SArr.c_a, SArr.d_a, SArr.c_b, SArr.d_b]
  cases sa <;> cases sb <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · obtain ⟨e, h⟩ := ArrComm.inv hc hL hR core hq
    exact ⟨e, h.mono (by omega)⟩
  · obtain ⟨e, h⟩ := ArrComm.conj hc hL hR (ArrComm.symm hc hL hR core) hq
    exact ⟨e, h.symm.mono (by omega)⟩
  · obtain ⟨e, h⟩ := ArrComm.conj hc hL hR core hq
    exact ⟨e, h.mono (by omega)⟩
  · obtain ⟨e, h⟩ := core q hq
    exact ⟨e, h.mono (by omega)⟩

/-- **Equivalence of arrow words** from `q` in at most `N` steps. -/
def WEq (q : Fin g.nv) (N : ℕ) (U V : List (SArr g)) : Prop :=
  g.StepLe q (endW hc hL hR q U) N (realizeW hc hL hR q U) (realizeW hc hL hR q V)

/-- A bounded step between realized words gives the word equivalence of the arrow lists. -/
theorem WEq.of_stepLe {q e : Fin g.nv} {N : ℕ} {U V : List (SArr g)} (hq : g.part q = base hL hR)
    (h : g.StepLe q e N (realizeW hc hL hR q U) (realizeW hc hL hR q V)) : WEq hc hL hR q N U V := by
  have he : e = endW hc hL hR q U := Path.unique h.path_left (path_realizeW hc hL hR U hq)
  subst he; exact h

/-- Equivalent arrow words end at the same vertex. -/
theorem WEq.ends {q : Fin g.nv} {N : ℕ} {U V : List (SArr g)} (hq : g.part q = base hL hR)
    (h : WEq hc hL hR q N U V) : endW hc hL hR q U = endW hc hL hR q V :=
  endW_eq_of_stepLe hc hL hR hq h

/-- Word equivalence is reflexive. -/
theorem WEq.refl {q : Fin g.nv} (U : List (SArr g)) (hq : g.part q = base hL hR) (N : ℕ) :
    WEq hc hL hR q N U U := StepLe.refl (path_realizeW hc hL hR U hq) N

/-- Word equivalence is symmetric. -/
theorem WEq.symm {q : Fin g.nv} {N : ℕ} {U V : List (SArr g)} (hq : g.part q = base hL hR)
    (h : WEq hc hL hR q N U V) : WEq hc hL hR q N V U := by
  have := StepLe.symm h
  unfold WEq; rw [← WEq.ends hc hL hR hq h]; exact this

/-- Word equivalence is transitive. -/
theorem WEq.trans {q : Fin g.nv} {N N' : ℕ} {U V W : List (SArr g)} (hq : g.part q = base hL hR)
    (h : WEq hc hL hR q N U V) (h' : WEq hc hL hR q N' V W) : WEq hc hL hR q (N + N') U W := by
  unfold WEq at h' ⊢
  rw [← WEq.ends hc hL hR hq h] at h'
  exact StepLe.trans h h'

/-- Word equivalence is monotone in the bound. -/
theorem WEq.mono {q : Fin g.nv} {N N' : ℕ} {U V : List (SArr g)} (h : WEq hc hL hR q N U V) (hN : N ≤ N') :
    WEq hc hL hR q N' U V := StepLe.mono h hN

/-- Equivalence of arrow words is a congruence. -/
theorem WEq.context {q : Fin g.nv} {N : ℕ} (P S : List (SArr g)) {U V : List (SArr g)}
    (hq : g.part q = base hL hR) (h : WEq hc hL hR (endW hc hL hR q P) N U V) :
    WEq hc hL hR q N (P ++ U ++ S) (P ++ V ++ S) := by
  have hP := part_endW hc hL hR q P hq
  have hS := path_realizeW hc hL hR S (part_endW hc hL hR _ U hP)
  have := StepLe.context h (path_realizeW hc hL hR P hq) hS
  apply WEq.of_stepLe hc hL hR hq
  rw [realizeW_append, realizeW_append, realizeW_append, realizeW_append, endW_append, endW_append,
    ← WEq.ends hc hL hR hP h]
  simpa only [List.append_assoc] using this

/-- **Exchange** of an `a`-arrow and a `b`-arrow, as arrow words. -/
theorem WEq.exch {x y : SArr g} (hx : x.isA = true) (hy : y.isA = false) {q : Fin g.nv}
    (hq : g.part q = base hL hR) : WEq hc hL hR q 200 [y, x] [x, y] := by
  obtain ⟨xa, i, r, sa⟩ := x
  obtain ⟨yb, l, j, sb⟩ := y
  simp only at hx hy
  subst hx hy
  obtain ⟨e, h⟩ := StepLe.exch hc hL hR i l r j sa sb hq
  exact WEq.of_stepLe hc hL hR hq h

/-- **Moving `a`-arrows past a `b`-arrow**: `y U ≈ U y` for `U` all `a`. -/
theorem WEq.pass {y : SArr g} (hy : y.isA = false) : ∀ {q : Fin g.nv} (U : List (SArr g)),
    (∀ x ∈ U, x.isA = true) → g.part q = base hL hR →
    WEq hc hL hR q (200 * U.length) (y :: U) (U ++ [y])
  | q, [], _, hq => WEq.refl hc hL hR _ hq _
  | q, x :: U, hU, hq => by
    have h1 := WEq.context hc hL hR [] U hq (WEq.exch hc hL hR (hU x (by simp)) hy hq)
    have h2 := WEq.context hc hL hR [x] [] hq
      (WEq.pass hy U (fun z hz => hU z (by simp [hz])) (part_next hc hL hR x q))
    simp only [List.nil_append, List.cons_append, List.append_nil] at h1 h2
    exact WEq.mono hc hL hR (WEq.trans hc hL hR hq h1 h2) (by simp only [List.length_cons]; omega)

omit hc hL hR in
/-- `200 n² + 200 m ≤ 200 (n + 1)²` for `m ≤ n`. -/
theorem sq_cost (n m : ℕ) (h : m ≤ n) : 200 * n ^ 2 + 200 * m ≤ 200 * (n + 1) ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  simp only [Nat.mul_one, Nat.one_mul]
  generalize n * n = t
  omega

/-- **Sorting an arrow word**: every word is equivalent to its `a`-arrows followed by its
`b`-arrows, in at most `200 |U|²` steps. -/
theorem WEq.sort : ∀ {q : Fin g.nv} (U : List (SArr g)), g.part q = base hL hR →
    WEq hc hL hR q (200 * U.length ^ 2) U (U.filter (·.isA) ++ U.filter (fun x => !x.isA))
  | q, [], hq => WEq.refl hc hL hR _ hq _
  | q, x :: U, hq => by
    have ih := WEq.context hc hL hR [x] [] hq (WEq.sort U (part_next hc hL hR x q))
    simp only [List.singleton_append, List.append_nil] at ih
    cases hx : x.isA
    · have hp := WEq.context hc hL hR [] (U.filter (fun x => !x.isA)) hq
        (WEq.pass hc hL hR hx (U.filter (·.isA)) (fun z hz => by simpa using (List.mem_filter.1 hz).2) hq)
      simp only [List.nil_append, List.cons_append, List.append_assoc] at hp
      have := WEq.trans hc hL hR hq ih hp
      simp only [List.filter_cons, hx, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      exact WEq.mono hc hL hR this (sq_cost _ _ (List.length_filter_le _ U))
    · simp only [List.filter_cons, hx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
        List.cons_append]
      exact WEq.mono hc hL hR ih (sq_cost _ _ (Nat.zero_le _) |>.trans' (by simp))

end LoopGraph
