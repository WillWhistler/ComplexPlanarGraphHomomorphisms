module

public import SymPlGH.Paper.Census.OperationsBasic

/-!
# Loops and pendant edges keep the two parities

Section 50.4. A loop is never cut and contributes `y_v + y_v = 0` to the Laplacian, so adding it
changes neither the harmonic vectors nor any common cut. A pendant vertex `w` joined to `v` has
Laplacian `y_v + y_w`, so a harmonic vector carries at `w` the bit of `v`; the pendant edge is then
never cut, and the harmonic vectors, the radical and the common cuts correspond to those of the
graph without `w` (`loopPendantParities`).

The common frame is `parities_iff_of_extension`: an injective extension of vectors that is onto
the harmonic vectors and keeps every common cut keeps both parities.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight

section Extension

variable {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [DecidableEq W]
  [Fintype F] (P : MultiGraph V E) (G : MultiGraph W F)

omit [Fintype W] [DecidableEq W] in
private theorem vec2 {α : Type} (f : (W → ZMod 2) → α) (a b : W → ZMod 2) :
    (fun j => f (![a, b] j)) = ![f a, f b] := by
  funext j; fin_cases j <;> rfl

omit [Fintype W] [DecidableEq W] in
private theorem vec3 {α : Type} (f : (W → ZMod 2) → α) (a b c : W → ZMod 2) :
    (fun j => f (![a, b, c] j)) = ![f a, f b, f c] := by
  funext j; fin_cases j <;> rfl

omit [Fintype W] [DecidableEq W] in
private theorem vec4 {α : Type} (f : (W → ZMod 2) → α) (a b c d : W → ZMod 2) :
    (fun j => f (![a, b, c, d] j)) = ![f a, f b, f c, f d] := by
  funext j; fin_cases j <;> rfl

omit [Fintype V] [Fintype W] in
/-- **Parities along an extension of vectors.** Let `ext` extend the vectors of `G` to vectors of
`P`, onto the harmonic vectors of `P`, with `x` harmonic exactly when `ext x` is, and
with every common cut of nonzero length kept. Then `P` and `G` have the same two parities. -/
theorem parities_iff_of_extension (ext : (W → ZMod 2) → (V → ZMod 2))
    (hharm : ∀ x, IsHarmonic P (ext x) ↔ IsHarmonic G x)
    (honto : ∀ y, IsHarmonic P y → ∃ x, y = ext x)
    (hcut : ∀ k (w : Fin (k + 1) → W → ZMod 2), cutCount P (fun j => ext (w j)) = cutCount G w) :
    (FourCutsEvenAt P ↔ FourCutsEvenAt G) ∧ (ThreeCutsDivisibleAt P ↔ ThreeCutsDivisibleAt G) := by
  have hpair : ∀ a b, cutPairing P (ext a) (ext b) = cutPairing G a b := by
    intro a b
    unfold cutPairing
    rw [← vec2 ext a b, hcut 1]
  have hrad : ∀ x, InRadical P (ext x) ↔ InRadical G x := by
    intro x
    unfold InRadical
    rw [hharm]
    refine and_congr Iff.rfl ⟨fun h r hr => ?_, fun h r hr => ?_⟩
    · rw [← hpair]; exact h _ ((hharm r).mpr hr)
    · obtain ⟨r', rfl⟩ := honto r hr
      rw [hpair]; exact h _ ((hharm r').mp hr)
  have hradonto : ∀ y, InRadical P y → ∃ x, y = ext x := fun y hy => honto y hy.1
  constructor
  · constructor
    · intro h x y₁ y₂ y₃ hx h₁ h₂ h₃
      have := h _ _ _ _ ((hharm x).mpr hx) ((hharm y₁).mpr h₁) ((hharm y₂).mpr h₂)
        ((hharm y₃).mpr h₃)
      rwa [← vec4 ext, hcut 3] at this
    · intro h x y₁ y₂ y₃ hx h₁ h₂ h₃
      obtain ⟨x, rfl⟩ := honto _ hx
      obtain ⟨y₁, rfl⟩ := honto _ h₁
      obtain ⟨y₂, rfl⟩ := honto _ h₂
      obtain ⟨y₃, rfl⟩ := honto _ h₃
      rw [← vec4 ext, hcut 3]
      exact h _ _ _ _ ((hharm x).mp hx) ((hharm y₁).mp h₁) ((hharm y₂).mp h₂) ((hharm y₃).mp h₃)
  · constructor
    · intro h y₁ y₂ y₃ h₁ h₂ h₃
      have := h _ _ _ ((hrad y₁).mpr h₁) ((hrad y₂).mpr h₂) ((hrad y₃).mpr h₃)
      rwa [← vec3 ext, hcut 2] at this
    · intro h y₁ y₂ y₃ h₁ h₂ h₃
      obtain ⟨y₁, rfl⟩ := hradonto _ h₁
      obtain ⟨y₂, rfl⟩ := hradonto _ h₂
      obtain ⟨y₃, rfl⟩ := hradonto _ h₃
      rw [← vec3 ext, hcut 2]
      exact h _ _ _ ((hrad y₁).mp h₁) ((hrad y₂).mp h₂) ((hrad y₃).mp h₃)

end Extension

namespace GraphCode

theorem sum_fin_of_eq_succ {β : Type} [AddCommMonoid β] {m n : ℕ} (hmn : m = n + 1)
    (f : Fin m → β) : ∑ e, f e = ∑ k : Fin n, f ⟨k, by omega⟩ + f ⟨n, by omega⟩ := by
  subst hmn
  rw [Fin.sum_univ_castSucc]
  rfl

theorem get_append_old (l : List (ℕ × ℕ)) (x : ℕ × ℕ) (k : Fin l.length) :
    (l ++ [x]).get ⟨k, by simp⟩ = l.get k := by
  simp [List.getElem_append_left k.isLt]

theorem get_append_new (l : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (l ++ [x]).get ⟨l.length, by simp⟩ = x := by
  simp

theorem cutCount_eq_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)
    {k : ℕ} (w : Fin k → V → ZMod 2) :
    cutCount G w = ∑ e, if ∀ j, w j (G.src e) ≠ w j (G.dst e) then 1 else 0 := by
  unfold cutCount
  rw [Finset.card_filter]

private theorem two_eq_zero (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-! ### A loop -/

section Loop

variable {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices) (h : (addLoop g v).Valid)

/-- The vertices of `g` as vertices of `addLoop g v`. -/
def loopVertex (u : Fin g.vertices) : Fin (addLoop g v).vertices := ⟨u.val, by simp⟩

theorem loopVertex_surjective : Function.Surjective (loopVertex (g := g) (v := v)) :=
  fun w => ⟨⟨w.val, by simpa using w.isLt⟩, rfl⟩

theorem loopVertex_inj {u u' : Fin g.vertices} :
    loopVertex (v := v) u = loopVertex u' ↔ u = u' := by
  simp [loopVertex, Fin.ext_iff]

/-- A vector of `g` as a vector of `addLoop g v`. -/
def loopExt (x : Fin g.vertices → ZMod 2) : Fin (addLoop g v).vertices → ZMod 2 :=
  fun w => x ⟨w.val, by simpa using w.isLt⟩

@[simp] theorem loopExt_loopVertex (x : Fin g.vertices → ZMod 2) (u : Fin g.vertices) :
    loopExt (v := v) x (loopVertex u) = x u := rfl

theorem addLoop_src_old (k : Fin g.edges.length) :
    ((addLoop g v).toGraph h).src ⟨k, by simp⟩ = loopVertex ((g.toGraph hg).src k) :=
  Fin.ext (by simp [GraphCode.toGraph, loopVertex, List.getElem_append_left k.isLt])

theorem addLoop_dst_old (k : Fin g.edges.length) :
    ((addLoop g v).toGraph h).dst ⟨k, by simp⟩ = loopVertex ((g.toGraph hg).dst k) :=
  Fin.ext (by simp [GraphCode.toGraph, loopVertex, List.getElem_append_left k.isLt])

theorem addLoop_src_new :
    ((addLoop g v).toGraph h).src ⟨g.edges.length, by simp⟩ = loopVertex ⟨v, hv⟩ :=
  Fin.ext (by simp [GraphCode.toGraph, loopVertex])

theorem addLoop_dst_new :
    ((addLoop g v).toGraph h).dst ⟨g.edges.length, by simp⟩ = loopVertex ⟨v, hv⟩ :=
  Fin.ext (by simp [GraphCode.toGraph, loopVertex])

include hv in
theorem addLoop_laplacian (x : Fin g.vertices → ZMod 2) (u : Fin g.vertices) :
    laplacian ((addLoop g v).toGraph h) (loopExt x) (loopVertex u) =
      laplacian (g.toGraph hg) x u := by
  unfold laplacian
  rw [sum_fin_of_eq_succ (by simp : (addLoop g v).edges.length = g.edges.length + 1)]
  simp only [addLoop_src_old hg h, addLoop_dst_old hg h, addLoop_src_new hv h,
    addLoop_dst_new hv h, loopExt_loopVertex, two_eq_zero, mul_zero, add_zero]
  unfold ends
  simp only [addLoop_src_old hg h, addLoop_dst_old hg h, loopVertex_inj]

include hv in
theorem addLoop_cutCount {k : ℕ} (w : Fin (k + 1) → Fin g.vertices → ZMod 2) :
    cutCount ((addLoop g v).toGraph h) (fun j => loopExt (w j)) = cutCount (g.toGraph hg) w := by
  rw [cutCount_eq_sum, cutCount_eq_sum,
    sum_fin_of_eq_succ (by simp : (addLoop g v).edges.length = g.edges.length + 1)]
  simp only [addLoop_src_old hg h, addLoop_dst_old hg h, addLoop_src_new hv h,
    addLoop_dst_new hv h, loopExt_loopVertex]
  have : ¬ ∀ j : Fin (k + 1), w j ⟨v, hv⟩ ≠ w j ⟨v, hv⟩ := fun hall => hall 0 rfl
  simp only [this, ↓reduceIte, add_zero]

theorem addLoop_parities (hg : g.Valid) (hv : v < g.vertices) (h : (addLoop g v).Valid) :
    (FourCutsEvenAt ((addLoop g v).toGraph h) ↔ FourCutsEvenAt (g.toGraph hg)) ∧
      (ThreeCutsDivisibleAt ((addLoop g v).toGraph h) ↔ ThreeCutsDivisibleAt (g.toGraph hg)) := by
  refine parities_iff_of_extension ((addLoop g v).toGraph h) (g.toGraph hg) loopExt ?_ ?_
    (fun k w => addLoop_cutCount hg hv h w)
  · intro x
    unfold IsHarmonic
    constructor
    · intro hy
      funext u
      rw [← addLoop_laplacian hg hv h, hy]; rfl
    · intro hx
      funext w
      obtain ⟨u, rfl⟩ := loopVertex_surjective w
      rw [addLoop_laplacian hg hv h, hx]; rfl
  · intro y _
    exact ⟨fun u => y (loopVertex u), rfl⟩

end Loop

/-! ### A pendant edge -/

section Pendant

variable {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices) (h : (addPendant g v).Valid)

/-- The vertices of `g` as vertices of `addPendant g v`. -/
def pendantVertex (u : Fin g.vertices) : Fin (addPendant g v).vertices :=
  ⟨u.val, by simp only [addPendant_vertices]; omega⟩

/-- The pendant vertex. -/
def pendantLast : Fin (addPendant g v).vertices := ⟨g.vertices, by simp⟩

theorem pendantVertex_inj {u u' : Fin g.vertices} :
    pendantVertex (v := v) u = pendantVertex u' ↔ u = u' := by
  simp [pendantVertex, Fin.ext_iff]

theorem pendantVertex_ne_last (u : Fin g.vertices) : pendantVertex (v := v) u ≠ pendantLast := by
  simp [pendantVertex, pendantLast, Fin.ext_iff, u.isLt.ne]

theorem pendant_cases (w : Fin (addPendant g v).vertices) :
    (∃ u, w = pendantVertex u) ∨ w = pendantLast := by
  by_cases hw : w.val < g.vertices
  · exact Or.inl ⟨⟨w.val, hw⟩, rfl⟩
  · right
    have := w.isLt
    simp only [addPendant_vertices] at this
    exact Fin.ext (by simp [pendantLast]; omega)

/-- A vector of `g` extended to the pendant vertex by the bit of `v`. -/
def pendantExt (x : Fin g.vertices → ZMod 2) : Fin (addPendant g v).vertices → ZMod 2 :=
  fun w => if hw : w.val < g.vertices then x ⟨w.val, hw⟩ else x ⟨v, hv⟩

@[simp] theorem pendantExt_vertex (x : Fin g.vertices → ZMod 2) (u : Fin g.vertices) :
    pendantExt hv x (pendantVertex u) = x u := by
  simp [pendantExt, pendantVertex]

@[simp] theorem pendantExt_last (x : Fin g.vertices → ZMod 2) :
    pendantExt hv x pendantLast = x ⟨v, hv⟩ := by
  simp [pendantExt, pendantLast]

theorem addPendant_src_old (k : Fin g.edges.length) :
    ((addPendant g v).toGraph h).src ⟨k, by simp⟩ = pendantVertex ((g.toGraph hg).src k) :=
  Fin.ext (by simp [GraphCode.toGraph, pendantVertex, List.getElem_append_left k.isLt])

theorem addPendant_dst_old (k : Fin g.edges.length) :
    ((addPendant g v).toGraph h).dst ⟨k, by simp⟩ = pendantVertex ((g.toGraph hg).dst k) :=
  Fin.ext (by simp [GraphCode.toGraph, pendantVertex, List.getElem_append_left k.isLt])

theorem addPendant_src_new :
    ((addPendant g v).toGraph h).src ⟨g.edges.length, by simp⟩ = pendantVertex ⟨v, hv⟩ :=
  Fin.ext (by simp [GraphCode.toGraph, pendantVertex])

theorem addPendant_dst_new :
    ((addPendant g v).toGraph h).dst ⟨g.edges.length, by simp⟩ = pendantLast :=
  Fin.ext (by simp [GraphCode.toGraph, pendantLast])

theorem addPendant_laplacian_vertex (y : Fin (addPendant g v).vertices → ZMod 2)
    (u : Fin g.vertices) :
    laplacian ((addPendant g v).toGraph h) y (pendantVertex u) =
      laplacian (g.toGraph hg) (fun u' => y (pendantVertex u')) u +
        (if u = ⟨v, hv⟩ then 1 else 0) * (y (pendantVertex ⟨v, hv⟩) + y pendantLast) := by
  unfold laplacian
  rw [sum_fin_of_eq_succ (by simp : (addPendant g v).edges.length = g.edges.length + 1)]
  unfold ends
  simp only [addPendant_src_old hg h, addPendant_dst_old hg h, addPendant_src_new hv h,
    addPendant_dst_new h, pendantVertex_inj, (pendantVertex_ne_last u).symm, ↓reduceIte, add_zero]
  congr 2
  exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

include hg in
theorem addPendant_laplacian_last (y : Fin (addPendant g v).vertices → ZMod 2) :
    laplacian ((addPendant g v).toGraph h) y pendantLast =
      y (pendantVertex ⟨v, hv⟩) + y pendantLast := by
  unfold laplacian
  rw [sum_fin_of_eq_succ (by simp : (addPendant g v).edges.length = g.edges.length + 1)]
  unfold ends
  simp only [addPendant_src_old hg h, addPendant_dst_old hg h, addPendant_src_new hv h,
    addPendant_dst_new h, pendantVertex_ne_last, ↓reduceIte, add_zero, zero_add,
    zero_mul, Finset.sum_const_zero, one_mul]

theorem addPendant_harmonic_ext (x : Fin g.vertices → ZMod 2) :
    IsHarmonic ((addPendant g v).toGraph h) (pendantExt hv x) ↔ IsHarmonic (g.toGraph hg) x := by
  unfold IsHarmonic
  constructor
  · intro hy
    funext u
    have := congrFun hy (pendantVertex u)
    rw [addPendant_laplacian_vertex hg hv h] at this
    simpa [two_eq_zero] using this
  · intro hx
    funext w
    rcases pendant_cases w with ⟨u, rfl⟩ | rfl
    · rw [addPendant_laplacian_vertex hg hv h]
      simp [two_eq_zero, hx]
    · rw [addPendant_laplacian_last hg hv h]
      simp [two_eq_zero]

include hg in
theorem addPendant_harmonic_onto (y : Fin (addPendant g v).vertices → ZMod 2)
    (hy : IsHarmonic ((addPendant g v).toGraph h) y) :
    ∃ x, y = pendantExt hv x := by
  refine ⟨fun u => y (pendantVertex u), ?_⟩
  have hlast := congrFun hy pendantLast
  rw [addPendant_laplacian_last hg hv h] at hlast
  have hl : y pendantLast = y (pendantVertex ⟨v, hv⟩) := by
    have := congrArg (· + y (pendantVertex ⟨v, hv⟩)) hlast
    simp only [Pi.zero_apply, zero_add] at this
    rw [← this, add_comm, ← add_assoc, two_eq_zero, zero_add]
  funext w
  rcases pendant_cases w with ⟨u, rfl⟩ | rfl
  · rw [pendantExt_vertex]
  · rw [pendantExt_last, hl]

theorem addPendant_cutCount {k : ℕ} (w : Fin (k + 1) → Fin g.vertices → ZMod 2) :
    cutCount ((addPendant g v).toGraph h) (fun j => pendantExt hv (w j)) =
      cutCount (g.toGraph hg) w := by
  rw [cutCount_eq_sum, cutCount_eq_sum,
    sum_fin_of_eq_succ (by simp : (addPendant g v).edges.length = g.edges.length + 1)]
  simp only [addPendant_src_old hg h, addPendant_dst_old hg h, addPendant_src_new hv h,
    addPendant_dst_new h, pendantExt_vertex, pendantExt_last]
  have : ¬ ∀ j : Fin (k + 1), w j ⟨v, hv⟩ ≠ w j ⟨v, hv⟩ := fun hall => hall 0 rfl
  simp only [this, ↓reduceIte, add_zero]

theorem addPendant_parities (hg : g.Valid) (hv : v < g.vertices) (h : (addPendant g v).Valid) :
    (FourCutsEvenAt ((addPendant g v).toGraph h) ↔ FourCutsEvenAt (g.toGraph hg)) ∧
      (ThreeCutsDivisibleAt ((addPendant g v).toGraph h) ↔
        ThreeCutsDivisibleAt (g.toGraph hg)) := by
  exact parities_iff_of_extension ((addPendant g v).toGraph h) (g.toGraph hg)
    (pendantExt hv) (addPendant_harmonic_ext hg hv h) (addPendant_harmonic_onto hg hv h)
    (fun k w => addPendant_cutCount hg hv h w)

end Pendant

end GraphCode

open GraphCode

/-- **Loops and pendant edges keep the two parities, both ways** (Section 50.4). -/
theorem loopPendantParities : LoopPendantParitiesStatement := fun _ _ hg hv =>
  ⟨fun h => addLoop_parities hg hv h, fun h => addPendant_parities hg hv h⟩

end SymPlGH.Paper.Census
