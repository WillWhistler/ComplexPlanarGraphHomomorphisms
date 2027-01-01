module

public import SymPlGH.Paper.RealHadamard.ParityLocal
public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane

@[expose] public section

attribute [local simp] Function.swap

/-!
# Products of traces of admissible sets on a planar rotation system

Let `K` be a multigraph with a rotation system `R` on which every mod-two cycle has a face
potential (on the sphere this holds for every cycle). A vector `Z : W → 𝔽₂` is *admissible*
when its cut `e ↦ Z(src e) + Z(dst e)` is a mod-two cycle: every vertex meets an even number of
edges of the cut. In the use below `K` is bipartite and `Z` is the indicator of a set of rows,
so the cut is the set of edges at that set and the condition says that every column has an even
number of edges into it (rows having even degree).

Suppose a vertex `z` (the apex) is joined to each terminal `τ t` through a connector `γ t`: the
connector has edges to `z` and to `τ t` and to no other vertex, and neither is `z = τ t` nor `γ t`
one of them. Then for two admissible vectors vanishing on the connectors and at `z`, there is a
third with the same properties whose value at every terminal is the product of theirs
(`exists_admissible_mul`).

The proof multiplies two face potentials pointwise. Around a vertex the potential of `Z` jumps
by `Z` of the edge at every dart; so after a normalisation at the apex both potentials vanish on
the darts at `z`, and the product has, around every vertex, a jump that does not depend on the
dart, which defines the new vector. Through a connector the value at a dart of the terminal is
the value of the vector at the terminal.
-/

namespace SymPlGH.Paper.EvenWeights

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Paper.RealHadamard
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)]
variable {K : MultiGraph W F} (R : RotationRows K)

/-! ### Orbits of the rotation -/

/-- The host of a dart, the vertex at which it starts. -/
abbrev host (K : MultiGraph W F) (a : Dart F) : W := (K.dartPair a).1

/-- The other end of a dart. -/
abbrev other (K : MultiGraph W F) (a : Dart F) : W := (K.dartPair a).2

theorem host_rotation_pow (n : ℕ) (a : Dart F) : host K ((R.rotation ^ n) a) = host K a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, host, RotationRows.rotation_host]; exact ih

theorem rotation_pow_eq (n : ℕ) (a : Dart F) :
    (R.rotation ^ n) a = ((R.row (host K a)).formPerm ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
    change (R.row (host K ((R.rotation ^ n) a))).formPerm _ = _
    rw [host_rotation_pow]

/-- **The rotation at a vertex is one cycle**: two darts at one vertex are joined by a power of
the rotation. -/
theorem exists_rotation_pow {a b : Dart F} (h : host K a = host K b) :
    ∃ n : ℕ, (R.rotation ^ n) a = b := by
  have ha : a ∈ R.row (host K a) := (R.mem _ _).mpr rfl
  have hb : b ∈ R.row (host K a) := (R.mem _ _).mpr h.symm
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hb
  refine ⟨j + (R.row (host K a)).length - i, ?_⟩
  have key := List.formPerm_pow_apply_getElem _ (R.nodup (host K a))
    (j + (R.row (host K a)).length - i) i hi
  rw [hai] at key
  rw [rotation_pow_eq, key, ← hbj]
  congr 1
  rw [show i + (j + (R.row (host K a)).length - i) = j + (R.row (host K a)).length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- A function on the darts at a vertex that the rotation keeps is constant there. -/
theorem eq_of_rotation_invariant (f : Dart F → ZMod 2) (v : W)
    (hf : ∀ a, host K a = v → f (R.rotation a) = f a) {a b : Dart F}
    (ha : host K a = v) (hb : host K b = v) : f a = f b := by
  have pw : ∀ n : ℕ, f ((R.rotation ^ n) a) = f a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hf _ ((host_rotation_pow R n a).trans ha), ih]
  obtain ⟨n, rfl⟩ := exists_rotation_pow R (ha.trans hb.symm)
  exact (pw n).symm

/-! ### Cuts, cycles and potentials -/

/-- The cut of a vector: the edges whose two ends have different values. -/
def cut (Z : W → ZMod 2) (e : F) : ZMod 2 := Z (K.src e) + Z (K.dst e)

/-- A mod-two cycle: every vertex meets an even number of edges of its support. -/
def IsCycle (x : F → ZMod 2) : Prop := (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0

/-- **An admissible vector**: its cut is a mod-two cycle. -/
def Admissible (Z : W → ZMod 2) : Prop := IsCycle (K := K) (cut (K := K) Z)

theorem cut_dart (Z : W → ZMod 2) (a : Dart F) :
    cut (K := K) Z a.1 = Z (host K a) + Z (other K a) := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [cut, host, other, dartPair, add_comm]

theorem host_reverse (a : Dart F) : host K (reversePerm F a) = other K a := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

theorem other_reverse (a : Dart F) : other K (reversePerm F a) = host K a := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

/-- The coboundary of an edge function at a vertex, read over the darts at that vertex. -/
theorem coboundary_apply (x : F → ZMod 2) (v : W) :
    (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x v =
      ∑ a ∈ Finset.univ.filter (fun a : Dart F => host K a = v), x a.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coboundaryMatrix]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [host, dartPair, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> simp [CharTwo.add_self_eq_zero]

/-- A face-invariant function on darts is a potential of its own jumps, and these jumps form a
cycle. -/
theorem isCycle_of_face (P : Dart F → ZMod 2) (hP : ∀ a, P (R.facePerm a) = P a) :
    IsCycle (K := K) (fun e => P (e, true) - P (e, false)) := by
  let S : FacePotential R (fun e => P (e, true) - P (e, false)) := ⟨P, hP, fun _ => rfl⟩
  funext v
  rw [coboundary_apply, Pi.zero_apply]
  have h : ∀ a, P (R.rotation a) - P a = P (a.1, true) - P (a.1, false) := fun a => by
    have h' : P (R.rotation a) = P a + (P (a.1, true) - P (a.1, false)) := S.rotation a
    rw [h']; ring
  rw [← Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, sum_host_rotation R v P,
    sub_self]

/-- Across the two darts of one edge a potential differs by the cycle. -/
theorem pot_reverse {x : F → ZMod 2} (S : FacePotential R x) (a : Dart F) :
    S.pot (reversePerm F a) = S.pot a + x a.1 := by
  obtain ⟨e, b⟩ := a
  have hc := S.cross e
  cases b
  · show S.pot (e, true) = S.pot (e, false) + x e
    linear_combination hc
  · show S.pot (e, false) = S.pot (e, true) + x e
    have t : (2 : ZMod 2) * x e = 0 := by rw [zmod_two_two, zero_mul]
    linear_combination -hc - t

/-! ### The product of two traces -/

/-- The data of an apex `z` joined to `k` terminals `τ t` through connectors `γ t`, in a graph
whose vertices are rows and columns, every edge joining a row to a column. -/
structure Apex (K : MultiGraph W F) (k : ℕ) where
  row : W → Prop
  bip : ∀ a : Dart F, row (host K a) ↔ ¬ row (other K a)
  z : W
  τ : Fin k → W
  γ : Fin k → W
  z_row : row z
  τ_row : ∀ t, row (τ t)
  γ_col : ∀ t, ¬ row (γ t)
  τ_ne : ∀ t, τ t ≠ z
  edges : ∀ (t : Fin k) (a : Dart F), host K a = γ t →
    other K a = z ∨ other K a = τ t
  to_z : ∀ t, ∃ a : Dart F, host K a = γ t ∧ other K a = z
  to_τ : ∀ t, ∃ a : Dart F, host K a = γ t ∧ other K a = τ t

variable {R} {k : ℕ}

/-- At each connector there is a dart to the apex whose successor in the rotation goes to the
terminal. -/
theorem Apex.exists_turn (A : Apex K k) (t : Fin k) :
    ∃ d : Dart F, host K d = A.γ t ∧ other K d = A.z ∧
      other K (R.rotation d) = A.τ t := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨d₀, hd₀, od₀⟩ := A.to_z t
  obtain ⟨b, hb, ob⟩ := A.to_τ t
  have step : ∀ n : ℕ, other K ((R.rotation ^ n) d₀) = A.z := by
    intro n
    induction n with
    | zero => exact od₀
    | succ n ih =>
      have hn : host K ((R.rotation ^ n) d₀) = A.γ t :=
        (host_rotation_pow R n d₀).trans hd₀
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hh : host K (R.rotation ((R.rotation ^ n) d₀)) = A.γ t := by
        rw [host, RotationRows.rotation_host]; exact hn
      rcases A.edges t _ hh with h | h
      · exact h
      · exact absurd h (hno _ hn ih)
  obtain ⟨n, hn⟩ := exists_rotation_pow R (hd₀.trans hb.symm)
  have := step n
  rw [hn, ob] at this
  exact A.τ_ne t this

/-- A vector vanishing off the rows has, at a dart hosted at a row, the cut value of that row. -/
theorem cut_dart_row (A : Apex K k) {Z : W → ZMod 2} (hZ : ∀ v, ¬ A.row v → Z v = 0)
    {a : Dart F} (ha : A.row (host K a)) : cut (K := K) Z a.1 = Z (host K a) := by
  rw [cut_dart, hZ _ ((A.bip a).mp ha), add_zero]

theorem cut_dart_col (A : Apex K k) {Z : W → ZMod 2} (hZ : ∀ v, ¬ A.row v → Z v = 0)
    {a : Dart F} (ha : ¬ A.row (host K a)) : cut (K := K) Z a.1 = Z (other K a) := by
  rw [cut_dart, hZ _ ha, zero_add]

variable (hpot : ∀ x : F → ZMod 2, IsCycle (K := K) x → Nonempty (FacePotential R x))

include hpot in
/-- A potential of the cut of an admissible vector that vanishes off the rows and at the apex,
normalised to vanish on the darts at the apex. -/
theorem exists_normal_potential (A : Apex K k) {Z : W → ZMod 2} (hZ : Admissible (K := K) Z)
    (hrow : ∀ v, ¬ A.row v → Z v = 0) (hz : Z A.z = 0) :
    ∃ S : FacePotential R (cut (K := K) Z), ∀ a, host K a = A.z → S.pot a = 0 := by
  obtain ⟨S⟩ := hpot _ hZ
  by_cases h : ∃ d : Dart F, host K d = A.z
  · obtain ⟨d, hd⟩ := h
    have inv : ∀ a, host K a = A.z → S.pot (R.rotation a) = S.pot a := by
      intro a ha
      rw [S.rotation a, cut_dart_row A hrow (by rw [ha]; exact A.z_row), ha, hz, add_zero]
    refine ⟨⟨fun a => S.pot a + S.pot d, fun a => by rw [S.face], fun e => by
      rw [← S.cross e]; ring⟩, fun a ha => ?_⟩
    change S.pot a + S.pot d = 0
    rw [eq_of_rotation_invariant R S.pot A.z inv ha hd]
    exact CharTwo.add_self_eq_zero _
  · exact ⟨S, fun a ha => absurd ⟨a, ha⟩ h⟩

theorem zmod_two_mul_three (a b : ZMod 2) : a * b + b * a + a * b = a * b := by
  have t : (2 : ZMod 2) = 0 := rfl
  linear_combination (a * b) * t

open scoped Classical in
include hpot in
/-- **The product of two traces is a trace.** For two admissible vectors that vanish off the
rows and at the apex there is a third with the same properties whose value at each terminal is
the product of their values there. -/
theorem exists_admissible_mul (A : Apex K k) {Z₁ Z₂ : W → ZMod 2}
    (h₁ : Admissible (K := K) Z₁) (h₂ : Admissible (K := K) Z₂)
    (r₁ : ∀ v, ¬ A.row v → Z₁ v = 0) (r₂ : ∀ v, ¬ A.row v → Z₂ v = 0)
    (z₁ : Z₁ A.z = 0) (z₂ : Z₂ A.z = 0) :
    ∃ Z : W → ZMod 2, Admissible (K := K) Z ∧ (∀ v, ¬ A.row v → Z v = 0) ∧ Z A.z = 0 ∧
      ∀ t, Z (A.τ t) = Z₁ (A.τ t) * Z₂ (A.τ t) := by
  obtain ⟨S₁, n₁⟩ := exists_normal_potential hpot A h₁ r₁ z₁
  obtain ⟨S₂, n₂⟩ := exists_normal_potential hpot A h₂ r₂ z₂
  let P : Dart F → ZMod 2 := fun a => S₁.pot a * S₂.pot a
  have hP : ∀ a, P (R.facePerm a) = P a := fun a => by simp only [P, S₁.face, S₂.face]
  let x : F → ZMod 2 := fun e => P (e, true) - P (e, false)
  let SP : FacePotential R x := ⟨P, hP, fun _ => rfl⟩
  -- the jump of the product at a dart hosted at a row
  have jump : ∀ a, A.row (host K a) →
      x a.1 = Z₁ (host K a) * S₂.pot a + Z₂ (host K a) * S₁.pot a +
        Z₁ (host K a) * Z₂ (host K a) := by
    intro a ha
    have e₀ := SP.rotation a
    have e₁ := S₁.rotation a
    have e₂ := S₂.rotation a
    rw [cut_dart_row A r₁ ha] at e₁
    rw [cut_dart_row A r₂ ha] at e₂
    change S₁.pot (R.rotation a) * S₂.pot (R.rotation a) = S₁.pot a * S₂.pot a + x a.1 at e₀
    rw [e₁, e₂] at e₀
    linear_combination -e₀
  -- the jump does not depend on the dart at a row
  have const : ∀ a b, host K a = host K b → A.row (host K a) →
      x a.1 = x b.1 := by
    intro a b hab ha
    rw [jump a ha, jump b (hab ▸ ha), ← hab]
    congr 1
    let v := host K a
    have inv : ∀ c, host K c = v →
        (fun c => Z₁ v * S₂.pot c + Z₂ v * S₁.pot c) (R.rotation c) =
          (fun c => Z₁ v * S₂.pot c + Z₂ v * S₁.pot c) c := by
      intro c hc
      have hr : A.row (host K c) := by rw [hc]; exact ha
      simp only
      rw [S₁.rotation, S₂.rotation, cut_dart_row A r₁ hr, cut_dart_row A r₂ hr, hc]
      have t : (2 : ZMod 2) = 0 := rfl
      linear_combination (Z₁ v * Z₂ v) * t
    exact eq_of_rotation_invariant R (fun c => Z₁ v * S₂.pot c + Z₂ v * S₁.pot c) v inv rfl
      hab.symm
  let Z : W → ZMod 2 := fun v => if A.row v then
    (if h : ∃ a : Dart F, host K a = v then x h.choose.1 else 0) else 0
  have key : ∀ a, A.row (host K a) → Z (host K a) = x a.1 := by
    intro a ha
    have h : ∃ b : Dart F, host K b = host K a := ⟨a, rfl⟩
    simp only [Z, ite_eq_left ha, dite_eq_left h]
    exact const _ _ h.choose_spec (by rw [h.choose_spec]; exact ha)
  have zrow : ∀ v, ¬ A.row v → Z v = 0 := fun v hv => by simp only [Z, ite_eq_right hv]
  have hcut : cut (K := K) Z = x := by
    funext e
    by_cases hs : A.row (host K ((e, true) : Dart F))
    · rw [cut_dart_row A zrow hs, key _ hs]
    · rw [cut_dart_col A zrow hs]
      have hr : A.row (host K (reversePerm F (e, true))) := by
        rw [host_reverse]
        by_contra hc
        exact hs ((A.bip _).mpr hc)
      rw [← host_reverse, key _ hr]
      rfl
  refine ⟨Z, ?_, zrow, ?_, fun t => ?_⟩
  · unfold Admissible
    rw [hcut]
    exact isCycle_of_face R P hP
  · by_cases h : ∃ a : Dart F, host K a = A.z
    · obtain ⟨a, ha⟩ := h
      rw [← ha, key a (by rw [ha]; exact A.z_row), jump a (by rw [ha]; exact A.z_row), ha, z₁, z₂]
      ring
    · simp only [Z, ite_eq_left A.z_row, dite_eq_right h]
  · obtain ⟨d, hd, od, ot⟩ := A.exists_turn (R := R) t
    let a := reversePerm F (R.rotation d)
    have ha : host K a = A.τ t := by rw [host_reverse]; exact ot
    have hσ : host K (R.rotation d) = A.γ t := by
      rw [host, RotationRows.rotation_host]; exact hd
    have value : ∀ (Zi : W → ZMod 2) (S : FacePotential R (cut (K := K) Zi)),
        (∀ v, ¬ A.row v → Zi v = 0) → Zi A.z = 0 → (∀ b, host K b = A.z → S.pot b = 0) →
        S.pot a = Zi (A.τ t) := by
      intro Zi S r zi n
      have s₀ : S.pot (reversePerm F d) = S.pot d + cut (K := K) Zi d.1 := pot_reverse R S d
      rw [cut_dart_col A r (by rw [hd]; exact A.γ_col t), od, zi, add_zero,
        n _ (by rw [host_reverse]; exact od)] at s₀
      have s₁ : S.pot (R.rotation d) = S.pot d + cut (K := K) Zi d.1 := S.rotation d
      rw [cut_dart_col A r (by rw [hd]; exact A.γ_col t), od, zi, add_zero, ← s₀] at s₁
      have s₂ : S.pot a = S.pot (R.rotation d) + cut (K := K) Zi (R.rotation d).1 :=
        pot_reverse R S (R.rotation d)
      rw [cut_dart_col A r (by rw [hσ]; exact A.γ_col t), ot, s₁, zero_add] at s₂
      exact s₂
    have v₁ := value Z₁ S₁ r₁ z₁ n₁
    have v₂ := value Z₂ S₂ r₂ z₂ n₂
    have hr : A.row (host K a) := by rw [ha]; exact A.τ_row t
    rw [← ha, key a hr, jump a hr, v₁, v₂, ha]
    exact zmod_two_mul_three _ _

/-! ### On a plane multigraph -/

section Plane

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- An apex joined to `k` terminals through connectors in a multigraph with rows and columns,
every edge joining a row to a column: each connector has edges to the apex and to its terminal,
and to no other vertex. -/
structure PlaneApex (G : PlanarCounting.Statement.MultiGraph V E) (k : ℕ) where
  row : V → Prop
  bip : ∀ e, row (G.src e) ↔ ¬ row (G.dst e)
  z : V
  τ : Fin k → V
  γ : Fin k → V
  z_row : row z
  τ_row : ∀ t, row (τ t)
  γ_col : ∀ t, ¬ row (γ t)
  τ_ne : ∀ t, τ t ≠ z
  edges : ∀ t e, (G.src e = γ t → G.dst e = z ∨ G.dst e = τ t) ∧
    (G.dst e = γ t → G.src e = z ∨ G.src e = τ t)
  to_z : ∀ t, ∃ e, (G.src e = γ t ∧ G.dst e = z) ∨ (G.dst e = γ t ∧ G.src e = z)
  to_τ : ∀ t, ∃ e, (G.src e = γ t ∧ G.dst e = τ t) ∨ (G.dst e = γ t ∧ G.src e = τ t)

/-- **The product of two traces is a trace**, on a plane multigraph: for two harmonic vectors
that vanish off the rows and at the apex there is a third with the same properties whose value
at each terminal is the product of theirs. -/
theorem exists_harmonic_mul {G : PlanarCounting.Statement.MultiGraph V E} (hplane : G.IsPlane) {k : ℕ}
    (A : PlaneApex G k) {Z₁ Z₂ : V → ZMod 2} (h₁ : IsHarmonic G Z₁) (h₂ : IsHarmonic G Z₂)
    (r₁ : ∀ v, ¬ A.row v → Z₁ v = 0) (r₂ : ∀ v, ¬ A.row v → Z₂ v = 0)
    (z₁ : Z₁ A.z = 0) (z₂ : Z₂ A.z = 0) :
    ∃ Z : V → ZMod 2, IsHarmonic G Z ∧ (∀ v, ¬ A.row v → Z v = 0) ∧ Z A.z = 0 ∧
      ∀ t, Z (A.τ t) = Z₁ (A.τ t) * Z₂ (A.τ t) := by
  have hp := mixedCode_planarValid hplane
  let N := (mixedCode G).toMultiGraph hp.1
  let R := RealHadamard.lrRows (mixedCode G) hp
  have hpot : ∀ x, IsCycle (K := N) x → Nonempty (FacePotential R x) :=
    fun x hx => ⟨RealHadamard.facePotentialOf hp x hx⟩
  let vn := vertexNumber G
  have hostN : ∀ (e : E) (b : Bool), host N (enum G e, b) =
      vn (if b then G.src e else G.dst e) := by
    intro e b
    cases b
    · exact numbered_dst G hp.1 e
    · exact numbered_src G hp.1 e
  have otherN : ∀ (e : E) (b : Bool), other N (enum G e, b) =
      vn (if b then G.dst e else G.src e) := by
    intro e b
    cases b
    · exact numbered_src G hp.1 e
    · exact numbered_dst G hp.1 e
  have dart : ∀ a : Dart (Fin (mixedCode G).edges.length), ∃ e b, a = (enum G e, b) := by
    rintro ⟨f, b⟩
    obtain ⟨e, rfl⟩ := (enum G).surjective f
    exact ⟨e, b, rfl⟩
  let AN : Apex N k :=
    { row := fun w => A.row (vn.symm w)
      bip := by
        intro a
        obtain ⟨e, b, rfl⟩ := dart a
        rw [hostN, otherN]
        simp only [Equiv.symm_apply_apply]
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          rw [A.bip e]
          tauto
        · simp only [ite_true]
          exact A.bip e
      z := vn A.z
      τ := fun t => vn (A.τ t)
      γ := fun t => vn (A.γ t)
      z_row := by simp only [Equiv.symm_apply_apply]; exact A.z_row
      τ_row := fun t => by simp only [Equiv.symm_apply_apply]; exact A.τ_row t
      γ_col := fun t => by simp only [Equiv.symm_apply_apply]; exact A.γ_col t
      τ_ne := fun t h => A.τ_ne t (vn.injective h)
      edges := by
        intro t a ha
        obtain ⟨e, b, rfl⟩ := dart a
        rw [hostN] at ha
        rw [otherN]
        have ha' := vn.injective ha
        cases b
        · simp only [Bool.false_eq_true, ite_false] at ha' ⊢
          rcases (A.edges t e).2 ha' with h | h <;> simp [h]
        · simp only [ite_true] at ha' ⊢
          rcases (A.edges t e).1 ha' with h | h <;> simp [h]
      to_z := by
        intro t
        obtain ⟨e, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := A.to_z t
        · exact ⟨(enum G e, true), by rw [hostN]; simp [h₁], by rw [otherN]; simp [h₂]⟩
        · exact ⟨(enum G e, false), by rw [hostN]; simp [h₁], by rw [otherN]; simp [h₂]⟩
      to_τ := by
        intro t
        obtain ⟨e, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := A.to_τ t
        · exact ⟨(enum G e, true), by rw [hostN]; simp [h₁], by rw [otherN]; simp [h₂]⟩
        · exact ⟨(enum G e, false), by rw [hostN]; simp [h₁], by rw [otherN]; simp [h₂]⟩ }
  have adm : ∀ Zi : V → ZMod 2, IsHarmonic G Zi →
      Admissible (K := N) (numberedVec G Zi) := fun Zi h =>
    (isHarmonic_iff_numbered G hp.1 Zi).mp h
  have rowN : ∀ Zi : V → ZMod 2, (∀ v, ¬ A.row v → Zi v = 0) →
      ∀ w, ¬ AN.row w → numberedVec G Zi w = 0 := fun Zi r w hw => r _ hw
  obtain ⟨Z, hZ, hrow, hz, hτ⟩ := exists_admissible_mul hpot AN (adm _ h₁) (adm _ h₂)
    (rowN _ r₁) (rowN _ r₂) (by simp [AN, numberedVec, vn, z₁]) (by simp [AN, numberedVec, vn, z₂])
  refine ⟨fun v => Z (vn v), ?_, fun v hv => hrow _ (by simpa [AN] using hv), hz, fun t => ?_⟩
  · have e : numberedVec G (fun v => Z (vn v)) = Z := by
      funext w
      simp [numberedVec, vn]
    exact (isHarmonic_iff_numbered G hp.1 _).mpr (by rw [e]; exact hZ)
  · have := hτ t
    simpa [AN, numberedVec, vn] using this

end Plane

end SymPlGH.Paper.EvenWeights
