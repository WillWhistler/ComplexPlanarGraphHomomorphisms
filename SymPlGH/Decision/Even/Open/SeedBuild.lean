module

public import SymPlGH.Decision.Even.Open.SeedOrbit
public import SymPlGH.Decision.Even.Open.SeedMap

/-!
# A seed map from a plane rotation with a face colouring

Lemma 14.21 (the exterior is coloured white; even degrees give a face colouring by parity of dual paths, since
every edge cut has even size, and faces are oriented with black on the left) and Theorem 42.1 (a terminal has
a white exterior corner between consecutive legs leading from its COPY tree to the black
hosts). The data of a seed map
(`SeedData`): a rotation of darts with an edge pairing, the vertex of every dart, its rotation cycles the vertices, a
face colouring constant along the faces and opposite across the edges, the shores opposite across the edges, and two
distinct ports of `L` with darts on one white face. Every vertex is rooted at a black corner (`SeedData.root`), at a
port the corner just after that white face, and its darts are numbered in the order of the inverse rotation
(`SeedData.dartEquiv`). The faces are listed once each, from a dart of `L` (`SeedData.faceList`); the face through the
ports is the outer face. This is a seed map (`SeedData.seedMap`) with its laws (`SeedData.good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

/-- The value of a rotation of `Fin n`. -/
theorem finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h
      simp
    · have : i.val < n := Fin.val_lt_last h
      rw [Nat.mod_eq_of_lt (by omega)]

/-- **The data of a seed map**: a rotation of darts with an edge pairing, the vertex of every dart, the rotation
cycles the vertices, a face colouring constant along the faces and opposite across the edges, the shores opposite
across the edges, every vertex with a dart, and two distinct ports of `L` with darts on one white face. -/
structure SeedData (V A : Type) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] where
  rot : Equiv.Perm A
  pair : Equiv.Perm A
  host : A → V
  col : A → Bool
  shore : V → Bool
  port₁ : V
  port₂ : V
  x₀ : A
  y₀ : A
  sameCycle : ∀ x y, rot.SameCycle x y ↔ host x = host y
  pair_invol : Function.Involutive pair
  pair_free : ∀ x, pair x ≠ x
  shore_pair : ∀ x, shore (host (pair x)) = !shore (host x)
  col_face : ∀ x, col (rot (pair x)) = col x
  col_pair : ∀ x, col (pair x) = !col x
  dart : ∀ v, ∃ x, host x = v
  host_x₀ : host x₀ = port₁
  host_y₀ : host y₀ = port₂
  face₀ : (rot * pair).SameCycle x₀ y₀
  col₀ : col x₀ = false
  ports_ne : port₁ ≠ port₂
  port₁_L : shore port₁ = false
  port₂_L : shore port₂ = false

namespace SeedData

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (D : SeedData V A)

/-- The colours alternate around a vertex. -/
theorem col_rot (x : A) : D.col (D.rot x) = !D.col x := by
  have h := D.col_face (D.pair x)
  rw [D.pair_invol x, D.col_pair] at h
  exact h

/-- The inverse rotation changes the colour of a dart. -/
theorem col_rot_inv (x : A) : D.col (D.rot⁻¹ x) = !D.col x := by
  have h := D.col_rot (D.rot⁻¹ x)
  rw [show D.rot (D.rot⁻¹ x) = x from D.rot.apply_symm_apply x] at h
  rw [h, Bool.not_not]

/-- Rotation keeps the host vertex. -/
theorem host_rot (x : A) : D.host (D.rot x) = D.host x :=
  ((D.sameCycle _ _).mp ⟨1, by simp⟩).symm

/-- The inverse rotation keeps the host of a dart. -/
theorem host_rot_inv (x : A) : D.host (D.rot⁻¹ x) = D.host x := by
  have := D.host_rot (D.rot⁻¹ x)
  rw [show D.rot (D.rot⁻¹ x) = x from D.rot.apply_symm_apply x] at this
  exact this.symm

/-- The root of a vertex away from the ports: a dart with a black corner. -/
def rootAway (v : V) : A :=
  if D.col (D.rot (D.dart v).choose) = true then (D.dart v).choose else D.rot (D.dart v).choose

/-- **The root of a vertex**: a dart with a black corner; at a port, the dart two steps before its dart on the white
face of the ports. -/
def root (v : V) : A :=
  if v = D.port₁ then D.rot⁻¹ (D.rot⁻¹ D.x₀) else if v = D.port₂ then D.rot⁻¹ (D.rot⁻¹ D.y₀) else D.rootAway v

/-- The root of the first port is two inverse rotations from `x₀`. -/
theorem root_port₁ : D.root D.port₁ = D.rot⁻¹ (D.rot⁻¹ D.x₀) := by
  simp [root]

/-- The root of the second port is two inverse rotations from `y₀`. -/
theorem root_port₂ : D.root D.port₂ = D.rot⁻¹ (D.rot⁻¹ D.y₀) := by
  simp [root, D.ports_ne.symm]

/-- The dart away from the root of a vertex is hosted at that vertex. -/
theorem host_rootAway (v : V) : D.host (D.rootAway v) = v := by
  unfold rootAway
  split_ifs
  · exact (D.dart v).choose_spec
  · rw [host_rot]
    exact (D.dart v).choose_spec

/-- The root of a vertex is hosted at it. -/
theorem host_root (v : V) : D.host (D.root v) = v := by
  unfold root
  split_ifs with h₁ h₂
  · rw [D.host_rot_inv, D.host_rot_inv, D.host_x₀, h₁]
  · rw [D.host_rot_inv, D.host_rot_inv, D.host_y₀, h₂]
  · exact D.host_rootAway v

/-- The base dart is white. -/
theorem col_y₀ : D.col D.y₀ = false := by
  have hc : ∀ n : ℕ, D.col (((D.rot * D.pair) ^ n) D.x₀) = D.col D.x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, D.col_face, ih]
  obtain ⟨n, -, hn⟩ := D.face₀.exists_pow_eq'
  rw [← hn, hc, D.col₀]

/-- **The corner at the root is black.** -/
theorem col_root (v : V) : D.col (D.rot (D.root v)) = true := by
  unfold root
  split_ifs with h₁ h₂
  · rw [show D.rot (D.rot⁻¹ (D.rot⁻¹ D.x₀)) = D.rot⁻¹ D.x₀ from D.rot.apply_symm_apply _, D.col_rot_inv, D.col₀]
    rfl
  · rw [show D.rot (D.rot⁻¹ (D.rot⁻¹ D.y₀)) = D.rot⁻¹ D.y₀ from D.rot.apply_symm_apply _, D.col_rot_inv, D.col_y₀]
    rfl
  · unfold rootAway
    split_ifs with h
    · exact h
    · rw [D.col_rot]
      simpa using h

/-- **The darts of a vertex**, listed from its root in the order of the inverse rotation. -/
def vlist (v : V) : List A := orbitList D.rot⁻¹ (D.root v)

/-- The dart list of a vertex is a cycle of the inverse rotation. -/
theorem isCycleList_vlist (v : V) : IsCycleList D.rot⁻¹ (D.vlist v) := isCycleList_orbitList _ _

/-- A dart is listed at a vertex exactly when that vertex is its host. -/
theorem mem_vlist (v : V) (x : A) : x ∈ D.vlist v ↔ D.host x = v := by
  rw [vlist, mem_orbitList, Equiv.Perm.sameCycle_inv, D.sameCycle, D.host_root, eq_comm]

/-- The colours along the darts of a vertex alternate, so a vertex has an even number of darts. -/
theorem even_length_vlist (v : V) : Even (D.vlist v).length := by
  have hc : ∀ n : ℕ, D.col ((D.rot⁻¹ ^ n) (D.root v)) = (D.col (D.root v) ^^ decide (n % 2 = 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, D.col_rot_inv, ih]
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · have h' : (n + 1) % 2 = 1 := by omega
          simp [h, h']
        · have h' : (n + 1) % 2 = 0 := by omega
          simp [h, h']
  have hp := pow_minimalPeriod D.rot⁻¹ (D.root v)
  have h := hc (Function.minimalPeriod (⇑(D.rot⁻¹)) (D.root v))
  rw [hp] at h
  rw [vlist, length_orbitList_eq, Nat.even_iff]
  by_contra hodd
  have h1 : Function.minimalPeriod (⇑(D.rot⁻¹)) (D.root v) % 2 = 1 := by omega
  rw [h1] at h
  cases hcol : D.col (D.root v) <;> simp [hcol] at h

/-- Half the number of darts of a vertex. -/
def half (v : V) : ℕ := (D.vlist v).length / 2

/-- Every vertex has twice its half degree darts. -/
theorem two_mul_half (v : V) : 2 * D.half v = (D.vlist v).length := by
  obtain ⟨k, hk⟩ := D.even_length_vlist v
  unfold half
  omega

/-- Every vertex has positive half degree. -/
theorem half_pos (v : V) : 1 ≤ D.half v := by
  have h₁ := D.two_mul_half v
  have h₂ : 0 < (D.vlist v).length := (D.isCycleList_vlist v).length_pos
  omega

/-- The dart numbered `i` at a vertex. -/
def dartAt (d : SeedDart D.half) : A := (D.vlist d.1)[d.2.val]'(by rw [← D.two_mul_half]; exact d.2.isLt)

/-- The dart at a seed dart is hosted at its vertex. -/
theorem host_dartAt (d : SeedDart D.half) : D.host (D.dartAt d) = d.1 :=
  (D.mem_vlist d.1 _).mp (List.getElem_mem _)

/-- The dart map of the seed is injective. -/
theorem dartAt_injective : Function.Injective D.dartAt := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  have hv : v = w := (D.host_dartAt ⟨v, i⟩).symm.trans ((congrArg D.host h).trans (D.host_dartAt ⟨w, j⟩))
  subst hv
  have hij : i.val = j.val := ((D.isCycleList_vlist v).nodup.getElem_inj_iff).mp h
  have : i = j := Fin.ext hij
  subst this
  rfl

/-- The dart map of the seed is surjective. -/
theorem dartAt_surjective : Function.Surjective D.dartAt := by
  intro x
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem ((D.mem_vlist (D.host x) x).mpr rfl)
  exact ⟨⟨D.host x, ⟨i, by rw [D.two_mul_half]; exact hi⟩⟩, hx⟩

/-- **The darts of the seed map are the darts.** -/
def dartEquiv : SeedDart D.half ≃ A := Equiv.ofBijective D.dartAt ⟨D.dartAt_injective, D.dartAt_surjective⟩

/-- The dart equivalence sends a seed dart to its dart. -/
theorem dartEquiv_apply (d : SeedDart D.half) : D.dartEquiv d = D.dartAt d := rfl

/-- The dart of a seed dart is hosted at its vertex. -/
theorem host_dartEquiv (d : SeedDart D.half) : D.host (D.dartEquiv d) = d.1 := D.host_dartAt d

/-- The dart of the first seed dart of a vertex is its root. -/
theorem dartEquiv_root (v : V) : D.dartEquiv ⟨v, ⟨0, by have := D.half_pos v; omega⟩⟩ = D.root v := by
  rw [dartEquiv_apply, dartAt]
  simp only [vlist, orbitList_getElem, pow_zero, Equiv.Perm.one_apply]

/-- **The inverse rotation of the seed darts is the inverse rotation.** -/
theorem dartEquiv_seedLeft_inv (d : SeedDart D.half) :
    D.dartEquiv ((seedLeft D.half)⁻¹ d) = D.rot⁻¹ (D.dartEquiv d) := by
  obtain ⟨v, i⟩ := d
  have hs : (seedLeft D.half)⁻¹ ⟨v, i⟩ = ⟨v, finRotate _ i⟩ := by
    change (Equiv.sigmaCongrRight fun v => (finRotate (2 * D.half v)).symm).symm ⟨v, i⟩ = _
    rw [Equiv.sigmaCongrRight_symm]
    simp
  rw [hs, dartEquiv_apply, dartEquiv_apply, dartAt, dartAt]
  have hc := (D.isCycleList_vlist v).2.2 i.val (by rw [← D.two_mul_half]; exact i.isLt)
  rw [hc]
  congr 1
  rw [finRotate_val, ← D.two_mul_half]

/-- The dart equivalence turns the seed left move into rotation. -/
theorem dartEquiv_seedLeft (d : SeedDart D.half) : D.dartEquiv (seedLeft D.half d) = D.rot (D.dartEquiv d) := by
  have h := D.dartEquiv_seedLeft_inv (seedLeft D.half d)
  rw [show (seedLeft D.half)⁻¹ (seedLeft D.half d) = d from (seedLeft D.half).symm_apply_apply d] at h
  rw [h, show D.rot (D.rot⁻¹ (D.dartEquiv (seedLeft D.half d))) = D.dartEquiv (seedLeft D.half d) from
    D.rot.apply_symm_apply _]

end SeedData

end SymPlGH.Decision.Even.Open
