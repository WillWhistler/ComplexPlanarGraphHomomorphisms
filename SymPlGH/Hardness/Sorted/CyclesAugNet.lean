module

public import SymPlGH.Hardness.Sorted.CyclesNetPlane

/-!
# The plane augmentation of a network

Lemma 27.8, the plane augmentation, for the networks of
Lemma 27.7, in the form used here. From a plane network `N` with rows `R`
(rotation `σ`, face permutation `f = σ ∘ ᾱ`):

* every link `a` is subdivided at a fresh variable `m_a`; the half `a`
  keeps the source of `a` (so the constraint legs are unchanged) and ends
  at `m_a`, the half `a⁺` runs from `m_a` to the target of `a`;
* every face `F` of `R` gets a fresh variable, its hub;
* every dart `d` of `N` gets a spoke from `m_{link d}` to the hub of the face
  of `d`.

`aug N P` is this network. Its darts are the lifts of the darts of `N`
(`lift`), the darts at the subdivision variables (`mu d`, pointing along
`d` to its head; `nu d = mu ᾱd`), and the two darts `spM d`, `spH d` of each
spoke. Its rows (`augRows`) keep the rows of `N` at the old vertices, put
`[nu (a,+), spM (a,+), mu (a,+), spM (a,-)]` at `m_a`, and list the spokes
of a face at its hub in the order of `f⁻¹`. The rotation reads
(`augRows_rotation_*`):

  `σ' (lift d) = lift (σ d)`, `σ' (nu d) = spM d`, `σ' (spM d) = mu d`,
  `σ' (spH d) = spH (f⁻¹ d)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Aug

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationReturnWords
open scoped Classical

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]

/-! ### The links and the darts -/

/-- The links of the augmentation: the halves `a`, the halves `a⁺`, and one
spoke per dart. -/
abbrev ALk (Lk : Type) := Lk ⊕ Lk ⊕ Dart Lk

/-- The lift of a dart of `N`: the half at its host. -/
def lift : Dart Lk → Dart (ALk Lk)
  | (a, true) => (.inl a, true)
  | (a, false) => (.inr (.inl a), false)

/-- The dart at `m_{link d}` pointing to the head of `d`. -/
def mu : Dart Lk → Dart (ALk Lk)
  | (a, true) => (.inr (.inl a), true)
  | (a, false) => (.inl a, false)

/-- The dart at `m_{link d}` pointing to the host of `d`. -/
def nu (d : Dart Lk) : Dart (ALk Lk) := mu (reversePerm Lk d)

/-- The dart of the spoke of `d` at the subdivision variable. -/
def spM (d : Dart Lk) : Dart (ALk Lk) := (.inr (.inr d), true)

/-- The dart of the spoke of `d` at the hub. -/
def spH (d : Dart Lk) : Dart (ALk Lk) := (.inr (.inr d), false)

/-- The lift of darts into the augmentation is injective. -/
theorem lift_injective : Function.Injective (lift (Lk := Lk)) := by
  rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h <;> simp_all [lift]

/-- The hub spokes are injective in the dart. -/
theorem spH_injective : Function.Injective (spH (Lk := Lk)) := by
  intro d d' h
  simpa [spH] using h

/-- Every dart of the augmentation is a lift, a dart at a subdivision
variable, or a spoke dart. -/
theorem dart_cases (z : Dart (ALk Lk)) :
    (∃ d, z = lift d) ∨ (∃ d, z = mu d) ∨ (∃ d, z = spM d) ∨ ∃ d, z = spH d := by
  rcases z with ⟨a | a | d, _ | _⟩
  · exact Or.inr (Or.inl ⟨(a, false), rfl⟩)
  · exact Or.inl ⟨(a, true), rfl⟩
  · exact Or.inl ⟨(a, false), rfl⟩
  · exact Or.inr (Or.inl ⟨(a, true), rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨d, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))

/-- Reversing a hub spoke gives the matching middle spoke. -/
theorem reverse_spH (d : Dart Lk) : reversePerm (ALk Lk) (spH d) = spM d := rfl

/-- Reversing a middle spoke gives the matching hub spoke. -/
theorem reverse_spM (d : Dart Lk) : reversePerm (ALk Lk) (spM d) = spH d := rfl

/-- Reversing the dart `mu d` gives the lift of the reversed dart. -/
theorem reverse_mu (d : Dart Lk) : reversePerm (ALk Lk) (mu d) = lift (reversePerm Lk d) := by
  rcases d with ⟨a, _ | _⟩ <;> rfl

/-- Reversing the lift of a dart gives `nu d`. -/
theorem reverse_lift (d : Dart Lk) : reversePerm (ALk Lk) (lift d) = nu d := by
  rcases d with ⟨a, _ | _⟩ <;> rfl

/-- Lifted darts are distinct from `mu` darts. -/
theorem lift_ne_mu (d d' : Dart Lk) : lift d ≠ mu d' := by
  rcases d with ⟨a, _ | _⟩ <;> rcases d' with ⟨b, _ | _⟩ <;> simp [lift, mu]

/-- Lifted darts are distinct from middle spokes. -/
theorem lift_ne_spM (d d' : Dart Lk) : lift d ≠ spM d' := by
  rcases d with ⟨a, _ | _⟩ <;> simp [lift, spM]

/-- Lifted darts are never hub spokes. -/
theorem lift_ne_spH (d d' : Dart Lk) : lift d ≠ spH d' := by
  rcases d with ⟨a, _ | _⟩ <;> simp [lift, spH]

/-- The darts `mu d` are never hub spokes. -/
theorem mu_ne_spH (d d' : Dart Lk) : mu d ≠ spH d' := by
  rcases d with ⟨a, _ | _⟩ <;> simp [mu, spH]

/-- Middle spokes are never hub spokes. -/
theorem spM_ne_spH (d d' : Dart Lk) : spM d ≠ spH d' := by
  simp [spM, spH]

/-! ### The network -/

section Defs

variable (N : Net Lk Cn V) (P : PlaneNet N)

/-- The face permutation `d ↦ σ (ᾱ d)` of the rows of `N`. -/
def face : Equiv.Perm (Dart Lk) := P.rows.rotation * reversePerm Lk

/-- The faces of `N`. -/
abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid (face N P))

/-- The variables of the augmentation: the old variables, one subdivision
variable per link, one hub per face. -/
abbrev AV := V ⊕ Lk ⊕ Face N P

/-- The old vertices among the vertices of the augmentation. -/
def vmap : Cn ⊕ V → Cn ⊕ AV N P := Sum.map id Sum.inl

/-- The subdivision variable of a link. -/
def mv (a : Lk) : Cn ⊕ AV N P := .inr (.inr (.inl a))

/-- The hub of the face of a dart. -/
def hub (d : Dart Lk) : Cn ⊕ AV N P := .inr (.inr (.inr (Quotient.mk _ d)))

/-- **The plane augmentation** of `N`. -/
@[reducible] def aug : Net (ALk Lk) Cn (AV N P) where
  ar := N.ar
  leg c k := .inl (N.leg c k)
  leg_inj c _ _ h := N.leg_inj c (Sum.inl_injective h)
  src := fun x => match x with
    | .inl a => vmap N P (N.src a)
    | .inr (.inl a) => .inr (.inr (.inl a))
    | .inr (.inr d) => .inr (.inr (.inl d.1))
  tgt := fun x => match x with
    | .inl a => .inr (.inl a)
    | .inr (.inl a) => .inl (N.tgt a)
    | .inr (.inr d) => .inr (.inr (Quotient.mk _ d))
  src_leg c k := by simp [vmap, N.src_leg]
  leg_of_src a c h := by
    rcases a with a | a | d
    · have h' : N.src a = .inl c := by
        rcases hs : N.src a with c' | v
        · simp only [hs, vmap, Sum.map_inl, id_eq, Sum.inl.injEq] at h
          rw [h]
        · simp [hs, vmap] at h
      obtain ⟨k, hk⟩ := N.leg_of_src a c h'
      exact ⟨k, by rw [hk]⟩
    · simp at h
    · simp at h

/-! ### Hosts -/

/-- The host of a dart. -/
abbrev host {W L : Type} (G : MultiGraph W L) (z : Dart L) : W := (G.dartPair z).1

/-- A lifted dart is hosted at the image of its original host. -/
theorem host_lift (d : Dart Lk) :
    host (aug N P).graph (lift d) = vmap N P (host N.graph d) := by
  rcases d with ⟨a, _ | _⟩
  · rfl
  · rfl

/-- The dart `mu d` is hosted at the middle vertex of its link. -/
theorem host_mu (d : Dart Lk) : host (aug N P).graph (mu d) = mv N P d.1 := by
  rcases d with ⟨a, _ | _⟩
  · rfl
  · rfl

/-- The dart `nu d` is hosted at the middle vertex of its link. -/
theorem host_nu (d : Dart Lk) : host (aug N P).graph (nu d) = mv N P d.1 := by
  rw [nu, host_mu]
  rcases d with ⟨a, _ | _⟩ <;> rfl

/-- A middle spoke is hosted at the middle vertex of its link. -/
theorem host_spM (d : Dart Lk) : host (aug N P).graph (spM d) = mv N P d.1 := rfl

/-- A hub spoke is hosted at the hub of its face. -/
theorem host_spH (d : Dart Lk) : host (aug N P).graph (spH d) = hub N P d := rfl

/-- The map of original vertices into the augmentation is injective. -/
theorem vmap_injective : Function.Injective (vmap N P) := by
  rintro (c | v) (c' | v') h <;> simp_all [vmap]

/-- Original vertices are distinct from middle vertices. -/
theorem vmap_ne_mv (x : Cn ⊕ V) (a : Lk) : vmap N P x ≠ mv N P a := by
  rcases x with c | v <;> simp [vmap, mv]

/-- Original vertices are distinct from hubs. -/
theorem vmap_ne_hub (x : Cn ⊕ V) (d : Dart Lk) : vmap N P x ≠ hub N P d := by
  rcases x with c | v <;> simp [vmap, hub]

/-- Middle vertices are distinct from hubs. -/
theorem mv_ne_hub (a : Lk) (d : Dart Lk) : mv N P a ≠ hub N P d := by
  simp [mv, hub]

/-- Middle vertices are injective in the link. -/
theorem mv_injective : Function.Injective (mv N P) := by
  intro a b h
  simpa [mv] using h

/-- Two darts have the same hub exactly when they lie on the same face. -/
theorem hub_eq_iff (d d' : Dart Lk) : hub N P d = hub N P d' ↔ (face N P).SameCycle d d' := by
  simp only [hub, Sum.inr.injEq]
  exact Quotient.eq

/-! ### The rows -/

/-- The row at a subdivision variable. -/
def mrow (a : Lk) : List (Dart (ALk Lk)) :=
  [nu (a, true), spM (a, true), mu (a, true), spM (a, false)]

/-- The row at a hub: the spokes of the face in the order of `f⁻¹`. -/
def hubRow (F : Face N P) : List (Dart (ALk Lk)) :=
  (orbitPrefix (⇑(face N P)⁻¹) (Function.minimalPeriod (⇑(face N P)⁻¹) F.out) F.out).map spH

/-- `mu d` lies in the row of the middle vertex of `a` exactly when `d` is on `a`. -/
theorem mu_mem_mrow (d : Dart Lk) (a : Lk) : mu d ∈ mrow a ↔ d.1 = a := by
  rcases d with ⟨b, _ | _⟩ <;> simp [mrow, nu, mu, spM, reversePerm]

/-- `spM d` lies in the row of the middle vertex of `a` exactly when `d` is on `a`. -/
theorem spM_mem_mrow (d : Dart Lk) (a : Lk) : spM d ∈ mrow a ↔ d.1 = a := by
  rcases d with ⟨b, _ | _⟩ <;> simp [mrow, nu, mu, spM, reversePerm]

/-- The row of a middle vertex has no repeated darts. -/
theorem mrow_nodup (a : Lk) : (mrow a).Nodup := by
  simp [mrow, nu, mu, spM, reversePerm]

/-- A dart lies in the full orbit prefix of `a` exactly when it is on the cycle of `a`. -/
theorem mem_orbitPrefix_period (p : Equiv.Perm (Dart Lk)) (a b : Dart Lk) :
    b ∈ orbitPrefix p (Function.minimalPeriod p a) a ↔ p.SameCycle a b := by
  constructor
  · intro member
    obtain ⟨k, _, same⟩ := (mem_orbitPrefix p _ a b).mp member
    exact ⟨(k : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact same⟩
  · intro same
    obtain ⟨k, read⟩ := same.exists_nat_pow_eq
    have positive := Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts a)
    apply (mem_orbitPrefix p _ a b).mpr
    refine ⟨k % Function.minimalPeriod p a, Nat.mod_lt _ positive, ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
    exact read

/-- The cyclic permutation of a full orbit prefix agrees with the permutation on that orbit. -/
theorem formPerm_orbitPrefix_period (p : Equiv.Perm (Dart Lk)) (a b : Dart Lk)
    (member : b ∈ orbitPrefix p (Function.minimalPeriod p a) a) :
    (orbitPrefix p (Function.minimalPeriod p a) a).formPerm b = p b := by
  have nodup := orbitPrefix_nodup p a (le_refl (Function.minimalPeriod p a))
  obtain ⟨i, hi, read⟩ := List.mem_iff_getElem.mp member
  rw [← read, List.formPerm_apply_getElem _ nodup i hi]
  simp only [orbitPrefix, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

/-- A hub spoke lies in the row of a face exactly when its dart lies on that face. -/
theorem mem_hubRow (F : Face N P) (d : Dart Lk) :
    spH d ∈ hubRow N P F ↔ Quotient.mk _ d = F := by
  rw [hubRow, List.mem_map_of_injective spH_injective, mem_orbitPrefix_period,
    Equiv.Perm.sameCycle_inv]
  conv_rhs => rw [← Quotient.out_eq F]
  rw [Quotient.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- A dart that is not a hub spoke is not in a hub row. -/
theorem not_mem_hubRow_of_ne (F : Face N P) {z : Dart (ALk Lk)} (hz : ∀ d, z ≠ spH d) :
    z ∉ hubRow N P F := by
  intro h
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp h
  exact hz d rfl

/-- The rows of the augmentation. -/
def augRows : RotationRows (aug N P).graph where
  row := fun x => match x with
    | .inl c => (P.rows.row (.inl c)).map lift
    | .inr (.inl v) => (P.rows.row (.inr v)).map lift
    | .inr (.inr (.inl a)) => mrow a
    | .inr (.inr (.inr F)) => hubRow N P F
  nodup := fun x => match x with
    | .inl c => (P.rows.nodup _).map lift_injective
    | .inr (.inl v) => (P.rows.nodup _).map lift_injective
    | .inr (.inr (.inl a)) => mrow_nodup a
    | .inr (.inr (.inr F)) => (orbitPrefix_nodup _ _ le_rfl).map spH_injective
  mem := by
    intro x z
    change _ ↔ host (aug N P).graph z = x
    rcases dart_cases z with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [host_lift]
      rcases x with c | v | a | F
      · simp only [List.mem_map_of_injective lift_injective, P.rows.mem]
        exact ⟨fun h => by simp only [host, h]; rfl, fun h => (vmap_injective N P (h.trans rfl))⟩
      · simp only [List.mem_map_of_injective lift_injective, P.rows.mem]
        exact ⟨fun h => by simp only [host, h]; rfl, fun h => (vmap_injective N P (h.trans rfl))⟩
      · refine iff_of_false ?_ (vmap_ne_mv N P _ a)
        simp only [mrow, List.mem_cons, List.not_mem_nil, or_false, nu]
        rintro (h | h | h | h)
        · exact lift_ne_mu _ _ h
        · exact lift_ne_spM _ _ h
        · exact lift_ne_mu _ _ h
        · exact lift_ne_spM _ _ h
      · refine iff_of_false (not_mem_hubRow_of_ne N P F (lift_ne_spH d)) ?_
        intro h
        rcases hx : host N.graph d with c | v <;> rw [hx] at h <;> simp [vmap] at h
    · rw [host_mu]
      rcases x with c | v | a | F
      · refine iff_of_false ?_ (fun h => vmap_ne_mv N P (.inl c) _ h.symm)
        simp only [List.mem_map]
        rintro ⟨d', -, h⟩
        exact lift_ne_mu _ _ h
      · refine iff_of_false ?_ (fun h => vmap_ne_mv N P (.inr v) _ h.symm)
        simp only [List.mem_map]
        rintro ⟨d', -, h⟩
        exact lift_ne_mu _ _ h
      · change _ ↔ mv N P d.1 = mv N P a
        rw [(mv_injective N P).eq_iff]
        exact mu_mem_mrow d a
      · refine iff_of_false (not_mem_hubRow_of_ne N P F (mu_ne_spH d)) ?_
        intro h
        simp [mv] at h
    · rw [host_spM]
      rcases x with c | v | a | F
      · refine iff_of_false ?_ (fun h => vmap_ne_mv N P (.inl c) _ h.symm)
        simp only [List.mem_map]
        rintro ⟨d', -, h⟩
        exact lift_ne_spM _ _ h
      · refine iff_of_false ?_ (fun h => vmap_ne_mv N P (.inr v) _ h.symm)
        simp only [List.mem_map]
        rintro ⟨d', -, h⟩
        exact lift_ne_spM _ _ h
      · change _ ↔ mv N P d.1 = mv N P a
        rw [(mv_injective N P).eq_iff]
        exact spM_mem_mrow d a
      · refine iff_of_false ?_ ?_
        · exact not_mem_hubRow_of_ne N P F fun d' => spM_ne_spH d d'
        · intro h
          simp [mv] at h
    · rw [host_spH]
      rcases x with c | v | a | F
      · refine iff_of_false ?_ (fun h => vmap_ne_hub N P (.inl c) d h.symm)
        simp only [List.mem_map]
        rintro ⟨d', -, h⟩
        exact lift_ne_spH _ _ h
      · refine iff_of_false ?_ (fun h => vmap_ne_hub N P (.inr v) d h.symm)
        simp only [List.mem_map]
        rintro ⟨d', -, h⟩
        exact lift_ne_spH _ _ h
      · refine iff_of_false ?_ (fun h => mv_ne_hub N P a d h.symm)
        simp only [mrow, nu, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h)
        · exact mu_ne_spH _ _ h.symm
        · exact spM_ne_spH _ _ h.symm
        · exact mu_ne_spH _ _ h.symm
        · exact spM_ne_spH _ _ h.symm
      · rw [mem_hubRow]
        simp [hub]

end Defs

end SymPlGH.Hardness.Sorted.Cycles.Aug
