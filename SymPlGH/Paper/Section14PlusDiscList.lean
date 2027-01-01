module

public import SymPlGH.Paper.Section14CompositeDiscs

/-!
# The list of the fold of Lemma 14.36: the sets `R_{Δ,ω}` by the three rules

In the proof of Lemma 14.36 the support of the table `F` is the last member of a fold (Lemma 12.9) whose list has, for
every disc `Δ` of the family of `D⁺`, from the innermost outwards, and every station `ω` of its offset, the set
`R_{Δ,ω}` of the tuples of `Inv` at which the value `val_Δ(z, ω)` of the disc does not vanish. Each `R_{Δ,ω}` is a
union of intersections of earlier members, according to the rule by which `Δ` is obtained. The three rules give the
value of `Δ` from the values of the discs inside it; this file turns each into the set identity of the list.

* `discPrunedFamily`: the family of discs in which a capped pairing of a colour readout omits the disc it pairs, the
  one with the colour front, and keeps every disc inside that one, inserted bends included
  (`discPrunedFamily_capped`); a part of the family (`mem_family_of_mem_discPruned`);
* `plusDiscList`: **the discs of the pruned family, from the innermost outwards**, each with every station;
* `rule1_support`: **Rule 1** (Lemma 14.50): where `val_Δ = Λ_𝐥(val_{Δ₁}, …, val_{Δₘ})` with `Λ_𝐥` multilinear,
  `R_{Δ,ω}` is the union over the local labels `𝐥` and the directions `ϱ₁, …, ϱₘ` with `Λ_𝐥(ϱ₁, …, ϱₘ) ≠ 0` of the
  intersections of `{local labels = 𝐥}` with the direction classes of the `Δⱼ` with the direction `ϱⱼ`;
* `rule2_support`: **Rule 2** (Lemma 14.51): where `val_Δ(z, ω) = Ω(val_{Δ'}(z, λ(ω)))` with `Ω` injective and
  the vanishing of `Δ'` depending on the visible class of the station only, `R_{Δ,ω}` is the union over the values `a`
  of `a_o` and the visible classes `𝓗` of the intersections of `{a_o = a}`, `R_{Δ',ω'}` for one summand `ω'` of `𝓗`,
  and the set where the matching carries `ω` into `𝓗`;
* `rule3_bend_support`, `rule3_scalar_support`, `rule3_bendFront_support`: **Rule 3** (Lemma 14.52): for a bend
  `R_{Δ,ω} = Inv`, for a pairing or a closing `R_{Δ,ω} = R_{Δ',ω}`, and for a wire of the port bent into the front
  the union over the names `x` of the bent letter of `{name = x} ∩ R_{Δ',ω''(x)}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

/-! ## The discs of the family, from the innermost outwards -/

section List

variable {W A Ω : Type}

mutual
/-- **The pruned family of discs of a disc**: the family (`Disc.family`), in which a pairing marked by `leaf` (the
capped pairing of a colour readout, Section 14.10) is one disc of Rule 1 with the disc it pairs absorbed: its part
of the list is the pairing, then the discs inside the paired disc, without the paired disc itself. -/
def discPrunedFamily (leaf : Disc W A → Bool) : Disc W A → List (Disc W A × List Step)
  | .local p none b => (.local p none b, []) :: bodyPrunedFamily leaf b
  | .local p (some l) b => (.local p (some l) b, []) ::
      (bodyPrunedFamily leaf b).map fun e => (e.1, Step.compR :: e.2)
  | .wrap p X chi d => (.wrap p X chi d, []) ::
      (discPrunedFamily leaf d).map fun e => (e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2)
  | .bend x => [(.bend x, [])]
  | .pairing d L Y R pp => (.pairing d L Y R pp, []) ::
      ((if leaf (.pairing d L Y R pp) then (discPrunedFamily leaf d).tail else discPrunedFamily leaf d).map
        fun e => (e.1, Step.compL :: e.2))
  | .bendFront q d x => (.bendFront q d x, []) ::
      (discPrunedFamily leaf d).map fun e => (e.1, Step.compR :: Step.tens_l :: e.2)

/-- The pruned families of the discs of a construction (C1), with their positions in the juxtaposition. -/
def bodyPrunedFamily (leaf : Disc W A → Bool) : Body W A → List (Disc W A × List Step)
  | .nil => []
  | .disc d r => ((discPrunedFamily leaf d).map fun e => (e.1, Step.tens_l :: e.2)) ++
      (bodyPrunedFamily leaf r).map fun e => (e.1, Step.tens_r :: e.2)
  | .leg _ r => (bodyPrunedFamily leaf r).map fun e => (e.1, Step.tens_r :: e.2)
end

mutual
/-- **Every disc of the pruned family is a disc of the family at its position.** -/
theorem mem_family_of_mem_discPruned (leaf : Disc W A → Bool) :
    ∀ (Δ : Disc W A) (e : Disc W A × List Step), e ∈ discPrunedFamily leaf Δ → e ∈ Δ.family
  | .local p none b, e, he => by
      simp only [discPrunedFamily, Disc.family, List.mem_cons] at he ⊢
      rcases he with h | h
      · exact Or.inl h
      · exact Or.inr (mem_family_of_mem_bodyPruned leaf b e h)
  | .local p (some l) b, e, he => by
      simp only [discPrunedFamily, Disc.family, List.mem_cons] at he ⊢
      rcases he with h | h
      · exact Or.inl h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', mem_family_of_mem_bodyPruned leaf b e' he', rfl⟩)
  | .wrap p X chi d, e, he => by
      simp only [discPrunedFamily, Disc.family, List.mem_cons] at he ⊢
      rcases he with h | h
      · exact Or.inl h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', mem_family_of_mem_discPruned leaf d e' he', rfl⟩)
  | .bend x, e, he => by simpa [discPrunedFamily, Disc.family] using he
  | .pairing d L Y R pp, e, he => by
      simp only [discPrunedFamily, Disc.family, List.mem_cons] at he ⊢
      rcases he with h | h
      · exact Or.inl h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
        have he'' : e' ∈ discPrunedFamily leaf d := by
          split_ifs at he'
          · exact List.mem_of_mem_tail he'
          · exact he'
        exact Or.inr (List.mem_map.mpr ⟨e', mem_family_of_mem_discPruned leaf d e' he'', rfl⟩)
  | .bendFront q d x, e, he => by
      simp only [discPrunedFamily, Disc.family, List.mem_cons] at he ⊢
      rcases he with h | h
      · exact Or.inl h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', mem_family_of_mem_discPruned leaf d e' he', rfl⟩)

theorem mem_family_of_mem_bodyPruned (leaf : Disc W A → Bool) :
    ∀ (b : Body W A) (e : Disc W A × List Step), e ∈ bodyPrunedFamily leaf b → e ∈ b.family
  | .nil, e, he => by simp [bodyPrunedFamily] at he
  | .disc d r, e, he => by
      simp only [bodyPrunedFamily, Body.family, List.mem_append, List.mem_map] at he ⊢
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact Or.inl ⟨e', mem_family_of_mem_discPruned leaf d e' he', rfl⟩
      · exact Or.inr ⟨e', mem_family_of_mem_bodyPruned leaf r e' he', rfl⟩
  | .leg w r, e, he => by
      simp only [bodyPrunedFamily, Body.family, List.mem_map] at he ⊢
      obtain ⟨e', he', rfl⟩ := he
      exact ⟨e', mem_family_of_mem_bodyPruned leaf r e' he', rfl⟩
end

/-- The pruned family of a disc starts with the disc at the empty position. -/
theorem discPrunedFamily_head (leaf : Disc W A → Bool) (Δ : Disc W A) :
    ∃ rest, discPrunedFamily leaf Δ = (Δ, []) :: rest := by
  cases Δ with
  | «local» p lam b => cases lam <;> exact ⟨_, rfl⟩
  | wrap p X chi d => exact ⟨_, rfl⟩
  | bend x => exact ⟨_, rfl⟩
  | pairing d L Y R pp => exact ⟨_, rfl⟩
  | bendFront q d x => exact ⟨_, rfl⟩

/-- **A capped pairing absorbs the disc it pairs**: its pruned family is the pairing, then the discs strictly inside
the paired disc. -/
theorem discPrunedFamily_capped (leaf : Disc W A → Bool) (d : Disc W A) (L Y R : List W) (pp : A)
    (h : leaf (.pairing d L Y R pp) = true) :
    discPrunedFamily leaf (.pairing d L Y R pp) = (.pairing d L Y R pp, []) ::
      (discPrunedFamily leaf d).tail.map fun e => (e.1, Step.compL :: e.2) := by
  simp [discPrunedFamily, h]

/-- **The list of the discs of the pruned family of a disc with their stations, from the innermost outwards**: the
pruned family reversed (the family lists a disc before the discs inside it), each disc with its position and every
one of its stations; at a capped pairing marked by `leaf` only the paired disc, whose front is not old, is omitted, and
the rest of its body, inserted bends included, is kept. -/
def plusDiscList (Δ : Disc W A) (leaf : Disc W A → Bool) (stations : Disc W A → List Step → List Ω) :
    List (Disc W A × List Step × Ω) :=
  ((discPrunedFamily leaf Δ).reverse).flatMap fun e => (stations e.1 e.2).map fun ω => (e.1, e.2, ω)

/-- Every member of the list is a disc of the pruned family at one of its stations. -/
theorem mem_plusDiscList {Δ : Disc W A} {leaf : Disc W A → Bool} {stations : Disc W A → List Step → List Ω}
    {δ : Disc W A} {p : List Step} {ω : Ω} :
    (δ, p, ω) ∈ plusDiscList Δ leaf stations ↔ (δ, p) ∈ discPrunedFamily leaf Δ ∧ ω ∈ stations δ p := by
  unfold plusDiscList
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, ω', hω', rfl, rfl, rfl⟩
    exact ⟨he, hω'⟩
  · rintro ⟨he, hω⟩
    exact ⟨(δ, p), he, ω, hω, rfl, rfl, rfl⟩

/-- Every member of the list is a disc of the family (`Disc.family`) at its position. -/
theorem mem_family_of_mem_plusDiscList {Δ : Disc W A} {leaf : Disc W A → Bool}
    {stations : Disc W A → List Step → List Ω} {δ : Disc W A} {p : List Step} {ω : Ω}
    (h : (δ, p, ω) ∈ plusDiscList Δ leaf stations) : (δ, p) ∈ Δ.family :=
  mem_family_of_mem_discPruned leaf Δ _ (mem_plusDiscList.mp h).1

end List

/-! ## Rule 1: a local tensor -/

section Rule1

variable {K : Type} [Field K] {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)]
  [∀ i, Module K (M i)] {N : Type} [AddCommGroup N] [Module K N]

/-- **A multilinear map at nonzero multiples of directions**: it does not vanish exactly when it does not vanish at the
directions. -/
theorem multilinear_smul_ne_zero_iff (f : MultilinearMap (RingHom.id K) M N) (v ϱ : ∀ i, M i) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i, v i = c i • ϱ i) : f v ≠ 0 ↔ f ϱ ≠ 0 := by
  have e : v = fun i => c i • ϱ i := funext hv
  rw [e, MultilinearMap.map_smul_univ]
  exact ⟨fun h h0 => h (by rw [h0, smul_zero]),
    fun h => smul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using hc i) h⟩

variable {Z Lab : Type}

/-- **Rule 1 as a set identity** (Lemma 14.50, in the proof of Lemma 14.36): let the value of `Δ` at a tuple `z` be
`Λ_𝐥(v₁(z), …, vₘ(z))` with `𝐥` the local labels of `z` and `Λ_𝐥` multilinear, and let every nonzero value `vⱼ(z)` of a
disc `Δⱼ` be a nonzero multiple of its direction `dirⱼ(vⱼ(z))`. Then the value of `Δ` does not vanish exactly at the
tuples whose local labels are some `𝐥` and whose values `vⱼ` are nonzero with directions `ϱⱼ`, for some directions with
`Λ_𝐥(ϱ₁, …, ϱₘ) ≠ 0`: the union, over these `𝐥` and `ϱ`, of the intersections of `{local labels = 𝐥}` with the
direction classes `{vⱼ ≠ 0, dirⱼ vⱼ = ϱⱼ}`. -/
theorem rule1_support (Λ : Lab → MultilinearMap (RingHom.id K) M N) (loc : Z → Lab) (v : Z → ∀ i, M i)
    (dir : ∀ i, M i → M i) (hdir : ∀ i (x : M i), x ≠ 0 → ∃ c : K, c ≠ 0 ∧ x = c • dir i x) (z : Z) :
    Λ (loc z) (v z) ≠ 0 ↔
      ∃ (l : Lab) (ϱ : ∀ i, M i), Λ l ϱ ≠ 0 ∧ loc z = l ∧ ∀ i, v z i ≠ 0 ∧ dir i (v z i) = ϱ i := by
  constructor
  · intro h
    have hnz : ∀ i, v z i ≠ 0 := fun i h0 => h (MultilinearMap.map_coord_zero _ i h0)
    choose c hc hcv using fun i => hdir i (v z i) (hnz i)
    refine ⟨loc z, fun i => dir i (v z i), ?_, rfl, fun i => ⟨hnz i, rfl⟩⟩
    exact (multilinear_smul_ne_zero_iff _ _ _ c hc hcv).mp h
  · rintro ⟨l, ϱ, hl, rfl, hv⟩
    choose c hc hcv using fun i => hdir i (v z i) (hv i).1
    refine (multilinear_smul_ne_zero_iff _ _ ϱ c hc fun i => ?_).mpr hl
    rw [← (hv i).2]
    exact hcv i

end Rule1

/-! ## Rule 2: a wrap -/

section Rule2

variable {K : Type} [Field K] {Z Ω Bij Cls : Type} {V : Ω → Type} [∀ ω, AddCommGroup (V ω)] [∀ ω, Module K (V ω)]
  {N : Type} [AddCommGroup N] [Module K N]

/-- **Rule 2 as a set identity** (Lemma 14.51, in the proof of Lemma 14.36): let the value of `Δ` at `z` be
`Ω_{a}(val_{Δ'}(z, λ_{z}(ω)))`, with `a = a_o(z)` the bijection of the occurrence at the right end of the string that
wraps `Δ'`, `λ_z` its matching and `Ω_a` injective, and let the vanishing of `val_{Δ'}(z, ·)` at a station depend on
its visible class `cls` only. Then the value of `Δ` does not vanish exactly at the tuples with `a_o = a`, in
`R_{Δ',ω'}` for the chosen summand `ω' = rep 𝓗` of a visible class `𝓗`, and whose string carries `ω` into `𝓗`: the
union over `a` and `𝓗` of these intersections. -/
theorem rule2_support (Om : Bij → ∀ ω, V ω →ₗ[K] N) (hinj : ∀ a ω, Function.Injective (Om a ω)) (ao : Z → Bij)
    (lam : Z → Ω → Ω) (val : Z → ∀ ω, V ω) (cls : Ω → Cls) (rep : Cls → Ω) (hrep : ∀ H, cls (rep H) = H)
    (hvis : ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ → (val z ω₁ ≠ 0 ↔ val z ω₂ ≠ 0)) (z : Z) (ω : Ω) :
    Om (ao z) (lam z ω) (val z (lam z ω)) ≠ 0 ↔
      ∃ (a : Bij) (H : Cls), ao z = a ∧ val z (rep H) ≠ 0 ∧ cls (lam z ω) = H := by
  have hz : ∀ a ω' (x : V ω'), Om a ω' x ≠ 0 ↔ x ≠ 0 := fun a ω' x =>
    ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hinj a ω' (h0.trans (map_zero _).symm))⟩
  rw [hz]
  constructor
  · intro h
    exact ⟨ao z, cls (lam z ω), rfl, (hvis z _ _ (hrep _)).mpr h, rfl⟩
  · rintro ⟨a, H, -, hH, hcl⟩
    exact (hvis z _ _ (hcl.trans (hrep H).symm)).mpr hH

end Rule2

/-! ## Rule 3: bends -/

section Rule3

variable {K : Type} [Field K] {Z Ω Nm : Type} {N : Type} [AddCommGroup N] [Module K N]

/-- **Rule 3 for a bend as a set identity** (Lemma 14.52): the disc of a bend has at every station a value `κ ≠ 0`,
so `R_{Δ,ω}` is all of `Inv`. -/
theorem rule3_bend_support (κ : Z → K) (hκ : ∀ z, κ z ≠ 0) (z : Z) : κ z ≠ 0 ↔ True :=
  iff_true_intro (hκ z)

/-- **Rule 3 for a pairing or a closing as a set identity** (Lemma 14.52): the value of `Δ` is `κ'` times the value
of `Δ'` at the same station with `κ' ≠ 0`, so `R_{Δ,ω} = R_{Δ',ω}`. -/
theorem rule3_scalar_support (κ : Z → K) (hκ : ∀ z, κ z ≠ 0) (val : Z → N) (z : Z) :
    κ z • val z ≠ 0 ↔ val z ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, smul_zero]), fun h => smul_ne_zero (hκ z) h⟩

/-- **Rule 3 for a wire of the port bent into the front as a set identity** (Lemma 14.52): the value of `Δ` is `κ'`
times the value of `Δ'` at the image `ω''` of the station under the matching of the bent letter at the number its
name `x` names, with `κ' ≠ 0`, so `R_{Δ,ω}` is the union over the names `x` of `{name = x} ∩ R_{Δ',ω''(x)}`. -/
theorem rule3_bendFront_support (κ : Z → K) (hκ : ∀ z, κ z ≠ 0) (name : Z → Nm) (mat : Nm → Ω → Ω)
    (val : Z → Ω → N) (z : Z) (ω : Ω) :
    κ z • val z (mat (name z) ω) ≠ 0 ↔ ∃ x : Nm, name z = x ∧ val z (mat x ω) ≠ 0 := by
  rw [rule3_scalar_support κ hκ (fun z => val z (mat (name z) ω)) z]
  exact ⟨fun h => ⟨name z, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩

end Rule3

end SymPlGH.Paper.Section14Record
