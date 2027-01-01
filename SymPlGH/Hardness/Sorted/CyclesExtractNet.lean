module

public import SymPlGH.Hardness.Sorted.CyclesExtractPlane
public import SymPlGH.Hardness.Sorted.PolynomialsNet

/-!
# The incidence network of a plane incidence code

See Lemma 27.9. A complete bipartite incidence code `Ω`
(variables on the left, constraints on the right) is a network of Lemma 27.9: the constraints are
the right rows, the variables the left rows, the
links the edges, each running from its constraint port to its variable
(`incNet`). The rotation of the code is a plane rotation system of this
network whenever the code is plane (`incPlaneNet`), with the constraint
rows in port order, as `PlaneNet` requires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Source
open SymPlGH.Source.Permutation
open PlanarHom.PlanarityLRRealization PlanarHom.MultiGraph

variable (Ω : RawCode) (hleft : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (hright : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1)

/-- The variable row of an edge. -/
def varOf (e : Fin Ω.edgeCount) : Fin Ω.left.length := ((sidePortEquiv Ω.left hleft).symm e).1

/-- The constraint row of an edge. -/
def conOf (e : Fin Ω.edgeCount) : Fin Ω.right.length := ((sidePortEquiv Ω.right hright).symm e).1

/-- The side-port equivalence inverts the edge at a port. -/
theorem symm_edgeAt {n : ℕ} (rows : List (Row n)) (h : ∀ edge : Fin n, (sidePorts rows).count edge = 1)
    (p : RowPort rows) : (sidePortEquiv rows h).symm (edgeAt rows p) = p :=
  (sidePortEquiv rows h).symm_apply_apply p

/-- The ports of each row are distinct. -/
theorem ports_get_injective {n : ℕ} (rows : List (Row n))
    (h : ∀ edge : Fin n, (sidePorts rows).count edge = 1) (c : Fin rows.length) :
    Function.Injective (rows.get c).ports.get := by
  intro k k' hk
  have := (edgeAt_bijective rows h).1 (a₁ := ⟨c, k⟩) (a₂ := ⟨c, k'⟩) hk
  simpa using this

/-- **The incidence network** of a complete bipartite incidence code. -/
def incNet : Net (Fin Ω.edgeCount) (Fin Ω.right.length) (Fin Ω.left.length) where
  ar c := (Ω.right.get c).ports.length
  leg c k := (Ω.right.get c).ports.get k
  leg_inj c := ports_get_injective Ω.right hright c
  src e := .inl (conOf Ω hright e)
  tgt e := varOf Ω hleft e
  src_leg c k := by
    simp only [conOf]
    rw [show (Ω.right.get c).ports.get k = edgeAt Ω.right ⟨c, k⟩ from rfl, symm_edgeAt]
  leg_of_src a c h := by
    obtain ⟨⟨c', k⟩, rfl⟩ := (sidePortEquiv Ω.right hright).surjective a
    simp only [conOf, Equiv.symm_apply_apply, Sum.inl.injEq] at h
    subst h
    exact ⟨k, rfl⟩

/-- The variable of the edge at a left port is the row of that port. -/
theorem varOf_edgeAt (p : RowPort Ω.left) : varOf Ω hleft (edgeAt Ω.left p) = p.1 := by
  simp only [varOf, symm_edgeAt]

/-- The constraint of the edge at a right port is the row of that port. -/
theorem conOf_edgeAt (p : RowPort Ω.right) : conOf Ω hright (edgeAt Ω.right p) = p.1 := by
  simp only [conOf, symm_edgeAt]

/-- The rotation rows of the incidence network. -/
def incRowFun : Fin Ω.right.length ⊕ Fin Ω.left.length → List (PlanarHom.MultiGraph.Kasteleyn.Dart (Fin Ω.edgeCount))
  | .inl c => List.ofFn fun k => ((Ω.right.get c).ports.get k, true)
  | .inr v => List.ofFn fun i => ((Ω.left.get v).ports.get i, false)

/-- A dart lies in the incidence row of a vertex exactly when it is hosted there. -/
theorem mem_incRowFun (x : Fin Ω.right.length ⊕ Fin Ω.left.length)
    (a : PlanarHom.MultiGraph.Kasteleyn.Dart (Fin Ω.edgeCount)) :
    a ∈ incRowFun Ω x ↔ ((incNet Ω hleft hright).graph.dartPair a).1 = x := by
  rcases a with ⟨e, _ | _⟩
  · obtain ⟨⟨v, i⟩, rfl⟩ := (sidePortEquiv Ω.left hleft).surjective e
    change _ ↔ Sum.inr (varOf Ω hleft (edgeAt Ω.left ⟨v, i⟩)) = x
    rw [varOf_edgeAt]
    rcases x with c | w
    · simp [incRowFun]
    · simp only [incRowFun, List.mem_ofFn, Prod.mk.injEq, and_true, Sum.inr.injEq]
      constructor
      · rintro ⟨i', hi'⟩
        have := (edgeAt_bijective Ω.left hleft).1 (a₁ := ⟨w, i'⟩) (a₂ := ⟨v, i⟩) hi'
        exact (congrArg Sigma.fst this).symm
      · rintro rfl
        exact ⟨i, rfl⟩
  · obtain ⟨⟨c, k⟩, rfl⟩ := (sidePortEquiv Ω.right hright).surjective e
    change _ ↔ Sum.inl (conOf Ω hright (edgeAt Ω.right ⟨c, k⟩)) = x
    rw [conOf_edgeAt]
    rcases x with c' | w
    · simp only [incRowFun, List.mem_ofFn, Prod.mk.injEq, and_true, Sum.inl.injEq]
      constructor
      · rintro ⟨k', hk'⟩
        have := (edgeAt_bijective Ω.right hright).1 (a₁ := ⟨c', k'⟩) (a₂ := ⟨c, k⟩) hk'
        exact (congrArg Sigma.fst this).symm
      · rintro rfl
        exact ⟨k, rfl⟩
    · simp [incRowFun]

/-- The rotation rows of the incidence network. -/
def incRows : RotationRows (incNet Ω hleft hright).graph where
  row := incRowFun Ω
  nodup x := by
    rcases x with c | v
    · exact List.nodup_ofFn.mpr fun k k' h =>
        ports_get_injective Ω.right hright c (congrArg Prod.fst h)
    · exact List.nodup_ofFn.mpr fun i i' h =>
        ports_get_injective Ω.left hleft v (congrArg Prod.fst h)
  mem x a := mem_incRowFun Ω hleft hright x a

/-- The cyclic permutation of the list of an injective tuple sends each entry to the next one. -/
theorem formPerm_ofFn_apply {α : Type} [DecidableEq α] {m : ℕ} (f : Fin m → α)
    (hf : Function.Injective f) (k : Fin m) :
    (List.ofFn f).formPerm (f k) = f (finRotate m k) := by
  have h := List.formPerm_apply_getElem (List.ofFn f) (List.nodup_ofFn.mpr hf) k.val
    (by simp)
  simp only [List.getElem_ofFn, List.length_ofFn] at h
  rw [h]
  congr 1
  ext
  rw [finRotate_val]

/-- The rotation of the incidence network is the rotation of the code. -/
theorem incRows_rotation :
    (incRows Ω hleft hright).rotation = origRot (nL Ω hleft) (nR Ω hright) := by
  apply Equiv.ext
  rintro ⟨e, _ | _⟩
  · obtain ⟨⟨v, i⟩, rfl⟩ := (sidePortEquiv Ω.left hleft).surjective e
    rw [RotationRows.rotation_apply]
    change (incRowFun Ω ((incNet Ω hleft hright).graph.dartPair (edgeAt Ω.left ⟨v, i⟩, false)).1).formPerm
      (edgeAt Ω.left ⟨v, i⟩, false) = _
    have hhost : ((incNet Ω hleft hright).graph.dartPair (edgeAt Ω.left ⟨v, i⟩, false)).1 = .inr v := by
      change Sum.inr (varOf Ω hleft (edgeAt Ω.left ⟨v, i⟩)) = _
      rw [varOf_edgeAt]
    rw [hhost]
    simp only [incRowFun]
    rw [show (edgeAt Ω.left ⟨v, i⟩, false) =
      (fun i : Fin (Ω.left.get v).ports.length => ((Ω.left.get v).ports.get i, false)) i from rfl,
      formPerm_ofFn_apply _ (fun a b h => ports_get_injective Ω.left hleft v (congrArg Prod.fst h))]
    simp only [origRot, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false]
    change _ = (nL Ω hleft (edgeAt Ω.left ⟨v, i⟩), false)
    rw [nL_edgeAt]
    rfl
  · obtain ⟨⟨c, k⟩, rfl⟩ := (sidePortEquiv Ω.right hright).surjective e
    rw [RotationRows.rotation_apply]
    change (incRowFun Ω ((incNet Ω hleft hright).graph.dartPair (edgeAt Ω.right ⟨c, k⟩, true)).1).formPerm
      (edgeAt Ω.right ⟨c, k⟩, true) = _
    have hhost : ((incNet Ω hleft hright).graph.dartPair (edgeAt Ω.right ⟨c, k⟩, true)).1 = .inl c := by
      change Sum.inl (conOf Ω hright (edgeAt Ω.right ⟨c, k⟩)) = _
      rw [conOf_edgeAt]
    rw [hhost]
    simp only [incRowFun]
    rw [show (edgeAt Ω.right ⟨c, k⟩, true) =
      (fun k : Fin (Ω.right.get c).ports.length => ((Ω.right.get c).ports.get k, true)) k from rfl,
      formPerm_ofFn_apply _ (fun a b h => ports_get_injective Ω.right hright c (congrArg Prod.fst h))]
    simp only [origRot, Equiv.coe_fn_mk, ite_true]
    change _ = (nR Ω hright (edgeAt Ω.right ⟨c, k⟩), true)
    rw [nR_edgeAt]
    rfl

/-- The right rotation has one orbit per nonempty constraint row. -/
theorem orbitCount_nR :
    Permutation.orbitCount (nR Ω hright) = (Ω.right.filter fun row => !row.ports.isEmpty).length := by
  rw [← orbitCount_rotateRowPorts]
  symm
  refine Permutation.orbitCount_conj_equiv (sidePortEquiv Ω.right hright) (fun p => ?_)
  exact (nR_edgeAt Ω hright p).symm

/-- The original rotation has as many orbits as the left and right rotations together. -/
theorem orbitCount_origRot :
    Permutation.orbitCount (origRot (nL Ω hleft) (nR Ω hright)) =
      Permutation.orbitCount (nL Ω hleft) + Permutation.orbitCount (nR Ω hright) := by
  rw [← orbitCount_sumCongr]
  refine Permutation.orbitCount_conj_equiv
    ((Equiv.prodComm (Fin Ω.edgeCount) Bool).trans (Equiv.boolProdEquivSum (Fin Ω.edgeCount))) ?_
  rintro ⟨e, _ | _⟩ <;> rfl

/-- **The plane rotation system of the incidence network.** -/
def incPlaneNet (hplane : Ω.IsPlane) : PlaneNet (incNet Ω hleft hright) where
  rows := incRows Ω hleft hright
  plane := by
    obtain ⟨ρ, hρ, heuler⟩ := hplane
    have hρ' := rotation_eq_origRot Ω hleft hright ρ hρ
    subst hρ'
    have hsys : RotationContour.rotationSystem (incRows Ω hleft hright) =
        origSystem (nL Ω hleft) (nR Ω hright) := by
      apply PermutationSystem.ext
      · exact incRows_rotation Ω hleft hright
      · ext ⟨e, _ | _⟩ <;> rfl
    rw [hsys]
    have hfaceΩ : orbitCount Ω (facePerm Ω (origRot (nL Ω hleft) (nR Ω hright))) =
        Permutation.orbitCount (origFace (nL Ω hleft) (nR Ω hright)) := by
      rw [rawOrbitCount_eq]
      congr 1
      ext ⟨e, _ | _⟩ <;> simp [facePerm, origFace, origRot, flipPerm, flipDart]
    have hcompΩ : componentCount Ω (origRot (nL Ω hleft) (nR Ω hright)) =
        (origSystem (nL Ω hleft) (nR Ω hright)).componentCount := by
      rw [← rawPermutationSystem_componentCount]
      rfl
    rw [hfaceΩ, hcompΩ] at heuler
    have hact : activeVertexCount Ω = (Ω.left.filter fun row => !row.ports.isEmpty).length +
        (Ω.right.filter fun row => !row.ports.isEmpty).length := rfl
    rw [hact, ← orbitCount_nL Ω hleft, ← orbitCount_nR Ω hright] at heuler
    unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
    have hface : (origSystem (nL Ω hleft) (nR Ω hright)).left *
        (origSystem (nL Ω hleft) (nR Ω hright)).right = origFace (nL Ω hleft) (nR Ω hright) :=
      (origFace_eq _ _).symm
    rw [hface]
    change _ + ((Fintype.card (Fin Ω.edgeCount × Bool) / 2 : ℕ) : ℤ) = 0
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_div_cancel _ (by norm_num)]
    change 2 * _ - (Permutation.orbitCount (origRot (nL Ω hleft) (nR Ω hright)) : ℤ) - _ + _ = 0
    rw [orbitCount_origRot]
    push_cast at heuler ⊢
    linarith
  legs c := rfl

end SymPlGH.Hardness.Sorted.Cycles.Extract
