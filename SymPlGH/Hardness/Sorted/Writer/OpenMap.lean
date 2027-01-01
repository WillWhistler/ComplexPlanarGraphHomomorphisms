module

public import SymPlGH.Hardness.Sorted.Writer.Geometry
public import SymPlGH.Source.Map.MapNumberedPermutations
public import SymPlGH.Source.VertexRows
public import PlanarHom.PlanarityLRRealizationRotationSystem

/-!
# The map of a plane graph with every edge subdivided

Lemma 21.5 for open graphs: a rotation system of `2 (m + 1)`
darts (the graph with `m + 1` edges, the first one joining the two
terminals) with every edge subdivided at a new vertex of degree two
(`Permutation.selectedSubdivision…` with every dart selected). The new
vertex of the last edge is the boundary row of
`SymPlGH.Geometry.boundaryValue_mem`; the new vertices of the other edges
and the vertex rows of the rotation are the interior rows (`subRows`).
The subdivided map is planar when the rotation system is
(`subCode_isPlanar`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.Rows
open scoped Classical

variable {m : ℕ}

/-- Every dart is selected. -/
def takeAll (_ : Fin (2 * (m + 1))) : Bool := true

/-- The darts of the subdivided map: old darts and one new dart per old dart. -/
abbrev SD (m : ℕ) := SubdividedDart (takeAll (m := m))

/-- The old dart. -/
def oldD (d : Fin (2 * (m + 1))) : SD m := .inl d

/-- The new dart paired with an old dart. -/
def newD (d : Fin (2 * (m + 1))) : SD m := .inr ⟨d, rfl⟩

/-- The full selection is invariant under the standard mate. -/
theorem takeAll_stable (d : Fin (2 * (m + 1))) : takeAll (stdMate (m + 1) d) = takeAll d := rfl

variable (rot : Equiv.Perm (Fin (2 * (m + 1))))

/-- Rotation of the subdivided map. -/
def sRot : Equiv.Perm (SD m) :=
  selectedSubdivisionRotation takeAll (stdMate (m + 1)) takeAll_stable rot

/-- Edge pairing of the subdivided map. -/
def sPair : Equiv.Perm (SD m) :=
  selectedSubdivisionMate takeAll (stdMate (m + 1)) takeAll_stable stdMate_involutive

/-- Numbering of the darts. -/
def sName : SD m ≃ Fin (Fintype.card (SD m)) := Fintype.equivFin _

/-- **The subdivided map.** -/
def subCode : MapCode := MapCode.ofNumberedPermutations sName (sRot rot) (sPair (m := m))

/-- The subdivided rotation acts on old darts as the rotation. -/
@[simp] theorem sRot_old (d : Fin (2 * (m + 1))) : sRot rot (oldD d) = oldD (rot d) := rfl
/-- The subdivided rotation acts on new darts as the standard mate. -/
@[simp] theorem sRot_new (d : Fin (2 * (m + 1))) : sRot rot (newD d) = newD (stdMate (m + 1) d) := rfl
/-- The subdivided pairing sends an old dart to its new dart. -/
@[simp] theorem sPair_old (d : Fin (2 * (m + 1))) : sPair (oldD d) = newD d := rfl
/-- The subdivided pairing sends a new dart to its old dart. -/
@[simp] theorem sPair_new (d : Fin (2 * (m + 1))) : sPair (newD d) = oldD d := rfl

/-- The numbering of the darts, as darts of the subdivided map. -/
def dn : SD m ≃ Fin (subCode rot).dartCount := sName

/-- The rotation of the subdivided code is the subdivided rotation. -/
theorem subCode_rotation (x : SD m) : (subCode rot).rotation (dn rot x) = dn rot (sRot rot x) :=
  MapCode.ofNumberedPermutations_rotation _ _ _ x

/-- The pairing of the subdivided code is the subdivided pairing. -/
theorem subCode_pairing (x : SD m) : (subCode rot).pairing (dn rot x) = dn rot (sPair x) :=
  MapCode.ofNumberedPermutations_pairing _ _ _ x

/-- The standard mate has no fixed points. -/
theorem stdMate_ne (d : Fin (2 * (m + 1))) : stdMate (m + 1) d ≠ d := by
  rcases dart_cases d with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> intro h <;> have := congrArg Fin.val h <;>
    simp at this

/-- The Euler equation of a componentwise plane rotation system. -/
theorem dartMap_euler (hplanar : (dartMap rot).IsPlanar) :
    (orbitCount rot : ℤ) + orbitCount (rot * stdMate (m + 1)) - (m + 1 : ℕ) =
      2 * ((eulerComponentSystem rot (stdMate (m + 1))).componentCount : ℤ) := by
  have hwf := hplanar.1
  have hrotP : (dartMap rot).rotationPermutation hwf = rot := Equiv.ext fun _ => rfl
  have hpairP : (dartMap rot).pairingPermutation hwf = stdMate (m + 1) := Equiv.ext fun _ => rfl
  have hV : (dartMap rot).vertexCount = orbitCount rot := by
    rw [MapCode.vertexCount_eq_orbitCount _ hwf]
    exact orbitCount_conj_equiv (Equiv.refl _) (fun _ => rfl)
  have hF : (dartMap rot).faceCount = orbitCount (rot * stdMate (m + 1)) := by
    rw [MapCode.faceCount_eq_orbitCount _ hwf]
    exact orbitCount_conj_equiv (Equiv.refl _) (fun _ => rfl)
  have hC : (dartMap rot).componentCount =
      (eulerComponentSystem rot (stdMate (m + 1))).componentCount := by
    rw [← MapCode.componentPermutationSystem_componentCount _ hwf]
    congr 1
    exact PermutationSystem.ext hrotP hpairP
  have hE : (dartMap rot).edgeCount = m + 1 := by
    simp [dartMap, MapCode.edgeCount]
  have heuler := hplanar.2
  simp only [MapCode.eulerCharacteristic, hV, hF, hC, hE] at heuler
  push_cast at heuler ⊢
  linarith

/-- **The subdivided map is planar.** -/
theorem subCode_isPlanar (hplanar : (dartMap rot).IsPlanar) : (subCode rot).IsPlanar := by
  apply MapCode.ofNumberedPermutations_isPlanar
  · exact selectedSubdivisionMate_involutive _ _ _ _
  · exact selectedSubdivisionMate_fixedPointFree _ _ _ _ stdMate_ne
  · have hE := selectedSubdivision_euler (takeAll (m := m)) (stdMate (m + 1)) takeAll_stable
      stdMate_involutive rot stdMate_ne
    have hC := Nat.card_congr (selectedSubdivisionComponentEquiv (takeAll (m := m)) (stdMate (m + 1))
      takeAll_stable stdMate_involutive rot)
    change (orbitCount (sRot rot) : ℤ) + orbitCount (sRot rot * sPair) -
      (Fintype.card (SD m) / 2 : ℕ) = _ at hE
    rw [hE, show (eulerComponentSystem (sRot rot) (sPair (m := m))).componentCount =
      (eulerComponentSystem rot (stdMate (m + 1))).componentCount from hC]
    have h := dartMap_euler rot hplanar
    simp only [Fintype.card_fin] at h ⊢
    have : 2 * (m + 1) / 2 = m + 1 := by omega
    rw [this]
    exact h

/-! ## The rows of the subdivided map -/

/-- A list covering a finite type with as many entries as elements has no repetitions. -/
theorem nodup_of_covers {α : Type} [Fintype α] [DecidableEq α] (l : List α) (hc : ∀ x, x ∈ l)
    (hl : l.length = Fintype.card α) : l.Nodup := by
  have h := (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset α))).mp
  apply h
  have : (l : Multiset α).toFinset = Finset.univ := by
    ext x; simp [hc x]
  rw [this, Finset.card_univ]
  simpa using hl.symm

/-- A list covering a finite type without repetitions has as many entries as elements. -/
theorem length_of_covers {α : Type} [Fintype α] [DecidableEq α] (l : List α) (hc : ∀ x, x ∈ l)
    (hn : l.Nodup) : l.length = Fintype.card α := by
  rw [← List.toFinset_card_of_nodup hn]
  have : l.toFinset = Finset.univ := by ext x; simp [hc x]
  rw [this, Finset.card_univ]

/-- The boundary row: the new vertex of the first edge, source side first. -/
def bRow : List (Fin (subCode rot).dartCount) :=
  [dn rot (newD (srcDart ((0 : Fin (m + 1))))), dn rot (newD (dstDart ((0 : Fin (m + 1)))))]

/-- The row of the new vertex of an edge other than the first, source side first. -/
def eRow (e : Fin m) : List (Fin (subCode rot).dartCount) :=
  [dn rot (newD (srcDart e.succ)), dn rot (newD (dstDart e.succ))]

/-- A vertex row of the rotation, as a row of the subdivided map. -/
def vRow (r : List (Fin (2 * (m + 1)))) : List (Fin (subCode rot).dartCount) :=
  r.map (dn rot ∘ oldD)

/-- The old dart numbering is injective. -/
theorem oldD_injective : Function.Injective (oldD (m := m)) := fun _ _ h => Sum.inl_injective h

variable {rot} (rows : List (List (Fin (2 * (m + 1))))) (hrows : VertexRows rot rows)

include hrows in
/-- **The rows of the subdivided map**: the boundary row, the new vertices of the other
edges and the vertex rows of the rotation. -/
theorem subRows :
    VertexRows (subCode rot).rotation (bRow rot :: (List.ofFn (eRow rot) ++ rows.map (vRow rot))) := by
  have hcov : ∀ x, x ∈ (bRow rot :: (List.ofFn (eRow rot) ++ rows.map (vRow rot))).flatten := by
    intro x
    obtain ⟨y, rfl⟩ := (dn rot).surjective x
    simp only [List.flatten_cons, List.flatten_append, List.mem_append]
    rcases y with d | ⟨d, hd⟩
    · right; right
      obtain ⟨r, hr, hdr⟩ := List.mem_flatten.mp (hrows.covers d)
      refine List.mem_flatten.mpr ⟨vRow rot r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨d, hdr, rfl⟩
    · change dn rot (newD d) ∈ _ ∨ _
      have hlast : ∀ x, x ∈ bRow rot → x ∈ bRow rot ∨
          x ∈ (List.ofFn (eRow rot)).flatten ∨ x ∈ (rows.map (vRow rot)).flatten := fun x h => Or.inl h
      have hcast : ∀ (e : Fin m) x, x ∈ eRow rot e → x ∈ bRow rot ∨
          x ∈ (List.ofFn (eRow rot)).flatten ∨ x ∈ (rows.map (vRow rot)).flatten :=
        fun e x h => Or.inr (Or.inl (List.mem_flatten.mpr ⟨eRow rot e, List.mem_ofFn.mpr ⟨e, rfl⟩, h⟩))
      rcases dart_cases d with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · induction e using Fin.cases with
        | zero => exact hlast _ (by simp [bRow])
        | succ e => exact hcast e _ (by simp [eRow])
      · induction e using Fin.cases with
        | zero => exact hlast _ (by simp [bRow])
        | succ e => exact hcast e _ (by simp [eRow])
  refine ⟨nodup_of_covers _ hcov ?_, hcov, ?_⟩
  · have hlen := length_of_covers _ hrows.covers hrows.nodup
    simp only [List.flatten_cons, List.flatten_append, List.length_append, bRow, List.length_cons,
      List.length_nil]
    have h1 : (List.ofFn (eRow rot)).flatten.length = 2 * m := by
      simp [List.length_flatten, eRow, Function.comp_def]
      ring
    have h2 : (rows.map (vRow rot)).flatten.length = rows.flatten.length := by
      simp [List.length_flatten, vRow, Function.comp_def]
    rw [h1, h2, hlen]
    simp only [Fintype.card_fin]
    change _ = Fintype.card (SD m)
    simp only [SD, SubdividedDart, Fintype.card_sum, Fintype.card_fin]
    have : Fintype.card (SelectedDart (takeAll (m := m))) = 2 * (m + 1) := by
      rw [Fintype.card_subtype]
      simp [takeAll]
    rw [this]
    omega
  · intro row hrow x hx
    rcases List.mem_cons.mp hrow with rfl | hrow
    · simp only [bRow, List.formPerm_pair] at hx ⊢
      rcases List.mem_pair.mp hx with rfl | rfl
      · rw [Equiv.swap_apply_left, subCode_rotation, sRot_new, stdMate_src]
      · rw [Equiv.swap_apply_right, subCode_rotation, sRot_new, stdMate_dst]
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hrow
      simp only [eRow, List.formPerm_pair] at hx ⊢
      rcases List.mem_pair.mp hx with rfl | rfl
      · rw [Equiv.swap_apply_left, subCode_rotation, sRot_new, stdMate_src]
      · rw [Equiv.swap_apply_right, subCode_rotation, sRot_new, stdMate_dst]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have hnd : r.Nodup := (List.nodup_flatten.mp hrows.nodup).1 r hr
      rw [vRow, PlanarHom.PlanarityLRRealization.map_formPerm_apply _
        ((dn rot).injective.comp oldD_injective) _ hnd hd]
      simp only [Function.comp_apply]
      rw [subCode_rotation, sRot_old, hrows.follows r hr d hd]

end SymPlGH.Hardness.Sorted.Writer
