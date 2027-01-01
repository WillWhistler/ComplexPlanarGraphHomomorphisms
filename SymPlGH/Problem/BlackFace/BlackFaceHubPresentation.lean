module

public import SymPlGH.Problem.BlackFace.BlackFaceCollarHub
public import SymPlGH.Source.Map.MapCanonicalOrbitRows
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow

/-!
# Ordered shape presentation of the face hub

The least numbered hub dart is its first marker tip. The canonical
row enumerates precisely the original face occurrences, starting
at that first tip. Each port pairs with the corresponding near dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.SelectedFaceCollar

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}

/-- The input ports of the hub in occurrence order. -/
def hubWord (collar : SelectedFaceCollar code plane start) : List (Fin collar.map.dartCount) :=
  List.ofFn (fun i : FaceIndex code plane start => collar.port i true)

/-- The hub word has one letter per dart of the selected face. -/
theorem hubWord_length (collar : SelectedFaceCollar code plane start) :
    collar.hubWord.length = (selectedFaceDarts code plane start).length := List.length_ofFn

/-- The `i`-th letter of the hub word is the `i`-th collar port. -/
theorem hubWord_get (collar : SelectedFaceCollar code plane start) (i : Fin collar.hubWord.length) :
    collar.hubWord.get i = collar.port (i.cast collar.hubWord_length) true := List.get_ofFn _ _

/-- A selected face realized as one ordered vertex of a planar map. -/
structure OrderedHub (collar : SelectedFaceCollar code plane start) where
  rotation : Fin collar.map.dartCount → Fin collar.map.dartCount
  planar : (collar.withRotation rotation).IsPlanar
  vertex : Fin ((collar.withRotation rotation).canonicalOrderedRowsCertificate planar.1).rows.length
  row_eq : ((collar.withRotation rotation).canonicalOrderedRowsCertificate planar.1).rows.get vertex =
    collar.hubWord
  nonTip : ∀ x : Fin collar.map.dartCount, (∀ i : FaceIndex code plane start, x ≠ collar.port i true) →
    rotation x = collar.map.rotation x

namespace OrderedHub

variable {collar : SelectedFaceCollar code plane start} (hub : OrderedHub collar)

/-- The collar map with the hub rotation. -/
abbrev map := collar.withRotation hub.rotation

/-- The ordered shape presentation of the hub map. -/
abbrev presentation := (hub.map.canonicalOrderedRowsCertificate hub.planar.1).toPresentation

/-- The face hub has one port per dart of the selected face. -/
@[simp] theorem arity : hub.presentation.arity hub.vertex = (selectedFaceDarts code plane start).length :=
  (congrArg List.length hub.row_eq).trans collar.hubWord_length

/-- Port zero corresponds to the first departure in the supplied
face tour, and later ports retain literal occurrence numbers. -/
theorem port (i : FaceIndex code plane start) :
    hub.presentation.flagEquiv ⟨hub.vertex,i.cast hub.arity.symm⟩ = collar.port i true := by
  change ((hub.map.canonicalOrderedRowsCertificate hub.planar.1).rows.get hub.vertex).get
    (i.cast hub.arity.symm) = _
  have transport {α : Type} (a b : List α) (equal : a = b) (j : Fin a.length) :
      a.get j = b.get (j.cast (congrArg List.length equal)) := by
    subst b
    rfl
  rw [transport _ _ hub.row_eq]
  exact (collar.hubWord_get _).trans rfl

/-- The edge at each ordered port still reaches its original
occurrence in the face collar. -/
theorem mate (i : FaceIndex code plane start) :
    hub.map.pairing (hub.presentation.flagEquiv ⟨hub.vertex,i.cast hub.arity.symm⟩) = collar.port i false := by
  rw [hub.port]
  exact collar.pairing_port i true

end OrderedHub

private theorem rotate_cast {m n : ℕ} (length : m = n) (i : Fin m) :
    ((finRotate m) i).cast length = (finRotate n) (i.cast length) := by
  subst n
  rfl

/-- The supplied planar tip rotation presents the hub in the
original selected-face order. -/
theorem exists_orderedHub_of_rotation (collar : SelectedFaceCollar code plane start)
    (rotation : Fin collar.map.dartCount → Fin collar.map.dartCount)
    (planar : (collar.withRotation rotation).IsPlanar)
    (reverse : ∀ i : FaceIndex code plane start, rotation (collar.port i true) =
      collar.port ((finRotate (selectedFaceDarts code plane start).length).symm i) true)
    (nonTip : ∀ x : Fin collar.map.dartCount, (∀ i : FaceIndex code plane start, x ≠ collar.port i true) →
      rotation x = collar.map.rotation x) :
    ∃ hub : OrderedHub collar, hub.rotation = rotation := by
  let map := collar.withRotation rotation
  let ρ : Equiv.Perm (Fin collar.map.dartCount) := map.rotationPermutation planar.1
  let seed := collar.port firstIndex true
  have positive : 0 < collar.hubWord.length := collar.hubWord_length.symm ▸ (firstIndex (code := code)
    (plane := plane) (start := start)).isLt
  have nodup : collar.hubWord.Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ eq => (collar.port_inj eq).1)
  have exactRow : MapCode.orbitPortList ρ.symm seed = collar.hubWord := by
    have first : collar.hubWord.get ⟨0,positive⟩ = seed := collar.hubWord_get _
    rw [← first]
    apply MapCode.orbitPortList_eq_of_cyclicRow _ _ positive nodup
    intro i
    rw [collar.hubWord_get,collar.hubWord_get,rotate_cast collar.hubWord_length]
    apply ρ.injective
    rw [Equiv.apply_symm_apply]
    change collar.port (i.cast collar.hubWord_length) true = rotation
      (collar.port ((finRotate (selectedFaceDarts code plane start).length) (i.cast collar.hubWord_length)) true)
    rw [reverse,Equiv.symm_apply_apply]
  have canonical : seed ∈ canonicalOrbitSeeds ρ := by
    rw [mem_canonicalOrbitSeeds]
    apply le_antisymm _ (permutationOrbitId_le ρ seed)
    have inOrbit : permutationOrbitId ρ seed ∈ collar.hubWord := by
      rw [← exactRow,MapCode.mem_orbitPortList_iff_sameCycle]
      exact Equiv.Perm.sameCycle_inv.mpr (permutationOrbitId_sameCycle ρ seed)
    obtain ⟨i,value⟩ := List.mem_iff_get.mp inOrbit
    rw [← value,collar.hubWord_get]
    apply Fin.le_def.mpr
    change (collar.port firstIndex true).val ≤ (collar.port (i.cast collar.hubWord_length) true).val
    simp only [collar.port_index,firstIndex,Fin.val_cast]
    omega
  have row : collar.hubWord ∈ (map.canonicalOrderedRowsCertificate planar.1).rows :=
    List.mem_map.mpr ⟨seed,canonical,exactRow⟩
  obtain ⟨vertex,read⟩ := List.mem_iff_get.mp row
  exact ⟨⟨rotation,planar,vertex,read,nonTip⟩,rfl⟩

end SymPlGH.Record.SelectedFaceCollar
