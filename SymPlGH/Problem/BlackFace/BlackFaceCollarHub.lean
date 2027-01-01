module

public import SymPlGH.Problem.BlackFace.BlackFaceCollarOrder
public import SymPlGH.Source.Map.MapVertexCornerJoinSameFacePlanar

/-!
# Joining the ordered face collar at one vertex

Join successive marker tips without changing other vertices or
any edge. The occupied tip cycle grows backwards around the selected
face. Each join uses two distinct vertex cycles on one face cycle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.SelectedFaceCollar

open SymPlGH.Source

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}

/-- The positions on a selected face. -/
abbrev FaceIndex (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :=
  Fin (selectedFaceDarts code plane start).length

/-- The seed of the original ordered face walk. -/
def firstIndex : FaceIndex code plane start :=
  ⟨0,MapCode.orbitPortList_nonempty _ _⟩

def previousIndex (i : FaceIndex code plane start) : FaceIndex code plane start :=
  ⟨i.val - 1,lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

/-- Replace just the rotation row of the collar, keeping its type of darts. -/
def withRotation (collar : SelectedFaceCollar code plane start)
    (rotation : Fin collar.map.dartCount → Fin collar.map.dartCount) : MapCode :=
  { collar.map with rotation := rotation }

/-- The portion of the hub grown through a given occurrence. -/
structure HubPrefix (collar : SelectedFaceCollar code plane start) (last : FaceIndex code plane start) where
  rotation : Fin collar.map.dartCount → Fin collar.map.dartCount
  planar : (collar.withRotation rotation).IsPlanar
  first : rotation (collar.port firstIndex true) = collar.port last true
  earlier : ∀ i : FaceIndex code plane start, 0 < i.val → i.val ≤ last.val →
    rotation (collar.port i true) = collar.port (previousIndex i) true
  later : ∀ i : FaceIndex code plane start, last.val < i.val →
    rotation (collar.port i true) = collar.port i true
  nonTip : ∀ x, (∀ i : FaceIndex code plane start, x ≠ collar.port i true) →
    rotation x = collar.map.rotation x

namespace HubPrefix

variable {collar : SelectedFaceCollar code plane start} {last : FaceIndex code plane start}

abbrev map (grown : HubPrefix collar last) := collar.withRotation grown.rotation

private theorem nextIndex_eq_rotate {next : FaceIndex code plane start} (consecutive : next.val = last.val + 1) :
    next = (finRotate (selectedFaceDarts code plane start).length) last := by
  apply Fin.ext
  let _ := last.neZero
  have inside : last.val + 1 < (selectedFaceDarts code plane start).length := consecutive ▸ next.isLt
  rw [finRotate_apply,Fin.val_add_one_of_lt' inside]
  exact consecutive

theorem ne_tip_of_nonTip (x : Fin collar.map.dartCount)
    (different : ∀ i : FaceIndex code plane start, x ≠ collar.port i true)
    (i : FaceIndex code plane start) : collar.map.rotation x ≠ collar.port i true := by
  intro same
  exact different i (collar.plane.1.1.1 (same.trans (collar.rotation_tip i).symm))

theorem nextTip_sameFace (grown : HubPrefix collar last) {next : FaceIndex code plane start}
    (consecutive : next.val = last.val + 1) :
    (grown.map.facePermutation grown.planar.1).SameCycle (collar.port last true) (collar.port next true) := by
  let permutation := grown.map.facePermutation grown.planar.1
  let leaving := collar.old ((selectedFaceDarts code plane start).get last)
  have first : permutation (collar.port last true) = leaving := by
    change grown.rotation (collar.map.pairing (collar.port last true)) = leaving
    rw [collar.pairing_port,Bool.not_true,grown.nonTip]
    · exact collar.rotation_near last
    · intro i eq
      cases (collar.port_inj eq).2
  have middle : permutation leaving = collar.port next false := by
    change grown.rotation (collar.map.pairing leaving) = _
    rw [grown.nonTip]
    · change collar.map.faceRotation leaving = _
      rw [nextIndex_eq_rotate consecutive]
      exact (collar.face_successors last).2.2
    · dsimp only [leaving]
      rw [collar.oldPair]
      intro i
      exact (collar.port_ne_old i true _).symm
  have final : permutation (collar.port next false) = collar.port next true := by
    change grown.rotation (collar.map.pairing (collar.port next false)) = _
    rw [collar.pairing_port,Bool.not_false]
    exact grown.later next (by omega)
  have step (x : Fin collar.map.dartCount) : permutation.SameCycle x (permutation x) :=
    Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl permutation x)
  have left := step (collar.port last true)
  have between := step leaving
  have right := step (collar.port next false)
  rw [first] at left
  rw [middle] at between
  rw [final] at right
  exact left.trans (between.trans right)

/-- Join the next unused marker tip to the hub through the remaining
face. The one intervening old occurrence determines the same-face witness. -/
def extend (grown : HubPrefix collar last) (next : FaceIndex code plane start)
    (consecutive : next.val = last.val + 1) : HubPrefix collar next := by
  let h := collar.port firstIndex true
  let n := collar.port next true
  let joined := grown.map.joinVertexCorners h n
  have outside := grown.later next (by omega)
  have different : ¬ (grown.map.rotationPermutation grown.planar.1).SameCycle h n := by
    intro same
    have fixed : (grown.map.rotationPermutation grown.planar.1) n = n := outside
    have identical := Permutation.sameCycle_eq_of_fixed same.symm fixed
    have indices := congrArg Fin.val (collar.port_inj identical).1
    change 0 = next.val at indices
    omega
  have nearFace : (grown.map.facePermutation grown.planar.1).SameCycle
      (grown.map.rotation h) (grown.map.rotation n) := by
    change (grown.map.facePermutation grown.planar.1).SameCycle (grown.rotation h) (grown.rotation n)
    rw [grown.first,outside]
    exact grown.nextTip_sameFace consecutive
  have formula (x : Fin collar.map.dartCount) :
      joined.rotation x = Equiv.swap (collar.port last true) n (grown.rotation x) := by
    change Equiv.swap (grown.rotation h) (grown.rotation n) (grown.rotation x) = _
    rw [grown.first,outside]
  refine ⟨joined.rotation,grown.map.joinVertexCorners_isPlanar_of_sameFace grown.planar h n different nearFace,
    ?_,?_,?_,?_⟩
  · rw [formula,grown.first,Equiv.swap_apply_left]
  · intro i positive read
    rw [formula]
    by_cases old : i.val ≤ last.val
    · rw [grown.earlier i positive old]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro same
        have indices := congrArg Fin.val (collar.port_inj same).1
        change i.val - 1 = last.val at indices
        omega
      · intro same
        have indices := congrArg Fin.val (collar.port_inj same).1
        change i.val - 1 = next.val at indices
        omega
    · have new : i = next := Fin.ext (by omega)
      subst i
      rw [outside,Equiv.swap_apply_right]
      exact congrArg (fun j => collar.port j true) (Fin.ext (by change last.val = next.val - 1; omega))
  · intro i outsidePrefix
    rw [formula,grown.later i (by omega)]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro same
      exact Nat.ne_of_gt (by omega) (congrArg Fin.val (collar.port_inj same).1)
    · intro same
      exact Nat.ne_of_gt outsidePrefix (congrArg Fin.val (collar.port_inj same).1)
  · intro x outsideTips
    rw [formula,grown.nonTip x outsideTips]
    exact Equiv.swap_apply_of_ne_of_ne (ne_tip_of_nonTip x outsideTips last) (ne_tip_of_nonTip x outsideTips next)

end HubPrefix

/-- A hub through any occurrence is obtained by planar corner joins. -/
theorem exists_hubPrefix (collar : SelectedFaceCollar code plane start)
    (last : FaceIndex code plane start) : Nonempty (HubPrefix collar last) := by
  generalize numbered : last.val = k
  induction k generalizing last with
  | zero =>
    have first : last = firstIndex := Fin.ext numbered
    subst last
    exact ⟨⟨collar.map.rotation,collar.plane,collar.rotation_tip _,
      fun i hi stop => by change i.val ≤ 0 at stop; omega,
      fun i _ => collar.rotation_tip i,fun _ _ => rfl⟩⟩
  | succ k ih =>
    have inRange : k < (selectedFaceDarts code plane start).length := by
      have := last.isLt
      omega
    obtain ⟨prior⟩ := ih ⟨k,inRange⟩ rfl
    exact ⟨prior.extend last numbered⟩

/-- All marker tips share a planar hub. Its rotation is the reverse
of the input occurrence order, as required for oriented substitution. -/
theorem exists_reverseHub (collar : SelectedFaceCollar code plane start) :
    ∃ rotation : Fin collar.map.dartCount → Fin collar.map.dartCount,
      (collar.withRotation rotation).IsPlanar ∧
      (∀ i : FaceIndex code plane start, rotation (collar.port i true) =
        collar.port ((finRotate (selectedFaceDarts code plane start).length).symm i) true) ∧
      (∀ x, (∀ i : FaceIndex code plane start, x ≠ collar.port i true) → rotation x = collar.map.rotation x) := by
  let length := (selectedFaceDarts code plane start).length
  have positive : 0 < length := MapCode.orbitPortList_nonempty _ _
  let last : FaceIndex code plane start := ⟨length - 1,by omega⟩
  obtain ⟨grown⟩ := collar.exists_hubPrefix last
  refine ⟨grown.rotation,grown.planar,?_,grown.nonTip⟩
  intro i
  by_cases first : i.val = 0
  · have eq : i = firstIndex := Fin.ext first
    rw [eq,grown.first]
    apply congrArg (fun j => collar.port j true)
    apply (finRotate length).injective
    rw [Equiv.apply_symm_apply]
    let _ : NeZero length := ⟨by omega⟩
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add]
    change ((length - 1) + 1 % length) % length = 0
    rw [Nat.add_mod_mod,Nat.sub_add_cancel (by omega),Nat.mod_self]
  · have atMost : i.val ≤ last.val := by
      have inside := i.isLt
      change i.val < length at inside
      change i.val ≤ length - 1
      omega
    rw [grown.earlier i (by omega) atMost]
    apply congrArg (fun j => collar.port j true)
    let _ := i.neZero
    have nonzero : i ≠ 0 := fun eq => first (congrArg Fin.val eq)
    exact Fin.ext (coe_finRotate_symm_of_ne_zero nonzero).symm

end SymPlGH.Record.SelectedFaceCollar
