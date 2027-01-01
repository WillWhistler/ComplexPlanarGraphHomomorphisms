module

public import SymPlGH.Problem.BoundHostFaceInvariant
public import SymPlGH.Source.Permutation.PermutationMarkedWordFilter

/-!
# Filter a face tour through its numbered first return

The retained points follow the same based cyclic order. A
first-return condition on the orbit being read suffices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv.Perm Set

private theorem firstEndpoints_agree {A : Type*} (p : Equiv.Perm A) (marks : Set A) (x a b : A)
    (ha : a ∈ marks) (hb : b ∈ marks)
    (one : FirstReturnSegment p marks x a) (two : FirstReturnSegment p marks x b) : a = b := by
  obtain ⟨m,pm,atM,skipM⟩ := one
  obtain ⟨n,pn,atN,skipN⟩ := two
  rcases lt_trichotomy m n with shorter | equal | longer
  · exact (skipN m pm shorter (atM.symm ▸ ha)).elim
  · exact atM.symm.trans ((congrArg (fun k : ℕ => (p ^ k) x) equal).trans atN)
  · exact (skipM n pn longer (atN.symm ▸ hb)).elim

/-- The orbit port list of `x` begins with `x`. -/
theorem orbitPortList_cons_head {n : ℕ} (turn : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitPortList turn x = x :: (orbitPortList turn x).drop 1 := by
  have first := orbitPortList_head turn x
  cases shape : orbitPortList turn x with
  | nil => exact (List.ne_nil_of_length_pos (orbitPortList_nonempty turn x) shape).elim
  | cons d rest =>
    simp only [shape,List.head_cons] at first
    exact congrArg (fun a => a :: rest) first

/-- Reading a numbered first-return orbit in the old names is
exactly filtering the based old orbit. Only returns whose
start belongs to the old selected face are required. -/
theorem orbitPortList_map_firstReturn {m n : ℕ} (old : Equiv.Perm (Fin m)) (next : Equiv.Perm (Fin n))
    (keep : Fin n ↪ Fin m) (d : Fin n) (retains : Fin m → Bool)
    (marked : ∀ x, retains x = true ↔ x ∈ Set.range keep)
    (read : ∀ j, old.SameCycle (keep d) (keep j) →
      FirstReturnSegment old (Set.range keep) (keep j) (keep (next j))) :
    (orbitPortList next d).map keep = (orbitPortList old (keep d)).filter retains := by
  let orbit := orbitPortList old (keep d)
  let row := orbit.filter retains
  have oldDistinct : orbit.Nodup := orbitPortList_nodup old (keep d)
  have oneStep : FirstReturnOnMarked old {x | x ∈ orbit} orbit.formPerm := by
    intro j member
    refine ⟨1,Nat.one_pos,?_,fun k positive smaller => (by omega : False).elim⟩
    change j ∈ orbit at member
    rw [pow_one,List.formPerm_apply_mem_eq_next oldDistinct j member]
    exact (orbitPortList_next_eq_rotation old (keep d) j member).symm
  have onRetained := FirstReturnOnMarked.filter_formPerm old retains orbit oldDistinct oneStep
  have propagated (j : Fin n) (here : old.SameCycle (keep d) (keep j)) :
      old.SameCycle (keep d) (keep (next j)) := by
    obtain ⟨length,_,endAt,_⟩ := read j here
    have same : old.SameCycle (keep j) ((old^length) (keep j)) :=
      sameCycle_pow_right.mpr (SameCycle.refl _ _)
    rw [endAt] at same
    exact here.trans same
  have follows (k : ℕ) : old.SameCycle (keep d) (keep ((next^k) d)) := by
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact propagated _ ih
  have orbitOf (j : Fin n) (here : j ∈ orbitPortList next d) :
      old.SameCycle (keep d) (keep j) := by
    obtain ⟨k,named⟩ := ((mem_orbitPortList_iff_sameCycle next d j).mp here).exists_nat_pow_eq
    exact named ▸ follows k
  have inRow (j : Fin n) (same : old.SameCycle (keep d) (keep j)) : keep j ∈ row :=
    List.mem_filter.mpr ⟨(mem_orbitPortList_iff_sameCycle old (keep d) (keep j)).mpr same,
      (marked (keep j)).mpr (mem_range_self j)⟩
  have distinct : row.Nodup := oldDistinct.filter retains
  have step (j : Fin n) (seen : j ∈ orbitPortList next d) : keep (next j) = row.formPerm (keep j) := by
    have before := orbitOf j seen
    have start := inRow j before
    have endAt := inRow (next j) (propagated j before)
    have printed := List.next_mem row (keep j) start
    rw [← List.formPerm_apply_mem_eq_next distinct (keep j) start] at printed
    obtain ⟨length,positive,finish,skip⟩ := read j before
    have localRead : FirstReturnSegment old {x | x ∈ row} (keep j) (keep (next j)) :=
      ⟨length,positive,finish,fun k pos short found =>
        skip k pos short ((marked _).mp (List.mem_filter.mp found).2)⟩
    exact firstEndpoints_agree old {x | x ∈ row} (keep j) _ _ endAt printed localRead (onRetained _ start)
  have based := orbitPortList_map_of_successor row.formPerm next keep d step
  have starts : orbit = keep d :: orbit.drop 1 := orbitPortList_cons_head old (keep d)
  have retainedFirst : retains (keep d) = true := (marked _).mpr (mem_range_self d)
  have rowStarts : row = keep d :: ((orbit.drop 1).filter retains) := by
    unfold row
    conv_lhs => rw [starts,List.filter_cons,retainedFirst,ite_eq_left rfl]
  have positive : 0 < row.length := by rw [rowStarts]; simp
  have cyclic (i : Fin row.length) : row.formPerm (row.get i) = row.get ((finRotate row.length) i) := by
    rw [List.get_eq_getElem,List.get_eq_getElem,
      List.formPerm_apply_getElem row distinct i.val i.isLt]
    apply congrArg row.get
    apply Fin.ext
    simpa only [pow_one] using (finRotate_pow_value i 1).symm
  have first : row.get ⟨0,positive⟩ = keep d := by
    have atHead : row.head? = some (keep d) := by rw [rowStarts]; rfl
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive] at atHead
    exact Option.some.inj atHead
  have listed := orbitPortList_eq_of_cyclicRow row.formPerm row positive distinct cyclic
  rw [first] at listed
  exact based.trans listed

end SymPlGH.Record
