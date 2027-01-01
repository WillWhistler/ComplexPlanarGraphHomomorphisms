module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesEntries

/-!
# The entries of the state after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

The pass at the black corner `k` changes the fringes of the edges `L k` (emptied) and `R k` (the moved fringes,
renamed, appended) and the white corners `L k` (the old legs of the moved fringes appended) and `L⁻¹ k` (the strip legs
reversed put first). Read at a dart `w` with the dart before it in the face walk, the entry changes at three darts
(`pass_entry`): the entry of `a = R (L k)` loses the old legs at its start, the entry of `b = L (L k)` ends with them,
and the entry of `k` reads the renamed legs and the strip legs after the fringe legs of `R k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The edge of the dart before `w` in the face walk is the edge before `w` at its vertex. -/
theorem right_facePerm_inv (S : PermutationSystem Dt) (w : Dt) : S.right ((facePerm S)⁻¹ w) = S.left⁻¹ w := by
  have h : facePerm S ((facePerm S)⁻¹ w) = w := by simp
  have h' : S.left (S.right ((facePerm S)⁻¹ w)) = w := h
  rw [← h']
  simp

/-- **The entries after the pass at `k`**, at each dart with the dart before it in the face walk. -/
theorem pass_entry (S : PermutationSystem Dt) (dc dc' : Deco Dt) (hr : dc.right = S.right) (hr' : dc'.right = S.right)
    (k : Dt) (yf ys : List ℕ)
    (hfr' : dc'.fringes = Function.update (Function.update dc.fringes (S.right k)
      (dc.fringes (S.right k) ++ m2Renamed (dc.fringes (S.left k)) yf)) (S.left k) [])
    (hseg' : dc'.seg = Function.update (Function.update dc.seg (S.left k)
      (dc.seg (S.left k) ++ (intervalLegs (dc.fringes (S.left k))).map Sum.inl)) (S.left⁻¹ k)
      (ys.reverse.map Sum.inl ++ dc.seg (S.left⁻¹ k)))
    (hrr : ∀ x : Dt, S.right (S.right x) = x) (hne : S.right k ≠ S.left k) (hloop : S.left (S.left k) ≠ S.right (S.left k)) (hbk : S.left (S.left k) ≠ k)
    (hyf : intervalLegs (m2Renamed (dc.fringes (S.left k)) yf) = yf) (w : Dt) :
    dc'.entry w ((facePerm S)⁻¹ w) =
      if w = S.right (S.left k) then
        (dc.entry w ((facePerm S)⁻¹ w)).drop (intervalLegs (dc.fringes (S.left k))).length
      else if w = S.left (S.left k) then
        dc.entry w ((facePerm S)⁻¹ w) ++ (intervalLegs (dc.fringes (S.left k))).map Sum.inl
      else if w = k then
        (dc.fringeLegs (S.right k)).map Sum.inl ++ (yf ++ ys.reverse).map Sum.inl ++ dc.seg (S.left⁻¹ k)
      else dc.entry w ((facePerm S)⁻¹ w) := by
  have hφ := right_facePerm_inv S w
  have hLL : S.left k ≠ S.left⁻¹ k := fun h => hbk (by rw [h]; simp)
  unfold Deco.entry Deco.fringeLegs
  rw [hr, hr', hφ, hfr', hseg']
  by_cases ha : w = S.right (S.left k)
  · subst ha
    rw [if_pos rfl, hrr, Function.update_self]
    have h₁ : S.left⁻¹ (S.right (S.left k)) ≠ S.left⁻¹ k := fun h =>
      hne ((congrArg S.right (S.left⁻¹.injective h)).symm.trans (hrr _))
    have h₂ : S.left⁻¹ (S.right (S.left k)) ≠ S.left k := fun h => hloop (by
      have := congrArg S.left h
      simp at this
      exact this.symm)
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
    simp [intervalLegs]
  · rw [if_neg ha]
    have hra : S.right w ≠ S.left k := fun h => ha (by rw [← h, hrr])
    by_cases hb : w = S.left (S.left k)
    · subst hb
      rw [if_pos rfl]
      have hrk : S.right (S.left (S.left k)) ≠ S.right k := fun h => hbk (S.right.injective h)
      rw [Function.update_of_ne hra, Function.update_of_ne hrk]
      have h₁ : S.left⁻¹ (S.left (S.left k)) = S.left k := by simp
      rw [h₁, Function.update_of_ne hLL, Function.update_self]
      simp [intervalLegs, List.append_assoc]
    · rw [if_neg hb]
      have hlb : S.left⁻¹ w ≠ S.left k := fun h => hb (by rw [← h]; simp)
      by_cases hk : w = k
      · subst hk
        rw [if_pos rfl, Function.update_of_ne hra, Function.update_self, Function.update_self]
        simp only [List.flatMap_append, List.map_append, List.append_assoc]
        rw [show (m2Renamed (dc.fringes (S.left w)) yf).flatMap (fun f => f.2.legs) = yf from hyf]
      · rw [if_neg hk]
        have hrk : S.right w ≠ S.right k := fun h => hk (S.right.injective h)
        have hlk : S.left⁻¹ w ≠ S.left⁻¹ k := fun h => hk (S.left⁻¹.injective h)
        rw [Function.update_of_ne hra, Function.update_of_ne hrk, Function.update_of_ne hlk,
          Function.update_of_ne hlb]

/-- The renamed fringes carry the new names `yf`. -/
theorem intervalLegs_m2Renamed (fs : List (Bool × CTree)) (yf : List ℕ) (hnd : (intervalLegs fs).Nodup)
    (hlen : (intervalLegs fs).length = yf.length) : intervalLegs (m2Renamed fs yf) = yf := by
  have h : intervalLegs (m2Renamed fs yf) = (intervalLegs fs).map (renameTo (intervalLegs fs) yf) := by
    unfold m2Renamed intervalLegs
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun f _ => CTree.legs_mapLegs _ f.2
  rw [h, map_renameTo _ _ hnd hlen]

end SymPlGH.Paper.Section14Record
