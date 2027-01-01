module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotStep
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# The runs of the expansion of a rotated content

The expansion of the rotation of a content `x` by the string `Y` of the first ports of its target, the rest `C`
(the expansion of `.rotate`, `PlusCatalogue.rotE`), is the cup of `Y^∨`, the content between identities on `Y^∨` and
on `Y`, then the cap of `Y` beside the identities on `C Y`. Its letters go back to letters of `x`
(`PlusCatalogue.rotBack`): a letter of `x` to itself, every other letter to the letter of the target of `x` on its
run. Joined letters go to letters on one run of `x` (`rotBack_join`), every letter lies on the run of the letter of
`x` that it goes to (`rotBack_linked`), and the letter at the position `j` of the target goes to the letter at the
position `j + |Y|` (modulo the length) of the target of `x` (`rotBack_tgt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The expansion of a content rotated by the ports `Y`**, the rest of its target `C`. -/
def PlusCatalogue.rotE (x : CExpr P.R.signature) (Y C : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (Cat.cupPorts ws (dualPorts Y)) (.comp (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
    (.tensor (Cat.capPorts ws Y) (Cat.idPorts ws (C ++ Y))))

variable (x : CExpr P.R.signature) (Y C : List (ℕ × Bool))

/-- The first leaf of the content inside its rotation. -/
def PlusCatalogue.rotD : ℕ := leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y))

/-- The first leaf of the identities on `Y` after the content. -/
def PlusCatalogue.rotE2 : ℕ := Cat.rotD ws Y + leafCount x

/-- The first leaf of the cap. -/
def PlusCatalogue.rotEL : ℕ := Cat.rotE2 ws x Y + leafCount (Cat.idPorts ws Y)

/-- The first leaf of the identities on `C Y`. -/
def PlusCatalogue.rotE3 : ℕ := Cat.rotEL ws x Y + leafCount (Cat.capPorts ws Y)

/-- **The position in the target of the content of the run of a letter of the rotation** outside the content. -/
def PlusCatalogue.rotPos (u : ℕ × ℕ) : ℕ :=
  if u.1 < leafCount (Cat.cupPorts ws (dualPorts Y)) then
    Cat.pLen ws Y - 1 - Cat.cupCls ws (dualPorts Y) 0 u
  else if u.1 < Cat.rotD ws Y then
    Cat.pLen ws Y - 1 - (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y))
      (leafCount (Cat.cupPorts ws (dualPorts Y)))).idxOf u
  else if u.1 < Cat.rotEL ws x Y then
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y)).idxOf u
  else if u.1 < Cat.rotE3 ws x Y then
    Cat.pLen ws Y - 1 - Cat.capCls ws Y (Cat.rotEL ws x Y) u
  else ((tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y)).idxOf u + Cat.pLen ws Y) %
    (Cat.pLen ws Y + Cat.pLen ws C)

/-- **The letter of the content that a letter of its rotation goes back to.** -/
def PlusCatalogue.rotBack (u : ℕ × ℕ) : ℕ × ℕ :=
  if Cat.rotD ws Y ≤ u.1 ∧ u.1 < Cat.rotE2 ws x Y then (u.1 - Cat.rotD ws Y, u.2)
  else (tgtL (Cat.plusProgram ws) x 0).getD (Cat.rotPos ws x Y C u) (0, 0)

theorem tgtL_offset (c : CExpr P.R.signature) (o : ℕ) :
    tgtL (Cat.plusProgram ws) c o = (tgtL (Cat.plusProgram ws) c 0).map (shiftL o) := by
  simp only [tgtL, runTgt_offset _ c o, List.map_map]
  rfl

theorem tgtL_rotE (o : ℕ) : tgtL (Cat.plusProgram ws) (Cat.rotE ws x Y C) o =
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (o + Cat.rotE3 ws x Y) := by
  simp only [PlusCatalogue.rotE, tgtL, runTgt, runTgt_capPorts, List.nil_append, leafCount, PlusCatalogue.rotE3,
    PlusCatalogue.rotEL, PlusCatalogue.rotE2, PlusCatalogue.rotD]
  congr 2
  omega

theorem pLen_append (A B : List (ℕ × Bool)) : Cat.pLen ws (A ++ B) = Cat.pLen ws A + Cat.pLen ws B := by
  simp [PlusCatalogue.pLen]

section Pos

variable {x Y C}

theorem rotD_le_E2 : Cat.rotD ws Y ≤ Cat.rotE2 ws x Y := by simp [PlusCatalogue.rotE2]

theorem rotE2_le_EL : Cat.rotE2 ws x Y ≤ Cat.rotEL ws x Y := by simp [PlusCatalogue.rotEL]

theorem rotEL_lt_E3 : Cat.rotEL ws x Y < Cat.rotE3 ws x Y := by
  have := one_le_leafCount (S := P.R.signature) (Cat.capPorts ws Y)
  simp only [PlusCatalogue.rotE3]; omega

theorem lcu_le_rotD : leafCount (Cat.cupPorts ws (dualPorts Y)) ≤ Cat.rotD ws Y := by simp [PlusCatalogue.rotD]

theorem rotBack_out {u : ℕ × ℕ} (h : ¬ (Cat.rotD ws Y ≤ u.1 ∧ u.1 < Cat.rotE2 ws x Y)) :
    Cat.rotBack ws x Y C u = (tgtL (Cat.plusProgram ws) x 0).getD (Cat.rotPos ws x Y C u) (0, 0) := by
  unfold PlusCatalogue.rotBack; rw [ite_f h]

theorem rotBack_in {u : ℕ × ℕ} (h1 : Cat.rotD ws Y ≤ u.1) (h2 : u.1 < Cat.rotE2 ws x Y) :
    Cat.rotBack ws x Y C u = (u.1 - Cat.rotD ws Y, u.2) := by
  unfold PlusCatalogue.rotBack; rw [ite_t ⟨h1, h2⟩]

theorem rotBack_shift {w : ℕ × ℕ} (hw : w.1 < leafCount x) :
    Cat.rotBack ws x Y C (shiftL (Cat.rotD ws Y) w) = w := by
  rw [rotBack_in Cat ws (by simp [shiftL]) (by simp only [shiftL, PlusCatalogue.rotE2]; omega)]
  simp [shiftL]

theorem rotPos_cu {u : ℕ × ℕ} (h : u.1 < leafCount (Cat.cupPorts ws (dualPorts Y))) :
    Cat.rotPos ws x Y C u = Cat.pLen ws Y - 1 - Cat.cupCls ws (dualPorts Y) 0 u := by
  unfold PlusCatalogue.rotPos; rw [ite_t h]

theorem rotPos_i1 {u : ℕ × ℕ} (h1 : leafCount (Cat.cupPorts ws (dualPorts Y)) ≤ u.1) (h2 : u.1 < Cat.rotD ws Y) :
    Cat.rotPos ws x Y C u = Cat.pLen ws Y - 1 - (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y))
      (leafCount (Cat.cupPorts ws (dualPorts Y)))).idxOf u := by
  unfold PlusCatalogue.rotPos; rw [ite_f (by omega), ite_t h2]

theorem rotPos_i2 {u : ℕ × ℕ} (h1 : Cat.rotE2 ws x Y ≤ u.1) (h2 : u.1 < Cat.rotEL ws x Y) :
    Cat.rotPos ws x Y C u = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y)).idxOf u := by
  have := lcu_le_rotD Cat ws (Y := Y)
  have := rotD_le_E2 Cat ws (x := x) (Y := Y)
  unfold PlusCatalogue.rotPos; rw [ite_f (by omega), ite_f (by omega), ite_t h2]

theorem rotPos_ca {u : ℕ × ℕ} (h1 : Cat.rotEL ws x Y ≤ u.1) (h2 : u.1 < Cat.rotE3 ws x Y) :
    Cat.rotPos ws x Y C u = Cat.pLen ws Y - 1 - Cat.capCls ws Y (Cat.rotEL ws x Y) u := by
  have := lcu_le_rotD Cat ws (Y := Y)
  have := rotD_le_E2 Cat ws (x := x) (Y := Y)
  have := rotE2_le_EL Cat ws (x := x) (Y := Y)
  unfold PlusCatalogue.rotPos; rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t h2]

theorem rotPos_i3 {u : ℕ × ℕ} (h1 : Cat.rotE3 ws x Y ≤ u.1) :
    Cat.rotPos ws x Y C u = ((tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y)).idxOf u +
      Cat.pLen ws Y) % (Cat.pLen ws Y + Cat.pLen ws C) := by
  have := lcu_le_rotD Cat ws (Y := Y)
  have := rotD_le_E2 Cat ws (x := x) (Y := Y)
  have := rotE2_le_EL Cat ws (x := x) (Y := Y)
  have := rotEL_lt_E3 Cat ws (x := x) (Y := Y)
  unfold PlusCatalogue.rotPos; rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega)]

/-- **The letter at a position of the target of the rotation goes back to the letter of the target of the content
at that position moved on by the letters of `Y`.** -/
theorem rotBack_tgt (j : ℕ) (u : ℕ × ℕ) (h : (tgtL (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0)[j]? = some u) :
    Cat.rotBack ws x Y C u = (tgtL (Cat.plusProgram ws) x 0).getD ((j + Cat.pLen ws Y) %
      (Cat.pLen ws Y + Cat.pLen ws C)) (0, 0) := by
  rw [tgtL_rotE, Nat.zero_add] at h
  have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? h)
  have := rotE2_le_EL Cat ws (x := x) (Y := Y)
  have := rotEL_lt_E3 Cat ws (x := x) (Y := Y)
  rw [rotBack_out Cat ws (by omega), rotPos_i3 Cat ws hr.1,
    idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup h]

end Pos

theorem srcLs_tensor (f g : CExpr P.R.signature) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (.tensor f g) o =
      srcLs (Cat.plusProgram ws) f o ++ srcLs (Cat.plusProgram ws) g (o + leafCount f) := by
  simp [srcLs, runSrc]

theorem tgtL_lt (c : CExpr P.R.signature) {o : ℕ} {w : ℕ × ℕ} (hw : w ∈ tgtL (Cat.plusProgram ws) c o) :
    o ≤ w.1 ∧ w.1 < o + leafCount c := by
  simp only [tgtL, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  exact letterAt_range (runTgt_letter _ _ y hy)

theorem srcLs_lt (c : CExpr P.R.signature) {o : ℕ} {w : ℕ × ℕ} (hw : w ∈ srcLs (Cat.plusProgram ws) c o) :
    o ≤ w.1 ∧ w.1 < o + leafCount c := by
  simp only [srcLs, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  exact letterAt_range (runSrc_letter _ _ y hy)

theorem getElem?_map_shiftL {l : List (ℕ × ℕ)} {o k : ℕ} {u : ℕ × ℕ} (h : (l.map (shiftL o))[k]? = some u) :
    ∃ w, l[k]? = some w ∧ u = shiftL o w := by
  rw [List.getElem?_map] at h
  cases h' : l[k]? with
  | none => rw [h'] at h; cases h
  | some w => rw [h'] at h; exact ⟨w, rfl, (Option.some.inj h).symm⟩

section Join

variable {x Y C}

/-- **Joined letters of the rotation go back to letters on one run of the content.** -/
theorem rotBack_join (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) (u v : ℕ × ℕ)
    (h : JoinsAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u v) :
    LinkedAt (Cat.plusProgram ws) x 0 (Cat.rotBack ws x Y C u) (Cat.rotBack ws x Y C v) := by
  obtain ⟨φ, h⟩ := h
  set L := Cat.pLen ws Y with hL
  set m := Cat.pLen ws Y + Cat.pLen ws C with hmm
  have hd : Cat.rotD ws Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) := rfl
  have he2 : Cat.rotE2 ws x Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) + leafCount x := rfl
  have heL : Cat.rotEL ws x Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) + leafCount x + leafCount (Cat.idPorts ws Y) := rfl
  have he3 : Cat.rotE3 ws x Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) + leafCount x + leafCount (Cat.idPorts ws Y) + leafCount (Cat.capPorts ws Y) := rfl
  have hl1 := one_le_leafCount (S := P.R.signature) (Cat.idPorts ws (dualPorts Y))
  have hl2 := one_le_leafCount (S := P.R.signature) (Cat.idPorts ws Y)
  have hlx := one_le_leafCount (S := P.R.signature) x
  have hlca := one_le_leafCount (S := P.R.signature) (Cat.capPorts ws Y)
  have lI1 : ∀ o, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y)) o).length = L := fun o => by
    rw [length_tgtL_idPorts', pLen_dualPorts]
  have lI2 : ∀ o, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) o).length = L := fun o => length_tgtL_idPorts' Cat ws _ _
  have lI3 : ∀ o, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) o).length = Cat.pLen ws C + L := fun o => by
    rw [length_tgtL_idPorts', pLen_append]
  have lCU : (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts Y)) 0).length = 2 * L := by
    rw [length_tgtL_cupPorts, pLen_dualPorts]
  have lCA : ∀ o, (srcLs (Cat.plusProgram ws) (Cat.capPorts ws Y) o).length = 2 * L := fun o => length_srcLs_capPorts Cat ws _ _
  have lX : ∀ o, (tgtL (Cat.plusProgram ws) x o).length = m := fun o => by
    rw [tgtL_offset, List.length_map, hm]
  have same : ∀ a b : ℕ × ℕ, ¬ (Cat.rotD ws Y ≤ a.1 ∧ a.1 < Cat.rotE2 ws x Y) →
      ¬ (Cat.rotD ws Y ≤ b.1 ∧ b.1 < Cat.rotE2 ws x Y) → Cat.rotPos ws x Y C a = Cat.rotPos ws x Y C b →
      LinkedAt (Cat.plusProgram ws) x 0 (Cat.rotBack ws x Y C a) (Cat.rotBack ws x Y C b) := by
    intro a b ha hb hab
    rw [rotBack_out Cat ws ha, rotBack_out Cat ws hb, hab]
    exact Relation.EqvGen.refl _
  simp only [PlusCatalogue.rotE, RunJoins, leafCount, Nat.zero_add] at h
  have eL : leafCount (Cat.cupPorts ws (dualPorts Y)) + (leafCount (Cat.idPorts ws (dualPorts Y)) + (leafCount x + leafCount (Cat.idPorts ws Y))) = Cat.rotEL ws x Y := by
    rw [heL]; omega
  rw [eL] at h
  have e3 : Cat.rotEL ws x Y + leafCount (Cat.capPorts ws Y) = Cat.rotE3 ws x Y := rfl
  rw [e3] at h
  rcases h with h | ((h | h | h) | (h | h) | ⟨k, a, b, hu, hv, -⟩) | ⟨k, a, b, hu, hv, -⟩
  · -- inside the cup
    have hr := joinsAt_range _ _ ⟨φ, h⟩
    refine same u v (by omega) (by omega) ?_
    rw [rotPos_cu Cat ws (u := u) (by omega), rotPos_cu Cat ws (u := v) (by omega), cupCls_join Cat ws _ 0 u v ⟨φ, h⟩]
  · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
  · -- inside the content
    rw [← hd] at h
    have hg := runJoins_ge _ x _ u v φ h
    have hr := joinsAt_range _ _ ⟨φ, h⟩
    rw [← shiftL_sub hg.1, ← shiftL_sub hg.2, runJoins_offset] at h
    rw [← shiftL_sub hg.1, ← shiftL_sub hg.2, rotBack_shift Cat ws (w := (u.1 - Cat.rotD ws Y, u.2)) (by dsimp only; omega),
      rotBack_shift Cat ws (w := (v.1 - Cat.rotD ws Y, v.2)) (by dsimp only; omega)]
    exact Relation.EqvGen.rel _ _ ⟨φ, h⟩
  · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
  · -- inside the cap
    have hr := joinsAt_range _ _ ⟨φ, h⟩
    have := rotE2_le_EL Cat ws (x := x) (Y := Y)
    refine same u v (by omega) (by omega) ?_
    rw [rotPos_ca Cat ws (u := u) (by omega) (by rw [← e3]; omega),
      rotPos_ca Cat ws (u := v) (by omega) (by rw [← e3]; omega),
      capCls_join Cat ws _ _ u v ⟨φ, h⟩]
  · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
  · -- between the content with its identities and the cap with its identities
    have hu' := runTgt_getElem?_fst Cat ws hu
    have hv' := runSrc_getElem?_fst Cat ws hv
    rw [tgtL_tensor, tgtL_tensor] at hu'
    rw [srcLs_tensor, srcLs_idPorts, e3] at hv'
    have := lcu_le_rotD Cat ws (Y := Y)
    have := rotD_le_E2 Cat ws (x := x) (Y := Y)
    have := rotE2_le_EL Cat ws (x := x) (Y := Y)
    have := rotEL_lt_E3 Cat ws (x := x) (Y := Y)
    have hk := (List.getElem?_eq_some_iff.mp hu').1
    simp only [List.length_append, lI1, lI2, lX] at hk
    by_cases hk1 : k < L
    · rw [List.getElem?_append_left (by rw [lI1]; exact hk1)] at hu'
      rw [List.getElem?_append_left (by rw [lCA]; omega)] at hv'
      have hru := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu')
      have hrv := srcLs_lt Cat ws _ (List.mem_of_getElem? hv')
      refine same u v (by omega) (by omega) ?_
      rw [rotPos_i1 Cat ws (u := u) hru.1 (by rw [hd]; exact hru.2),
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hu',
        rotPos_ca Cat ws (u := v) hrv.1 (by rw [← e3]; exact hrv.2), capCls_src Cat ws _ _ k v hv']
      omega
    rw [List.getElem?_append_right (by rw [lI1]; omega), lI1] at hu'
    by_cases hk2 : k - L < m
    · rw [List.getElem?_append_left (by rw [lX]; exact hk2), ← hd, tgtL_offset] at hu'
      obtain ⟨w, hw, rfl⟩ := getElem?_map_shiftL hu'
      have hwr := tgtL_lt Cat ws x (List.mem_of_getElem? hw)
      rw [rotBack_shift Cat ws (w := w) (by omega)]
      have hpos : Cat.rotPos ws x Y C v = k - L := by
        by_cases hk3 : k < 2 * L
        · rw [List.getElem?_append_left (by rw [lCA]; omega)] at hv'
          have hrv := srcLs_lt Cat ws _ (List.mem_of_getElem? hv')
          rw [rotPos_ca Cat ws (u := v) hrv.1 (by rw [← e3]; exact hrv.2), capCls_src Cat ws _ _ k v hv']
          omega
        · rw [List.getElem?_append_right (by rw [lCA]; omega), lCA] at hv'
          have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv')
          rw [rotPos_i3 Cat ws (u := v) hrv.1, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hv']
          rw [show k - 2 * L + Cat.pLen ws Y = k - L by omega]
          exact Nat.mod_eq_of_lt (by omega)
      have hvr : ¬ (Cat.rotD ws Y ≤ v.1 ∧ v.1 < Cat.rotE2 ws x Y) := by
        have hrv : Cat.rotEL ws x Y ≤ v.1 := by
          rcases List.mem_append.mp (List.mem_of_getElem? hv') with h | h
          · exact (srcLs_lt Cat ws _ h).1
          · have := (tgtL_idPorts_range Cat ws _ _ h).1; omega
        omega
      rw [rotBack_out Cat ws hvr, hpos, List.getD_eq_getElem?_getD, hw]
      exact Relation.EqvGen.refl _
    · rw [List.getElem?_append_right (by rw [lX]; omega), lX] at hu'
      rw [List.getElem?_append_right (by rw [lCA]; omega), lCA] at hv'
      rw [← he2] at hu'
      have hru := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu')
      have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv')
      refine same u v (by omega) (by omega) ?_
      rw [rotPos_i2 Cat ws (u := u) hru.1 (by rw [heL, ← he2]; exact hru.2),
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hu',
        rotPos_i3 Cat ws (u := v) hrv.1, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hv']
      rw [show k - 2 * L + Cat.pLen ws Y = (k - L - m) + m by omega, Nat.add_mod_right]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  · -- between the cup and the content with its identities
    have hu' := runTgt_getElem?_fst Cat ws hu
    have hv' := runSrc_getElem?_fst Cat ws hv
    change (srcLs (Cat.plusProgram ws) (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
      (leafCount (Cat.cupPorts ws (dualPorts Y))))[k]? = some v at hv'
    have hxs : srcLs (Cat.plusProgram ws) x (leafCount (Cat.cupPorts ws (dualPorts Y)) +
        leafCount (Cat.idPorts ws (dualPorts Y))) = [] := by
      rw [srcLs, runSrc_offset _ x, hsrc]; rfl
    rw [srcLs_tensor, srcLs_tensor, hxs, List.nil_append, srcLs_idPorts, srcLs_idPorts] at hv'
    have := lcu_le_rotD Cat ws (Y := Y)
    have := rotD_le_E2 Cat ws (x := x) (Y := Y)
    have := rotE2_le_EL Cat ws (x := x) (Y := Y)
    have hk := (List.getElem?_eq_some_iff.mp hu').1
    rw [lCU] at hk
    have hru := tgtL_cupPorts_range Cat ws _ _ (List.mem_of_getElem? hu')
    have hcu := cupCls_tgt Cat ws _ _ k u hu'
    rw [pLen_dualPorts] at hcu
    by_cases hk1 : k < L
    · rw [List.getElem?_append_left (by rw [lI1]; exact hk1)] at hv'
      have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv')
      refine same u v (by omega) (by omega) ?_
      rw [rotPos_cu Cat ws (u := u) (by omega), hcu,
        rotPos_i1 Cat ws (u := v) hrv.1 (by rw [hd]; exact hrv.2),
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hv']
      omega
    · rw [List.getElem?_append_right (by rw [lI1]; omega), lI1, ← he2] at hv'
      have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv')
      refine same u v (by omega) (by omega) ?_
      rw [rotPos_cu Cat ws (u := u) (by omega), hcu,
        rotPos_i2 Cat ws (u := v) hrv.1 (by rw [heL, ← he2]; exact hrv.2),
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hv']
      omega

end Join

theorem cupCls_linked (ps : List (ℕ × Bool)) (o : ℕ) {u v : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws ps) o u v) : Cat.cupCls ws ps o u = Cat.cupCls ws ps o v := by
  induction h with
  | rel a b hab => exact cupCls_join Cat ws ps o a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem capCls_linked (ps : List (ℕ × Bool)) (o : ℕ) {u v : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws ps) o u v) : Cat.capCls ws ps o u = Cat.capCls ws ps o v := by
  induction h with
  | rel a b hab => exact capCls_join Cat ws ps o a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Linked

variable {x Y C}

/-- **Every letter of the rotation lies on the run of the letter of the content that it goes back to.** -/
theorem rotBack_linked (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) (u : ℕ × ℕ)
    (hu : LetterAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u) :
    LinkedAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u (shiftL (Cat.rotD ws Y) (Cat.rotBack ws x Y C u)) := by
  set L := Cat.pLen ws Y with hL
  set m := Cat.pLen ws Y + Cat.pLen ws C with hmm
  set R := Cat.rotE ws x Y C with hR
  have hd : Cat.rotD ws Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) := rfl
  have he2 : Cat.rotE2 ws x Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) +
    leafCount x := rfl
  have heL : Cat.rotEL ws x Y = leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) +
    leafCount x + leafCount (Cat.idPorts ws Y) := rfl
  have he3 : Cat.rotE3 ws x Y = Cat.rotEL ws x Y + leafCount (Cat.capPorts ws Y) := rfl
  have eL : leafCount (Cat.cupPorts ws (dualPorts Y)) + (leafCount (Cat.idPorts ws (dualPorts Y)) +
      (leafCount x + leafCount (Cat.idPorts ws Y))) = Cat.rotEL ws x Y := by rw [heL]; omega
  have lI1 : ∀ o, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y)) o).length = L := fun o => by
    rw [length_tgtL_idPorts', pLen_dualPorts]
  have lI2 : ∀ o, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) o).length = L := fun o => length_tgtL_idPorts' Cat ws _ _
  have lI3 : ∀ o, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) o).length = Cat.pLen ws C + L := fun o => by
    rw [length_tgtL_idPorts', pLen_append]
  have lCU : (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts Y)) 0).length = 2 * L := by
    rw [length_tgtL_cupPorts, pLen_dualPorts]
  have lCA : ∀ o, (srcLs (Cat.plusProgram ws) (Cat.capPorts ws Y) o).length = 2 * L := fun o =>
    length_srcLs_capPorts Cat ws _ _
  have lX : ∀ o, (tgtL (Cat.plusProgram ws) x o).length = m := fun o => by
    rw [tgtL_offset, List.length_map, hm]
  -- the lists at the two joints
  set M := CExpr.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)) with hM
  set Lst := CExpr.tensor (Cat.capPorts ws Y) (Cat.idPorts ws (C ++ Y)) with hLst
  have hRe : R = .comp (Cat.cupPorts ws (dualPorts Y)) (.comp M Lst) := rfl
  have hlM : leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount M = Cat.rotEL ws x Y := by
    simp only [hM, leafCount]; exact eL
  have tM : tgtL (Cat.plusProgram ws) M (leafCount (Cat.cupPorts ws (dualPorts Y))) =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y)) (leafCount (Cat.cupPorts ws (dualPorts Y))) ++
        (tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y) ++ tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y)) := by
    rw [hM, tgtL_tensor, tgtL_tensor]; rfl
  have sM : srcLs (Cat.plusProgram ws) M (leafCount (Cat.cupPorts ws (dualPorts Y))) =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y)) (leafCount (Cat.cupPorts ws (dualPorts Y))) ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y) := by
    have hxs : srcLs (Cat.plusProgram ws) x (Cat.rotD ws Y) = [] := by
      rw [srcLs, runSrc_offset _ x, hsrc]; rfl
    rw [hM, srcLs_tensor, srcLs_tensor, srcLs_idPorts, srcLs_idPorts]
    rw [show leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) = Cat.rotD ws Y from rfl,
      hxs, List.nil_append]; rfl
  have sL : srcLs (Cat.plusProgram ws) Lst (Cat.rotEL ws x Y) =
      srcLs (Cat.plusProgram ws) (Cat.capPorts ws Y) (Cat.rotEL ws x Y) ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y) := by
    rw [hLst, srcLs_tensor, srcLs_idPorts]; rfl
  -- the two joints
  have jIn : ∀ (k : ℕ) (a b : ℕ × ℕ), (tgtL (Cat.plusProgram ws) M (leafCount (Cat.cupPorts ws (dualPorts Y))))[k]? = some a →
      (srcLs (Cat.plusProgram ws) Lst (Cat.rotEL ws x Y))[k]? = some b → LinkedAt (Cat.plusProgram ws) R 0 a b := by
    intro k a b ha hb
    have := linkedAt_zipL' Cat ws (f := M) (g := Lst) (o := leafCount (Cat.cupPorts ws (dualPorts Y))) ha
      (by rw [hlM]; exact hb)
    rw [hRe]
    exact LinkedAt.comp_right (by rw [Nat.zero_add]; exact this)
  have jOut : ∀ (k : ℕ) (a b : ℕ × ℕ), (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts Y)) 0)[k]? = some a →
      (srcLs (Cat.plusProgram ws) M (leafCount (Cat.cupPorts ws (dualPorts Y))))[k]? = some b →
      LinkedAt (Cat.plusProgram ws) R 0 a b := by
    intro k a b ha hb
    rw [hRe]
    exact linkedAt_zipL' Cat ws (f := Cat.cupPorts ws (dualPorts Y)) (g := .comp M Lst) (o := 0) ha
      (by rw [Nat.zero_add]; exact hb)
  have liftCU : ∀ a b, LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts Y)) 0 a b →
      LinkedAt (Cat.plusProgram ws) R 0 a b := fun a b h => by rw [hRe]; exact LinkedAt.comp_left h
  have liftCA : ∀ a b, LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws Y) (Cat.rotEL ws x Y) a b →
      LinkedAt (Cat.plusProgram ws) R 0 a b := fun a b h => by
    rw [hRe]
    refine LinkedAt.comp_right (LinkedAt.comp_right (LinkedAt.tensor_left ?_))
    rw [Nat.zero_add, hlM]; exact h
  -- the anchors: the letters of the target of the content
  set anc : ℕ → ℕ × ℕ := fun i => shiftL (Cat.rotD ws Y) ((tgtL (Cat.plusProgram ws) x 0).getD i (0, 0)) with hanc
  have hlcu := lcu_le_rotD Cat ws (Y := Y)
  have h12 := rotD_le_E2 Cat ws (x := x) (Y := Y)
  have h2L := rotE2_le_EL Cat ws (x := x) (Y := Y)
  have hL3 := rotEL_lt_E3 Cat ws (x := x) (Y := Y)
  have tMx : ∀ i < m, (tgtL (Cat.plusProgram ws) M (leafCount (Cat.cupPorts ws (dualPorts Y))))[L + i]? =
      some (anc i) := by
    intro i hi
    rw [tM, List.getElem?_append_right (by rw [lI1]; omega), lI1, List.getElem?_append_left (by rw [lX]; omega),
      tgtL_offset, List.getElem?_map, (show L + i - L = i by omega),
      List.getElem?_eq_getElem (by rw [hm]; exact hi)]
    simp only [Option.map_some, hanc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm]; exact hi),
      Option.getD_some]
  have exCA : ∀ k < 2 * L, ∃ b, (srcLs (Cat.plusProgram ws) (Cat.capPorts ws Y) (Cat.rotEL ws x Y))[k]? = some b :=
    fun k hk => ⟨_, List.getElem?_eq_getElem (by rw [lCA]; exact hk)⟩
  have FCAhi : ∀ k, L ≤ k → k < 2 * L → ∀ b,
      (srcLs (Cat.plusProgram ws) (Cat.capPorts ws Y) (Cat.rotEL ws x Y))[k]? = some b →
      LinkedAt (Cat.plusProgram ws) R 0 b (anc (k - L)) := by
    intro k hk1 hk2 b hb
    have h1 := tMx (k - L) (by omega)
    rw [(show L + (k - L) = k by omega)] at h1
    exact (jIn k _ b h1 (by rw [sL, List.getElem?_append_left (by rw [lCA]; exact hk2)]; exact hb)).symm'
  have FCA : ∀ k < 2 * L, ∀ b, (srcLs (Cat.plusProgram ws) (Cat.capPorts ws Y) (Cat.rotEL ws x Y))[k]? = some b →
      LinkedAt (Cat.plusProgram ws) R 0 b (anc (L - 1 - min k (2 * L - 1 - k))) := by
    intro k hk b hb
    by_cases hk1 : k < L
    · obtain ⟨b', hb'⟩ := exCA (2 * L - 1 - k) (by omega)
      have l1 := liftCA _ _ (capPorts_link Cat ws Y _ k b b' hb hb')
      have l2 := FCAhi (2 * L - 1 - k) (by omega) (by omega) b' hb'
      rw [(show L - 1 - min k (2 * L - 1 - k) = 2 * L - 1 - k - L by omega)]
      exact l1.trans' l2
    · rw [(show L - 1 - min k (2 * L - 1 - k) = k - L by omega)]
      exact FCAhi k (by omega) hk b hb
  have FI1 : ∀ t < L, ∀ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y))
      (leafCount (Cat.cupPorts ws (dualPorts Y))))[t]? = some a →
      LinkedAt (Cat.plusProgram ws) R 0 a (anc (L - 1 - t)) := by
    intro t ht a ha
    obtain ⟨b, hb⟩ := exCA t (by omega)
    have l1 := jIn t a b (by rw [tM, List.getElem?_append_left (by rw [lI1]; exact ht)]; exact ha)
      (by rw [sL, List.getElem?_append_left (by rw [lCA]; omega)]; exact hb)
    have l2 := FCA t (by omega) b hb
    rw [(show min t (2 * L - 1 - t) = t by omega)] at l2
    exact l1.trans' l2
  have exCU : ∀ k < 2 * L, ∃ c, (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts Y)) 0)[k]? = some c :=
    fun k hk => ⟨_, List.getElem?_eq_getElem (by rw [lCU]; exact hk)⟩
  have exI1 : ∀ t < L, ∃ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y))
      (leafCount (Cat.cupPorts ws (dualPorts Y))))[t]? = some a :=
    fun t ht => ⟨_, List.getElem?_eq_getElem (by rw [lI1]; exact ht)⟩
  have FI2 : ∀ s < L, ∀ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y))[s]? = some a →
      LinkedAt (Cat.plusProgram ws) R 0 a (anc s) := by
    intro s hs a ha
    obtain ⟨c, hc⟩ := exCU (L + s) (by omega)
    obtain ⟨c', hc'⟩ := exCU (L - 1 - s) (by omega)
    obtain ⟨a', ha'⟩ := exI1 (L - 1 - s) (by omega)
    have l1 := jOut (L + s) c a hc (by
      rw [sM, List.getElem?_append_right (by rw [lI1]; omega), lI1, Nat.add_sub_cancel_left]; exact ha)
    have l2 := liftCU _ _ (cupPorts_link Cat ws (dualPorts Y) 0 (L + s) c c' hc
      (by rw [pLen_dualPorts, (show 2 * Cat.pLen ws Y - 1 - (L + s) = L - 1 - s by omega)]; exact hc'))
    have l3 := jOut (L - 1 - s) c' a' hc' (by rw [sM, List.getElem?_append_left (by rw [lI1]; omega)]; exact ha')
    have l4 := FI1 (L - 1 - s) (by omega) a' ha'
    rw [(show L - 1 - (L - 1 - s) = s by omega)] at l4
    exact l1.symm'.trans' (l2.trans' (l3.trans' l4))
  have FCU : ∀ k < 2 * L, ∀ c, (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts Y)) 0)[k]? = some c →
      LinkedAt (Cat.plusProgram ws) R 0 c (anc (L - 1 - min k (2 * L - 1 - k))) := by
    intro k hk c hc
    by_cases hk1 : k < L
    · obtain ⟨a, ha⟩ := exI1 k hk1
      have l1 := jOut k c a hc (by rw [sM, List.getElem?_append_left (by rw [lI1]; exact hk1)]; exact ha)
      rw [(show min k (2 * L - 1 - k) = k by omega)]
      exact l1.trans' (FI1 k hk1 a ha)
    · obtain ⟨a, ha⟩ : ∃ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y))[k - L]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by rw [lI2]; omega)⟩
      have l1 := jOut k c a hc (by rw [sM, List.getElem?_append_right (by rw [lI1]; omega), lI1]; exact ha)
      rw [(show L - 1 - min k (2 * L - 1 - k) = k - L by omega)]
      exact l1.trans' (FI2 (k - L) (by omega) a ha)
  have FI3 : ∀ t < Cat.pLen ws C + L, ∀ a,
      (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y))[t]? = some a →
      LinkedAt (Cat.plusProgram ws) R 0 a (anc ((t + L) % m)) := by
    intro t ht a ha
    have hb : (srcLs (Cat.plusProgram ws) Lst (Cat.rotEL ws x Y))[2 * L + t]? = some a := by
      rw [sL, List.getElem?_append_right (by rw [lCA]; omega), lCA, (show 2 * L + t - 2 * L = t by omega)]; exact ha
    by_cases ht1 : t < Cat.pLen ws C
    · have h1 := tMx (L + t) (by omega)
      rw [(show L + (L + t) = 2 * L + t by omega)] at h1
      rw [Nat.mod_eq_of_lt (by omega), (show t + L = L + t by omega)]
      exact (jIn _ _ a h1 hb).symm'
    · obtain ⟨a', ha'⟩ : ∃ a', (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y))[t + L - m]? =
          some a' := ⟨_, List.getElem?_eq_getElem (by rw [lI2]; omega)⟩
      have h1 : (tgtL (Cat.plusProgram ws) M (leafCount (Cat.cupPorts ws (dualPorts Y))))[2 * L + t]? = some a' := by
        rw [tM, List.getElem?_append_right (by rw [lI1]; omega), lI1, List.getElem?_append_right (by rw [lX]; omega),
          lX, (show 2 * L + t - L - m = t + L - m by omega)]; exact ha'
      have l1 := jIn _ _ a h1 hb
      rw [(show t + L = (t + L - m) + m by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact l1.symm'.trans' (FI2 _ (by omega) a' ha')
  -- the letters
  have hout : ∀ v : ℕ × ℕ, ¬ (Cat.rotD ws Y ≤ v.1 ∧ v.1 < Cat.rotE2 ws x Y) →
      shiftL (Cat.rotD ws Y) (Cat.rotBack ws x Y C v) = anc (Cat.rotPos ws x Y C v) := fun v hv => by
    rw [rotBack_out Cat ws hv]
  rw [hRe] at hu
  rcases letterAt_comp.mp hu with h | h
  · obtain ⟨k, u', hk, hl⟩ := cupPorts_cover Cat ws _ 0 u h
    have hr := letterAt_range h
    have hk' := (List.getElem?_eq_some_iff.mp hk).1
    rw [lCU] at hk'
    rw [hout u (by omega), rotPos_cu Cat ws (u := u) (by omega), cupCls_linked Cat ws _ 0 hl,
      cupCls_tgt Cat ws _ 0 k u' hk, pLen_dualPorts]
    exact (liftCU _ _ hl).trans' (FCU k hk' u' hk)
  rw [Nat.zero_add] at h
  rcases letterAt_comp.mp h with h | h
  · rcases letterAt_tensor.mp h with h | h
    · have hm' := (passPiece_idPorts Cat ws _ _).letters u h
      obtain ⟨t, ht, hx⟩ := List.getElem_of_mem hm'
      have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y))
          (leafCount (Cat.cupPorts ws (dualPorts Y))))[t]? = some u := by rw [← hx]; exact List.getElem?_eq_getElem ht
      have hr := tgtL_idPorts_range Cat ws _ _ hm'
      rw [lI1] at ht
      rw [hout u (by omega), rotPos_i1 Cat ws (u := u) hr.1 (by rw [hd]; exact hr.2),
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hget]
      exact FI1 t ht u hget
    rcases letterAt_tensor.mp h with h | h
    · have hr := letterAt_range h
      rw [show leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) =
        Cat.rotD ws Y from rfl] at hr
      rw [rotBack_in Cat ws hr.1 (by rw [he2]; rw [hd] at hr; omega), shiftL_sub hr.1]
      exact Relation.EqvGen.refl _
    · have hm' := (passPiece_idPorts Cat ws _ _).letters u h
      rw [show leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) +
        leafCount x = Cat.rotE2 ws x Y from rfl] at hm'
      obtain ⟨t, ht, hx⟩ := List.getElem_of_mem hm'
      have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y))[t]? = some u := by
        rw [← hx]; exact List.getElem?_eq_getElem ht
      have hr := tgtL_idPorts_range Cat ws _ _ hm'
      rw [lI2] at ht
      rw [hout u (by omega), rotPos_i2 Cat ws (u := u) hr.1 (by rw [heL, ← he2]; exact hr.2),
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hget]
      exact FI2 t ht u hget
  · rw [hlM] at h
    rcases letterAt_tensor.mp h with h | h
    · obtain ⟨k, u', hk, hl⟩ := capPorts_cover Cat ws _ _ u h
      have hr := letterAt_range h
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      rw [lCA] at hk'
      rw [hout u (by omega), rotPos_ca Cat ws (u := u) hr.1 (by rw [he3]; exact hr.2), capCls_linked Cat ws _ _ hl,
        capCls_src Cat ws _ _ k u' hk]
      exact (liftCA _ _ hl).trans' (FCA k hk' u' hk)
    · have hm' := (passPiece_idPorts Cat ws _ _).letters u h
      rw [← he3] at hm'
      obtain ⟨t, ht, hx⟩ := List.getElem_of_mem hm'
      have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y))[t]? = some u := by
        rw [← hx]; exact List.getElem?_eq_getElem ht
      have hr := tgtL_idPorts_range Cat ws _ _ hm'
      rw [lI3] at ht
      rw [hout u (by omega), rotPos_i3 Cat ws (u := u) hr.1,
        idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hget]
      exact FI3 t ht u hget

end Linked

section Iff

variable {x Y C}

/-- A join of the content is a join of its rotation, its letters moved to the place of the content. -/
theorem rotE_join_of (u v : ℕ × ℕ) (h : JoinsAt (Cat.plusProgram ws) x 0 u v) :
    JoinsAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 (shiftL (Cat.rotD ws Y) u) (shiftL (Cat.rotD ws Y) v) := by
  obtain ⟨φ, h⟩ := h
  rw [← runJoins_offset _ x (Cat.rotD ws Y)] at h
  refine ⟨φ, ?_⟩
  simp only [PlusCatalogue.rotE, RunJoins, Nat.zero_add]
  exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl h))))

theorem rotE_linked_of {u v : ℕ × ℕ} (h : LinkedAt (Cat.plusProgram ws) x 0 u v) :
    LinkedAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 (shiftL (Cat.rotD ws Y) u) (shiftL (Cat.rotD ws Y) v) := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (rotE_join_of Cat ws a b hab)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem rotBack_linkedAt (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {u v : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u v) :
    LinkedAt (Cat.plusProgram ws) x 0 (Cat.rotBack ws x Y C u) (Cat.rotBack ws x Y C v) := by
  induction h with
  | rel a b hab => exact rotBack_join Cat ws hsrc hm a b hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Two letters of the rotation lie on one run exactly when the letters of the content that they go back to do.** -/
theorem rotE_linked_iff (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {u v : ℕ × ℕ}
    (hu : LetterAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u)
    (hv : LetterAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 v) :
    LinkedAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u v ↔
      LinkedAt (Cat.plusProgram ws) x 0 (Cat.rotBack ws x Y C u) (Cat.rotBack ws x Y C v) := by
  constructor
  · exact rotBack_linkedAt Cat ws hsrc hm
  · intro h
    exact (rotBack_linked Cat ws hsrc hm u hu).trans' ((rotE_linked_of Cat ws h).trans'
      (rotBack_linked Cat ws hsrc hm v hv).symm')

end Iff

/-! ## The markers -/

theorem markers_eq_nil_of {c : CExpr P.R.signature} (h : ∀ e ∈ leavesFrom c 0, ∀ l s t, e.2 ≠ .table l s t) :
    markers c = [] := by
  unfold markers
  rw [List.filterMap_eq_nil_iff]
  intro e he
  split
  · rename_i l s t hst; exact absurd hst (h e he l s t)
  · rfl

theorem leaves_idPorts_noTable : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.idPorts ws ps) o,
    ∀ l s t, e.2 ≠ .table l s t
  | [], o, e, he, l, s, t => by simp [PlusCatalogue.idPorts, leavesFrom] at he; rw [he]; simp
  | [p], o, e, he, l, s, t => by simp [PlusCatalogue.idPorts, leavesFrom] at he; rw [he]; simp
  | p :: q :: ps, o, e, he, l, s, t => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with rfl | he
      · simp
      · exact leaves_idPorts_noTable (q :: ps) _ e he l s t

theorem leaves_cupPorts_noTable : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.cupPorts ws ps) o,
    ∀ l s t, e.2 ≠ .table l s t
  | [], o, e, he, l, s, t => by simp [PlusCatalogue.cupPorts, leavesFrom] at he; rw [he]; simp
  | [p], o, e, he, l, s, t => by simp [PlusCatalogue.cupPorts, leavesFrom] at he; rw [he]; simp
  | p :: q :: ps, o, e, he, l, s, t => by
      simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with rfl | rfl | he | rfl
      · simp
      · simp
      · exact leaves_cupPorts_noTable (q :: ps) _ e he l s t
      · simp

theorem leaves_capPorts_noTable : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.capPorts ws ps) o,
    ∀ l s t, e.2 ≠ .table l s t
  | [], o, e, he, l, s, t => by simp [PlusCatalogue.capPorts, leavesFrom] at he; rw [he]; simp
  | [p], o, e, he, l, s, t => by simp [PlusCatalogue.capPorts, leavesFrom] at he; rw [he]; simp
  | p :: q :: ps, o, e, he, l, s, t => by
      simp only [PlusCatalogue.capPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with (he | rfl | he) | he
      · exact leaves_idPorts_noTable Cat ws _ _ e he l s t
      · simp
      · exact leaves_idPorts_noTable Cat ws _ _ e he l s t
      · exact leaves_capPorts_noTable (q :: ps) _ e he l s t

/-- The marker of a leaf, if it is one. -/
def markF (e : ℕ × CExpr P.R.signature) : Option (ℕ × ℕ × (ℕ × Bool)) :=
  match e.2 with
  | .table l s t => if s.2 && t.2 && s == t then some (e.1, l, s) else none
  | _ => none

theorem markers_eq_markF (c : CExpr P.R.signature) : markers c = (leavesFrom c 0).filterMap markF := by
  unfold markers
  congr 1
  funext e
  rcases e with ⟨o, d⟩
  cases d <;> rfl

theorem filterMap_markF_nil {c : CExpr P.R.signature} {o : ℕ}
    (h : ∀ e ∈ leavesFrom c o, ∀ l s t, e.2 ≠ .table l s t) : (leavesFrom c o).filterMap markF = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  unfold markF
  split
  · rename_i l s t hst; exact absurd hst (h e he l s t)
  · rfl

/-- **The markers of the rotation are those of the content**, moved to its place. -/
theorem markers_rotE : markers (Cat.rotE ws x Y C) =
    (markers x).map fun e => (e.1 + Cat.rotD ws Y, e.2) := by
  rw [markers_eq_markF, markers_eq_markF]
  simp only [PlusCatalogue.rotE, leavesFrom, List.filterMap_append, Nat.zero_add]
  rw [filterMap_markF_nil (leaves_cupPorts_noTable Cat ws _ _), filterMap_markF_nil (leaves_idPorts_noTable Cat ws _ _),
    filterMap_markF_nil (leaves_idPorts_noTable Cat ws _ _), filterMap_markF_nil (leaves_capPorts_noTable Cat ws _ _),
    filterMap_markF_nil (leaves_idPorts_noTable Cat ws _ _)]
  simp only [List.nil_append, List.append_nil]
  rw [leavesFrom_offset, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr rfl
  intro e _
  simp only [Function.comp_def, markF]
  split
  · split <;> simp [PlusCatalogue.rotD]
  · simp

end SymPlGH.Paper.Section14Record
