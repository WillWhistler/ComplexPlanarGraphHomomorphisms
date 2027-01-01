module

public import SymPlGH.Paper.Section14PlusKeyCommLaws
public import SymPlGH.Paper.Section14PlusTablePairCode
public import SymPlGH.Paper.Section14PlusDirSteps

/-!
# Read the label congruence in the layout of codes of the fold

Only nonzero directions are used. The extra zero entry of the list of directions
need not be distinct from all the entries of the original list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Core (LabelCongruence)

section Layout

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {A B : Type} {n m r' nP : ℕ} (dirs : Fin m → V) (tops : Fin nP → B) (hP : 0 < nP)

theorem plusDirsSucc_inj_of_ne (hi : Function.Injective dirs) {a b : Fin (m+1)}
    (hne : plusDirsSucc dirs a ≠ 0) (he : plusDirsSucc dirs a = plusDirsSucc dirs b) : a = b := by
  unfold plusDirsSucc at hne he
  split at hne
  · rename_i ha
    rw [dite_eq_left ha] at he
    split at he
    · have hval := congrArg Fin.val (hi he)
      exact Fin.ext hval
    · exact (hne he).elim
  · exact (hne rfl).elim

theorem plusCodeDir_top_inj_of_ne (hd : Function.Injective dirs) (ht : Function.Injective tops)
    (a b : Fin r') (ha : a.val < (m+1) * nP) (hb : b.val < (m+1) * nP)
    (hne : plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) a ≠ 0)
    (he : plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) a =
      plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) b)
    (he' : plusCodeTop hP tops a = plusCodeTop hP tops b) : a = b := by
  unfold plusCodeDir at he hne
  have hq := congrArg Fin.val (plusDirsSucc_inj_of_ne dirs hd hne he)
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hq
  have hr : a.val % nP = b.val % nP := congrArg Fin.val (ht he')
  refine Fin.ext ?_
  calc
    a.val = a.val % nP + nP * (a.val / nP) := (Nat.mod_add_div _ _).symm
    _ = b.val % nP + nP * (b.val / nP) := by rw [hr, hq]
    _ = b.val := Nat.mod_add_div _ _

theorem plusCodeDir_lineDir (hd : ∀ j, lineDir K (dirs j) = dirs j) (a : Fin r') :
    lineDir K (plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) a) =
      plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) a := by
  unfold plusCodeDir plusDirsSucc
  split
  · exact hd _
  · exact lineDir_zero

/-- A nonzero scalar multiple of the coded direction, and the correct top label,
suffice to read the congruence at an in-range code. -/
theorem PlusKeyGateLaws.codes_layout (hd : Function.Injective dirs) (ht : Function.Injective tops)
    (hcanon : ∀ j, lineDir K (dirs j) = dirs j)
    {op : A → A → A → A} {S : (Fin n → A) → Prop}
    {top : (Fin n → A) → B} {Vv : (Fin n → A) → V}
    (laws : PlusKeyGateLaws op S top (fun z => lineDir K (Vv z)))
    (code : (Fin n → A) → Fin r')
    (hb : ∀ z, S z → (code z).val < (m+1) * nP)
    (hne : ∀ z, S z → Vv z ≠ 0)
    (hc : ∀ z, S z →
      (∃ c : K, c ≠ 0 ∧ Vv z = c • plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) (code z)) ∧
      plusCodeTop hP tops (code z) = top z) : LabelCongruence op S code := by
  let dir := plusCodeDir (r' := r') hP (Nat.succ_pos _) (plusDirsSucc dirs)
  have hv : ∀ z, S z → lineDir K (Vv z) = dir (code z) := by
    intro z hz
    obtain ⟨c, hcz, he⟩ := (hc z hz).1
    rw [he, lineDir_smul hcz, plusCodeDir_lineDir dirs hP hcanon]
  refine laws.codes code ?_
  intro a b ha hb'
  have hn := (lineDir_of_ne_zero (K := K) (hne a ha)).1
  rw [hv a ha] at hn
  rw [hv a ha, hv b hb', ← (hc a ha).2, ← (hc b hb').2]
  constructor
  · intro eq
    rw [eq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨htop, hdir⟩
    exact plusCodeDir_top_inj_of_ne dirs tops hP hd ht _ _ (hb a ha) (hb b hb') hn hdir htop


end Layout

end SymPlGH.Paper.Section14Record
