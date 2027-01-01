module

public import SymPlGH.Hardness.Sorted.ThreadWalk
public import SymPlGH.Hardness.Sorted.ThreadTensor

/-!
# Thread: the vertices after a stage

Lemma 29.4 and Theorem 29.2. A vertex labelling `vc` of a
two-permutation map (`σ`-cycles = fibres of `vc`) is carried through a
stage (`stage_sameCycle_iff`). The column `c` of `t` splits into `c^L`
(`f, t, A, j, A'`, a new label) and `c` (`B', j', B` in place of `f, t`); the
hub receives `ϖ₂`; the thread row `ρ` receives `b, a, ϖ` (a new row at the
first stage); the new row `ρ'` is `(a', b')`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadParts

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The vertex labels after a stage: `c^L` gets `nx`, the first thread row
`nx + 1`, the new row `ρ'` gets `nx + 2`. -/
def newVc (S : PermutationSystem α) (d : α) (bm : Option α) (vc : α → ℕ) (nx : ℕ) :
    α ⊕ (Fin 6 × Bool) → ℕ
  | .inl z => if z = fOf S d ∨ z = tOf S d then nx else vc z
  | .inr (i, s) =>
    if i = 0 then (if s then nx else vc (tOf S d))
    else if i = 1 ∨ i = 2 then
      (if s then (match bm with | none => nx + 1 | some b0 => vc b0) else
        (if i = 1 then vc (tOf S d) else nx))
    else if i = 3 then (if s then (match bm with | none => nx + 1 | some b0 => vc b0) else vc d)
    else if i = 4 then (if s then nx + 2 else nx)
    else (if s then nx + 2 else vc (tOf S d))

variable {S : PermutationSystem α} {d : α} {bm : Option α} {vc : α → ℕ} {nx : ℕ}

/-- A point and its image lie on the same cycle. -/
theorem sameCycle_of_apply' {γ : Type} {f : Equiv.Perm γ} {z w : γ} (h : f z = w) :
    f.SameCycle z w := ⟨1, by simpa using h⟩

/-- The labels of a stage are constant along the new rotation. -/
theorem newVc_left (h : StageHyp S d bm) (hvc : ∀ a b, S.left.SameCycle a b ↔ vc a = vc b) :
    ∀ z, newVc S d bm vc nx ((stage S d bm).left z) = newVc S d bm vc nx z := by
  have hft := h.ft
  have vcf : vc (fOf S d) = vc (tOf S d) := (hvc _ _).mp (sameCycle_fOf S d)
  have vcx : vc (xOf S d) = vc (tOf S d) := (hvc _ _).mp (sameCycle_xOf S d)
  have vcl : ∀ z, vc (S.left z) = vc z := fun z =>
    ((hvc _ _).mp (sameCycle_of_apply' rfl)).symm
  have vcd : vc d ≠ vc (tOf S d) := fun e => h.dt ((hvc _ _).mpr e)
  have hdf : d ≠ fOf S d := fun e => vcd (by have := vcf; rw [← e] at this; exact this)
  have hdt : d ≠ tOf S d := h.d_ne_t
  have vcb : ∀ b0, bm = some b0 → vc b0 ≠ vc (tOf S d) := fun b0 hb e =>
    (h.last b0 hb).1 ((hvc _ _).mpr e)
  have hlf : S.left (fOf S d) = tOf S d := left_fOf S d
  have hlx : S.left (xOf S d) = fOf S d := left_xOf S d
  rintro (z | ⟨i, s⟩)
  · by_cases hzt : z = tOf S d
    · subst hzt; rw [stage_left_t h]; simp [newVc]
    by_cases hzx : z = xOf S d
    · have hxt : xOf S d ≠ tOf S d := hzx ▸ hzt
      subst hzx; rw [stage_left_x hxt]
      have : xOf S d ≠ fOf S d := (ThreadWalk.f_ne_x hft).symm
      simp [newVc, this, hxt, vcx]
    by_cases hzd : z = d
    · subst hzd; rw [stage_left_d h]; simp [newVc, hdf, hdt]
    by_cases hzb : ∃ b0, bm = some b0 ∧ z = b0
    · obtain ⟨b0, hb, rfl⟩ := hzb
      rw [stage_left_b0 h hb]
      have hbf : z ≠ fOf S d := fun e => vcb z hb (by rw [e, vcf])
      simp [newVc, hb, hbf, hzt]
    simp only [not_exists, not_and] at hzb
    rw [stage_left_old hzt hzx hzd (fun b0 hb => hzb b0 hb)]
    by_cases hzf : z = fOf S d
    · subst hzf; simp [newVc, hlf]
    have h1 : S.left z ≠ fOf S d := fun e => hzx (by rw [← hlx] at e; exact S.left.injective e)
    have h2 : S.left z ≠ tOf S d := fun e => hzf (by rw [← hlf] at e; exact S.left.injective e)
    simp [newVc, h1, h2, hzf, hzt, vcl]
  · fin_cases i <;> cases s
    · -- j'
      simp only [Fin.zero_eta]; rw [stage_left_j']; simp [newVc]
    · -- j
      simp only [Fin.zero_eta]; rw [stage_left_j]; simp [newVc]
    · -- B
      by_cases hx : xOf S d = tOf S d
      · simp only [Fin.mk_one]; rw [stage_left_B_deg hx]; simp [newVc]
      · simp only [Fin.mk_one]; rw [stage_left_B hx]
        have h2 : S.left (tOf S d) ≠ tOf S d := fun e => hft (by
          simp only [fOf]; rw [Equiv.symm_apply_eq]; exact e.symm)
        have h1 : S.left (tOf S d) ≠ fOf S d := fun e => hx (by
          apply S.left.injective; rw [hlx, e])
        simp [newVc, h1, h2, vcl]
    · -- b
      simp only [Fin.mk_one]; rw [stage_left_b]; simp [newVc]
    · -- A
      rw [show ((⟨2, by omega⟩ : Fin 6), false) = ((2 : Fin 6), false) from rfl, stage_left_A h]
      simp [newVc]
    · -- a
      rw [show ((⟨2, by omega⟩ : Fin 6), true) = ((2 : Fin 6), true) from rfl, stage_left_a]
      simp [newVc]
    · -- ϖ₂
      rw [show ((⟨3, by omega⟩ : Fin 6), false) = ((3 : Fin 6), false) from rfl, stage_left_W h]
      have h1 : S.left d ≠ fOf S d := fun e => vcd (by rw [← vcl, e, vcf])
      have h2 : S.left d ≠ tOf S d := fun e => vcd (by rw [← vcl, e])
      simp [newVc, h1, h2, vcl]
    · -- ϖ
      rw [show ((⟨3, by omega⟩ : Fin 6), true) = ((3 : Fin 6), true) from rfl]
      by_cases hb0 : bm = none
      · subst hb0; rw [stage_left_w_none]; simp [newVc]
      · obtain ⟨b0, hb⟩ := Option.ne_none_iff_exists'.mp hb0
        rw [stage_left_w_some h hb]
        have h1 : S.left b0 ≠ fOf S d := fun e => vcb b0 hb (by rw [← vcl, e, vcf])
        have h2 : S.left b0 ≠ tOf S d := fun e => vcb b0 hb (by rw [← vcl, e])
        simp [newVc, h1, h2, vcl, hb]
    · -- A'
      rw [show ((⟨4, by omega⟩ : Fin 6), false) = ((4 : Fin 6), false) from rfl, stage_left_A']
      simp [newVc]
    · -- a'
      rw [show ((⟨4, by omega⟩ : Fin 6), true) = ((4 : Fin 6), true) from rfl, stage_left_a']
      simp [newVc]
    · -- B'
      rw [show ((⟨5, by omega⟩ : Fin 6), false) = ((5 : Fin 6), false) from rfl, stage_left_B' h]
      simp [newVc]
    · -- b'
      rw [show ((⟨5, by omega⟩ : Fin 6), true) = ((5 : Fin 6), true) from rfl, stage_left_b']
      simp [newVc]

/-- The dart of the first thread row standing for `ρ` (`b` at the first
stage, the old `b₋` later). -/
def bRep (bm : Option α) : α ⊕ (Fin 6 × Bool) :=
  match bm with
  | none => nd 1 true
  | some b0 => .inl b0

/-- A representative of the new vertex of each dart. -/
def rep (S : PermutationSystem α) (d : α) (bm : Option α) (vc : α → ℕ) :
    α ⊕ (Fin 6 × Bool) → α ⊕ (Fin 6 × Bool)
  | .inl z => if vc z = vc (tOf S d) then
      (if z = fOf S d ∨ z = tOf S d then .inl (tOf S d) else nd 5 false) else .inl z
  | .inr (i, s) =>
    if i = 0 then (if s then .inl (tOf S d) else nd 5 false)
    else if i = 1 then (if s then bRep bm else nd 5 false)
    else if i = 2 then (if s then bRep bm else .inl (tOf S d))
    else if i = 3 then (if s then bRep bm else .inl d)
    else if i = 4 then (if s then nd 4 true else .inl (tOf S d))
    else (if s then nd 4 true else nd 5 false)

section Back

variable (h : StageHyp S d bm) (hvc : ∀ a b, S.left.SameCycle a b ↔ vc a = vc b)
include h hvc

/-- The vertex labelling is constant along the rotation. -/
theorem vc_left (z : α) : vc (S.left z) = vc z := ((hvc _ _).mp (sameCycle_of_apply' rfl)).symm

/-- The dart `f` has the vertex of `t`. -/
theorem vc_f : vc (fOf S d) = vc (tOf S d) := (hvc _ _).mp (sameCycle_fOf S d)
/-- The dart `x` has the vertex of `t`. -/
theorem vc_x : vc (xOf S d) = vc (tOf S d) := (hvc _ _).mp (sameCycle_xOf S d)
/-- The landing dart has a different vertex from `t`. -/
theorem vc_d : vc d ≠ vc (tOf S d) := fun e => h.dt ((hvc _ _).mpr e)
/-- The previous tie dart has a different vertex from `t`. -/
theorem vc_b {b0 : α} (hb : bm = some b0) : vc b0 ≠ vc (tOf S d) := fun e =>
  (h.last b0 hb).1 ((hvc _ _).mpr e)

/-- The vertex labelling is constant along powers of the rotation. -/
theorem vc_pow (n : ℕ) (a : α) : vc ((S.left ^ n) a) = vc a := by
  induction n with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, vc_left h hvc, ih]

/-- Off the column `c`, one old step is a path of the new rotation. -/
theorem step_off {z : α} (hz : vc z ≠ vc (tOf S d)) :
    (stage S d bm).left.SameCycle (.inl z) (.inl (S.left z)) := by
  by_cases hzd : z = d
  · subst hzd
    exact (sameCycle_of_apply' (stage_left_d h)).trans (sameCycle_of_apply' (stage_left_W h))
  by_cases hzb : ∃ b0, bm = some b0 ∧ z = b0
  · obtain ⟨b0, hb, rfl⟩ := hzb
    exact (((sameCycle_of_apply' (stage_left_b0 h hb)).trans
      (sameCycle_of_apply' stage_left_b)).trans (sameCycle_of_apply' stage_left_a)).trans
      (sameCycle_of_apply' (stage_left_w_some h hb))
  simp only [not_exists, not_and] at hzb
  refine sameCycle_of_apply' (stage_left_old (fun e => hz (by rw [e])) (fun e => hz (by rw [e, vc_x h hvc]))
    hzd (fun b0 hb => hzb b0 hb))

/-- Darts on the same vertex away from `t` stay on the same vertex after the stage. -/
theorem sameCycle_off {a b : α} (ha : vc a ≠ vc (tOf S d)) (hab : S.left.SameCycle a b) :
    (stage S d bm).left.SameCycle (.inl a) (.inl b) := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    have hv : vc ((S.left ^ n) a) = vc a := vc_pow h hvc n a
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (step_off h hvc (by rw [hv]; exact ha))

/-- The old darts of the column `c` other than `f, t` stay with `B'`. -/
theorem col_to_B' {z : α} (hz : vc z = vc (tOf S d)) (hzf : z ≠ fOf S d) (hzt : z ≠ tOf S d) :
    (stage S d bm).left.SameCycle (.inl z) (nd 5 false) := by
  have hlf : S.left (fOf S d) = tOf S d := left_fOf S d
  have hlx : S.left (xOf S d) = fOf S d := left_xOf S d
  have hzx : S.left.SameCycle z (xOf S d) := (hvc _ _).mpr (hz.trans (vc_x h hvc).symm)
  by_cases hdeg : xOf S d = tOf S d
  · exfalso
    have hlt : S.left (tOf S d) = fOf S d := by rw [← hdeg, hlx]
    have hzt' : S.left.SameCycle (tOf S d) z := ((hvc _ _).mpr hz).symm
    obtain ⟨n, hn⟩ := hzt'.exists_nat_pow_eq
    have key : ∀ m : ℕ, (S.left ^ m) (tOf S d) = tOf S d ∨ (S.left ^ m) (tOf S d) = fOf S d := by
      intro m
      induction m with
      | zero => left; rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with e | e <;> rw [e]
        · right; exact hlt
        · left; exact hlf
    rcases key n with e | e
    · exact hzt (hn ▸ e)
    · exact hzf (hn ▸ e)
  have hex : ∃ n, (S.left ^ n) z = xOf S d := hzx.exists_nat_pow_eq
  classical
  let n := Nat.find hex
  have hn : (S.left ^ n) z = xOf S d := Nat.find_spec hex
  have hmin : ∀ k < n, (S.left ^ k) z ≠ xOf S d := fun k hk => Nat.find_min hex hk
  have hnf : ∀ k < n, (S.left ^ k) z ≠ fOf S d := by
    intro k hk e
    rcases k with _ | k
    · exact hzf e
    · apply hmin k (by omega)
      apply S.left.injective
      rw [hlx, ← e, pow_succ', Equiv.Perm.mul_apply]
  have hnt : ∀ k < n, (S.left ^ k) z ≠ tOf S d := by
    intro k hk e
    rcases k with _ | k
    · exact hzt e
    · apply hnf k (by omega)
      apply S.left.injective
      rw [hlf, ← e, pow_succ', Equiv.Perm.mul_apply]
  have P : ∀ k ≤ n, (stage S d bm).left.SameCycle (.inl z) (.inl ((S.left ^ k) z)) := by
    intro k
    induction k with
    | zero => intro _; exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      intro hk
      have hv : vc ((S.left ^ k) z) = vc (tOf S d) := (vc_pow h hvc k z).trans hz
      have e := stage_left_old (bm := bm) (hnt k (by omega)) (hmin k (by omega))
        (fun e => vc_d h hvc (by have := hv; rw [e] at this; exact this))
        (fun b0 hb e => vc_b h hvc hb (by have := hv; rw [e] at this; exact this))
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih (by omega)).trans (sameCycle_of_apply' e)
  have := P n le_rfl
  rw [hn] at this
  exact this.trans (sameCycle_of_apply' (stage_left_x hdeg))

/-- The previous tie representative and the new dart `(1, true)` lie on the same vertex after the
    stage. -/
theorem sameCycle_bRep : (stage S d bm).left.SameCycle (bRep bm) (nd 1 true) := by
  cases hb : bm with
  | none => exact Equiv.Perm.SameCycle.refl _ _
  | some b0 =>
    rw [hb] at h
    exact sameCycle_of_apply' (stage_left_b0 h rfl)

/-- Every dart lies on the vertex of its representative after the stage. -/
theorem sameCycle_rep (z : α ⊕ (Fin 6 × Bool)) :
    (stage S d bm).left.SameCycle z (rep S d bm vc z) := by
  have tA := sameCycle_of_apply' (stage_left_t h)
  have Aj := sameCycle_of_apply' (stage_left_A h)
  have jA' := sameCycle_of_apply' (stage_left_j (S := S) (d := d) (bm := bm))
  have B'j' := sameCycle_of_apply' (stage_left_B' h)
  have j'B := sameCycle_of_apply' (stage_left_j' (S := S) (d := d) (bm := bm))
  have ba := sameCycle_of_apply' (stage_left_b (S := S) (d := d) (bm := bm))
  have aw := sameCycle_of_apply' (stage_left_a (S := S) (d := d) (bm := bm))
  have dW := sameCycle_of_apply' (stage_left_d h)
  have a'b' := sameCycle_of_apply' (stage_left_a' (S := S) (d := d) (bm := bm))
  have bR := sameCycle_bRep h hvc
  rcases z with z | ⟨i, s⟩
  · simp only [rep]
    split_ifs with h1 h2
    · rcases h2 with rfl | rfl
      · have hf : (stage S d bm).left (.inl (fOf S d)) = .inl (tOf S d) := by
          rw [stage_left_old h.ft (ThreadWalk.f_ne_x h.ft)
            (fun e => vc_d h hvc (by have := vc_f h hvc; rw [e] at this; exact this))
            (fun b0 hb e => vc_b h hvc hb (by have := vc_f h hvc; rw [e] at this; exact this)),
            left_fOf]
        exact sameCycle_of_apply' hf
      · exact Equiv.Perm.SameCycle.refl _ _
    · push Not at h2
      exact col_to_B' h hvc h1 h2.1 h2.2
    · exact Equiv.Perm.SameCycle.refl _ _
  · fin_cases i <;> cases s <;> simp [rep] <;>
      try exact Equiv.Perm.SameCycle.refl _ _
    · exact B'j'.symm
    · exact (tA.trans Aj).symm
    · exact (B'j'.trans j'B).symm
    · exact bR.symm
    · exact tA.symm
    · exact (bR.trans ba).symm
    · exact dW.symm
    · exact (bR.trans (ba.trans aw)).symm
    · exact ((tA.trans Aj).trans jA').symm
    · exact a'b'.symm

/-- The representative of a dart is an old dart off `t`, the dart `t`, or one of two new darts. -/
theorem rep_cases (z : α ⊕ (Fin 6 × Bool)) :
    (∃ z0, vc z0 ≠ vc (tOf S d) ∧ rep S d bm vc z = .inl z0) ∨ rep S d bm vc z = .inl (tOf S d) ∨
      rep S d bm vc z = nd 5 false ∨ (bm = none ∧ rep S d bm vc z = nd 1 true) ∨
      rep S d bm vc z = nd 4 true := by
  have hbR : (∃ z0, vc z0 ≠ vc (tOf S d) ∧ bRep bm = .inl z0) ∨ (bm = none ∧ bRep bm = nd 1 true) := by
    cases hb : bm with
    | none => right; exact ⟨rfl, rfl⟩
    | some b0 => left; exact ⟨b0, vc_b h hvc hb, rfl⟩
  rcases z with z | ⟨i, s⟩
  · simp only [rep]
    split_ifs with h1 h2
    · right; left; rfl
    · right; right; left; rfl
    · left; exact ⟨z, h1, rfl⟩
  · fin_cases i <;> cases s <;> simp [rep]
    all_goals first
      | (rcases hbR with ⟨z0, hz0, e⟩ | ⟨e1, e2⟩
         · left; exact ⟨z0, hz0, e⟩
         · right; right; right; left; exact ⟨e1, e2⟩)
      | exact Or.inl (vc_d h hvc)

/-- **The vertices after a stage** are the fibres of the new labels. -/
theorem stage_sameCycle_iff (hnx : ∀ z, vc z < nx) (a b : α ⊕ (Fin 6 × Bool)) :
    (stage S d bm).left.SameCycle a b ↔ newVc S d bm vc nx a = newVc S d bm vc nx b := by
  have fwd : ∀ a b, (stage S d bm).left.SameCycle a b →
      newVc S d bm vc nx a = newVc S d bm vc nx b := by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, newVc_left h hvc, ih]
  refine ⟨fwd a b, fun hab => ?_⟩
  have ra := sameCycle_rep h hvc a
  have rb := sameCycle_rep h hvc b
  have e : newVc S d bm vc nx (rep S d bm vc a) = newVc S d bm vc nx (rep S d bm vc b) := by
    rw [← fwd _ _ ra, ← fwd _ _ rb, hab]
  refine ra.trans (Equiv.Perm.SameCycle.trans ?_ rb.symm)
  have nv : ∀ z0, vc z0 ≠ vc (tOf S d) → newVc S d bm vc nx (.inl z0) = vc z0 := by
    intro z0 hz0
    have h1 : z0 ≠ fOf S d := fun e => hz0 (by rw [e, vc_f h hvc])
    have h2 : z0 ≠ tOf S d := fun e => hz0 (by rw [e])
    simp [newVc, h1, h2]
  have ht := hnx (tOf S d)
  have cls : ∀ z, ∃ c : ℕ, newVc S d bm vc nx (rep S d bm vc z) = c ∧
      ((∃ z0, vc z0 ≠ vc (tOf S d) ∧ rep S d bm vc z = .inl z0 ∧ c = vc z0 ∧ c < nx) ∨
        (rep S d bm vc z = .inl (tOf S d) ∧ c = nx) ∨
        (rep S d bm vc z = nd 5 false ∧ c = vc (tOf S d)) ∨
        (rep S d bm vc z = nd 1 true ∧ c = nx + 1) ∨ (rep S d bm vc z = nd 4 true ∧ c = nx + 2)) := by
    intro z
    refine ⟨_, rfl, ?_⟩
    rcases rep_cases h hvc z with ⟨z0, hz0, ea⟩ | ea | ea | ⟨hb, ea⟩ | ea <;> rw [ea]
    · exact .inl ⟨z0, hz0, rfl, nv z0 hz0, by rw [nv z0 hz0]; exact hnx z0⟩
    · exact .inr (.inl ⟨rfl, by simp [newVc]⟩)
    · exact .inr (.inr (.inl ⟨rfl, by simp [newVc]⟩))
    · subst hb; exact .inr (.inr (.inr (.inl ⟨rfl, by simp [newVc]⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl, by simp [newVc]⟩)))
  obtain ⟨ca, hca, A⟩ := cls a
  obtain ⟨cb, hcb, B⟩ := cls b
  rw [hca, hcb] at e
  rcases A with ⟨z0, hz0, ea, c0, l0⟩ | ⟨ea, c0⟩ | ⟨ea, c0⟩ | ⟨ea, c0⟩ | ⟨ea, c0⟩ <;>
  rcases B with ⟨z1, hz1, eb, c1, l1⟩ | ⟨eb, c1⟩ | ⟨eb, c1⟩ | ⟨eb, c1⟩ | ⟨eb, c1⟩ <;>
  rw [ea, eb] <;>
  first
    | exact sameCycle_off h hvc hz0 ((hvc _ _).mpr (by omega))
    | (exfalso; omega)

end Back

/-! ### The column parts -/

section Parts

open ThreadWalk

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β] {ι κ : Type}

/-- The edge of a column `K`-dart seen from its part: the row and the sign. -/
def edgeOf (T : PermutationSystem D) (rowIdx : D → ℕ) (sg : D → Bool) (z : D) : Thread.Edge :=
  (rowIdx (T.right z), sg z)

/-- The column class of a part. -/
def partCol : Thread.Part ι κ → κ
  | .trunk col _ _ => col
  | .empty col _ _ _ _ _ => col

/-- The edges of a part. -/
def partEdges : Thread.Part ι κ → List Thread.Edge
  | .trunk _ _ es => es
  | .empty _ _ e₁ e₂ e₃ e₄ => [e₁, e₂, e₃, e₄]

/-- **The column parts of the map** (in the construction for Theorem 29.2): `VL` lists one
dart of every column vertex with its part; the `K`-darts of the vertex carry
the edges of the part; the darts of a trunk have distinct origins; an empty
part has two matched pairs, each of one origin, of two origins unless the
part is frozen, and a frozen part has no future corner; every future corner
at an empty part is a matched pair. -/
structure PInv (T : PermutationSystem D) (row : D → Bool) (o : D → β) (vc : D → ℕ) (nx : ℕ)
    (isK sg : D → Bool) (rowIdx : D → ℕ) (VL : List (D × Thread.Part ι κ)) (d : D) (R : List D) :
    Prop where
  hvc : ∀ a b, T.left.SameCycle a b ↔ vc a = vc b
  hnx : ∀ z, vc z < nx
  kR : ∀ z, isK (T.right z) = isK z
  kRow : ∀ z, isK z = true → row (T.right z) = !row z
  futK : ∀ p ∈ pairs (d :: R), isK (zOf T p.1) = true ∧ isK (T.right p.2) = true
  repCol : ∀ q ∈ VL, row q.1 = false
  repDist : VL.Pairwise fun q q' => vc q.1 ≠ vc q'.1
  cover : ∀ z, isK z = true → row z = false → ∃ q ∈ VL, vc q.1 = vc z
  edges : ∀ q ∈ VL, ∃ Lz : List D, Lz.Nodup ∧ (∀ z, z ∈ Lz ↔ isK z = true ∧ vc z = vc q.1) ∧
    (Lz.map (edgeOf T rowIdx sg)).Perm (partEdges q.2)
  trunkO : ∀ q ∈ VL, (∃ col fld es, q.2 = .trunk col fld es) → ∀ z z', isK z = true →
    isK z' = true → vc z = vc q.1 → vc z' = vc q.1 → o z = o z' → z = z'
  emptyO : ∀ q ∈ VL, ∀ col fz e₁ e₂ e₃ e₄, q.2 = .empty col fz e₁ e₂ e₃ e₄ →
    ∃ z₁ z₂ z₃ z₄ : D, (∀ z, (isK z = true ∧ vc z = vc q.1) ↔ (z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄)) ∧
      [z₁, z₂, z₃, z₄].Nodup ∧
      edgeOf T rowIdx sg z₁ = e₁ ∧ edgeOf T rowIdx sg z₂ = e₂ ∧ edgeOf T rowIdx sg z₃ = e₃ ∧
      edgeOf T rowIdx sg z₄ = e₄ ∧ o z₁ = o z₂ ∧ o z₃ = o z₄ ∧
      (fz = false → o z₁ ≠ o z₃) ∧
      (fz = true → ∀ p ∈ pairs (d :: R), vc (zOf T p.1) ≠ vc q.1)
  futEmpty : ∀ p ∈ pairs (d :: R), ∀ q ∈ VL, (∃ col fz e₁ e₂ e₃ e₄, q.2 = .empty col fz e₁ e₂ e₃ e₄) →
    vc (zOf T p.1) = vc q.1 → o (T.right p.2) = o (zOf T p.1)

/-- Mapping commutes with erasing up to permutation. -/
theorem perm_map_erase {γ δ : Type} [DecidableEq γ] [DecidableEq δ] (g : γ → δ) {l : List γ} {a : γ}
    (ha : a ∈ l) : ((l.erase a).map g).Perm ((l.map g).erase (g a)) := by
  have h1 : (l.map g).Perm (g a :: (l.erase a).map g) := by
    have := (List.perm_cons_erase ha).map g
    simpa using this
  have h2 : (l.map g).Perm (g a :: (l.map g).erase (g a)) :=
    List.perm_cons_erase (List.mem_map_of_mem ha)
  exact (h1.symm.trans h2).cons_inv

variable {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D} {d w : D}
  {R : List D} {vc : D → ℕ} {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ}
  {VL : List (D × Thread.Part ι κ)}

/-- Under the part invariant, the dart `t` is a `K`-dart. -/
theorem PInv.t_K (P : PInv T row o vc nx isK sg rowIdx VL d (w :: R)) : isK (tOf T d) = true :=
  (P.futK (d, w) (by simp)).1

/-- Under the walk and part invariants, the dart `f` is a `K`-dart. -/
theorem PInv.f_K (I : Inv T row o bm d (w :: R)) (P : PInv T row o vc nx isK sg rowIdx VL d (w :: R)) :
    isK (fOf T d) = true := by
  rw [← I.right_w]; exact (P.futK (d, w) (by simp)).2

/-- The part of the column of the corner of the stage. -/
theorem PInv.locate (I : Inv T row o bm d (w :: R)) (P : PInv T row o vc nx isK sg rowIdx VL d (w :: R)) :
    ∃ q ∈ VL, vc q.1 = vc (tOf T d) :=
  P.cover _ P.t_K I.row_t

/-- **A stage at a trunk** gives a step of the part network. -/
theorem PInv.step_trunk (I : Inv T row o bm d (w :: R))
    (hft : fOf T d ≠ tOf T d) {l₁ l₂ : List (D × Thread.Part ι κ)} {q : D × Thread.Part ι κ}
    (P : PInv T row o vc nx isK sg rowIdx (l₁ ++ q :: l₂) d (w :: R)) (hvq : vc q.1 = vc (tOf T d))
    {col : κ} {fld : ι → ℂ} {es : List Thread.Edge} (hp : q.2 = .trunk col fld es) (r r' : ℕ) :
    Thread.Step ((l₁ ++ q :: l₂).map Prod.snd)
      (.trunk col fld ((es.erase (edgeOf T rowIdx sg (fOf T d))).erase (edgeOf T rowIdx sg (tOf T d)) ++
          [(r', (edgeOf T rowIdx sg (fOf T d)).2), (r, (edgeOf T rowIdx sg (tOf T d)).2)]) ::
        .empty col false (edgeOf T rowIdx sg (tOf T d)) (r, !(edgeOf T rowIdx sg (tOf T d)).2)
          (r', !(edgeOf T rowIdx sg (fOf T d)).2) (edgeOf T rowIdx sg (fOf T d)) ::
        (l₁ ++ l₂).map Prod.snd)
      (edgeOf T rowIdx sg (fOf T d)) (edgeOf T rowIdx sg (tOf T d)) r r' := by
  obtain ⟨Lz, _, hLz, hperm⟩ := P.edges q (by simp)
  rw [hp] at hperm
  simp only [partEdges] at hperm
  have hvf : vc (fOf T d) = vc (tOf T d) := (P.hvc _ _).mp (sameCycle_fOf T d)
  have hf : fOf T d ∈ Lz := (hLz _).mpr ⟨P.f_K I, hvf.trans hvq.symm⟩
  have ht : tOf T d ∈ Lz := (hLz _).mpr ⟨P.t_K, hvq.symm⟩
  have ht' : tOf T d ∈ Lz.erase (fOf T d) := (List.mem_erase_of_ne (Ne.symm hft)).mpr ht
  refine Thread.Step.trunk (rest := (l₁ ++ l₂).map Prod.snd) ?_ ?_ ?_
  · simp [hp]
  · exact hperm.subset (List.mem_map_of_mem hf)
  · have h1 := (perm_map_erase (edgeOf T rowIdx sg) hf).trans (hperm.erase _)
    exact h1.subset (List.mem_map_of_mem ht')

/-- **A stage at an empty part** is at one of its matched pairs: a step of
the part network, the part left keeping the other matched pair. -/
theorem PInv.step_empty (I : Inv T row o bm d (w :: R))
    (hft : fOf T d ≠ tOf T d) {l₁ l₂ : List (D × Thread.Part ι κ)} {q : D × Thread.Part ι κ}
    (P : PInv T row o vc nx isK sg rowIdx (l₁ ++ q :: l₂) d (w :: R)) (hvq : vc q.1 = vc (tOf T d))
    {col : κ} {fz : Bool} {e₁ e₂ e₃ e₄ : Thread.Edge} (hp : q.2 = .empty col fz e₁ e₂ e₃ e₄)
    (r r' : ℕ) :
    ∃ y₁ y₂ : D, (∀ z, (isK z = true ∧ vc z = vc q.1) ↔
        (z = y₁ ∨ z = y₂ ∨ z = fOf T d ∨ z = tOf T d)) ∧
      [y₁, y₂, fOf T d, tOf T d].Nodup ∧ o y₁ = o y₂ ∧ o y₁ ≠ o (fOf T d) ∧
      o (fOf T d) = o (tOf T d) ∧
      Thread.Step ((l₁ ++ q :: l₂).map Prod.snd)
        (.empty col false (edgeOf T rowIdx sg y₁) (edgeOf T rowIdx sg y₂)
            (r', (edgeOf T rowIdx sg (fOf T d)).2) (r, (edgeOf T rowIdx sg (tOf T d)).2) ::
          .empty col true (edgeOf T rowIdx sg (tOf T d)) (r, !(edgeOf T rowIdx sg (tOf T d)).2)
            (r', !(edgeOf T rowIdx sg (fOf T d)).2) (edgeOf T rowIdx sg (fOf T d)) ::
          (l₁ ++ l₂).map Prod.snd)
        (edgeOf T rowIdx sg (fOf T d)) (edgeOf T rowIdx sg (tOf T d)) r r' := by
  have hq : q ∈ l₁ ++ q :: l₂ := by simp
  obtain ⟨z₁, z₂, z₃, z₄, hz, hnd, h1, h2, h3, h4, o12, o34, hfz, hfr⟩ :=
    P.emptyO q hq col fz e₁ e₂ e₃ e₄ hp
  have hcorner : vc (zOf T (d, w).1) = vc q.1 := hvq.symm
  have fz0 : fz = false := by
    cases fz
    · rfl
    · exact absurd hcorner (hfr rfl (d, w) (by simp))
  subst fz0
  have o13 := hfz rfl
  have hoft : o (fOf T d) = o (tOf T d) := by
    have := P.futEmpty (d, w) (by simp) q hq ⟨col, false, e₁, e₂, e₃, e₄, hp⟩ hcorner
    rwa [I.right_w] at this
  have hvf : vc (fOf T d) = vc (tOf T d) := (P.hvc _ _).mp (sameCycle_fOf T d)
  have hf := (hz (fOf T d)).mp ⟨P.f_K I, hvf.trans hvq.symm⟩
  have ht := (hz (tOf T d)).mp ⟨P.t_K, hvq.symm⟩
  subst h1 h2 h3 h4
  have hstep : ∀ (N : List (Thread.Part ι κ)) (o₁ o₂ : Thread.Edge),
      Thread.HasPair q.2 o₁ o₂ (edgeOf T rowIdx sg (fOf T d)) (edgeOf T rowIdx sg (tOf T d)) →
      N = (l₁ ++ l₂).map Prod.snd →
      Thread.Step ((l₁ ++ q :: l₂).map Prod.snd)
        (.empty col false o₁ o₂ (r', (edgeOf T rowIdx sg (fOf T d)).2)
            (r, (edgeOf T rowIdx sg (tOf T d)).2) ::
          .empty col true (edgeOf T rowIdx sg (tOf T d)) (r, !(edgeOf T rowIdx sg (tOf T d)).2)
            (r', !(edgeOf T rowIdx sg (fOf T d)).2) (edgeOf T rowIdx sg (fOf T d)) :: N)
        (edgeOf T rowIdx sg (fOf T d)) (edgeOf T rowIdx sg (tOf T d)) r r' := by
    intro N o₁ o₂ hP hN
    subst hN
    exact Thread.Step.empty (p := q.2) (by simp) hP ⟨_, _, _, _, _, hp⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd
  generalize fOf T d = F at hft hoft hf hstep ⊢
  generalize tOf T d = Tt at hft hoft ht hstep ⊢
  have nd : ∀ a b : D, a ≠ b → b ≠ a := fun _ _ h e => h e.symm
  rcases hf with hf | hf | hf | hf <;> rcases ht with ht | ht | ht | ht <;>
    simp only [hf, ht] at hoft hft hstep ⊢
  all_goals try (first
    | exact absurd rfl hft
    | (exfalso; (try simp only [← o12, ← o34] at hoft)
       first | exact o13 hoft | exact o13 hoft.symm))
  · refine ⟨z₃, z₄, fun z => (hz z).trans (by tauto), ?_, o34, fun e => o13 e.symm, hoft,
      hstep _ _ _ ⟨col, .inr (.inr (.inl hp))⟩ rfl⟩
    simp [n34, nd _ _ n13, nd _ _ n14, nd _ _ n23, nd _ _ n24, n12]
  · refine ⟨z₃, z₄, fun z => (hz z).trans (by tauto), ?_, o34, fun e => o13 (o12.trans e.symm), hoft,
      hstep _ _ _ ⟨col, .inr (.inr (.inr hp))⟩ rfl⟩
    simp [n34, nd _ _ n13, nd _ _ n14, nd _ _ n23, nd _ _ n24, nd _ _ n12]
  · refine ⟨z₁, z₂, fun z => (hz z).trans (by tauto), ?_, o12, o13, hoft,
      hstep _ _ _ ⟨col, .inl hp⟩ rfl⟩
    simp [n12, n13, n14, n23, n24, n34]
  · refine ⟨z₁, z₂, fun z => (hz z).trans (by tauto), ?_, o12, fun e => o13 (e.trans o34.symm), hoft,
      hstep _ _ _ ⟨col, .inr (.inl hp)⟩ rfl⟩
    simp [n12, n13, n14, n23, n24, nd _ _ n34]

/-! ### The new future after a stage -/

/-- The transitions of the new future, each coming from an old future
transition `P`: kept (`U`), or a step of the path through `a'` and `b`. -/
theorem pair_forms {T : PermutationSystem D} {d w : D} {R : List D}
    {q : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))}
    (hq : q ∈ pairs (expandAll Sum.inl (ins T d) (w :: R))) :
    ∃ P ∈ pairs (w :: R),
      (q = (.inl P.1, .inl P.2) ∧ zOf T P.1 ≠ fOf T d ∧ zOf T P.1 ≠ T.left (tOf T d)) ∨
      (q = (.inl P.1, nd 4 true) ∧ zOf T P.1 = fOf T d) ∨
      (q = (nd 4 true, .inl P.2) ∧ zOf T P.1 = fOf T d ∧ zOf T P.1 ≠ T.left (tOf T d)) ∨
      (q = (nd 4 true, nd 1 true) ∧ zOf T P.1 = fOf T d ∧ zOf T P.1 = T.left (tOf T d)) ∨
      (q = (.inl P.1, nd 1 true) ∧ zOf T P.1 = T.left (tOf T d) ∧ zOf T P.1 ≠ fOf T d) ∨
      (q = (nd 1 true, .inl P.2) ∧ zOf T P.1 = T.left (tOf T d)) := by
  rw [pairs_expandAll, List.mem_flatMap] at hq
  obtain ⟨P, hP, hq⟩ := hq
  refine ⟨P, hP, ?_⟩
  by_cases zf : zOf T P.1 = fOf T d <;> by_cases zs : zOf T P.1 = T.left (tOf T d)
  · have hins : ins T d P.1 = [nd 4 true, nd 1 true] := by unfold ins; split_ifs; rfl
    rw [hins] at hq
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inr (.inl ⟨rfl, zf⟩)
    · exact .inr (.inr (.inr (.inl ⟨rfl, zf, zs⟩)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, zs⟩))))
  · have hins : ins T d P.1 = [nd 4 true] := by unfold ins; split_ifs; rfl
    rw [hins] at hq
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr (.inl ⟨rfl, zf⟩)
    · exact .inr (.inr (.inl ⟨rfl, zf, zs⟩))
  · have hins : ins T d P.1 = [nd 1 true] := by unfold ins; split_ifs; rfl
    rw [hins] at hq
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, zs, zf⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, zs⟩))))
  · have hins : ins T d P.1 = [] := by unfold ins; split_ifs; rfl
    rw [hins] at hq
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    exact .inl ⟨hq, zf, zs⟩

/-- `K`-darts after a stage: the new edges but the two ties. -/
def newK (isK : D → Bool) : D ⊕ (Fin 6 × Bool) → Bool :=
  Sum.elim isK fun p => decide (p.1 ≠ 0 ∧ p.1 ≠ 3)

/-- Signs after a stage: `b, B` carry `s_t`, `a, A` carry `-s_t`, `a', A'`
carry `-s_f`, `b', B'` carry `s_f`. -/
def newSg (T : PermutationSystem D) (d : D) (sg : D → Bool) : D ⊕ (Fin 6 × Bool) → Bool :=
  Sum.elim sg fun p => if p.1 = 1 then sg (tOf T d) else if p.1 = 2 then !sg (tOf T d)
    else if p.1 = 4 then !sg (fOf T d) else if p.1 = 5 then sg (fOf T d) else true

/-- Row indices after a stage: `ρ` is `r`, `ρ'` is `r'`, `ϖ₂` is at the hub. -/
def newRowIdx (d : D) (rowIdx : D → ℕ) (r r' : ℕ) : D ⊕ (Fin 6 × Bool) → ℕ :=
  Sum.elim rowIdx fun p => if p.1 = 4 ∨ p.1 = 5 then r' else if p.1 = 3 ∧ p.2 = false then rowIdx d
    else r

section Assemble

variable {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D} {d w : D}
  {R : List D} {vc : D → ℕ} {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ} {r r' : ℕ}

/-- The stage keeps the edge data of old darts. -/
theorem edgeOf_stage_inl (z : D) :
    edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) (.inl z) =
      edgeOf T rowIdx sg z := by
  simp [edgeOf, st_right_stage, newRowIdx, newSg]

/-- The new vertex labelling keeps the label of an old dart outside the vertex of `t`. -/
theorem newVc_inl_of_ne (hvc : ∀ a b, T.left.SameCycle a b ↔ vc a = vc b) {z : D}
    (hz : vc z ≠ vc (tOf T d)) : newVc T d bm vc nx (.inl z) = vc z := by
  have h1 : z ≠ fOf T d := fun e => hz (by rw [e]; exact (hvc _ _).mp (sameCycle_fOf T d))
  have h2 : z ≠ tOf T d := fun e => hz (by rw [e])
  simp [newVc, h1, h2]

/-- The `K`-darts of an old vertex away from the column of the stage. -/
theorem char_old (I : Inv T row o bm d (w :: R))
    (hvc : ∀ a b, T.left.SameCycle a b ↔ vc a = vc b) (hnx : ∀ z, vc z < nx) {c : D}
    (hc : vc c ≠ vc (tOf T d)) (hrc : row c = false) (z' : D ⊕ (Fin 6 × Bool)) :
    (newK isK z' = true ∧ newVc T d bm vc nx z' = vc c) ↔
      ∃ z, z' = .inl z ∧ isK z = true ∧ vc z = vc c := by
  have hrow : ∀ a b, vc a = vc b → row a = row b := fun a b e =>
    ThreadWalk.row_of_sameCycle I.hrow ((hvc a b).mpr e)
  have hcn := hnx c
  rcases z' with z | ⟨i, s⟩
  · constructor
    · rintro ⟨hk, hv⟩
      by_cases hz : vc z = vc (tOf T d)
      · exfalso
        by_cases hft' : z = fOf T d ∨ z = tOf T d
        · simp [newVc, hft'] at hv; omega
        · simp [newVc, hft'] at hv; exact hc (hv ▸ hz)
      · exact ⟨z, rfl, hk, (newVc_inl_of_ne hvc hz).symm.trans hv⟩
    · rintro ⟨z0, e, hk, hv⟩
      cases e
      exact ⟨hk, (newVc_inl_of_ne hvc (hv ▸ hc)).trans hv⟩
  · constructor
    · rintro ⟨hk, hv⟩
      exfalso
      fin_cases i <;> cases s <;> simp [newK, newVc] at hk hv
      all_goals first
        | omega
        | (cases hb : bm with
            | none => simp [hb] at hv; omega
            | some b0 =>
              simp [hb] at hv
              have := hrow _ _ hv
              rw [hrc, (I.last b0 hb).2.1] at this
              exact Bool.noConfusion this)
    · rintro ⟨_, e, _⟩; cases e

/-- The first dart of a new future transition. -/
theorem first_forms (I : Inv T row o bm d (w :: R))
    {q : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))}
    (hq : q ∈ pairs (expandAll Sum.inl (ins T d) (w :: R))) :
    ∃ P ∈ pairs (w :: R),
      (q.1 = .inl P.1 ∧ zOf (stage T d bm) q.1 = .inl (zOf T P.1) ∧
        (zOf T P.1 ≠ fOf T d → zOf T P.1 ≠ T.left (tOf T d) → q.2 = .inl P.2)) ∨
      (q.1 = nd 4 true ∧ zOf (stage T d bm) q.1 = nd 5 false ∧ zOf T P.1 = fOf T d) ∨
      (q.1 = nd 1 true ∧ zOf (stage T d bm) q.1 = nd 2 false ∧ zOf T P.1 = T.left (tOf T d)) := by
  obtain ⟨P, hP, hf⟩ := pair_forms hq
  have zu := zOf_stage_inl (bm := bm) (I.kept_fst hP)
  refine ⟨P, hP, ?_⟩
  rcases hf with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · exact .inl ⟨rfl, zu, fun _ _ => rfl⟩
  · exact .inl ⟨rfl, zu, fun h => absurd h1 h⟩
  · exact .inr (.inl ⟨rfl, zOf_stage_a', h1⟩)
  · exact .inr (.inl ⟨rfl, zOf_stage_a', h1⟩)
  · exact .inl ⟨rfl, zu, fun _ h => absurd h1 h⟩
  · exact .inr (.inr ⟨rfl, zOf_stage_b, h1⟩)

/-- **The column parts after a stage**, given the two new parts (`c` and
`c^L`) at the head of the list: the old parts away from the column of the
stage keep their darts. -/
theorem PInv.stage_of_heads (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {l₁ l₂ : List (D × Thread.Part ι κ)} {q : D × Thread.Part ι κ}
    (P : PInv T row o vc nx isK sg rowIdx (l₁ ++ q :: l₂) d (w :: R)) (hvq : vc q.1 = vc (tOf T d))
    {R' : List (D ⊕ (Fin 6 × Bool))} (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R')
    (p' pL : Thread.Part ι κ)
    (heads : ∀ q' ∈ [((nd 5 false : D ⊕ (Fin 6 × Bool)), p'), (.inl (tOf T d), pL)],
      (∃ Lz : List (D ⊕ (Fin 6 × Bool)), Lz.Nodup ∧
        (∀ z, z ∈ Lz ↔ newK isK z = true ∧ newVc T d bm vc nx z = newVc T d bm vc nx q'.1) ∧
        (Lz.map (edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg))).Perm
          (partEdges q'.2)) ∧
      ((∃ col fld es, q'.2 = .trunk col fld es) → ∀ z z', newK isK z = true → newK isK z' = true →
        newVc T d bm vc nx z = newVc T d bm vc nx q'.1 →
        newVc T d bm vc nx z' = newVc T d bm vc nx q'.1 →
        ThreadWalk.newO T d o z = ThreadWalk.newO T d o z' → z = z') ∧
      (∀ col fz e₁ e₂ e₃ e₄, q'.2 = .empty col fz e₁ e₂ e₃ e₄ →
        ∃ z₁ z₂ z₃ z₄ : D ⊕ (Fin 6 × Bool),
          (∀ z, (newK isK z = true ∧ newVc T d bm vc nx z = newVc T d bm vc nx q'.1) ↔
            (z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄)) ∧ [z₁, z₂, z₃, z₄].Nodup ∧
          edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) z₁ = e₁ ∧
          edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) z₂ = e₂ ∧
          edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) z₃ = e₃ ∧
          edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) z₄ = e₄ ∧
          ThreadWalk.newO T d o z₁ = ThreadWalk.newO T d o z₂ ∧
          ThreadWalk.newO T d o z₃ = ThreadWalk.newO T d o z₄ ∧
          (fz = false → ThreadWalk.newO T d o z₁ ≠ ThreadWalk.newO T d o z₃) ∧
          (fz = true → ∀ p ∈ pairs (.inl w :: R'),
            newVc T d bm vc nx (zOf (stage T d bm) p.1) ≠ newVc T d bm vc nx q'.1)) ∧
      (∀ p ∈ pairs (.inl w :: R'), (∃ col fz e₁ e₂ e₃ e₄, q'.2 = .empty col fz e₁ e₂ e₃ e₄) →
        newVc T d bm vc nx (zOf (stage T d bm) p.1) = newVc T d bm vc nx q'.1 →
        ThreadWalk.newO T d o ((stage T d bm).right p.2) =
          ThreadWalk.newO T d o (zOf (stage T d bm) p.1))) :
    PInv (stage T d bm) (ThreadWalk.newRow row) (ThreadWalk.newO T d o) (newVc T d bm vc nx)
      (nx + 3) (newK isK) (newSg T d sg) (newRowIdx d rowIdx r r')
      ((nd 5 false, p') :: (.inl (tOf T d), pL) :: (l₁ ++ l₂).map fun q => (.inl q.1, q.2))
      (.inl w) R' := by
  have h := I.stage_hyp hft
  have hvt : vc (fOf T d) = vc (tOf T d) := (P.hvc _ _).mp (sameCycle_fOf T d)
  have hrowv : ∀ a b, vc a = vc b → row a = row b := fun a b e =>
    ThreadWalk.row_of_sameCycle I.hrow ((P.hvc a b).mpr e)
  have hqm : q ∈ l₁ ++ q :: l₂ := by simp
  have hold : ∀ x ∈ l₁ ++ l₂, x ∈ l₁ ++ q :: l₂ := by
    intro x hx; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
  have hdist : ∀ x ∈ l₁ ++ l₂, vc x.1 ≠ vc q.1 := by
    have hp := P.repDist
    rw [List.pairwise_append, List.pairwise_cons] at hp
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp.2.2 x hx q (by simp)
    · exact fun e => hp.2.1.1 x hx e.symm
  have hoff : ∀ x ∈ l₁ ++ l₂, vc x.1 ≠ vc (tOf T d) := fun x hx e => hdist x hx (e.trans hvq.symm)
  have hnv : ∀ x ∈ l₁ ++ l₂, newVc T d bm vc nx (.inl x.1) = vc x.1 := fun x hx =>
    newVc_inl_of_ne P.hvc (hoff x hx)
  have nB' : newVc T d bm vc nx (nd 5 false) = vc (tOf T d) := by simp [newVc]
  have nt : newVc T d bm vc nx (.inl (tOf T d)) = nx := by simp [newVc]
  have ht := P.hnx (tOf T d)
  have hpE : pairs (.inl w :: R') = pairs (expandAll Sum.inl (ins T d) (w :: R)) := by rw [hE]
  refine ⟨stage_sameCycle_iff h P.hvc P.hnx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- labels
    rintro (z | ⟨i, s⟩)
    · have := P.hnx z; simp only [newVc]; split_ifs <;> omega
    · have := P.hnx d
      have hm : ∀ bm' : Option D, (match bm' with | none => nx + 1 | some b0 => vc b0) < nx + 3 := by
        intro bm'; cases bm' with
        | none => simp
        | some b0 => have := P.hnx b0; simp; omega
      fin_cases i <;> cases s <;> simp [newVc] <;> first | omega | exact hm bm
  · -- `K` along edges
    rintro (z | ⟨i, s⟩)
    · simp [newK, st_right_stage, P.kR]
    · rw [st_right_stage, withNew_right_inr]; simp [newK]
  · rintro (z | ⟨i, s⟩) hk
    · simp only [newK, Sum.elim_inl] at hk
      simp [ThreadWalk.newRow, st_right_stage, P.kRow z hk]
    · rw [st_right_stage, withNew_right_inr]
      fin_cases i <;> cases s <;> simp [newK, ThreadWalk.newRow] at hk ⊢
  · -- future `K`-corners
    intro p hp
    rw [hpE] at hp
    obtain ⟨P0, hP0, hf⟩ := pair_forms hp
    have hP0' := mem_pairs_cons (w := d) hP0
    have k1 := (P.futK P0 hP0').1
    have k2 := (P.futK P0 hP0').2
    have zu := zOf_stage_inl (bm := bm) (I.kept_fst hP0)
    rcases hf with ⟨rfl, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -⟩ <;>
      simp only [zu, zOf_stage_a', zOf_stage_b, st_right_stage, withNew_right_inl,
        withNew_right_inr] <;> simp [newK, k1, k2]
  · -- representatives at columns
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
    · simp [ThreadWalk.newRow]
    · exact I.row_t
    · exact P.repCol y (hold y hy)
  · -- distinct representatives
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
    · intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · rw [nB', nt]; omega
      · rw [nB', hnv y hy]; exact fun e => hoff y hy e.symm
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [nt, hnv y hy]; have := P.hnx y.1; omega
    · have hp := P.repDist.sublist (List.Sublist.append_left (List.sublist_cons_self q l₂) l₁)
      rw [List.pairwise_map]
      exact hp.imp_of_mem fun {a b} ha hb e => by
        simp only
        rw [hnv a ha, hnv b hb]; exact e
  · -- every column `K`-dart has its part
    rintro (z | ⟨i, s⟩) hk hr
    · simp only [newK, Sum.elim_inl] at hk
      simp only [ThreadWalk.newRow, Sum.elim_inl] at hr
      obtain ⟨q0, hq0, e⟩ := P.cover z hk hr
      by_cases hz : vc z = vc (tOf T d)
      · by_cases hft' : z = fOf T d ∨ z = tOf T d
        · exact ⟨(.inl (tOf T d), pL), by simp, by rw [nt]; simp [newVc, hft']⟩
        · exact ⟨(nd 5 false, p'), by simp, by rw [nB']; simp [newVc, hft', hz]⟩
      · have hq0' : q0 ∈ l₁ ++ l₂ := by
          simp only [List.mem_append, List.mem_cons] at hq0 ⊢
          rcases hq0 with h1 | rfl | h1
          · exact .inl h1
          · exact absurd (e.symm.trans hvq) hz
          · exact .inr h1
        refine ⟨(.inl q0.1, q0.2), ?_, ?_⟩
        · simp only [List.mem_cons, List.mem_map]
          exact .inr (.inr ⟨q0, hq0', rfl⟩)
        rw [hnv q0 hq0', newVc_inl_of_ne P.hvc hz, e]
    · fin_cases i <;> cases s <;> simp [newK, ThreadWalk.newRow] at hk hr
      · exact ⟨(nd 5 false, p'), by simp, by rw [nB']; simp [newVc]⟩
      · exact ⟨(.inl (tOf T d), pL), by simp, by rw [nt]; simp [newVc]⟩
      · exact ⟨(.inl (tOf T d), pL), by simp, by rw [nt]; simp [newVc]⟩
      · exact ⟨(nd 5 false, p'), by simp, by rw [nB']; simp [newVc]⟩
  · -- edges
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
    · exact (heads _ (by simp)).1
    · exact (heads _ (by simp)).1
    · obtain ⟨Lz, hnd, hLz, hperm⟩ := P.edges y (hold y hy)
      refine ⟨Lz.map Sum.inl, hnd.map Sum.inl_injective, fun z => ?_, ?_⟩
      · rw [hnv y hy, char_old I P.hvc P.hnx (hoff y hy) (P.repCol y (hold y hy))]
        simp only [List.mem_map]
        constructor
        · rintro ⟨z0, h0, rfl⟩; exact ⟨z0, rfl, (hLz z0).mp h0⟩
        · rintro ⟨z0, rfl, h0⟩; exact ⟨z0, (hLz z0).mpr h0, rfl⟩
      · rw [List.map_map]
        have : (edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) ∘ Sum.inl) =
            edgeOf T rowIdx sg := funext fun z => edgeOf_stage_inl z
        rw [this]; exact hperm
  · -- trunks
    intro x hx htr
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
    · exact (heads _ (by simp)).2.1 htr
    · exact (heads _ (by simp)).2.1 htr
    · intro z z' hk hk' hv hv' ho
      have c := char_old I P.hvc P.hnx (bm := bm) (isK := isK) (hoff y hy) (P.repCol y (hold y hy))
      simp only at hv hv'
      rw [hnv y hy] at hv hv'
      obtain ⟨z0, rfl, k0, v0⟩ := (c z).mp ⟨hk, hv⟩
      obtain ⟨z1, rfl, k1, v1⟩ := (c z').mp ⟨hk', hv'⟩
      exact congrArg _ (P.trunkO y (hold y hy) htr z0 z1 k0 k1 v0 v1 ho)
  · -- empty parts
    intro x hx col fz e₁ e₂ e₃ e₄ hxe
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
    · exact (heads _ (by simp)).2.2.1 col fz e₁ e₂ e₃ e₄ hxe
    · exact (heads _ (by simp)).2.2.1 col fz e₁ e₂ e₃ e₄ hxe
    · obtain ⟨z₁, z₂, z₃, z₄, hz, hnd, h1, h2, h3, h4, o12, o34, hfz, hfr⟩ :=
        P.emptyO y (hold y hy) col fz e₁ e₂ e₃ e₄ hxe
      have c := char_old I P.hvc P.hnx (bm := bm) (isK := isK) (hoff y hy) (P.repCol y (hold y hy))
      refine ⟨.inl z₁, .inl z₂, .inl z₃, .inl z₄, fun z => ?_, ?_, by rw [edgeOf_stage_inl, h1],
        by rw [edgeOf_stage_inl, h2], by rw [edgeOf_stage_inl, h3], by rw [edgeOf_stage_inl, h4],
        o12, o34, hfz, ?_⟩
      · simp only
        rw [hnv y hy, c]
        constructor
        · rintro ⟨z0, rfl, h0⟩
          rcases (hz z0).mp h0 with rfl | rfl | rfl | rfl <;> simp
        · intro hz'
          rcases hz' with rfl | rfl | rfl | rfl
          · exact ⟨z₁, rfl, (hz z₁).mpr (by simp)⟩
          · exact ⟨z₂, rfl, (hz z₂).mpr (by simp)⟩
          · exact ⟨z₃, rfl, (hz z₃).mpr (by simp)⟩
          · exact ⟨z₄, rfl, (hz z₄).mpr (by simp)⟩
      · have := hnd.map (Sum.inl_injective (β := Fin 6 × Bool))
        simpa using this
      · intro hf p hp
        simp only
        rw [hnv y hy]
        rw [hpE] at hp
        obtain ⟨P0, hP0, hform⟩ := first_forms (bm := bm) I hp
        have hP0' := mem_pairs_cons (w := d) hP0
        have hyn := P.hnx y.1
        rcases hform with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e]
        · by_cases hz0 : vc (zOf T P0.1) = vc (tOf T d)
          · by_cases hft' : zOf T P0.1 = fOf T d ∨ zOf T P0.1 = tOf T d
            · simp [newVc, hft']; omega
            · simp [newVc, hft', hz0]; exact fun e => hoff y hy e.symm
          · rw [newVc_inl_of_ne P.hvc hz0]; exact hfr hf P0 hP0'
        · rw [nB']; exact fun e => hoff y hy e.symm
        · simp [newVc]; omega
  · -- future corners at empty parts
    intro p hp x hx hxe hv
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
    · exact (heads _ (by simp)).2.2.2 p hp hxe hv
    · exact (heads _ (by simp)).2.2.2 p hp hxe hv
    · simp only at hv
      rw [hnv y hy] at hv
      have hp' := hp
      rw [hpE] at hp'
      obtain ⟨P0, hP0, hform⟩ := first_forms (bm := bm) I hp'
      have hP0' := mem_pairs_cons (w := d) hP0
      have hyn := P.hnx y.1
      rcases hform with ⟨e1, e, e2⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at hv ⊢
      · by_cases hz0 : vc (zOf T P0.1) = vc (tOf T d)
        · exfalso
          by_cases hft' : zOf T P0.1 = fOf T d ∨ zOf T P0.1 = tOf T d
          · simp [newVc, hft'] at hv; omega
          · simp [newVc, hft', hz0] at hv; exact hoff y hy hv.symm
        · rw [newVc_inl_of_ne P.hvc hz0] at hv
          have n1 : zOf T P0.1 ≠ fOf T d := fun e' => hz0 (by rw [e', hvt])
          have n2 : zOf T P0.1 ≠ T.left (tOf T d) := fun e' => hz0 (by
            rw [e']; exact ThreadParts.vc_left h P.hvc _)
          rw [e2 n1 n2, st_right_stage, withNew_right_inl]
          exact P.futEmpty P0 hP0' y (hold y hy) hxe hv
      · exfalso; rw [nB'] at hv; exact hoff y hy hv.symm
      · exfalso; simp [newVc] at hv; omega

/-- The new `K`-darts of `c^L` (label `nx`): `t, A, A', f`. -/
theorem char_cl (I : Inv T row o bm d (w :: R))
    {l : List (D × Thread.Part ι κ)} (P : PInv T row o vc nx isK sg rowIdx l d (w :: R))
    (z : D ⊕ (Fin 6 × Bool)) :
    (newK isK z = true ∧ newVc T d bm vc nx z = nx) ↔
      (z = .inl (tOf T d) ∨ z = nd 2 false ∨ z = nd 4 false ∨ z = .inl (fOf T d)) := by
  have hnd := P.hnx d
  rcases z with z | ⟨i, s⟩
  · by_cases hft' : z = fOf T d ∨ z = tOf T d
    · rcases hft' with rfl | rfl
      · simp [newK, newVc, P.f_K I]
      · simp [newK, newVc, P.t_K]
    · have := P.hnx z
      simp only [not_or] at hft'
      simp [newVc, newK, hft'.1, hft'.2]; omega
  · have ht := P.hnx (tOf T d)
    fin_cases i <;> cases s <;> simp [newK, newVc] <;> (try omega)
    all_goals
      cases hb : bm with
      | none => simp
      | some b0 => have := P.hnx b0; simp; omega

/-- The new `K`-darts of `c` (label `vc t`) at a trunk stage. -/
theorem char_c (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {l : List (D × Thread.Part ι κ)} (P : PInv T row o vc nx isK sg rowIdx l d (w :: R))
    (z : D ⊕ (Fin 6 × Bool)) :
    (newK isK z = true ∧ newVc T d bm vc nx z = vc (tOf T d)) ↔
      ((∃ z0, z = .inl z0 ∧ isK z0 = true ∧ vc z0 = vc (tOf T d) ∧ z0 ≠ fOf T d ∧
        z0 ≠ tOf T d) ∨ z = nd 5 false ∨ z = nd 1 false) := by
  have h := I.stage_hyp hft
  have ht := P.hnx (tOf T d)
  rcases z with z | ⟨i, s⟩
  · by_cases hft' : z = fOf T d ∨ z = tOf T d
    · have : ¬ (nx = vc (tOf T d)) := by omega
      rcases hft' with rfl | rfl <;> simp [newK, newVc, this, hft]
    · simp only [not_or] at hft'
      simp [newK, newVc, hft'.1, hft'.2]
  · have hd := vc_d h P.hvc
    fin_cases i <;> cases s <;> simp [newK, newVc] <;> (try omega)
    all_goals
      cases hb : bm with
      | none => simp; omega
      | some b0 => simp; exact vc_b h P.hvc hb

/-- The new dart `(5, false)` has the edge data of `f` at row `r'`. -/
theorem edge_B' : edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) (nd 5 false) =
    (r', sg (fOf T d)) := by
  simp [edgeOf, st_right_stage, newRowIdx, newSg]
/-- The new dart `(1, false)` has the edge data of `t` at row `r`. -/
theorem edge_B : edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) (nd 1 false) =
    (r, sg (tOf T d)) := by
  simp [edgeOf, st_right_stage, newRowIdx, newSg]
/-- The new dart `(2, false)` has the flipped edge data of `t` at row `r`. -/
theorem edge_A : edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) (nd 2 false) =
    (r, !sg (tOf T d)) := by
  simp [edgeOf, st_right_stage, newRowIdx, newSg]
/-- The new dart `(4, false)` has the flipped edge data of `f` at row `r'`. -/
theorem edge_A' : edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) (nd 4 false) =
    (r', !sg (fOf T d)) := by
  simp [edgeOf, st_right_stage, newRowIdx, newSg]

/-- The future corners at `c^L` are its matched pairs. -/
theorem futEmpty_cL (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {l : List (D × Thread.Part ι κ)} (P : PInv T row o vc nx isK sg rowIdx l d (w :: R))
    {R' : List (D ⊕ (Fin 6 × Bool))} (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R')
    (p : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))) (hp : p ∈ pairs (.inl w :: R'))
    (hv : newVc T d bm vc nx (zOf (stage T d bm) p.1) = nx) :
    ThreadWalk.newO T d o ((stage T d bm).right p.2) =
      ThreadWalk.newO T d o (zOf (stage T d bm) p.1) := by
  rw [← hE] at hp
  obtain ⟨P0, hP0, hf⟩ := pair_forms hp
  have hP0' := mem_pairs_cons (w := d) hP0
  have zu := zOf_stage_inl (bm := bm) (I.kept_fst hP0)
  have htr : T.left (T.right P0.2) = zOf T P0.1 := I.chain P0 hP0'
  have hnz := I.zOf_ne_t hP0
  have ht := P.hnx (tOf T d)
  rcases hf with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · exfalso
    simp only [zu] at hv
    have : ¬ (zOf T P0.1 = fOf T d ∨ zOf T P0.1 = tOf T d) := by tauto
    have hn := P.hnx (zOf T P0.1)
    simp [newVc, this] at hv; omega
  · simp only [zu, st_right_stage, withNew_right_inr, h1]
    simp [ThreadWalk.newO]
  · exfalso; simp only [zOf_stage_a'] at hv; simp [newVc] at hv; omega
  · exfalso; simp only [zOf_stage_a'] at hv; simp [newVc] at hv; omega
  · exfalso
    simp only [zu, h1] at hv
    have hst : T.left (tOf T d) ≠ tOf T d := fun e => hft (by
      simp only [fOf]; rw [Equiv.symm_apply_eq]; exact e.symm)
    have hsf : T.left (tOf T d) ≠ fOf T d := fun e => h2 (h1.trans e)
    simp [newVc, hst, hsf] at hv
    have := P.hnx (T.left (tOf T d)); omega
  · have hg : T.right P0.2 = tOf T d := t_eq_of_left (htr.trans h1)
    simp only [zOf_stage_b, st_right_stage, withNew_right_inl, hg]
    simp [ThreadWalk.newO]

/-- **The parts after a stage at a trunk**. -/
theorem PInv.stage_trunk (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {l₁ l₂ : List (D × Thread.Part ι κ)} {q : D × Thread.Part ι κ}
    (P : PInv T row o vc nx isK sg rowIdx (l₁ ++ q :: l₂) d (w :: R)) (hvq : vc q.1 = vc (tOf T d))
    {col : κ} {fld : ι → ℂ} {es : List Thread.Edge} (hp : q.2 = .trunk col fld es)
    {R' : List (D ⊕ (Fin 6 × Bool))} (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R') :
    PInv (stage T d bm) (ThreadWalk.newRow row) (ThreadWalk.newO T d o) (newVc T d bm vc nx)
      (nx + 3) (newK isK) (newSg T d sg) (newRowIdx d rowIdx r r')
      ((nd 5 false, .trunk col fld ((es.erase (edgeOf T rowIdx sg (fOf T d))).erase
          (edgeOf T rowIdx sg (tOf T d)) ++
          [(r', (edgeOf T rowIdx sg (fOf T d)).2), (r, (edgeOf T rowIdx sg (tOf T d)).2)])) ::
        (.inl (tOf T d), .empty col false (edgeOf T rowIdx sg (tOf T d))
          (r, !(edgeOf T rowIdx sg (tOf T d)).2) (r', !(edgeOf T rowIdx sg (fOf T d)).2)
          (edgeOf T rowIdx sg (fOf T d))) ::
        (l₁ ++ l₂).map fun q => (.inl q.1, q.2))
      (.inl w) R' := by
  have hqm : q ∈ l₁ ++ q :: l₂ := by simp
  have hvf : vc (fOf T d) = vc (tOf T d) := (P.hvc _ _).mp (sameCycle_fOf T d)
  have nB' : newVc T d bm vc nx (nd 5 false) = vc (tOf T d) := by simp [newVc]
  have nt : newVc T d bm vc nx (.inl (tOf T d)) = nx := by simp [newVc]
  have htK := P.t_K
  have hfK := P.f_K I
  have hinj : ∀ z z', isK z = true → isK z' = true → vc z = vc (tOf T d) →
      vc z' = vc (tOf T d) → o z = o z' → z = z' := fun z z' k k' v v' e =>
    P.trunkO q hqm ⟨col, fld, es, hp⟩ z z' k k' (v.trans hvq.symm) (v'.trans hvq.symm) e
  have hoft : o (fOf T d) ≠ o (tOf T d) := fun e => hft (hinj _ _ hfK htK hvf rfl e)
  refine PInv.stage_of_heads I hft P hvq hE _ _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · -- the trunk `c`
    obtain ⟨Lz, hnd, hLz, hperm⟩ := P.edges q hqm
    rw [hp] at hperm
    simp only [partEdges] at hperm
    have hf : fOf T d ∈ Lz := (hLz _).mpr ⟨hfK, hvf.trans hvq.symm⟩
    have ht : tOf T d ∈ Lz := (hLz _).mpr ⟨htK, hvq.symm⟩
    have ht' : tOf T d ∈ Lz.erase (fOf T d) := (List.mem_erase_of_ne (Ne.symm hft)).mpr ht
    refine ⟨⟨((Lz.erase (fOf T d)).erase (tOf T d)).map Sum.inl ++ [nd 5 false, nd 1 false], ?_, ?_,
      ?_⟩, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨((hnd.erase _).erase _).map Sum.inl_injective, by simp, ?_⟩
      intro a ha b hb e
      subst e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      simp at hb
    · intro z
      simp only
      rw [nB', char_c I hft P]
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨z0, h0, rfl⟩ | rfl | rfl)
        · left
          have h1 := List.mem_of_mem_erase h0
          have h2 := List.mem_of_mem_erase h1
          obtain ⟨k0, v0⟩ := (hLz z0).mp h2
          refine ⟨z0, rfl, k0, v0.trans hvq, fun e => ?_, fun e => ?_⟩
          · subst e; exact ((hnd.erase _).mem_erase_iff.mp h0).2 |> fun h =>
              (hnd.mem_erase_iff.mp h).1 rfl
          · subst e; exact (((hnd.erase _).mem_erase_iff.mp h0).1) rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · rintro (⟨z0, rfl, k0, v0, n1, n2⟩ | rfl | rfl)
        · left
          refine ⟨z0, ?_, rfl⟩
          rw [(hnd.erase _).mem_erase_iff, hnd.mem_erase_iff]
          exact ⟨n2, n1, (hLz z0).mpr ⟨k0, v0.trans hvq.symm⟩⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · simp only [partEdges, List.map_append, List.map_map, List.map_cons, List.map_nil]
      have hc : (edgeOf (stage T d bm) (newRowIdx d rowIdx r r') (newSg T d sg) ∘ Sum.inl) =
          edgeOf T rowIdx sg := funext fun z => edgeOf_stage_inl z
      rw [hc, edge_B', edge_B]
      refine List.Perm.append_right _ ?_
      exact (perm_map_erase _ ht').trans
        (((perm_map_erase _ hf).erase _).trans ((hperm.erase _).erase _))
    · intro _ z z' hk hk' hv hv' ho
      simp only at hv hv'
      rw [nB'] at hv hv'
      have oB' : ThreadWalk.newO T d o (nd 5 false) = o (fOf T d) := by simp [ThreadWalk.newO]
      have oB : ThreadWalk.newO T d o (nd 1 false) = o (tOf T d) := by simp [ThreadWalk.newO]
      have oI : ∀ z0, ThreadWalk.newO T d o (.inl z0) = o z0 := fun _ => rfl
      rcases (char_c I hft P z).mp ⟨hk, hv⟩ with ⟨z0, rfl, k0, v0, n0, m0⟩ | rfl | rfl <;>
      rcases (char_c I hft P z').mp ⟨hk', hv'⟩ with ⟨z1, rfl, k1, v1, n1, m1⟩ | rfl | rfl <;>
      simp only [oB', oB, oI] at ho
      · exact congrArg _ (hinj _ _ k0 k1 v0 v1 ho)
      · exact absurd (hinj _ _ k0 hfK v0 hvf ho) n0
      · exact absurd (hinj _ _ k0 htK v0 rfl ho) m0
      · exact absurd (hinj _ _ hfK k1 hvf v1 ho) (Ne.symm n1)
      · rfl
      · exact absurd ho hoft
      · exact absurd (hinj _ _ htK k1 rfl v1 ho) (Ne.symm m1)
      · exact absurd ho.symm hoft
      · rfl
    · intro col' fz e₁ e₂ e₃ e₄ he
      exact absurd he (by simp)
    · intro p _ hex
      obtain ⟨_, _, _, _, _, _, he⟩ := hex
      exact absurd he (by simp)
  · -- the empty part `c^L`
    have oI : ∀ z0, ThreadWalk.newO T d o (.inl z0) = o z0 := fun _ => rfl
    have oA : ThreadWalk.newO T d o (nd 2 false) = o (tOf T d) := by simp [ThreadWalk.newO]
    have oA' : ThreadWalk.newO T d o (nd 4 false) = o (fOf T d) := by simp [ThreadWalk.newO]
    have hnd4 : [(.inl (tOf T d) : D ⊕ (Fin 6 × Bool)), nd 2 false, nd 4 false, .inl (fOf T d)].Nodup := by
      simp [Ne.symm hft]
    have hch : ∀ z, (newK isK z = true ∧ newVc T d bm vc nx z = newVc T d bm vc nx (.inl (tOf T d))) ↔
        (z = .inl (tOf T d) ∨ z = nd 2 false ∨ z = nd 4 false ∨ z = .inl (fOf T d)) := by
      intro z; rw [nt]; exact char_cl I P z
    refine ⟨⟨[.inl (tOf T d), nd 2 false, nd 4 false, .inl (fOf T d)], hnd4, fun z => ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hch]; simp
    · simp only [partEdges, List.map_cons, List.map_nil, edgeOf_stage_inl, edge_A, edge_A']
      exact List.Perm.refl _
    · rintro ⟨_, _, _, he⟩; exact absurd he (by simp)
    · intro col' fz e₁ e₂ e₃ e₄ he
      simp only [Thread.Part.empty.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨.inl (tOf T d), nd 2 false, nd 4 false, .inl (fOf T d), hch, hnd4,
        edgeOf_stage_inl _, edge_A, edge_A', edgeOf_stage_inl _, by rw [oI, oA], by rw [oA', oI],
        fun _ => by rw [oI, oA']; exact Ne.symm hoft, fun h => by cases h⟩
    · intro p hp _ hv
      rw [nt] at hv
      exact futEmpty_cL I hft P hE p hp hv

/-- **The parts after a stage at an empty part**: the part left keeps the
other matched pair and receives `B', B`; the new part `c^L` is frozen. -/
theorem PInv.stage_empty (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {l₁ l₂ : List (D × Thread.Part ι κ)} {q : D × Thread.Part ι κ}
    (P : PInv T row o vc nx isK sg rowIdx (l₁ ++ q :: l₂) d (w :: R)) (hvq : vc q.1 = vc (tOf T d))
    {col : κ} {fz : Bool} {e₁ e₂ e₃ e₄ : Thread.Edge} (hp : q.2 = .empty col fz e₁ e₂ e₃ e₄)
    {y₁ y₂ : D} (hy : ∀ z, (isK z = true ∧ vc z = vc q.1) ↔
        (z = y₁ ∨ z = y₂ ∨ z = fOf T d ∨ z = tOf T d))
    (hnd : [y₁, y₂, fOf T d, tOf T d].Nodup) (o12 : o y₁ = o y₂) (o1f : o y₁ ≠ o (fOf T d))
    (hoft : o (fOf T d) = o (tOf T d))
    {R' : List (D ⊕ (Fin 6 × Bool))} (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R') :
    PInv (stage T d bm) (ThreadWalk.newRow row) (ThreadWalk.newO T d o) (newVc T d bm vc nx)
      (nx + 3) (newK isK) (newSg T d sg) (newRowIdx d rowIdx r r')
      ((nd 5 false, .empty col false (edgeOf T rowIdx sg y₁) (edgeOf T rowIdx sg y₂)
          (r', (edgeOf T rowIdx sg (fOf T d)).2) (r, (edgeOf T rowIdx sg (tOf T d)).2)) ::
        (.inl (tOf T d), .empty col true (edgeOf T rowIdx sg (tOf T d))
          (r, !(edgeOf T rowIdx sg (tOf T d)).2) (r', !(edgeOf T rowIdx sg (fOf T d)).2)
          (edgeOf T rowIdx sg (fOf T d))) ::
        (l₁ ++ l₂).map fun q => (.inl q.1, q.2))
      (.inl w) R' := by
  have hqm : q ∈ l₁ ++ q :: l₂ := by simp
  have nB' : newVc T d bm vc nx (nd 5 false) = vc (tOf T d) := by simp [newVc]
  have nt : newVc T d bm vc nx (.inl (tOf T d)) = nx := by simp [newVc]
  have ht := P.hnx (tOf T d)
  have oI : ∀ z0, ThreadWalk.newO T d o (.inl z0) = o z0 := fun _ => rfl
  have oA : ThreadWalk.newO T d o (nd 2 false) = o (tOf T d) := by simp [ThreadWalk.newO]
  have oA' : ThreadWalk.newO T d o (nd 4 false) = o (fOf T d) := by simp [ThreadWalk.newO]
  have oB' : ThreadWalk.newO T d o (nd 5 false) = o (fOf T d) := by simp [ThreadWalk.newO]
  have oB : ThreadWalk.newO T d o (nd 1 false) = o (tOf T d) := by simp [ThreadWalk.newO]
  -- no insertion at a matched pair
  have hnb : ∀ Q ∈ pairs (w :: R), zOf T Q.1 ≠ fOf T d ∧ zOf T Q.1 ≠ T.left (tOf T d) := by
    intro Q hQ
    have heq : o (T.right (d, w).2) = o (zOf T (d, w).1) := by
      simp only; rw [I.right_w]; exact hoft
    have hne : T.right (d, w).2 ≠ zOf T (d, w).1 := by simp only; rw [I.right_w]; exact hft
    have := I.nb (d, w) (by simp) heq hne Q (mem_pairs_cons hQ)
    simp only [I.right_w] at this
    exact this
  have hU : ∀ p ∈ pairs (.inl w :: R'), ∃ P0 ∈ pairs (w :: R),
      p = (.inl P0.1, .inl P0.2) ∧ zOf T P0.1 ≠ fOf T d ∧ zOf T P0.1 ≠ T.left (tOf T d) := by
    intro p hp
    rw [← hE] at hp
    obtain ⟨P0, hP0, hf⟩ := pair_forms hp
    obtain ⟨n1, n2⟩ := hnb P0 hP0
    refine ⟨P0, hP0, ?_⟩
    rcases hf with h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩
    · exact h
    all_goals first | exact absurd h n1 | exact absurd h n2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n12, n1f, n1t⟩, ⟨n2f, n2t⟩, nft, -⟩ := hnd
  have hch : ∀ z, (newK isK z = true ∧ newVc T d bm vc nx z = vc (tOf T d)) ↔
      (z = .inl y₁ ∨ z = .inl y₂ ∨ z = nd 5 false ∨ z = nd 1 false) := by
    intro z
    rw [char_c I hft P]
    constructor
    · rintro (⟨z0, rfl, k0, v0, m1, m2⟩ | rfl | rfl)
      · rcases (hy z0).mp ⟨k0, v0.trans hvq.symm⟩ with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact absurd rfl m1
        · exact absurd rfl m2
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨k, v⟩ := (hy y₁).mpr (.inl rfl)
        exact .inl ⟨y₁, rfl, k, v.trans hvq, n1f, n1t⟩
      · obtain ⟨k, v⟩ := (hy y₂).mpr (.inr (.inl rfl))
        exact .inl ⟨y₂, rfl, k, v.trans hvq, n2f, n2t⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have hnd' : [(.inl y₁ : D ⊕ (Fin 6 × Bool)), .inl y₂, nd 5 false, nd 1 false].Nodup := by
    simp [n12]
  have hchL : ∀ z, (newK isK z = true ∧ newVc T d bm vc nx z = nx) ↔
      (z = .inl (tOf T d) ∨ z = nd 2 false ∨ z = nd 4 false ∨ z = .inl (fOf T d)) :=
    char_cl I P
  have hndL : [(.inl (tOf T d) : D ⊕ (Fin 6 × Bool)), nd 2 false, nd 4 false, .inl (fOf T d)].Nodup := by
    simp [Ne.symm hft]
  -- no future corner at `c^L`
  have hnoL : ∀ p ∈ pairs (.inl w :: R'), newVc T d bm vc nx (zOf (stage T d bm) p.1) ≠ nx := by
    intro p hp
    obtain ⟨P0, hP0, rfl, n1, _⟩ := hU p hp
    rw [zOf_stage_inl (I.kept_fst hP0)]
    have hn0 := I.zOf_ne_t hP0
    have := P.hnx (zOf T P0.1)
    simp [newVc, n1, hn0]; omega
  refine PInv.stage_of_heads I hft P hvq hE _ _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨⟨[.inl y₁, .inl y₂, nd 5 false, nd 1 false], hnd', fun z => ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only; rw [nB', hch]; simp
    · simp only [partEdges, List.map_cons, List.map_nil, edgeOf_stage_inl, edge_B', edge_B]
      exact List.Perm.refl _
    · rintro ⟨_, _, _, he⟩; exact absurd he (by simp)
    · intro col' fz' f₁ f₂ f₃ f₄ he
      simp only [Thread.Part.empty.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨.inl y₁, .inl y₂, nd 5 false, nd 1 false, fun z => by simp only; rw [nB', hch], hnd',
        edgeOf_stage_inl _, edgeOf_stage_inl _, edge_B', edge_B, by rw [oI, oI, o12],
        by rw [oB', oB, hoft], fun _ => by rw [oI, oB']; exact o1f, fun h => by cases h⟩
    · intro p hpp _ hv
      simp only at hv
      rw [nB'] at hv
      obtain ⟨P0, hP0, rfl, n1, n2⟩ := hU p hpp
      have hP0' := mem_pairs_cons (w := d) hP0
      rw [zOf_stage_inl (I.kept_fst hP0)] at hv ⊢
      have hn0 := I.zOf_ne_t hP0
      have hv' : vc (zOf T P0.1) = vc (tOf T d) := by
        by_contra hc
        rw [newVc_inl_of_ne P.hvc hc] at hv; exact hc hv
      simp only [st_right_stage, withNew_right_inl, oI]
      exact P.futEmpty P0 hP0' q hqm ⟨col, fz, e₁, e₂, e₃, e₄, hp⟩ (hv'.trans hvq.symm)
  · refine ⟨⟨[.inl (tOf T d), nd 2 false, nd 4 false, .inl (fOf T d)], hndL, fun z => ?_, ?_⟩, ?_,
      ?_, ?_⟩
    · simp only; rw [nt, hchL]; simp
    · simp only [partEdges, List.map_cons, List.map_nil, edgeOf_stage_inl, edge_A, edge_A']
      exact List.Perm.refl _
    · rintro ⟨_, _, _, he⟩; exact absurd he (by simp)
    · intro col' fz' f₁ f₂ f₃ f₄ he
      simp only [Thread.Part.empty.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨.inl (tOf T d), nd 2 false, nd 4 false, .inl (fOf T d),
        fun z => by simp only; rw [nt, hchL], hndL, edgeOf_stage_inl _, edge_A, edge_A',
        edgeOf_stage_inl _, by rw [oI, oA], by rw [oA', oI], fun h => absurd h (by decide),
        fun _ p hpp => by simp only; rw [nt]; exact hnoL p hpp⟩
    · intro p hp _ hv
      simp only at hv
      rw [nt] at hv
      exact absurd hv (hnoL p hp)

/-- **A stage on the parts**: a step of the part network and the part
invariant after the stage. -/
theorem PInv.stage (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {VL : List (D × Thread.Part ι κ)} (P : PInv T row o vc nx isK sg rowIdx VL d (w :: R))
    {R' : List (D ⊕ (Fin 6 × Bool))} (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R') :
    ∃ VL' : List ((D ⊕ (Fin 6 × Bool)) × Thread.Part ι κ),
      Thread.Step (VL.map Prod.snd) (VL'.map Prod.snd) (edgeOf T rowIdx sg (fOf T d))
        (edgeOf T rowIdx sg (tOf T d)) r r' ∧
      PInv (stage T d bm) (ThreadWalk.newRow row) (ThreadWalk.newO T d o) (newVc T d bm vc nx)
        (nx + 3) (newK isK) (newSg T d sg) (newRowIdx d rowIdx r r') VL' (.inl w) R' ∧
      ∃ (l₁ l₂ : List (D × Thread.Part ι κ)) (q : D × Thread.Part ι κ) (p' pL : Thread.Part ι κ),
        VL = l₁ ++ q :: l₂ ∧ vc q.1 = vc (tOf T d) ∧ partCol p' = partCol q.2 ∧
        partCol pL = partCol q.2 ∧
        VL' = (nd 5 false, p') :: (.inl (tOf T d), pL) :: (l₁ ++ l₂).map fun q => (.inl q.1, q.2) := by
  obtain ⟨q, hq, hvq⟩ := P.locate I
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
  rcases hp : q.2 with ⟨col, fld, es⟩ | ⟨col, fz, e₁, e₂, e₃, e₄⟩
  · refine ⟨_, ?_, P.stage_trunk (r := r) (r' := r') I hft hvq hp hE,
      l₁, l₂, q, _, _, rfl, hvq, by simp [partCol, hp], by simp [partCol, hp], rfl⟩
    simpa [List.map_cons, List.map_map, Function.comp_def] using P.step_trunk I hft hvq hp r r'
  · obtain ⟨y₁, y₂, hy, hnd, o12, o1f, hoft, hstep⟩ := P.step_empty I hft hvq hp r r'
    refine ⟨_, ?_, P.stage_empty (r := r) (r' := r') I hft hvq hp hy hnd o12 o1f hoft hE,
      l₁, l₂, q, _, _, rfl, hvq, by simp [partCol, hp], by simp [partCol, hp], rfl⟩
    simpa [List.map_cons, List.map_map, Function.comp_def] using hstep

/-- **A pass on the parts**: nothing changes but the future. -/
theorem PInv.pass {VL : List (D × Thread.Part ι κ)}
    (P : PInv T row o vc nx isK sg rowIdx VL d (w :: R)) :
    PInv T row o vc nx isK sg rowIdx VL w R := by
  have hsub : ∀ p ∈ pairs (w :: R), p ∈ pairs (d :: w :: R) := fun p hp => mem_pairs_cons hp
  refine ⟨P.hvc, P.hnx, P.kR, P.kRow, fun p hp => P.futK p (hsub p hp), P.repCol, P.repDist,
    P.cover, P.edges, P.trunkO, ?_, fun p hp => P.futEmpty p (hsub p hp)⟩
  intro x hx col fz e₁ e₂ e₃ e₄ he
  obtain ⟨z₁, z₂, z₃, z₄, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    P.emptyO x hx col fz e₁ e₂ e₃ e₄ he
  exact ⟨z₁, z₂, z₃, z₄, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    fun h p hp => a10 h p (hsub p hp)⟩

end Assemble

end Parts

end SymPlGH.Hardness.Sorted.ThreadParts
