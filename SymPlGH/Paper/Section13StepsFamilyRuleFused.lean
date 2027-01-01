module

public import SymPlGH.Paper.Section13StepsFamilyRuleSym
public import SymPlGH.Evaluation.Frames.CodeLibrary
public import SymPlGH.Evaluation.Frames.FusedLabels

/-!
# Several label wires: the passages of a family have the shared properties (Lemma 13.17)

The label wires of a family `F` are placed in the label set `Pt = Σ s, X s`, the kind of a label
being its code. Their passages form the fused self-passage `F.fR` of `Pt`, which acts as `cross s t` on
a label of the code `s` and one of the code `t`. It has the shared properties of the passages of a
family (`fR_isSymmetryK`): those of a self-passage of one wire, from the laws of a code
(`selfPorts_isSymmetry`), and `s (1_k ⊗ v) = v ⊗ 1_k` for the vector of each kind, because it carries
the labels of the kinds `s, t` to labels of the kinds `t, s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv Matrix SymPlGH.Paper.Coordinates SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Matrix

section Juxt

variable {X : Type} [Fintype X] [DecidableEq X]

theorem juxt_one_one_right_apply (M : Mat X 2 2) (y x : Fin 3 → X) :
    juxt M (1 : Mat X 1 1) y x = if y 2 = x 2 then M ![y 0, y 1] ![x 0, x 1] else 0 := by
  rw [juxt_apply, Matrix.one_apply]
  have e1 : (fun i : Fin 2 => y (Fin.castAdd 1 i)) = ![y 0, y 1] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i : Fin 2 => x (Fin.castAdd 1 i)) = ![x 0, x 1] := by
    funext i; fin_cases i <;> rfl
  have e3 : ((fun i : Fin 1 => y (Fin.natAdd 2 i)) = fun i => x (Fin.natAdd 2 i)) ↔ y 2 = x 2 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [e1, e2]
  by_cases h : y 2 = x 2
  · rw [if_pos (e3.2 h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (e3.1 h')), if_neg h, mul_zero]

theorem juxt_one_one_left_apply (M : Mat X 2 2) (y x : Fin 3 → X) :
    juxt (1 : Mat X 1 1) M y x = if y 0 = x 0 then M ![y 1, y 2] ![x 1, x 2] else 0 := by
  rw [juxt_apply, Matrix.one_apply]
  have e1 : (fun i : Fin 2 => y (Fin.natAdd 1 i)) = ![y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i : Fin 2 => x (Fin.natAdd 1 i)) = ![x 1, x 2] := by
    funext i; fin_cases i <;> rfl
  have e3 : ((fun i : Fin 1 => y (Fin.castAdd 2 i)) = fun i => x (Fin.castAdd 2 i)) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [e1, e2]
  by_cases h : y 0 = x 0
  · rw [if_pos (e3.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (e3.1 h')), if_neg h, zero_mul]

theorem localize_zero_eq_juxt (M : Mat X 2 2) :
    SymPlGH.CopyPartition.localizeMatrix (adjacentWirePorts (0 : Fin 2)) M = juxt M (1 : Mat X 1 1) := by
  ext y x
  rw [localizeMatrix_apply, juxt_one_one_right_apply]
  have hoff : EqualOffPorts (adjacentWirePorts (0 : Fin 2)) y x ↔ y 2 = x 2 := by
    constructor
    · intro h; exact h 2 (by
        rintro ⟨p, hp⟩
        have := congrArg Fin.val hp
        simp [adjacentWirePorts] at this; omega)
    · intro h j hj
      have : j = 2 := by
        by_contra hne
        have hne' : j.val ≠ 2 := fun h => hne (Fin.ext h)
        exact hj ⟨⟨j.val, by have := j.isLt; omega⟩, Fin.ext (by simp [adjacentWirePorts])⟩
      rw [this]; exact h
  have hy : y ∘ adjacentWirePorts (0 : Fin 2) = ![y 0, y 1] := by
    funext p; fin_cases p <;> rfl
  have hx : x ∘ adjacentWirePorts (0 : Fin 2) = ![x 0, x 1] := by
    funext p; fin_cases p <;> rfl
  rw [hy, hx]
  by_cases h : y 2 = x 2
  · rw [if_pos (hoff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hoff.1 h')), if_neg h]

theorem localize_one_eq_juxt (M : Mat X 2 2) :
    SymPlGH.CopyPartition.localizeMatrix (adjacentWirePorts (1 : Fin 2)) M = juxt (1 : Mat X 1 1) M := by
  ext y x
  rw [localizeMatrix_apply, juxt_one_one_left_apply]
  have hoff : EqualOffPorts (adjacentWirePorts (1 : Fin 2)) y x ↔ y 0 = x 0 := by
    constructor
    · intro h; exact h 0 (by
        rintro ⟨p, hp⟩
        have := congrArg Fin.val hp
        simp [adjacentWirePorts] at this)
    · intro h j hj
      have : j = 0 := by
        by_contra hne
        exact hj ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by
          simp [adjacentWirePorts]; have : j.val ≠ 0 := fun h => hne (Fin.ext h); omega)⟩
      rw [this]; exact h
  have hy : y ∘ adjacentWirePorts (1 : Fin 2) = ![y 1, y 2] := by
    funext p; fin_cases p <;> rfl
  have hx : x ∘ adjacentWirePorts (1 : Fin 2) = ![x 1, x 2] := by
    funext p; fin_cases p <;> rfl
  rw [hy, hx]
  by_cases h : y 0 = x 0
  · rw [if_pos (hoff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hoff.1 h')), if_neg h]

theorem one_one_apply (a b : Fin 1 → X) : (1 : Mat X 1 1) a b = if a 0 = b 0 then 1 else 0 := by
  rw [Matrix.one_apply]
  by_cases h : a 0 = b 0
  · rw [if_pos (funext fun i => by rw [Subsingleton.elim i 0]; exact h), if_pos h]
  · rw [if_neg (fun h' => h (congrFun h' 0)), if_neg h]

end Juxt

section Code

variable {σ : Type} [Fintype σ] [DecidableEq σ] (G : CodeFamily σ) (s : σ)

theorem selfPorts_apply (y x : Fin 2 → G.X s) :
    G.selfPorts s y x = G.cross s s (y 0, y 1) (x 0, x 1) := rfl

/-- **The self-passage of a code has the properties of one wire** (the hypotheses of Theorem 13.16 for one wire): it is an
involution, self-adjoint, satisfies the Yang–Baxter relation, passes the vector `1` and the adjoint
of the copying tensor, and fixes the copying tensor. -/
theorem selfPorts_isSymmetry : IsSymmetry (∅ : Set (G.X s)) (G.selfPorts s) where
  square := G.selfPorts_square s
  selfAdjoint := G.selfPorts_adjoint s
  braid := by
    have h := G.selfPorts_braid s
    simp only [SatisfiesAdjacentBraid, localize_zero_eq_juxt, localize_one_eq_juxt] at h
    exact h
  ones := by
    ext y x
    erw [Matrix.mul_apply]
    have e : ∀ z : Fin 2 → G.X s, juxt (onesM (G.X s)) (1 : Mat (G.X s) 1 1) z x =
        if z 1 = x 0 then 1 else 0 := by
      intro z
      rw [juxt_apply, Matrix.one_apply]
      simp only [onesM, Matrix.of_apply, one_mul]
      exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => by
        rw [Subsingleton.elim i 0]; exact h⟩ rfl rfl
    simp only [e]
    have hf := congrFun (G.selfPorts_flip s (x 0)) y
    simp only [Matrix.mulVec, dotProduct] at hf
    rw [hf, juxt_apply, Matrix.one_apply]
    simp only [onesM, Matrix.of_apply, mul_one]
    exact if_congr ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h,
      fun h => congrFun h 0⟩ rfl rfl
  copyAdj := by
    ext y x
    have e : ∀ z : Fin 2 → G.X s, juxt (cpM (G.X s))ᴴ (1 : Mat (G.X s) 1 1) z x =
        if z = ![x 0, x 2] ∧ x 0 = x 1 then 1 else 0 := by
      intro z
      rw [juxt_apply, one_one_apply, Matrix.conjTranspose_apply]
      show star (if x 0 = z 0 ∧ x 1 = z 0 then (1 : ℂ) else 0) * (if z 1 = x 2 then 1 else 0) = _
      by_cases h : z = ![x 0, x 2] ∧ x 0 = x 1
      · obtain ⟨rfl, hx⟩ := h
        rw [if_pos ⟨rfl, hx.symm⟩, star_one, one_mul,
          if_pos (show ![x 0, x 2] 1 = x 2 from rfl), if_pos ⟨rfl, hx⟩]
      · rw [if_neg h]
        by_cases h1 : x 0 = z 0 ∧ x 1 = z 0
        · by_cases h2 : z 1 = x 2
          · exfalso
            refine h ⟨funext fun i => ?_, h1.1.trans h1.2.symm⟩
            fin_cases i
            exacts [h1.1.symm, h2]
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, star_zero, zero_mul]
    have lhs : (G.selfPorts s * juxt (cpM (G.X s))ᴴ (1 : Mat (G.X s) 1 1)) y x =
        if x 0 = x 1 then G.cross s s (y 0, y 1) (x 0, x 2) else 0 := by
      erw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ![x 0, x 2]]
      · rw [e]
        by_cases hx : x 0 = x 1
        · rw [if_pos ⟨rfl, hx⟩, if_pos hx, mul_one]; rfl
        · rw [if_neg (fun h => hx h.2), if_neg hx, mul_zero]
      · intro z _ hz
        rw [e, if_neg (fun h => hz h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [lhs]
    have e1 : ∀ v : Fin 3 → G.X s, juxt (1 : Mat (G.X s) 1 1) (cpM (G.X s))ᴴ y v =
        if v = ![y 0, y 1, y 1] then 1 else 0 := by
      intro v
      rw [juxt_apply, one_one_apply, Matrix.conjTranspose_apply]
      show (if y 0 = v 0 then (1 : ℂ) else 0) * star (if v 1 = y 1 ∧ v 2 = y 1 then 1 else 0) = _
      by_cases h : v = ![y 0, y 1, y 1]
      · subst h
        simp
      · rw [if_neg h]
        by_cases h0 : y 0 = v 0
        · by_cases h12 : v 1 = y 1 ∧ v 2 = y 1
          · exfalso
            refine h (funext fun i => ?_)
            fin_cases i
            exacts [h0.symm, h12.1, h12.2]
          · rw [if_neg h12, star_zero, mul_zero]
        · rw [if_neg h0, zero_mul]
    have hAB : ∀ w : Fin 3 → G.X s,
        (juxt (1 : Mat (G.X s) 1 1) (cpM (G.X s))ᴴ * juxt (G.selfPorts s) (1 : Mat (G.X s) 1 1)) y w =
          if y 1 = w 2 then G.cross s s (y 0, y 1) (w 0, w 1) else 0 := by
      intro w
      erw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ![y 0, y 1, y 1]]
      · rw [e1, if_pos rfl, one_mul, juxt_one_one_right_apply]; rfl
      · intro v _ hv
        rw [e1, if_neg hv, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    erw [Matrix.mul_apply]
    simp only [hAB, juxt_one_one_left_apply]
    let eq3 : (Fin 3 → G.X s) ≃ G.X s × G.X s × G.X s :=
      ⟨fun v => (v 0, v 1, v 2), fun p => ![p.1, p.2.1, p.2.2],
        fun v => funext fun i => by fin_cases i <;> rfl, fun p => rfl⟩
    rw [← eq3.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    change _ = (∑ a, ∑ b, ∑ c, (if y 1 = c then G.cross s s (y 0, y 1) (a, b) else 0) *
      (if a = x 0 then G.selfPorts s ![b, c] ![x 1, x 2] else 0))
    rw [Finset.sum_eq_single (x 0)]
    · have hr := congrFun (congrFun ((G.magic s s).rowProduct (y 1) (x 0) (x 1)) (y 0)) (x 2)
      rw [Matrix.mul_apply] at hr
      have hr' : (∑ b, G.cross s s (y 0, y 1) (x 0, b) * G.cross s s (b, y 1) (x 1, x 2)) =
          if x 0 = x 1 then G.cross s s (y 0, y 1) (x 0, x 2) else 0 := by
        by_cases hx : x 0 = x 1
        · rw [if_pos hx] at hr ⊢; exact hr
        · rw [if_neg hx] at hr ⊢; exact hr
      rw [← hr']
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (y 1)]
      · rw [if_pos rfl, if_pos rfl]; rfl
      · intro c _ hc
        rw [if_neg (fun h => hc h.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg ha, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  copy := by
    ext y x
    erw [Matrix.mul_apply]
    simp only [cpM, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (fun _ => x 0)]
    · rw [if_pos ⟨rfl, rfl⟩, G.selfPorts_fix s (x 0) y]
      exact if_congr ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => funext fun i => by
        fin_cases i
        exacts [h.1, h.2]⟩ rfl rfl
    · intro z _ hz
      rw [if_neg]
      rintro ⟨h0, h1⟩
      exact hz (funext fun i => by fin_cases i; exacts [h0, h1])
    · simp
  basis := fun _ h => absurd h (Set.notMem_empty _)

end Code

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The vector `1_k` of each kind passes `F.fR`, because `F.fR` carries labels of the kinds `s, t` to
labels of the kinds `t, s`. -/
theorem fR_onesK (k : σ) :
    F.fR * juxt (onesK Sigma.fst k) (1 : Mat F.Pt 1 1) = juxt (1 : Mat F.Pt 1 1) (onesK Sigma.fst k) := by
  have hg := (selfPorts_isSymmetry F.fused ()).ones
  ext y x
  have hgy := congrFun (congrFun hg y) x
  erw [Matrix.mul_apply] at hgy ⊢
  have e : ∀ z : Fin 2 → F.Pt, juxt (onesK Sigma.fst k) (1 : Mat F.Pt 1 1) z x =
      (if (z 0).1 = k then 1 else 0) * juxt (onesM F.Pt) (1 : Mat F.Pt 1 1) z x := by
    intro z
    rw [juxt_apply, juxt_apply]
    simp only [onesK, onesM, Matrix.of_apply, one_mul]
    rfl
  have e2 : ∀ z : Fin 2 → F.Pt, F.fR y z * ((if (z 0).1 = k then 1 else 0) *
      juxt (onesM F.Pt) (1 : Mat F.Pt 1 1) z x) =
      (if (y 1).1 = k then 1 else 0) * (F.fR y z * juxt (onesM F.Pt) (1 : Mat F.Pt 1 1) z x) := by
    intro z
    by_cases hz : F.fR y z = 0
    · simp [hz]
    · rw [(F.fR_ne_zero hz).1]; ring
  have e3 : juxt (1 : Mat F.Pt 1 1) (onesK Sigma.fst k) y x =
      (if (y 1).1 = k then 1 else 0) * juxt (1 : Mat F.Pt 1 1) (onesM F.Pt) y x := by
    rw [juxt_apply, juxt_apply]
    simp only [onesK, onesM, Matrix.of_apply, mul_one]
    rw [mul_comm]; rfl
  simp only [e, e2, ← Finset.mul_sum]
  rw [e3]
  congr 1

/-- **Transparency in the fused code.** If `e_a` of the code `s` is transparent for the passages
`cross t s` of all the codes through `s`, its basis vector in the fused code is transparent for
`F.fR`. -/
theorem fR_basis {s : σ} {a : F.X s}
    (htr : ∀ t (y : F.X s × F.X t) (x : F.X t), F.cross t s y (x, a) = if y = (a, x) then 1 else 0) :
    F.fR * juxt (basisM F.Pt ⟨s, a⟩) (1 : Mat F.Pt 1 1) =
      juxt (1 : Mat F.Pt 1 1) (basisM F.Pt ⟨s, a⟩) := by
  have hst : ∀ t (b : F.X t) (a' : F.X s) (z : F.X t),
      F.cross s t (b, a') (a, z) = if (b, a') = (z, a) then 1 else 0 := by
    intro t b a' z
    have hu := (F.unitary s t).2
    rw [← F.opposite s t] at hu
    have h := congrFun (congrFun hu (b, a')) (z, a)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [htr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h
  ext y x
  erw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ![⟨s, a⟩, x 0]]
  · rw [juxt_apply, juxt_apply, one_one_apply, one_one_apply]
    simp only [basisM, Matrix.of_apply]
    show F.fR y ![⟨s, a⟩, x 0] * ((if (⟨s, a⟩ : F.Pt) = ⟨s, a⟩ then (1 : ℂ) else 0) *
      (if x 0 = x 0 then 1 else 0)) = (if y 0 = x 0 then 1 else 0) * (if y 1 = ⟨s, a⟩ then 1 else 0)
    rw [if_pos rfl, if_pos rfl, mul_one, mul_one, CodeFamily.fR_apply]
    show F.fusedCross (y 0, y 1) (⟨s, a⟩, x 0) = _
    generalize y 0 = p, y 1 = q, x 0 = r
    rcases p with ⟨t', b⟩
    rcases q with ⟨s', a'⟩
    rcases r with ⟨t, z⟩
    by_cases h1 : s' = s
    · subst h1
      by_cases h2 : t' = t
      · subst h2
        rw [CodeFamily.fusedCross_mk, hst]
        by_cases hb : b = z <;> by_cases ha : a' = a <;> simp [hb, ha]
      · rw [F.fusedCross_eq_zero _ _ (Or.inr (fun h => h2 h.symm))]
        simp [h2]
    · rw [F.fusedCross_eq_zero _ _ (Or.inl (fun h => h1 h.symm))]
      simp [h1]
  · intro z _ hz
    rw [juxt_apply, one_one_apply]
    simp only [basisM, Matrix.of_apply]
    show F.fR y z * ((if z 0 = ⟨s, a⟩ then (1 : ℂ) else 0) * (if z 1 = x 0 then 1 else 0)) = 0
    by_cases h0 : z 0 = ⟨s, a⟩
    · by_cases h1 : z 1 = x 0
      · exact absurd (funext fun i => by fin_cases i; exacts [h0, h1]) hz
      · rw [if_neg h1, mul_zero, mul_zero]
    · rw [if_neg h0, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The fused self-passage has the shared properties of the passages of a family**, the basis
vectors of the labels in `S` being transparent. -/
theorem fR_isSymmetryK (S : ∀ s, Set (F.X s))
    (htr : ∀ s, ∀ a ∈ S s, ∀ t (y : F.X s × F.X t) (x : F.X t),
      F.cross t s y (x, a) = if y = (a, x) then 1 else 0) :
    IsSymmetryK Sigma.fst {p : F.Pt | p.2 ∈ S p.1} F.fR where
  square := F.fR_square
  selfAdjoint := F.fR_adjoint
  braid := (selfPorts_isSymmetry F.fused ()).braid
  onesK := fR_onesK F
  copyAdj := (selfPorts_isSymmetry F.fused ()).copyAdj
  copy := (selfPorts_isSymmetry F.fused ()).copy
  basis := fun p hp => by
    rcases p with ⟨s, a⟩
    exact fR_basis F (htr s a hp)

end Family

end SymPlGH.Paper.StepsFamilyRule
