module

public import SymPlGH.Decision.Branch.PrimVal
public import SymPlGH.Decision.Branch.PrimIdx

/-!
# The quadratic test on a code

Lemma 45.1. When the numbered elements of the odd group (or of its
characters) multiply uniquely (`huniq`, `hclos`), the product found by `prodIdx` is
the product, and the Boolean test `quadB` at a code is the test `QuadIdx` of the
values (`quadB_sound`), and conversely (`quadB_complete`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open scoped ComplexConjugate

variable {c : SheetCode} {w : PrimCert} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
  {side : Bool} {s u : ℕ} {T : Fin w.m → Fin w.m → ℂ} {f : Fin w.m → ℂ}
  (hT : ∀ a b : Fin w.m, NumC.Good (envOf L) (tabN c w side a b) ∧
    NumC.val (envOf L) (tabN c w side a b) = T a b)
  (hf : ∀ a : Fin w.m, NumC.Good (envOf L) (markN c w side s u a) ∧
    NumC.val (envOf L) (markN c w side s u a) = f a)
  (huniq : ∀ a a' : Fin w.m, (∀ β, T a β = T a' β) → a = a')
  (hclos : ∀ a b : Fin w.m, ∃ d, SRel T a b d)
include hL hT

/-- The Boolean product test `srelB` holds exactly when row `d` of the table is the entrywise
    product of rows `a` and `b`. -/
theorem srelB_iff (a b d : Fin w.m) : srelB c w side a b d = true ↔ SRel T a b d := by
  rw [srelB, Spec.decideAt_iff hL]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · intro H β
    have := (holds_eqAtoms _ (NumC.good_mul _ (hT a β).1 (hT b β).1) (hT d β).1).1
      fun t ht => H t ⟨β, β.isLt, ht⟩
    rwa [NumC.val_mul, (hT a β).2, (hT b β).2, (hT d β).2] at this
  · rintro H t ⟨β, hβ, ht⟩
    refine (holds_eqAtoms _ (NumC.good_mul _ (hT a ⟨β, hβ⟩).1 (hT b ⟨β, hβ⟩).1) (hT d ⟨β, hβ⟩).1).2
      ?_ t ht
    rw [NumC.val_mul, (hT a _).2, (hT b _).2, (hT d _).2]
    exact H ⟨β, hβ⟩

include hclos huniq in
/-- The index `prodIdx` found by search is the unique row that is the entrywise product of rows `a`
    and `b`. -/
theorem prodIdx_spec (a b : Fin w.m) :
    ∃ hlt : prodIdx c w side a b < w.m, SRel T a b ⟨_, hlt⟩ ∧
      ∀ d, SRel T a b d → d = ⟨_, hlt⟩ := by
  obtain ⟨d, hd⟩ := hclos a b
  have hsome : ((List.range w.m).find? fun d' => srelB c w side a b d').isSome := by
    rw [List.find?_isSome]
    exact ⟨d, List.mem_range.2 d.isLt, (srelB_iff hL hT a b d).2 hd⟩
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hd'
  have hp := List.find?_some hd'
  have hlt : d' < w.m := List.mem_range.1 hmem
  have e : prodIdx c w side a b = d' := by simp [prodIdx, hd']
  have hs : SRel T a b ⟨d', hlt⟩ := (srelB_iff hL hT a b ⟨d', hlt⟩).1 hp
  refine ⟨e ▸ hlt, ?_, ?_⟩
  · convert hs using 2
  · intro d'' hd''
    have := huniq d'' ⟨d', hlt⟩ fun β => (hd'' β).symm.trans (hs β)
    rw [this]; exact Fin.ext e.symm

include hf hclos huniq in
/-- **The quadratic test on a code is the test on the values.** -/
theorem quadB_sound (hq : quadB c w side s u = true) : QuadIdx T f := by
  have nzB : ∀ a : Fin w.m, (!zB c (markN c w side s u a)) = true ↔ f a ≠ 0 := by
    intro a
    rw [Bool.not_eq_true', ← Bool.not_eq_true, zB_iff hL (hf a).1, (hf a).2]
  let pr : Fin w.m → Fin w.m → Fin w.m := fun a b => ⟨_, (prodIdx_spec hL hT huniq hclos a b).1⟩
  have prS : ∀ a b, SRel T a b (pr a b) := fun a b => (prodIdx_spec hL hT huniq hclos a b).2.1
  have prU : ∀ a b d, SRel T a b d → d = pr a b := fun a b => (prodIdx_spec hL hT huniq hclos a b).2.2
  have prV : ∀ a b : Fin w.m, prodIdx c w side a b = (pr a b : ℕ) := fun _ _ => rfl
  simp only [quadB, Bool.or_eq_true, Bool.and_eq_true, allLt_iff] at hq
  rcases hq with h0 | ⟨⟨hcos, hmod⟩, hind⟩
  · left
    intro a
    rw [← (hf a).2]
    exact (zB_iff hL (hf a).1).1 (h0 a a.isLt)
  right
  refine ⟨fun x y z a d hxz hay hx hy hz => ?_, fun x y hx hy => ?_,
    fun x x' g h xg xh xgh x'g x'h x'gh e1 e2 e3 e4 e5 e6 hx hx' hxg hxh hx'g hx'h => ?_⟩
  · have hd := prU x z d hxz
    subst hd
    have := hcos x x.isLt y y.isLt z z.isLt a a.isLt
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
    rcases this with ((((h1 | h1) | h1) | h1) | h1)
    · exact absurd hx ((not_congr (nzB x)).1 (by simp [h1]))
    · exact absurd hy ((not_congr (nzB y)).1 (by simp [h1]))
    · exact absurd hz ((not_congr (nzB z)).1 (by simp [h1]))
    · rw [prV, (srelB_iff hL hT a y (pr x z)).2 hay] at h1; exact absurd h1 (by simp)
    · exact (nzB a).1 (by simp [h1])
  · have := hmod x x.isLt y y.isLt
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
    rcases this with ((h1 | h1) | h1)
    · exact absurd hx ((not_congr (nzB x)).1 (by simp [h1]))
    · exact absurd hy ((not_congr (nzB y)).1 (by simp [h1]))
    · have g1 := (hf x).1; have g2 := (hf y).1
      have := (eqB_iff hL (NumC.good_mul _ g1 (NumC.good_conj _ g1))
        (NumC.good_mul _ g2 (NumC.good_conj _ g2))).1 h1
      simpa [(hf x).2, (hf y).2] using this
  · obtain rfl := prU _ _ _ e1
    obtain rfl := prU _ _ _ e2
    obtain rfl := prU _ _ _ e3
    obtain rfl := prU _ _ _ e4
    obtain rfl := prU _ _ _ e5
    obtain rfl := prU _ _ _ e6
    have := hind x x.isLt x' x'.isLt g g.isLt h h.isLt
    simp only [prV, Bool.not_eq_true', Bool.and_eq_false_iff] at this
    rcases this with ((((((h1 | h1) | h1) | h1) | h1) | h1) | h1)
    · exact absurd hx ((not_congr (nzB x)).1 (by simp [h1]))
    · exact absurd hx' ((not_congr (nzB x')).1 (by simp [h1]))
    · exact absurd hxg ((not_congr (nzB _)).1 (by simp [h1]))
    · exact absurd hxh ((not_congr (nzB _)).1 (by simp [h1]))
    · exact absurd hx'g ((not_congr (nzB _)).1 (by simp [h1]))
    · exact absurd hx'h ((not_congr (nzB _)).1 (by simp [h1]))
    · have g := fun a => (hf a).1
      have := (eqB_iff hL (NumC.good_mul _ (NumC.good_mul _ (NumC.good_mul _ (g _) (g _)) (g _)) (g _))
        (NumC.good_mul _ (NumC.good_mul _ (NumC.good_mul _ (g _) (g _)) (g _)) (g _))).1 h1
      simpa [(hf _).2] using this

end SymPlGH.Decision.Branch
