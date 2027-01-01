module

public import SymPlGH.Core.Physical.PhysicalExchangeLocality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Torsion

/-!
# Moving a COPY unit past one wire

The pad matrix places its input on prescribed ports and fills the
other ports with COPY units. An exchange past a padding port acts
on the pad by moving the prescribed port across it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

variable {C I J : Type*}

/-- Insert COPY units at all ports outside an embedding. -/
def copyUnitPad (f : I ↪ J) : Matrix (J → C) (I → C) ℂ :=
  Matrix.of (fun y x => if y ∘ f = x then 1 else 0)

/-- The pad matrix has entry one where `y ∘ f = x` and zero elsewhere. -/
theorem copyUnitPad_apply (f : I ↪ J) (y : J → C) (x : I → C) :
    copyUnitPad f y x = if y ∘ f = x then 1 else 0 :=
  rfl

variable [Fintype C] [DecidableEq C]

/-- The local exchange moves a one-wire COPY unit to the other side
of a basis wire. -/
def SatisfiesCopyUnitFlip (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) : Prop :=
  ∀ c : C, R *ᵥ (fun x => if x (1 : Fin 2) = c then 1 else 0) =
    (fun y => if y (0 : Fin 2) = c then 1 else 0)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem outsidePair_of_otherLive (f : I ↪ J) (p : Fin 2 ↪ J) (live : I)
    (right : f live = p 1) (vacant : p 0 ∉ Set.range f) {i : I} (other : i ≠ live) :
    f i ∉ Set.range p := by
  rintro ⟨b, hb⟩
  fin_cases b
  · exact vacant ⟨i, hb.symm⟩
  · exact other (f.injective (hb.symm.trans right.symm))

/-- An exchange carrying the unit on its left moves the live
port from its right to its left. -/
theorem localizeMatrix_mul_copyUnitPad
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (flip : SatisfiesCopyUnitFlip R)
    (f : I ↪ J) (p : Fin 2 ↪ J) (live : I) (right : f live = p 1)
    (vacant : p 0 ∉ Set.range f) :
    localizeMatrix p R * copyUnitPad (C := C) f =
      copyUnitPad (f.trans (swap (p 0) (p 1)).toEmbedding) := by
  ext y x
  let rest : ({j // j ∉ Set.range p} → C) → ℂ := fun z =>
    if ∀ i : I, ∀ other : i ≠ live,
        z ⟨f i, outsidePair_of_otherLive f p live right vacant other⟩ = x i
    then 1 else 0
  let u : (Fin 2 → C) → ℂ := fun z => if z 1 = x live then 1 else 0
  let u' : (Fin 2 → C) → ℂ := fun z => if z 0 = x live then 1 else 0
  have factor (z : J → C) :
      copyUnitPad f z x = u (z ∘ p) * rest (fun j => z j.val) := by
    have test : z ∘ f = x ↔
        (z (p 1) = x live ∧ ∀ i : I, i ≠ live → z (f i) = x i) := by
      constructor
      · intro eq
        refine ⟨?_, fun i _ => congrFun eq i⟩
        simpa only [Function.comp_apply, right] using congrFun eq live
      · rintro ⟨here, remain⟩
        funext i
        by_cases atLive : i = live
        · subst i
          exact (congrArg z right).trans here
        · exact remain i atLive
    rw [copyUnitPad_apply]
    simp only [test, u, rest, Function.comp_apply]
    by_cases here : z (p 1) = x live
      <;> by_cases remain : ∀ i : I, i ≠ live → z (f i) = x i
      <;> simp [here, remain]
  have image (i : I) (other : i ≠ live) :
      swap (p 0) (p 1) (f i) = f i := by
    have out := outsidePair_of_otherLive f p live right vacant other
    exact swap_apply_of_ne_of_ne (fun h => out ⟨0, h.symm⟩) (fun h => out ⟨1, h.symm⟩)
  have liveImage : swap (p 0) (p 1) (f live) = p 0 := by rw [right, swap_apply_right]
  have after : copyUnitPad (f.trans (swap (p 0) (p 1)).toEmbedding) y x =
      u' (y ∘ p) * rest (fun j => y j.val) := by
    have test : y ∘ (f.trans (swap (p 0) (p 1)).toEmbedding) = x ↔
        (y (p 0) = x live ∧ ∀ i : I, i ≠ live → y (f i) = x i) := by
      constructor
      · intro eq
        have here := congrFun eq live
        change y (swap (p 0) (p 1) (f live)) = x live at here
        refine ⟨by rwa [liveImage] at here, ?_⟩
        intro i other
        have v := congrFun eq i
        change y (swap (p 0) (p 1) (f i)) = x i at v
        rwa [image i other] at v
      · rintro ⟨here, remain⟩
        funext i
        change y (swap (p 0) (p 1) (f i)) = x i
        by_cases atLive : i = live
        · subst i
          rwa [liveImage]
        · rw [image i atLive]
          exact remain i atLive
    rw [copyUnitPad_apply]
    simp only [test, u', rest, Function.comp_apply]
    by_cases here : y (p 0) = x live
      <;> by_cases remain : ∀ i : I, i ≠ live → y (f i) = x i
      <;> simp [here, remain]
  have exchange : R *ᵥ u = u' := flip (x live)
  change (localizeMatrix p R *ᵥ (fun z => copyUnitPad f z x)) y = _
  simp only [factor, localizeMatrix_mulVec_factor, exchange, after]

/-- The inverse exchange moves a live left port to its right
across a padding unit. -/
theorem localizeMatrix_mul_copyUnitPad_reverse
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (flip : SatisfiesCopyUnitFlip R)
    (f : I ↪ J) (p : Fin 2 ↪ J) (live : I) (left : f live = p 0)
    (vacant : p 1 ∉ Set.range f) :
    localizeMatrix p R * copyUnitPad (C := C) f =
      copyUnitPad (f.trans (swap (p 0) (p 1)).toEmbedding) := by
  let s := swap (p 0) (p 1)
  let g := f.trans s.toEmbedding
  have right : g live = p 1 := by change s (f live) = p 1; rw [left]; exact swap_apply_left _ _
  have empty : p 0 ∉ Set.range g := by
    rintro ⟨i, hi⟩
    change s (f i) = p 0 at hi
    have bad : f i = p 1 := by
      apply s.injective
      rw [hi]; exact (swap_apply_right _ _).symm
    exact vacant ⟨i, bad⟩
  have twice : g.trans s.toEmbedding = f := by
    apply Function.Embedding.ext
    intro i
    change s (s (f i)) = f i
    exact swap_apply_self _ _ _
  have h := localizeMatrix_mul_copyUnitPad R flip g p live right empty
  change localizeMatrix p R * copyUnitPad g = copyUnitPad (g.trans s.toEmbedding) at h
  rw [twice] at h
  rw [← h, ← Matrix.mul_assoc, ← map_mul, square, map_one, Matrix.one_mul]

end SymPlGH.CopyPartition
