module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure

/-!
# Independent products of quadratic-coset marks

An independent tensor product of two easy group-copy marks has the
same quadratic-coset form, with the product support and product phase.
This is the local algebraic closure used in the finite side. It makes no claim about physical palette gadgets.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Nonzero scalar multiplication preserves the quadratic-coset form. -/
def GroupCopyQuadraticOnCoset.scale
    {mark : A → ℂ} (hmark : GroupCopyQuadraticOnCoset mark)
    (c : ℂ) (hc : c ≠ 0) :
    GroupCopyQuadraticOnCoset (fun x => c * mark x) where
  subgroup := hmark.subgroup
  shift := hmark.shift
  scalar := c * hmark.scalar
  scalar_ne_zero := mul_ne_zero hc hmark.scalar_ne_zero
  phase := hmark.phase
  phase_quadratic := hmark.phase_quadratic
  on_coset := by
    intro x
    rw [hmark.on_coset]
    ring
  outside_coset := by
    intro x hx
    simp [hmark.outside_coset x hx]

/-- Easy marks remain easy after any scalar multiplication, including
the zero scalar and a zero mark. -/
theorem groupCopyEasyMark_scale
    {mark : A → ℂ} (hmark : GroupCopyEasyMark mark)
    (c : ℂ) : GroupCopyEasyMark (fun x => c * mark x) := by
  by_cases hc : c = 0
  · left
    funext x
    simp [hc]
  change mark = 0 ∨ Nonempty (GroupCopyQuadraticOnCoset mark) at hmark
  rcases hmark with hzero | hquad
  · left
    funext x
    simp [hzero]
  · right
    obtain ⟨hquad⟩ := hquad
    exact ⟨hquad.scale c hc⟩

def quadraticProdLeft
    (L : AddSubgroup A) (M : AddSubgroup B) :
    L.prod M →+ L where
  toFun x := ⟨x.val.1, (AddSubgroup.mem_prod.mp x.property).1⟩
  map_zero' := by ext; rfl
  map_add' := by intro x y; ext; rfl

def quadraticProdRight
    (L : AddSubgroup A) (M : AddSubgroup B) :
    L.prod M →+ M where
  toFun x := ⟨x.val.2, (AddSubgroup.mem_prod.mp x.property).2⟩
  map_zero' := by ext; rfl
  map_add' := by intro x y; ext; rfl

/-- Independent products preserve the unit quadratic phase law. -/
theorem GroupCopyQuadraticPhase.prod
    {L : AddSubgroup A} {M : AddSubgroup B}
    {p : L → ℂ} {q : M → ℂ}
    (hp : GroupCopyQuadraticPhase L p)
    (hq : GroupCopyQuadraticPhase M q) :
    GroupCopyQuadraticPhase (L.prod M)
      (fun x => p (quadraticProdLeft L M x) *
        q (quadraticProdRight L M x)) :=
  (hp.comp (quadraticProdLeft L M)).mul
    (hq.comp (quadraticProdRight L M))

/-- The independent tensor product of two quadratic-coset marks is
quadratic on the product coset. -/
def GroupCopyQuadraticOnCoset.prod
    {markA : A → ℂ} {markB : B → ℂ}
    (hA : GroupCopyQuadraticOnCoset markA)
    (hB : GroupCopyQuadraticOnCoset markB) :
    GroupCopyQuadraticOnCoset
      (fun x : A × B => markA x.1 * markB x.2) where
  subgroup := hA.subgroup.prod hB.subgroup
  shift := (hA.shift, hB.shift)
  scalar := hA.scalar * hB.scalar
  scalar_ne_zero := mul_ne_zero hA.scalar_ne_zero hB.scalar_ne_zero
  phase := fun x =>
    hA.phase (quadraticProdLeft hA.subgroup hB.subgroup x) *
      hB.phase (quadraticProdRight hA.subgroup hB.subgroup x)
  phase_quadratic := hA.phase_quadratic.prod hB.phase_quadratic
  on_coset := by
    intro x
    let xA := quadraticProdLeft hA.subgroup hB.subgroup x
    let xB := quadraticProdRight hA.subgroup hB.subgroup x
    have ha := hA.on_coset xA
    have hb := hB.on_coset xB
    change markA (hA.shift + xA.val) *
        markB (hB.shift + xB.val) =
      (hA.scalar * hB.scalar) *
        (hA.phase xA * hB.phase xB)
    rw [ha, hb]
    ring
  outside_coset := by
    intro x hx
    have hnot : x.1 - hA.shift ∉ hA.subgroup ∨
        x.2 - hB.shift ∉ hB.subgroup := by
      simpa only [Prod.fst_sub, Prod.snd_sub,
        AddSubgroup.mem_prod, not_and_or] using hx
    rcases hnot with ha | hb
    · simp [hA.outside_coset x.1 ha]
    · simp [hB.outside_coset x.2 hb]

/-- Independent tensor products preserve the easy-mark predicate,
including either zero factor. -/
theorem groupCopyEasyMark_prod
    {markA : A → ℂ} {markB : B → ℂ}
    (hA : GroupCopyEasyMark markA)
    (hB : GroupCopyEasyMark markB) :
    GroupCopyEasyMark
      (fun x : A × B => markA x.1 * markB x.2) := by
  change markA = 0 ∨ Nonempty (GroupCopyQuadraticOnCoset markA) at hA
  change markB = 0 ∨ Nonempty (GroupCopyQuadraticOnCoset markB) at hB
  rcases hA with ha | hqa
  · left
    funext x
    simp [ha]
  rcases hB with hb | hqb
  · left
    funext x
    simp [hb]
  right
  obtain ⟨ha⟩ := hqa
  obtain ⟨hb⟩ := hqb
  exact ⟨ha.prod hb⟩

end SymPlGH.Core
