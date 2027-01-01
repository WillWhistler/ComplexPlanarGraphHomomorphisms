module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseReplayCountProgram
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Generator-kernel cardinality across coprime cyclic moduli

A coefficient word over `ZMod (m*n)` is a pair of coefficient words
over `ZMod m` and `ZMod n` when the moduli are coprime. If a generator
map respects those component projections, its kernel cardinality is
the product of the two component kernel cardinalities. The physical
CRT coset printer must separately supply the projection equation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical BigOperators

/-- Coordinatewise Chinese remainder equivalence on a coefficient
word of fixed physical length. -/
def crtCoefficientEquiv
    (m n : ℕ) (hcoprime : m.Coprime n) (count : ℕ) :
    (Fin count → ZMod (m * n)) ≃
      (Fin count → ZMod m) × (Fin count → ZMod n) where
  toFun coefficients :=
    (fun i => ((ZMod.chineseRemainder hcoprime)
      (coefficients i)).1,
      fun i => ((ZMod.chineseRemainder hcoprime)
        (coefficients i)).2)
  invFun components i :=
    (ZMod.chineseRemainder hcoprime).symm
      (components.1 i, components.2 i)
  left_inv := by
    intro coefficients
    funext i
    exact (ZMod.chineseRemainder hcoprime).symm_apply_apply
      (coefficients i)
  right_inv := by
    intro components
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst
        ((ZMod.chineseRemainder hcoprime).apply_symm_apply
          (components.1 i, components.2 i))
    · funext i
      exact congrArg Prod.snd
        ((ZMod.chineseRemainder hcoprime).apply_symm_apply
          (components.1 i, components.2 i))

/-- An exact CRT projection equation suffices to multiply the sizes
of the two component generator kernels. -/
theorem crt_compatible_generator_kernel_card
    (m n count width : ℕ)
    (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (productHom :
      (Fin count → ZMod (m * n)) →+
        (Fin width → ZMod (m * n)))
    (leftHom :
      (Fin count → ZMod m) →+
        (Fin width → ZMod m))
    (rightHom :
      (Fin count → ZMod n) →+
        (Fin width → ZMod n))
    (hprojection : ∀ coefficients i,
      (ZMod.chineseRemainder hcoprime)
          (productHom coefficients i) =
        (leftHom (crtCoefficientEquiv m n hcoprime count
          coefficients).1 i,
          rightHom (crtCoefficientEquiv m n hcoprime count
            coefficients).2 i)) :
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    letI : NeZero (m * n) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
    Fintype.card productHom.ker =
      Fintype.card leftHom.ker * Fintype.card rightHom.ker := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : NeZero (m * n) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
  let e := crtCoefficientEquiv m n hcoprime count
  have hiff (coefficients : Fin count → ZMod (m * n)) :
      productHom coefficients = 0 ↔
        leftHom (e coefficients).1 = 0 ∧
          rightHom (e coefficients).2 = 0 := by
    constructor
    · intro h
      constructor
      · funext i
        have hcell := hprojection coefficients i
        have hzero := congrFun h i
        rw [hzero] at hcell
        simpa using congrArg Prod.fst hcell.symm
      · funext i
        have hcell := hprojection coefficients i
        have hzero := congrFun h i
        rw [hzero] at hcell
        simpa using congrArg Prod.snd hcell.symm
    · rintro ⟨hleft, hright⟩
      funext i
      apply (ZMod.chineseRemainder hcoprime).injective
      rw [hprojection coefficients i]
      have hl := congrFun hleft i
      have hr := congrFun hright i
      change (leftHom (e coefficients).1 i,
          rightHom (e coefficients).2 i) =
        (ZMod.chineseRemainder hcoprime)
          (0 : ZMod (m * n))
      change leftHom (e coefficients).1 i =
        (0 : ZMod m) at hl
      change rightHom (e coefficients).2 i =
        (0 : ZMod n) at hr
      simp [hl, hr]
  have hiff' (coefficients : Fin count → ZMod (m * n)) :
      coefficients ∈ productHom.ker ↔
        (e coefficients).1 ∈ leftHom.ker ∧
          (e coefficients).2 ∈ rightHom.ker := by
    change productHom coefficients = 0 ↔
      leftHom (e coefficients).1 = 0 ∧
        rightHom (e coefficients).2 = 0
    exact hiff coefficients
  have he : productHom.ker ≃
      leftHom.ker × rightHom.ker :=
    (Equiv.subtypeEquiv e (fun coefficients =>
      hiff' coefficients)).trans
        (Equiv.subtypeProdEquivProd
          (p := fun coefficients => coefficients ∈ leftHom.ker)
          (q := fun coefficients => coefficients ∈ rightHom.ker))
  calc
    Fintype.card productHom.ker =
        Fintype.card (leftHom.ker × rightHom.ker) :=
      Fintype.card_congr he
    _ = Fintype.card leftHom.ker *
        Fintype.card rightHom.ker := Fintype.card_prod _ _

/-- A printed numeric generator map projects through CRT to the same
physical generator list interpreted modulo each coprime factor. -/
theorem cosetTypedGeneratorHom_crtProjection
    (m n : ℕ) (hcoprime : m.Coprime n)
    (coset : CosetWord)
    (coefficients : Fin coset.2.2.length → ZMod (m * n))
    (coordinate : Fin coset.1) :
    (ZMod.chineseRemainder hcoprime)
        (cosetTypedGeneratorHom (m * n) coset
          coefficients coordinate) =
      (cosetTypedGeneratorHom m coset
          (crtCoefficientEquiv m n hcoprime
            coset.2.2.length coefficients).1 coordinate,
        cosetTypedGeneratorHom n coset
          (crtCoefficientEquiv m n hcoprime
            coset.2.2.length coefficients).2 coordinate) := by
  change (ZMod.chineseRemainder hcoprime)
      (∑ generator : Fin coset.2.2.length,
        coefficients generator *
          cosetTypedGenerator (m * n) coset generator coordinate) =
    (∑ generator : Fin coset.2.2.length,
        (crtCoefficientEquiv m n hcoprime coset.2.2.length
          coefficients).1 generator *
          cosetTypedGenerator m coset generator coordinate,
      ∑ generator : Fin coset.2.2.length,
        (crtCoefficientEquiv m n hcoprime coset.2.2.length
          coefficients).2 generator *
          cosetTypedGenerator n coset generator coordinate)
  simp [map_sum, map_mul, crtCoefficientEquiv,
    cosetTypedGenerator, cosetTypedVector]
  apply Prod.ext
  · change (AddMonoidHom.fst (ZMod m) (ZMod n))
        (∑ x : Fin coset.2.2.length,
          (ZMod.chineseRemainder hcoprime)
            (coefficients x) *
              ((coset.2.2[x.val][coordinate.val]?.getD 0 : ℕ) :
                ZMod m × ZMod n)) = _
    rw [map_sum]
    simp
  · change (AddMonoidHom.snd (ZMod m) (ZMod n))
        (∑ x : Fin coset.2.2.length,
          (ZMod.chineseRemainder hcoprime)
            (coefficients x) *
              ((coset.2.2[x.val][coordinate.val]?.getD 0 : ℕ) :
                ZMod m × ZMod n)) = _
    rw [map_sum]
    simp

/-- The kernel of any printed numeric generator list over a coprime
product modulus has cardinality equal to the product of its two
component-kernel cardinalities, using the same physical list. -/
theorem cosetTypedGeneratorHom_crtKernelCard
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (coset : CosetWord) :
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    letI : NeZero (m * n) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
    Fintype.card (cosetTypedGeneratorHom (m * n) coset).ker =
      Fintype.card (cosetTypedGeneratorHom m coset).ker *
        Fintype.card (cosetTypedGeneratorHom n coset).ker := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : NeZero (m * n) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
  exact crt_compatible_generator_kernel_card m n coset.2.2.length
    coset.1 hcoprime hm hn
      (cosetTypedGeneratorHom (m * n) coset)
      (cosetTypedGeneratorHom m coset)
      (cosetTypedGeneratorHom n coset)
      (cosetTypedGeneratorHom_crtProjection m n hcoprime coset)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
