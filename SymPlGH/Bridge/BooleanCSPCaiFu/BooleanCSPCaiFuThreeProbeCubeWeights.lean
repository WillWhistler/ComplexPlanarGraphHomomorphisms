module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCommonRatio

/-!
# Cube-root unary weights in Cai–Fu Lemma 7.7

The three normalized probes are 1, omega, omega^2, where
omega^2 + omega + 1 = 0. Distinct probes differ by a factor
omega or omega^2. This file connects that finite algebra to the
connected D/E normal form.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical

variable {K : Type} [Field K]

/-- The three normalized cube-root weights as a set predicate. -/
def CaiFuCubeWeight
    (omega weight : K) : Prop :=
  weight = 1 ∨ weight = omega ∨ weight = omega ^ 2

/-- A root of `ω² + ω + 1` satisfies `ω³ = 1`. -/
theorem caiFuCubeRoot_pow_three
    (omega : K)
    (hpoly : omega ^ 2 + omega + 1 = 0) :
    omega ^ 3 = 1 := by
  have h : omega ^ 3 - 1 = 0 := by
    calc
      _ = (omega - 1) * (omega ^ 2 + omega + 1) := by ring
      _ = 0 := by rw [hpoly]; ring
  exact sub_eq_zero.mp h

/-- A root of `ω² + ω + 1` is nonzero. -/
theorem caiFuCubeRoot_ne_zero
    (omega : K)
    (hpoly : omega ^ 2 + omega + 1 = 0) :
    omega ≠ 0 := by
  intro hzero
  simp [hzero] at hpoly

/-- Every cube-root weight is nonzero. -/
theorem caiFuCubeWeight_ne_zero
    (omega weight : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hweight : CaiFuCubeWeight omega weight) :
    weight ≠ 0 := by
  have homega := caiFuCubeRoot_ne_zero omega hpoly
  rcases hweight with h | h | h <;>
    rw [h] <;>
    simp [homega]

/-- Two distinct members of the cube-root menu differ by one of
the two nontrivial cube roots. -/
theorem caiFuCubeWeight_ratio
    (omega first second : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hfirst : CaiFuCubeWeight omega first)
    (hsecond : CaiFuCubeWeight omega second)
    (hne : first ≠ second) :
    ∃ ratio : K,
      (ratio = omega ∨ ratio = omega ^ 2) ∧
        second = ratio * first := by
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  have hfour : omega ^ 4 = omega := by
    calc
      _ = omega ^ 3 * omega := by ring
      _ = omega := by rw [hthree]; ring
  rcases hfirst with hfirst | hfirst | hfirst
  · rcases hsecond with hsecond | hsecond | hsecond
    · exact False.elim (hne (hfirst.trans hsecond.symm))

    · refine ⟨omega, Or.inl rfl, ?_⟩
      rw [hfirst, hsecond]
      ring
    · refine ⟨omega ^ 2, Or.inr rfl, ?_⟩
      rw [hfirst, hsecond]
      ring
  · rcases hsecond with hsecond | hsecond | hsecond
    · refine ⟨omega ^ 2, Or.inr rfl, ?_⟩
      rw [hfirst, hsecond]
      calc
        (1 : K) = omega ^ 3 := hthree.symm
        _ = omega ^ 2 * omega := by ring
    · exact False.elim (hne (hfirst.trans hsecond.symm))
    · refine ⟨omega, Or.inl rfl, ?_⟩
      rw [hfirst, hsecond]
      ring
  · rcases hsecond with hsecond | hsecond | hsecond
    · refine ⟨omega, Or.inl rfl, ?_⟩
      rw [hfirst, hsecond]
      calc
        (1 : K) = omega ^ 3 := hthree.symm
        _ = omega * omega ^ 2 := by ring
    · refine ⟨omega ^ 2, Or.inr rfl, ?_⟩
      rw [hfirst, hsecond]
      calc
        omega = omega ^ 4 := hfour.symm
        _ = omega ^ 2 * omega ^ 2 := by ring
    · exact False.elim (hne (hfirst.trans hsecond.symm))

/-- In the connected three-probe branch, the common E/D ratio is
one of the two nontrivial cube roots. The source's other physical
port weights are allowed to be arbitrary here; their D/E equations
and the non-product premise force them onto the same ratio. -/
theorem caiFuThreeProbe_cubeConnectedNormalForm
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega x xPrime y yPrime z zPrime : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hx : CaiFuCubeWeight omega x)
    (hxPrime : CaiFuCubeWeight omega xPrime)
    (hxxPrime : x ≠ xPrime)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstD : CaiFuTernaryFirstD P table x)
    (hfirstE : CaiFuTernaryFirstE P table xPrime)
    (hmiddleD : CaiFuTernaryMiddleD P table y)
    (hmiddleE : CaiFuTernaryMiddleE P table yPrime)
    (hlastD : CaiFuTernaryLastD P table z)
    (hlastE : CaiFuTernaryLastE P table zPrime) :
    ∃ rho : P.K,
      (rho = omega ∨ rho = omega ^ 2) ∧
        xPrime = rho * x ∧
        yPrime = rho * y ∧
        zPrime = rho * z ∧
        table = caiFuThreeProbeConnectedNormalForm
          (table ![1, 1, 1]) rho x y z := by
  have hx0 := caiFuCubeWeight_ne_zero omega x hpoly hx
  obtain ⟨rho, hx', hy', hz', htable⟩ :=
    caiFuThreeProbe_DE_commonNormalForm
      P table x xPrime y yPrime z zPrime
      hx0 hnot hfirstD hfirstE hmiddleD
      hmiddleE hlastD hlastE
  obtain ⟨rhoRoot, hroot, hxRoot⟩ :=
    caiFuCubeWeight_ratio omega x xPrime
      hpoly hx hxPrime hxxPrime
  have hrho : rho = rhoRoot := by
    have hmul : rho * x = rhoRoot * x :=
      hx'.symm.trans hxRoot
    have hzero : (rho - rhoRoot) * x = 0 := by
      linear_combination hmul
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hzero).resolve_right hx0)
  subst rhoRoot
  exact ⟨rho, hroot, hx', hy', hz', htable⟩

/-- The paper's preferred symmetric exceptional coordinates
`[1,-1,xi,-xi]`. -/
def caiFuThreeProbeRootExceptional
    (xi : K) (bits : Fin 3 → Fin 2) : K :=
  if booleanHammingWeight bits = 0 then 1
  else if booleanHammingWeight bits = 1 then -1
  else if booleanHammingWeight bits = 2 then xi
  else -xi

/-- The connected normal form `[-rho,rho,-1,1]` is a nonzero
scalar multiple of `[1,-1,rho²,-rho²]` when rho is a cube root. -/
theorem caiFuThreeProbeConnectedExceptional_root
    (rho : K)
    (hthree : rho ^ 3 = 1)
    (bits : Fin 3 → Fin 2) :
    caiFuThreeProbeConnectedExceptional rho bits =
      -rho * caiFuThreeProbeRootExceptional (rho ^ 2) bits := by
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  generalize hb2 : bits 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [caiFuThreeProbeConnectedExceptional,
      caiFuThreeProbeRootExceptional,
      booleanHammingWeight, Fin.sum_univ_three] <;>
    ring_nf <;> simp [hthree]

/-- The square of a cube-weight ratio is a cube weight. -/
theorem caiFuCubeWeight_ratio_square
    (omega rho : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hrho : rho = omega ∨ rho = omega ^ 2) :
    CaiFuCubeWeight omega (rho ^ 2) := by
  have hfour : omega ^ 4 = omega := by
    have hthree := caiFuCubeRoot_pow_three omega hpoly
    calc
      _ = omega ^ 3 * omega := by ring
      _ = omega := by rw [hthree]; ring
  rcases hrho with rfl | rfl
  · exact Or.inr (Or.inr rfl)
  · refine Or.inr (Or.inl ?_)
    calc
      (omega ^ 2) ^ 2 = omega ^ 4 := by ring
      _ = omega := hfour

/-- A cube-weight ratio is a cube root of unity. -/
theorem caiFuCubeWeight_ratio_pow_three
    (omega rho : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hrho : rho = omega ∨ rho = omega ^ 2) :
    rho ^ 3 = 1 := by
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  rcases hrho with rfl | rfl
  · exact hthree
  · calc
      (omega ^ 2) ^ 3 = (omega ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hthree]; ring

/-- Tensor form with the paper's preferred normalized exceptional
coordinates. -/
def caiFuThreeProbeRootNormalForm
    (scalar xi x y z : K)
    (bits : Fin 3 → Fin 2) : K :=
  scalar *
    (if bits 0 = 0 then x else 1) *
    (if bits 1 = 0 then y else 1) *
    (if bits 2 = 0 then z else 1) *
    caiFuThreeProbeRootExceptional xi bits

/-- The connected cube-root D/E branch in the paper's final
`[1,-1,xi,-xi]` coordinates, with the exact scalar and
`xi ∈ {omega,omega²}`. -/
theorem caiFuThreeProbe_cubeConnectedRootNormalForm
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega x xPrime y yPrime z zPrime : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hx : CaiFuCubeWeight omega x)
    (hxPrime : CaiFuCubeWeight omega xPrime)
    (hxxPrime : x ≠ xPrime)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstD : CaiFuTernaryFirstD P table x)
    (hfirstE : CaiFuTernaryFirstE P table xPrime)
    (hmiddleD : CaiFuTernaryMiddleD P table y)
    (hmiddleE : CaiFuTernaryMiddleE P table yPrime)
    (hlastD : CaiFuTernaryLastD P table z)
    (hlastE : CaiFuTernaryLastE P table zPrime) :
    ∃ xi rho : P.K,
      CaiFuCubeWeight omega xi ∧
        xi = rho ^ 2 ∧
        (rho = omega ∨ rho = omega ^ 2) ∧
        -(table ![1, 1, 1]) * rho ≠ 0 ∧
        table = caiFuThreeProbeRootNormalForm
          (-(table ![1, 1, 1]) * rho) xi x y z := by
  obtain ⟨rho, hrho, _hxPrime, _hyPrime,
      _hzPrime, htable⟩ :=
    caiFuThreeProbe_cubeConnectedNormalForm
      P table omega x xPrime y yPrime z zPrime
      hpoly hx hxPrime hxxPrime hnot
      hfirstD hfirstE hmiddleD hmiddleE
      hlastD hlastE
  let xi := rho ^ 2
  have hxi : CaiFuCubeWeight omega xi :=
    caiFuCubeWeight_ratio_square omega rho hpoly hrho
  have hthree : rho ^ 3 = 1 :=
    caiFuCubeWeight_ratio_pow_three omega rho hpoly hrho
  have hrho0 : rho ≠ 0 := by
    intro hzero
    simp [hzero] at hthree
  have h111 := caiFuThreeProbe_DE_h111_ne_zero
    P table x xPrime y yPrime z zPrime hnot
    hfirstD hfirstE hmiddleD hmiddleE hlastD hlastE
  have hscale : -(table ![1, 1, 1]) * rho ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h111) hrho0
  refine ⟨xi, rho, hxi, rfl, hrho, hscale, ?_⟩
  funext bits
  conv_lhs => rw [htable]
  simp only [caiFuThreeProbeConnectedNormalForm,
    caiFuThreeProbeRootNormalForm]
  rw [caiFuThreeProbeConnectedExceptional_root
    rho hthree bits]
  ring

end SymPlGH.Bridge
