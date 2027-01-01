module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeConnectedNormalForm

/-!
# The common E/D ratio in Cai–Fu Lemma 7.7

The connected case of the three cube-root probes first produces one
D and one E weight at each physical port. The D/E entry equations
force f111 to be nonzero for a non-product source. Comparing two
expressions for f001 and f010 then makes all three E/D ratios equal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- If all six D/E conditions hold, f111 cannot vanish unless the
entire ordered table is zero and hence product type. -/
theorem caiFuThreeProbe_DE_h111_ne_zero
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (x xPrime y yPrime z zPrime : P.K)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstD : CaiFuTernaryFirstD P table x)
    (hfirstE : CaiFuTernaryFirstE P table xPrime)
    (hmiddleD : CaiFuTernaryMiddleD P table y)
    (hmiddleE : CaiFuTernaryMiddleE P table yPrime)
    (hlastD : CaiFuTernaryLastD P table z)
    (_hlastE : CaiFuTernaryLastE P table zPrime) :
    table ![1, 1, 1] ≠ 0 := by
  intro ht
  have h011 : table ![0, 1, 1] = 0 := by
    have h := hfirstD.2
    change table ![0, 1, 1] +
      x * table ![1, 1, 1] = 0 at h
    simpa [ht] using h
  have h101 : table ![1, 0, 1] = 0 := by
    have h := hmiddleD.2
    change table ![1, 0, 1] +
      y * table ![1, 1, 1] = 0 at h
    simpa [ht] using h
  have h110 : table ![1, 1, 0] = 0 := by
    have h := hlastD.2
    change table ![1, 1, 0] +
      z * table ![1, 1, 1] = 0 at h
    simpa [ht] using h
  have h001 : table ![0, 0, 1] = 0 := by
    have h := hfirstE.1
    change table ![0, 0, 1] +
      xPrime * table ![1, 0, 1] = 0 at h
    simpa [h101] using h
  have h010 : table ![0, 1, 0] = 0 := by
    have h := hfirstE.2
    change table ![0, 1, 0] +
      xPrime * table ![1, 1, 0] = 0 at h
    simpa [h110] using h
  have h100 : table ![1, 0, 0] = 0 := by
    have h := hmiddleE.2
    change table ![1, 0, 0] +
      yPrime * table ![1, 1, 0] = 0 at h
    simpa [h110] using h
  have h000 : table ![0, 0, 0] = 0 := by
    have h := hfirstD.1
    change table ![0, 0, 0] +
      x * table ![1, 0, 0] = 0 at h
    simpa [h100] using h
  have htableZero :
      table = (fun _ : Fin 3 → Fin 2 => (0 : P.K)) := by
    funext bits
    have hbits : bits = ![bits 0, bits 1, bits 2] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits]
    generalize hb0 : bits 0 = b0
    generalize hb1 : bits 1 = b1
    generalize hb2 : bits 2 = b2
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [h000, h001, h010, h011,
        h100, h101, h110, ht]
  apply hnot
  rw [htableZero]
  exact caiFuZeroOneTable_productType P 3

/-- In the non-product connected D/E branch, the first-to-middle
and first-to-last E/D ratios agree, without dividing by f111. -/
theorem caiFuThreeProbe_DE_crossRatios
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (x xPrime y yPrime z zPrime : P.K)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstD : CaiFuTernaryFirstD P table x)
    (hfirstE : CaiFuTernaryFirstE P table xPrime)
    (hmiddleD : CaiFuTernaryMiddleD P table y)
    (hmiddleE : CaiFuTernaryMiddleE P table yPrime)
    (hlastD : CaiFuTernaryLastD P table z)
    (hlastE : CaiFuTernaryLastE P table zPrime) :
    xPrime * y = yPrime * x ∧
      xPrime * z = zPrime * x := by
  have ht := caiFuThreeProbe_DE_h111_ne_zero
    P table x xPrime y yPrime z zPrime hnot
    hfirstD hfirstE hmiddleD hmiddleE hlastD hlastE
  have hd : table ![0, 1, 1] =
      -x * table ![1, 1, 1] := by
    have h := hfirstD.2
    change table ![0, 1, 1] +
      x * table ![1, 1, 1] = 0 at h
    linear_combination h
  have hf : table ![1, 0, 1] =
      -y * table ![1, 1, 1] := by
    have h := hmiddleD.2
    change table ![1, 0, 1] +
      y * table ![1, 1, 1] = 0 at h
    linear_combination h
  have hg : table ![1, 1, 0] =
      -z * table ![1, 1, 1] := by
    have h := hlastD.2
    change table ![1, 1, 0] +
      z * table ![1, 1, 1] = 0 at h
    linear_combination h
  have hbFirst : table ![0, 0, 1] =
      xPrime * y * table ![1, 1, 1] := by
    have h := hfirstE.1
    change table ![0, 0, 1] +
      xPrime * table ![1, 0, 1] = 0 at h
    rw [hf] at h
    linear_combination h
  have hbMiddle : table ![0, 0, 1] =
      yPrime * x * table ![1, 1, 1] := by
    have h := hmiddleE.1
    change table ![0, 0, 1] +
      yPrime * table ![0, 1, 1] = 0 at h
    rw [hd] at h
    linear_combination h
  have hcFirst : table ![0, 1, 0] =
      xPrime * z * table ![1, 1, 1] := by
    have h := hfirstE.2
    change table ![0, 1, 0] +
      xPrime * table ![1, 1, 0] = 0 at h
    rw [hg] at h
    linear_combination h
  have hcLast : table ![0, 1, 0] =
      zPrime * x * table ![1, 1, 1] := by
    have h := hlastE.1
    change table ![0, 1, 0] +
      zPrime * table ![0, 1, 1] = 0 at h
    rw [hd] at h
    linear_combination h
  have hxyScaled :
      (xPrime * y - yPrime * x) *
        table ![1, 1, 1] = 0 := by
    linear_combination hbMiddle - hbFirst
  have hxzScaled :
      (xPrime * z - zPrime * x) *
        table ![1, 1, 1] = 0 := by
    linear_combination hcLast - hcFirst
  exact ⟨sub_eq_zero.mp
      ((mul_eq_zero.mp hxyScaled).resolve_right ht),
    sub_eq_zero.mp
      ((mul_eq_zero.mp hxzScaled).resolve_right ht)⟩

/-- The six source D/E weights share one ratio rho. This gives the
exact connected exceptional tensor form using only the nonzero
first D weight; the cube-root menu supplies that premise. -/
theorem caiFuThreeProbe_DE_commonNormalForm
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (x xPrime y yPrime z zPrime : P.K)
    (hx : x ≠ 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstD : CaiFuTernaryFirstD P table x)
    (hfirstE : CaiFuTernaryFirstE P table xPrime)
    (hmiddleD : CaiFuTernaryMiddleD P table y)
    (hmiddleE : CaiFuTernaryMiddleE P table yPrime)
    (hlastD : CaiFuTernaryLastD P table z)
    (hlastE : CaiFuTernaryLastE P table zPrime) :
    ∃ rho : P.K,
      xPrime = rho * x ∧
        yPrime = rho * y ∧
        zPrime = rho * z ∧
        table = caiFuThreeProbeConnectedNormalForm
          (table ![1, 1, 1]) rho x y z := by
  obtain ⟨hxy, hxz⟩ :=
    caiFuThreeProbe_DE_crossRatios
      P table x xPrime y yPrime z zPrime hnot
      hfirstD hfirstE hmiddleD hmiddleE
      hlastD hlastE
  let rho := xPrime / x
  have hxPrime : xPrime = rho * x := by
    dsimp [rho]
    field_simp [hx]
  have hyPrime : yPrime = rho * y := by
    dsimp [rho]
    field_simp [hx]
    linear_combination hxy.symm
  have hzPrime : zPrime = rho * z := by
    dsimp [rho]
    field_simp [hx]
    linear_combination hxz.symm
  have hpattern :
      CaiFuTernaryCubeDEPattern P table rho x y z := by
    rw [hxPrime] at hfirstE
    rw [hyPrime] at hmiddleE
    rw [hzPrime] at hlastE
    exact ⟨hfirstD, hfirstE, hmiddleD,
      hmiddleE, hlastD, hlastE⟩
  exact ⟨rho, hxPrime, hyPrime, hzPrime,
    caiFuThreeProbeConnectedNormalForm_of_DEPattern
      P table rho x y z hpattern⟩

end SymPlGH.Bridge
