module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledBooleanBranch
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSupportTripleXor

/-!
# The nonzero-vacuum Boolean tableau step of Cai–Fu Lemma 3.10

After a first-coordinate split, the paper uses two XOR-closed
supports: the zero section and the sum of both sections. A witness
that the original Boolean support is not XOR-closed forces the
summed section to take both values one and two. This is the precise
algebraic source of a distinct-nonzero-value unary in the induction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement

private theorem caiFuBoolean_trace_nonzero
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (first second : (Fin n → Fin 2) → K)
    (hboolean : ∀ bits, second bits = 0 ∨ second bits = 1)
    (bits : Fin n → Fin 2)
    (hfirst : first bits = 1) :
    first bits + second bits ≠ 0 := by
  rcases hboolean bits with hzero | hone
  · rw [hfirst, hzero]
    norm_num
  · rw [hfirst, hone]
    norm_num

/-- The exact nonzero-vacuum branch in the Boolean tableau.
The suffix `a` is supported by the zero section, `b` by the one
section, and the full XOR word is missing on the one section.
If both relevant supports are XOR-closed, the summed trace has
literal values `2` and `1` at two ordered suffixes. -/
theorem caiFuBooleanTableau_vacuumOne_trace_twoValues
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (zeroSection oneSection : (Fin n → Fin 2) → K)
    (hbooleanZero : ∀ bits, zeroSection bits = 0 ∨ zeroSection bits = 1)
    (hbooleanOne : ∀ bits, oneSection bits = 0 ∨ oneSection bits = 1)
    (a b : Fin n → Fin 2)
    (ha : zeroSection a = 1)
    (hb : oneSection b = 1)
    (hmissing : oneSection (binaryXor a b) = 0)
    (hzeroClosed : ∀ x y,
      zeroSection x ≠ 0 → zeroSection y ≠ 0 →
        zeroSection (binaryXor x y) ≠ 0)
    (htraceClosed : ∀ x y,
      zeroSection x + oneSection x ≠ 0 →
      zeroSection y + oneSection y ≠ 0 →
        zeroSection (binaryXor x y) +
          oneSection (binaryXor x y) ≠ 0) :
    zeroSection b + oneSection b = 2 ∧
      zeroSection (binaryXor a b) +
        oneSection (binaryXor a b) = 1 := by
  have htraceA : zeroSection a + oneSection a ≠ 0 :=
    caiFuBoolean_trace_nonzero zeroSection oneSection
      hbooleanOne a ha
  have htraceB : zeroSection b + oneSection b ≠ 0 := by
    have hcomm : zeroSection b + oneSection b =
        oneSection b + zeroSection b := add_comm _ _
    rw [hcomm]
    exact caiFuBoolean_trace_nonzero oneSection zeroSection
      hbooleanZero b hb
  have htraceC := htraceClosed a b htraceA htraceB
  have hzeroC : zeroSection (binaryXor a b) = 1 := by
    rcases hbooleanZero (binaryXor a b) with hzero | hone
    · exact False.elim (htraceC (by simp [hzero, hmissing]))
    · exact hone
  have hzeroB : zeroSection b = 1 := by
    have hnonzeroA : zeroSection a ≠ 0 := by rw [ha]; exact one_ne_zero
    have hnonzeroC : zeroSection (binaryXor a b) ≠ 0 := by
      rw [hzeroC]
      exact one_ne_zero
    have hclosed := hzeroClosed a (binaryXor a b)
      hnonzeroA hnonzeroC
    have hcancel : binaryXor a (binaryXor a b) = b := by
      rw [← binaryXor_assoc, binaryXor_self_zero,
        binaryXor_zero_left]
    rw [hcancel] at hclosed
    rcases hbooleanZero b with hzero | hone
    · exact False.elim (hclosed hzero)
    · exact hone
  constructor
  · rw [hzeroB, hb]
    norm_num
  · rw [hzeroC, hmissing]
    norm_num

/-- The same tableau witness excludes every common nonzero scale for
the trace: its two supported entries are exactly two and one. -/
theorem caiFuBooleanTableau_vacuumOne_trace_notScaledBoolean
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (zeroSection oneSection : (Fin n → Fin 2) → K)
    (hbooleanZero : ∀ bits, zeroSection bits = 0 ∨ zeroSection bits = 1)
    (hbooleanOne : ∀ bits, oneSection bits = 0 ∨ oneSection bits = 1)
    (a b : Fin n → Fin 2)
    (ha : zeroSection a = 1)
    (hb : oneSection b = 1)
    (hmissing : oneSection (binaryXor a b) = 0)
    (hzeroClosed : ∀ x y,
      zeroSection x ≠ 0 → zeroSection y ≠ 0 →
        zeroSection (binaryXor x y) ≠ 0)
    (htraceClosed : ∀ x y,
      zeroSection x + oneSection x ≠ 0 →
      zeroSection y + oneSection y ≠ 0 →
        zeroSection (binaryXor x y) +
          oneSection (binaryXor x y) ≠ 0) :
    ¬ CaiFuScaledBooleanTable
      (fun bits => zeroSection bits + oneSection bits) := by
  obtain ⟨htwo, hone⟩ :=
    caiFuBooleanTableau_vacuumOne_trace_twoValues
      zeroSection oneSection hbooleanZero hbooleanOne
      a b ha hb hmissing hzeroClosed htraceClosed
  apply (caiFu_not_scaledBooleanTable_iff
    (fun bits => zeroSection bits + oneSection bits)).mpr
  refine ⟨b, binaryXor a b, ?_, ?_, ?_⟩
  · rw [htwo]
    norm_num
  · rw [hone]
    norm_num
  · rw [htwo, hone]
    norm_num

/-- The zero-vacuum branch uses triple XOR closure rather than the
linear closure of the preceding branch. Two words are supported by
one section, a third by the other, and the triple XOR is missing on
that other section. The trace again takes the literal values two and
one. The sections may be interchanged to cover both first-bit
orientations. -/
theorem caiFuBooleanTableau_zeroVacuum_trace_twoValues
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (firstSection secondSection : (Fin n → Fin 2) → K)
    (hbooleanFirst : ∀ bits,
      firstSection bits = 0 ∨ firstSection bits = 1)
    (hbooleanSecond : ∀ bits,
      secondSection bits = 0 ∨ secondSection bits = 1)
    (a b c : Fin n → Fin 2)
    (ha : firstSection a = 1)
    (hb : firstSection b = 1)
    (hc : secondSection c = 1)
    (hmissing :
      secondSection (binaryXor (binaryXor a b) c) = 0)
    (hfirstTriple : ∀ x y z,
      firstSection x ≠ 0 → firstSection y ≠ 0 →
      firstSection z ≠ 0 →
        firstSection (binaryXor (binaryXor x y) z) ≠ 0)
    (htraceTriple : ∀ x y z,
      firstSection x + secondSection x ≠ 0 →
      firstSection y + secondSection y ≠ 0 →
      firstSection z + secondSection z ≠ 0 →
        firstSection (binaryXor (binaryXor x y) z) +
          secondSection (binaryXor (binaryXor x y) z) ≠ 0) :
    firstSection c + secondSection c = 2 ∧
      firstSection (binaryXor (binaryXor a b) c) +
        secondSection (binaryXor (binaryXor a b) c) = 1 := by
  let d := binaryXor (binaryXor a b) c
  have htraceA : firstSection a + secondSection a ≠ 0 :=
    caiFuBoolean_trace_nonzero firstSection secondSection
      hbooleanSecond a ha
  have htraceB : firstSection b + secondSection b ≠ 0 :=
    caiFuBoolean_trace_nonzero firstSection secondSection
      hbooleanSecond b hb
  have htraceC : firstSection c + secondSection c ≠ 0 := by
    rw [add_comm]
    exact caiFuBoolean_trace_nonzero secondSection firstSection
      hbooleanFirst c hc
  have htraceD : firstSection d + secondSection d ≠ 0 :=
    htraceTriple a b c htraceA htraceB htraceC
  have hmissingD : secondSection d = 0 := hmissing
  have hfirstD : firstSection d = 1 := by
    rcases hbooleanFirst d with hzero | hone
    · exact False.elim (htraceD (by rw [hzero, hmissingD]; ring))
    · exact hone
  have hfirstC : firstSection c = 1 := by
    have hnonzeroA : firstSection a ≠ 0 := by rw [ha]; exact one_ne_zero
    have hnonzeroB : firstSection b ≠ 0 := by rw [hb]; exact one_ne_zero
    have hnonzeroD : firstSection d ≠ 0 := by rw [hfirstD]; exact one_ne_zero
    have hclosed := hfirstTriple a b d
      hnonzeroA hnonzeroB hnonzeroD
    have hcancel : binaryXor (binaryXor a b) d = c := by
      dsimp [d]
      rw [← binaryXor_assoc, binaryXor_self_zero,
        binaryXor_zero_left]
    rw [hcancel] at hclosed
    rcases hbooleanFirst c with hzero | hone
    · exact False.elim (hclosed hzero)
    · exact hone
  constructor
  · rw [hfirstC, hc]
    norm_num
  · rw [hfirstD, hmissing]
    norm_num

/-- In the zero-vacuum tableau branch, the two explicit trace values
rule out a common Boolean scale and supply Lemma 3.9's input. -/
theorem caiFuBooleanTableau_zeroVacuum_trace_notScaledBoolean
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (firstSection secondSection : (Fin n → Fin 2) → K)
    (hbooleanFirst : ∀ bits,
      firstSection bits = 0 ∨ firstSection bits = 1)
    (hbooleanSecond : ∀ bits,
      secondSection bits = 0 ∨ secondSection bits = 1)
    (a b c : Fin n → Fin 2)
    (ha : firstSection a = 1)
    (hb : firstSection b = 1)
    (hc : secondSection c = 1)
    (hmissing :
      secondSection (binaryXor (binaryXor a b) c) = 0)
    (hfirstTriple : ∀ x y z,
      firstSection x ≠ 0 → firstSection y ≠ 0 →
      firstSection z ≠ 0 →
        firstSection (binaryXor (binaryXor x y) z) ≠ 0)
    (htraceTriple : ∀ x y z,
      firstSection x + secondSection x ≠ 0 →
      firstSection y + secondSection y ≠ 0 →
      firstSection z + secondSection z ≠ 0 →
        firstSection (binaryXor (binaryXor x y) z) +
          secondSection (binaryXor (binaryXor x y) z) ≠ 0) :
    ¬ CaiFuScaledBooleanTable
      (fun bits => firstSection bits + secondSection bits) := by
  obtain ⟨htwo, hone⟩ :=
    caiFuBooleanTableau_zeroVacuum_trace_twoValues
      firstSection secondSection hbooleanFirst hbooleanSecond
      a b c ha hb hc hmissing hfirstTriple htraceTriple
  apply (caiFu_not_scaledBooleanTable_iff
    (fun bits => firstSection bits + secondSection bits)).mpr
  refine ⟨c, binaryXor (binaryXor a b) c, ?_, ?_, ?_⟩
  · rw [htwo]
    norm_num
  · rw [hone]
    norm_num
  · rw [htwo, hone]
    norm_num

/-- The support-closure premises in the zero-vacuum tableau follow
from actual affine-support certificates on the chosen section and
the trace. This statement carries the exact ordered suffix words
needed by the later physical coordinate pinning schedule. -/
theorem caiFuBooleanTableau_zeroVacuum_of_affineSupports
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (firstSection secondSection : (Fin n → Fin 2) → K)
    (hbooleanFirst : ∀ bits,
      firstSection bits = 0 ∨ firstSection bits = 1)
    (hbooleanSecond : ∀ bits,
      secondSection bits = 0 ∨ secondSection bits = 1)
    (a b c : Fin n → Fin 2)
    (ha : firstSection a = 1)
    (hb : firstSection b = 1)
    (hc : secondSection c = 1)
    (hmissing :
      secondSection (binaryXor (binaryXor a b) c) = 0)
    (hfirstAffine : IsBinaryAffineSupport
      ⟨n, firstSection⟩)
    (htraceAffine : IsBinaryAffineSupport
      ⟨n, fun bits => firstSection bits + secondSection bits⟩) :
    ¬ CaiFuScaledBooleanTable
      (fun bits => firstSection bits + secondSection bits) := by
  exact caiFuBooleanTableau_zeroVacuum_trace_notScaledBoolean
    firstSection secondSection hbooleanFirst hbooleanSecond
    a b c ha hb hc hmissing
    (fun x y z hx hy hz =>
      hfirstAffine.triple_xor ⟨n, firstSection⟩
        x y z hx hy hz)
    (fun x y z hx hy hz =>
      htraceAffine.triple_xor
        ⟨n, fun bits => firstSection bits + secondSection bits⟩
        x y z hx hy hz)

/-- In the nonzero-vacuum branch, three-word affine closure with the
supported zero word supplies the two-word XOR laws required by the
tableau. The exact values two and one therefore follow from just
the two affine-support certificates. -/
theorem caiFuBooleanTableau_vacuumOne_of_affineSupports
    {K : Type} [Field K] [CharZero K]
    {n : ℕ} (zeroSection oneSection : (Fin n → Fin 2) → K)
    (hbooleanZero : ∀ bits, zeroSection bits = 0 ∨ zeroSection bits = 1)
    (hbooleanOne : ∀ bits, oneSection bits = 0 ∨ oneSection bits = 1)
    (hzeroVacuum : zeroSection (fun _ => 0) = 1)
    (a b : Fin n → Fin 2)
    (ha : zeroSection a = 1)
    (hb : oneSection b = 1)
    (hmissing : oneSection (binaryXor a b) = 0)
    (hzeroAffine : IsBinaryAffineSupport
      ⟨n, zeroSection⟩)
    (htraceAffine : IsBinaryAffineSupport
      ⟨n, fun bits => zeroSection bits + oneSection bits⟩) :
    ¬ CaiFuScaledBooleanTable
      (fun bits => zeroSection bits + oneSection bits) := by
  have hzeroClosed : ∀ x y,
      zeroSection x ≠ 0 → zeroSection y ≠ 0 →
        zeroSection (binaryXor x y) ≠ 0 := by
    intro x y hx hy
    have h := hzeroAffine.triple_xor ⟨n, zeroSection⟩
      (fun _ => 0) x y (by
        change zeroSection (fun _ : Fin n => 0) ≠ 0
        rw [hzeroVacuum]
        exact one_ne_zero)
      hx hy
    simpa only [binaryXor_zero_left] using h
  have htraceVacuum :
      zeroSection (fun _ : Fin n => 0) +
        oneSection (fun _ : Fin n => 0) ≠ 0 :=
    caiFuBoolean_trace_nonzero zeroSection oneSection
      hbooleanOne (fun _ => 0) hzeroVacuum
  have htraceClosed : ∀ x y,
      zeroSection x + oneSection x ≠ 0 →
      zeroSection y + oneSection y ≠ 0 →
        zeroSection (binaryXor x y) +
          oneSection (binaryXor x y) ≠ 0 := by
    intro x y hx hy
    have h := htraceAffine.triple_xor
      ⟨n, fun bits => zeroSection bits + oneSection bits⟩
      (fun _ => 0) x y htraceVacuum hx hy
    simpa only [binaryXor_zero_left] using h
  exact caiFuBooleanTableau_vacuumOne_trace_notScaledBoolean
    zeroSection oneSection hbooleanZero hbooleanOne
    a b ha hb hmissing hzeroClosed htraceClosed

end SymPlGH.Bridge
