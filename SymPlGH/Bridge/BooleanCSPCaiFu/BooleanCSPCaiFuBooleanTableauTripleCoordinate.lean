module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauCoordinate

/-!
# Ordered coordinate for the zero-vacuum Boolean tableau

Three supported words whose triple XOR is missing cannot have the
same bit at every physical port. At a port with a two-against-one
pattern, the three words can be ordered as two majority sections and
one minority section, retaining the original suffix order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement

private theorem caiFuBoolean_orientedTripleSection
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1))
    (first second third : Fin (n + 1) → Fin 2)
    (hsame : first port = second port)
    (hfirst : table first = 1)
    (hsecond : table second = 1)
    (hthird : table third = 1)
    (hmissing : table
      (binaryXor (binaryXor first second) third) = 0) :
    ∃ a b c : Fin n → Fin 2,
      caiFuBooleanSectionAt table port (first port) a = 1 ∧
      caiFuBooleanSectionAt table port (first port) b = 1 ∧
      caiFuBooleanSectionAt table port (third port) c = 1 ∧
      caiFuBooleanSectionAt table port (third port)
        (binaryXor (binaryXor a b) c) = 0 := by
  let a := port.removeNth first
  let b := port.removeNth second
  let c := port.removeNth third
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · change table (port.insertNth (first port)
        (port.removeNth first)) = 1
    exact (congrArg table
      (Fin.insertNth_self_removeNth port first)).trans hfirst
  · change table (port.insertNth (first port)
        (port.removeNth second)) = 1
    rw [hsame]
    exact (congrArg table
      (Fin.insertNth_self_removeNth port second)).trans hsecond
  · change table (port.insertNth (third port)
        (port.removeNth third)) = 1
    exact (congrArg table
      (Fin.insertNth_self_removeNth port third)).trans hthird
  · have hbit :
        (binaryXor (binaryXor first second) third) port =
          third port := by
      change first port + second port + third port = third port
      rw [hsame]
      have h : ∀ x y : Fin 2, x + x + y = y := by decide
      exact h (second port) (third port)
    have hsuffix :
        port.removeNth (binaryXor (binaryXor first second) third) =
          binaryXor (binaryXor a b) c := by
      funext i
      rfl
    have h := (congrArg table
      (Fin.insertNth_self_removeNth port
        (binaryXor (binaryXor first second) third))).trans hmissing
    rw [hbit, hsuffix] at h
    exact h

/-- A zero-vacuum triple-XOR support witness selects one actual port
and three ordered suffix words in the precise form used by the
two-section tableau. The majority state may be zero or one. -/
theorem caiFuBoolean_zeroVacuum_orientedTripleSection
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (first second third : Fin (n + 1) → Fin 2)
    (hfirst : table first = 1)
    (hsecond : table second = 1)
    (hthird : table third = 1)
    (hmissing : table
      (binaryXor (binaryXor first second) third) = 0) :
    ∃ (port : Fin (n + 1)) (majority minority : Fin 2),
      majority ≠ minority ∧
      ∃ a b c : Fin n → Fin 2,
        caiFuBooleanSectionAt table port majority a = 1 ∧
        caiFuBooleanSectionAt table port majority b = 1 ∧
        caiFuBooleanSectionAt table port minority c = 1 ∧
        caiFuBooleanSectionAt table port minority
          (binaryXor (binaryXor a b) c) = 0 := by
  have hport : ∃ port : Fin (n + 1),
      first port ≠ second port ∨ second port ≠ third port := by
    by_contra hnone
    have hsame : ∀ port, first port = second port ∧
        second port = third port := by
      intro port
      have hn := not_or.mp (not_exists.mp hnone port)
      exact ⟨not_not.mp hn.1, not_not.mp hn.2⟩
    have hsecondFirst : second = first := by
      funext port
      exact (hsame port).1.symm
    have hthirdFirst : third = first := by
      funext port
      exact (hsame port).2.symm.trans (hsame port).1.symm
    rw [hsecondFirst, hthirdFirst,
      binaryXor_self_zero, binaryXor_zero_left, hfirst] at hmissing
    exact zero_ne_one hmissing.symm
  obtain ⟨port, hdiff⟩ := hport
  have hmajor : ∀ x y z : Fin 2, x ≠ y ∨ y ≠ z →
      (x = y ∧ x ≠ z) ∨
      (x = z ∧ x ≠ y) ∨
      (y = z ∧ y ≠ x) := by decide
  rcases hmajor (first port) (second port) (third port) hdiff with
    hcase | hcase | hcase
  · obtain ⟨a, b, c, ha, hb, hc, hd⟩ :=
      caiFuBoolean_orientedTripleSection table port
        first second third hcase.1
        hfirst hsecond hthird hmissing
    exact ⟨port, first port, third port, hcase.2,
      a, b, c, ha, hb, hc, hd⟩
  · have hswap :
        binaryXor (binaryXor first third) second =
          binaryXor (binaryXor first second) third := by
      funext i
      dsimp [binaryXor]
      ac_rfl
    have hmiss : table
        (binaryXor (binaryXor first third) second) = 0 := by
      rw [hswap]
      exact hmissing
    obtain ⟨a, b, c, ha, hb, hc, hd⟩ :=
      caiFuBoolean_orientedTripleSection table port
        first third second hcase.1
        hfirst hthird hsecond hmiss
    exact ⟨port, first port, second port, hcase.2,
      a, b, c, ha, hb, hc, hd⟩
  · have hrotate :
        binaryXor (binaryXor second third) first =
          binaryXor (binaryXor first second) third := by
      funext i
      dsimp [binaryXor]
      ac_rfl
    have hmiss : table
        (binaryXor (binaryXor second third) first) = 0 := by
      rw [hrotate]
      exact hmissing
    obtain ⟨a, b, c, ha, hb, hc, hd⟩ :=
      caiFuBoolean_orientedTripleSection table port
        second third first hcase.1
        hsecond hthird hfirst hmiss
    exact ⟨port, second port, first port, hcase.2,
      a, b, c, ha, hb, hc, hd⟩

/-- If every one-port section and every all-one trace has affine
support, a missing triple XOR in the full Boolean support forces a
literal non-Boolean trace at some physical port. The trace is always
written in the canonical zero-plus-one order, regardless of which
state is the majority among the three support witnesses. -/
theorem caiFuBoolean_zeroVacuum_selectedTrace_notScaled
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (hboolean : ∀ word, table word = 0 ∨ table word = 1)
    (first second third : Fin (n + 1) → Fin 2)
    (hfirst : table first = 1)
    (hsecond : table second = 1)
    (hthird : table third = 1)
    (hmissing : table
      (binaryXor (binaryXor first second) third) = 0)
    (hsectionAffine : ∀ port : Fin (n + 1),
      ∀ state : Fin 2,
        IsBinaryAffineSupport
          ⟨n, caiFuBooleanSectionAt table port state⟩)
    (htraceAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, fun bits =>
          caiFuBooleanSectionAt table port 0 bits +
            caiFuBooleanSectionAt table port 1 bits⟩) :
    ∃ port : Fin (n + 1),
      ¬ CaiFuScaledBooleanTable
        (fun bits =>
          caiFuBooleanSectionAt table port 0 bits +
            caiFuBooleanSectionAt table port 1 bits) := by
  obtain ⟨port, majority, minority, hdiff,
    a, b, c, ha, hb, hc, hd⟩ :=
    caiFuBoolean_zeroVacuum_orientedTripleSection
      table first second third hfirst hsecond hthird hmissing
  have hboolMajority : ∀ bits,
      caiFuBooleanSectionAt table port majority bits = 0 ∨
        caiFuBooleanSectionAt table port majority bits = 1 := by
    intro bits
    exact hboolean _
  have hboolMinority : ∀ bits,
      caiFuBooleanSectionAt table port minority bits = 0 ∨
        caiFuBooleanSectionAt table port minority bits = 1 := by
    intro bits
    exact hboolean _
  have htraceEq (bits : Fin n → Fin 2) :
      caiFuBooleanSectionAt table port majority bits +
          caiFuBooleanSectionAt table port minority bits =
        caiFuBooleanSectionAt table port 0 bits +
          caiFuBooleanSectionAt table port 1 bits := by
    fin_cases majority <;> fin_cases minority <;>
      simp_all [add_comm]
  have htraceAffine' : IsBinaryAffineSupport
      ⟨n, fun bits =>
        caiFuBooleanSectionAt table port majority bits +
          caiFuBooleanSectionAt table port minority bits⟩ := by
    have hfun : (fun bits : Fin n → Fin 2 =>
          caiFuBooleanSectionAt table port majority bits +
            caiFuBooleanSectionAt table port minority bits) =
        (fun bits : Fin n → Fin 2 =>
          caiFuBooleanSectionAt table port 0 bits +
            caiFuBooleanSectionAt table port 1 bits) :=
      funext htraceEq
    rw [hfun]
    exact htraceAffine port
  have hnot := caiFuBooleanTableau_zeroVacuum_of_affineSupports
    (caiFuBooleanSectionAt table port majority)
    (caiFuBooleanSectionAt table port minority)
    hboolMajority hboolMinority a b c ha hb hc hd
    (hsectionAffine port majority) htraceAffine'
  refine ⟨port, ?_⟩
  intro hscaled
  apply hnot
  have hfun : (fun bits : Fin n → Fin 2 =>
        caiFuBooleanSectionAt table port majority bits +
          caiFuBooleanSectionAt table port minority bits) =
      (fun bits : Fin n → Fin 2 =>
        caiFuBooleanSectionAt table port 0 bits +
          caiFuBooleanSectionAt table port 1 bits) :=
    funext htraceEq
  rw [hfun]
  exact hscaled

end SymPlGH.Bridge
