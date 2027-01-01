module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFixedCap
public import SymPlGH.Core.CaiFuMinimalDistinctValueFace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedLeftCopyCorollas

/-!
# Planar all-one trace of a two-point distinct-value face

The named left degree-one copy row is the all-one unary. Capping the
last port of a right boundary with that actual corolla sums over its
two values while retaining the remaining port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- One physical all-one cap sums the two right-table sections at
the last port, with no scalar factor. -/
theorem caiFuActualCopyOneTraceLast_value
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (bits : Fin (k + 1) → Fin 2) :
    (rightFanPinLast palette k right copyOne.boundary).sourceValue
        bits =
      right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            bits ![(0 : Fin 2)]) +
        right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            bits ![(1 : Fin 2)]) := by
  rw [rightFanPinLast_sourceValue]
  unfold diagonalFinalPair
  have hsplit (state : Fin 2) :
      (right.juxtapose copyOne.boundary).sourceValue
          (Fin.append (m := k + 1) (n := 2)
            bits ![state, state]) =
        right.sourceValue
            (Fin.append (m := k + 1) (n := 1)
              bits ![state]) *
          copyOne.boundary.sourceValue ![state] := by
    rw [PaletteFormalBoundary.sourceValue_juxtapose]
    change right.sourceValue
        ((Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.castAdd 1) *
        copyOne.boundary.sourceValue
          ((Fin.append (m := k + 1) (n := 2)
            bits ![state, state]) ∘ Fin.natAdd (k + 2)) = _
    have hprefix :
        (Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.castAdd 1 =
            Fin.append (m := k + 1) (n := 1)
              bits ![state] := by
      have hdouble : (![state, state] : Fin 2 → Fin 2) =
          Fin.snoc ![state] state := by
        funext index
        fin_cases index <;> simp
      rw [hdouble, Fin.append_snoc]
      exact Fin.snoc_comp_castSucc
    have hsuffix :
        (Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.natAdd (k + 2) =
            ![state] := by
      have hdouble : (![state, state] : Fin 2 → Fin 2) =
          Fin.snoc ![state] state := by
        funext index
        fin_cases index <;> simp
      rw [hdouble, Fin.append_snoc]
      funext index
      have hlast : Fin.natAdd (k + 2) index =
          Fin.last (k + 2) := by
        apply Fin.ext
        have hindex := index.isLt
        simp only [Fin.natAdd, Fin.last]
        omega
      simp only [Function.comp_apply]
      rw [hlast, Fin.snoc_last]
      fin_cases index
      rfl
    rw [hprefix, hsuffix]
  simp only [hsplit, copyOne.boundary_table]
  simp [Fin.sum_univ_two]

private theorem caiFuAppend_init_last {n : ℕ}
    (word : Fin (n + 1) → Fin 2) :
    Fin.append (m := n) (n := 1) (Fin.init word)
      ![word (Fin.last n)] = word := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hindex : Fin.natAdd n (0 : Fin 1) =
        Fin.last n := Fin.ext rfl
    rw [← hindex]
    exact Fin.append_right (Fin.init word)
      ![word (Fin.last n)] (0 : Fin 1)
  · intro j
    have hindex : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
    rw [← hindex]
    exact Fin.append_left (Fin.init word)
      ![word (Fin.last n)] j

private theorem caiFuInit_of_append_eq {n : ℕ}
    (bits : Fin n → Fin 2) (state : Fin 2)
    (word : Fin (n + 1) → Fin 2)
    (h : Fin.append (m := n) (n := 1) bits ![state] = word) :
    bits = Fin.init word := by
  funext i
  have hi := congrFun h i.castSucc
  have hcast : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
  rw [hcast, Fin.append_left] at hi
  exact hi

private theorem caiFuLast_of_append_eq {n : ℕ}
    (bits : Fin n → Fin 2) (state : Fin 2)
    (word : Fin (n + 1) → Fin 2)
    (h : Fin.append (m := n) (n := 1) bits ![state] = word) :
    state = word (Fin.last n) := by
  have hi := congrFun h (Fin.last n)
  have hcast : Fin.last n = Fin.natAdd n (0 : Fin 1) :=
    Fin.ext rfl
  rw [hcast, Fin.append_right] at hi
  exact hi

/-- With only two complementary support points, one planar all-one
cap retains both exact coefficients and the complementary support. -/
theorem caiFuActualCopyOneTraceLast_twoPoint
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (first second : Fin (k + 2) → Fin 2)
    (hfull : ∀ port, first port ≠ second port)
    (hsupport : ∀ bits, right.sourceValue bits ≠ 0 →
      bits = first ∨ bits = second) :
    let reduced := rightFanPinLast palette k right copyOne.boundary
    reduced.sourceValue (Fin.init first) = right.sourceValue first ∧
    reduced.sourceValue (Fin.init second) = right.sourceValue second ∧
    (∀ port : Fin (k + 1),
      Fin.init first port ≠ Fin.init second port) ∧
    (∀ bits, reduced.sourceValue bits ≠ 0 →
      bits = Fin.init first ∨ bits = Fin.init second) := by
  let reduced := rightFanPinLast palette k right copyOne.boundary
  have hprefixDistinct : Fin.init first ≠ Fin.init second := by
    intro heq
    have hi := congrFun heq (0 : Fin (k + 1))
    exact hfull ((0 : Fin (k + 1)).castSucc) hi
  have hsectionFirst (state : Fin 2) :
      right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            (Fin.init first) ![state]) =
        if state = first (Fin.last (k + 1)) then
          right.sourceValue first else 0 := by
    by_cases hstate : state = first (Fin.last (k + 1))
    · subst state
      rw [caiFuAppend_init_last]
      simp
    · have hnotFirst : Fin.append (m := k + 1) (n := 1)
          (Fin.init first) ![state] ≠ first := by
        intro heq
        exact hstate (caiFuLast_of_append_eq _ _ _ heq)
      have hnotSecond : Fin.append (m := k + 1) (n := 1)
          (Fin.init first) ![state] ≠ second := by
        intro heq
        exact hprefixDistinct
          (caiFuInit_of_append_eq _ _ _ heq)
      have hzero : right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            (Fin.init first) ![state]) = 0 := by
        by_contra hnonzero
        rcases hsupport _ hnonzero with heq | heq
        · exact hnotFirst heq
        · exact hnotSecond heq
      simp [hstate, hzero]
  have hsectionSecond (state : Fin 2) :
      right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            (Fin.init second) ![state]) =
        if state = second (Fin.last (k + 1)) then
          right.sourceValue second else 0 := by
    by_cases hstate : state = second (Fin.last (k + 1))
    · subst state
      rw [caiFuAppend_init_last]
      simp
    · have hnotSecond : Fin.append (m := k + 1) (n := 1)
          (Fin.init second) ![state] ≠ second := by
        intro heq
        exact hstate (caiFuLast_of_append_eq _ _ _ heq)
      have hnotFirst : Fin.append (m := k + 1) (n := 1)
          (Fin.init second) ![state] ≠ first := by
        intro heq
        exact hprefixDistinct.symm
          (caiFuInit_of_append_eq _ _ _ heq)
      have hzero : right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            (Fin.init second) ![state]) = 0 := by
        by_contra hnonzero
        rcases hsupport _ hnonzero with heq | heq
        · exact hnotFirst heq
        · exact hnotSecond heq
      simp [hstate, hzero]
  have hbinary (state : Fin 2) :
      state = 0 ∨ state = 1 := by
    fin_cases state <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [caiFuActualCopyOneTraceLast_value]
    rw [hsectionFirst, hsectionFirst]
    rcases hbinary (first (Fin.last (k + 1))) with h | h <;>
      simp [h]
  · rw [caiFuActualCopyOneTraceLast_value]
    rw [hsectionSecond, hsectionSecond]
    rcases hbinary (second (Fin.last (k + 1))) with h | h <;>
      simp [h]
  · intro port
    exact hfull port.castSucc
  · intro bits hbits
    by_contra hne
    have hneFirst : bits ≠ Fin.init first := by
      intro heq
      exact hne (Or.inl heq)
    have hneSecond : bits ≠ Fin.init second := by
      intro heq
      exact hne (Or.inr heq)
    have hzero (state : Fin 2) :
        right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            bits ![state]) = 0 := by
      by_contra hnonzero
      rcases hsupport _ hnonzero with heq | heq
      · exact hneFirst (caiFuInit_of_append_eq _ _ _ heq)
      · exact hneSecond (caiFuInit_of_append_eq _ _ _ heq)
    rw [caiFuActualCopyOneTraceLast_value,
      hzero 0, hzero 1] at hbits
    exact hbits (by simp)

/-- Repeated planar all-one caps turn a complementary two-point
right boundary into one actual right unary. Its two entries are the
original distinct nonzero values, in the order determined by the
surviving first port. -/
theorem caiFuActualTwoPoint_traceToRightUnary
    (palette : Palette F 2)
    (copyOne : CaiFuNamedLeftCopyOne palette) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (first second : Fin arity → Fin 2),
      (∀ port, first port ≠ second port) →
      (∀ bits, right.sourceValue bits ≠ 0 →
        bits = first ∨ bits = second) →
      right.sourceValue first ≠ 0 →
      right.sourceValue second ≠ 0 →
      right.sourceValue first ≠ right.sourceValue second →
      ∃ (unary : PaletteFormalBoundary palette
          (fun _ : Fin 1 => false))
        (firstState secondState : Fin 2),
        firstState ≠ secondState ∧
        unary.sourceValue ![firstState] =
          right.sourceValue first ∧
        unary.sourceValue ![secondState] =
          right.sourceValue second := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro right first second hfull hsupport hfirst hsecond hdiff
    cases arity with
    | zero =>
        have heq : first = second := by
          funext port
          exact port.elim0
        exact False.elim (hdiff (congrArg right.sourceValue heq))
    | succ arity =>
      cases arity with
      | zero =>
          let firstState := first (0 : Fin 1)
          let secondState := second (0 : Fin 1)
          have hfirstWord : (![firstState] : Fin 1 → Fin 2) = first := by
            funext port
            fin_cases port
            rfl
          have hsecondWord : (![secondState] : Fin 1 → Fin 2) = second := by
            funext port
            fin_cases port
            rfl
          refine ⟨right, firstState, secondState, hfull 0,
            ?_, ?_⟩
          · rw [hfirstWord]
          · rw [hsecondWord]
      | succ k =>
          let reduced := rightFanPinLast palette k right
            copyOne.boundary
          obtain ⟨hfirstValue, hsecondValue,
            hfull', hsupport'⟩ :=
            caiFuActualCopyOneTraceLast_twoPoint palette k
              right copyOne first second hfull hsupport
          obtain ⟨unary, firstState, secondState,
            hstates, hreadFirst, hreadSecond⟩ :=
            ih (k + 1) (by omega) reduced
              (Fin.init first) (Fin.init second)
              hfull' hsupport'
              (by rw [hfirstValue]; exact hfirst)
              (by rw [hsecondValue]; exact hsecond)
              (by rw [hfirstValue, hsecondValue]; exact hdiff)
          refine ⟨unary, firstState, secondState,
            hstates, ?_, ?_⟩
          · rw [hreadFirst, hfirstValue]
          · rw [hreadSecond, hsecondValue]

/-- A literal EQ₁ cap removes one port of an all-ones pure tensor,
retaining its unique nonzero coefficient. -/
theorem caiFuActualCopyOneTraceLast_pureOne
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (scalar : F)
    (hvalue : right.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, right.sourceValue bits ≠ 0 →
      bits = fun _ => 1) :
    let reduced := rightFanPinLast palette k right copyOne.boundary
    reduced.sourceValue (fun _ => 1) = scalar ∧
      ∀ bits, reduced.sourceValue bits ≠ 0 →
        bits = fun _ => 1 := by
  let reduced := rightFanPinLast palette k right copyOne.boundary
  have honeAppend : Fin.append (m := k + 1) (n := 1)
      (fun _ => (1 : Fin 2)) ![(1 : Fin 2)] =
      (fun _ : Fin (k + 2) => (1 : Fin 2)) := by
    funext port
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) port <;>
      simp
  have hzeroSection : right.sourceValue
      (Fin.append (m := k + 1) (n := 1)
        (fun _ => (1 : Fin 2)) ![(0 : Fin 2)]) = 0 := by
    by_contra hnonzero
    have hall := honly _ hnonzero
    have hlast := caiFuLast_of_append_eq _ _ _ hall
    simp at hlast
  constructor
  · rw [caiFuActualCopyOneTraceLast_value,
      hzeroSection, honeAppend, hvalue]
    simp
  · intro bits hbits
    by_contra hne
    have hzero (state : Fin 2) :
        right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            bits ![state]) = 0 := by
      by_contra hnonzero
      have hall := honly _ hnonzero
      have hinit := caiFuInit_of_append_eq bits state
        (fun _ : Fin (k + 2) => (1 : Fin 2)) hall
      have hconst :
          Fin.init (fun _ : Fin (k + 2) => (1 : Fin 2)) =
            (fun _ : Fin (k + 1) => (1 : Fin 2)) := rfl
      exact hne (hinit.trans hconst)
    rw [caiFuActualCopyOneTraceLast_value,
      hzero 0, hzero 1] at hbits
    exact hbits (by simp)

/-- A nonzero all-ones right pure tensor becomes an exact scaled
right one pin by repeatedly closing its last port with the named
left EQ₁ corolla. -/
theorem caiFuActualPureOne_traceToRightPin
    (palette : Palette F 2)
    (copyOne : CaiFuNamedLeftCopyOne palette) :
    ∀ (arity : ℕ) (_positive : 0 < arity)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false)) (scalar : F),
      right.sourceValue (fun _ => 1) = scalar →
      (∀ bits, right.sourceValue bits ≠ 0 →
        bits = fun _ => 1) →
      ∃ unary : PaletteFormalBoundary palette
          (fun _ : Fin 1 => false),
        unary.sourceValue ![(0 : Fin 2)] = 0 ∧
        unary.sourceValue ![(1 : Fin 2)] = scalar := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro positive right scalar hvalue honly
    cases arity with
    | zero => omega
    | succ arity =>
      cases arity with
      | zero =>
          refine ⟨right, ?_, ?_⟩
          · by_contra hnonzero
            have hall := honly ![(0 : Fin 2)] hnonzero
            have hfirst := congrFun hall (0 : Fin 1)
            simp at hfirst
          · have hone : (![1] : Fin 1 → Fin 2) =
                (fun _ => (1 : Fin 2)) := by
              funext port
              fin_cases port
              rfl
            rw [hone, hvalue]
      | succ k =>
          let reduced := rightFanPinLast palette k right
            copyOne.boundary
          obtain ⟨hvalue', honly'⟩ :=
            caiFuActualCopyOneTraceLast_pureOne
              palette k right copyOne scalar hvalue honly
          exact ih (k + 1) (by omega) (by omega)
            reduced scalar hvalue' honly'

end SymPlGH.Bridge
