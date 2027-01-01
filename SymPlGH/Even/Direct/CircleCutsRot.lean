module

public import SymPlGH.Even.Direct.CircleCutsInit

/-!
# The circles of a rotation of the normal form

Lemma 14.20 (the rotation of a port word past the factors) and Lemma 14.34.

The rotation of the first output word `P` of a map `J` past its input (`rotPastE`) is three composites: the cup of `Pᵛ`
beside the identities of the factors, the transport `T` beside the identity of `P`, then `J` between two identities,
then the cap of `P` beside the identities of the rest. A circle of the rotation is a circle of `T` or of `J` or crosses
a middle word through a closed class (`Expr.cutCount_comp_le`). The first middle word has no closed class: every letter
reaches the source through the identities of the factors or the target through the transport (which continues the
letters of `Pᵛ`) or the identity of `P`. The second middle word reaches the target through the identities of `Pᵛ` and
`P` off the input of `J`. The third has none: a letter of `Pᵛ` is joined by the snake to the last copy of `P`, which
reaches the target, and a letter of the output `P` of `J` is joined to one of `Pᵛ` by the cap. So the rotation has at
most the circle cuts of `T` and `J` and one for each letter of the input of `J` (`Expr.cutCount_rotPastE_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **A recipe giving no end a partner has no circle cut.** -/
theorem circleCutsOf_eq_nil {r : SymPlGH.Record.Direct.Expr} (h : ∀ e, joinPartner ws listOne tsrc r e = none) :
    circleCutsOf ws listOne tsrc rail r = [] := by
  classical
  refine List.filter_eq_nil_iff.mpr fun x _ hx => ?_
  obtain ⟨hinner, -⟩ := of_decide_eq_true hx
  exact hinner x (Relation.EqvGen.refl _) false (h _)

/-- **A genuine cap alone has no circle cut.** -/
theorem cutCount_cap (w : ℕ) : cutCount ws listOne tsrc rail (.cap w) = 0 := by
  unfold cutCount
  rw [show (respellFrom ws.length 0 (Expr.cap w)).2 = .cap ((0 + 1) * ws.length + w) from rfl,
    circleCutsOf_eq_nil _ _ _ _ (fun _ => rfl)]
  rfl

/-- **The identity of a list of words joins each place of its source with the same place of its target**, by one
strand. -/
theorem conn_idsE (e₀ : ℕ) (empty : ws.word e₀ = []) :
    ∀ (as : List ℕ) {i : ℕ}, i < (as.flatMap ws.word).length →
      Conn ws listOne tsrc (idsE e₀ as) (false, i) (true, i)
  | [], i, hi => by simp at hi
  | b :: as, i, hi => by
      simp only [List.flatMap_cons, List.length_append] at hi
      by_cases h : i < (ws.word b).length
      · exact Or.inl (conn_identity ws listOne tsrc h)
      · refine Or.inr ⟨(false, i - (ws.word b).length), (true, i - (ws.word b).length),
          conn_idsE e₀ empty as (by omega), ?_, ?_⟩ <;>
          simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen] <;> congr 1 <;> omega

variable {ws listOne tsrc}

/-- **The snake of a rotation**: the composite of the first three layers joins the letter `i` of the last copy of `P`
at its target to the letter `n - 1 - i` of `Pᵛ` at its target. -/
theorem conn_rotSnake {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr} (empty : ws.word e₀ = [])
    {n : ℕ} (ha : (ws.word a).length = n) (ha' : (ws.word a').length = n)
    (hTsrc : srcLen ws T = (us.flatMap ws.word).length + n) (hTtgt : tgtLen ws T = n + srcLen ws J)
    (hJtgt : tgtLen ws J = n + (rs.flatMap ws.word).length)
    (hT : ∀ k < n, Relation.EqvGen (Conn ws listOne tsrc T) (false, (us.flatMap ws.word).length + k) (true, k))
    {i : ℕ} (hi : i < n) :
    Conn ws listOne tsrc (.comp (.comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
      (.tensor (.identity a') (.tensor J (.identity a)))) (true, 2 * n + (rs.flatMap ws.word).length + i)
      (true, n - 1 - i) := by
  set u := (us.flatMap ws.word).length with hu
  set r := (rs.flatMap ws.word).length with hr
  set B : SymPlGH.Record.Direct.Expr :=
    .comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)) with hB
  set L3 : SymPlGH.Record.Direct.Expr := .tensor (.identity a') (.tensor J (.identity a)) with hL3
  rw [conn_comp_iff]
  have t₁ : Relation.EqvGen (CompStep ws listOne tsrc B L3) (2, 2 * n + r + i) (1, n + srcLen ws J + i) := by
    have := eqvGen_tensor_right ws listOne tsrc (f := .identity a') (eqvGen_tensor_right ws listOne tsrc
      (f := J) (Relation.EqvGen.rel _ _ (conn_identity ws listOne tsrc (w := a) (i := i) (by omega))))
    simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen, ha', hJtgt] at this
    have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc (f := B) this)
    simp only [compSecond_true, compSecond_false] at e
    rw [show i + (n + r) + n = 2 * n + r + i by omega, show i + srcLen ws J + n = n + srcLen ws J + i by omega]
      at e
    exact e
  have t₃ : Relation.EqvGen (CompStep ws listOne tsrc B L3) (1, n - 1 - i) (2, n - 1 - i) := by
    have := eqvGen_tensor_left ws listOne tsrc (g := .tensor J (.identity a)) (Relation.EqvGen.rel _ _
      (conn_identity ws listOne tsrc (w := a') (i := n - 1 - i) (by omega)))
    exact eqvGen_compSecond ws listOne tsrc (f := B) this
  have t₂ : Relation.EqvGen (CompStep ws listOne tsrc B L3) (1, n + srcLen ws J + i) (1, n - 1 - i) := by
    have hBc : Conn ws listOne tsrc B (true, n + srcLen ws J + i) (true, n - 1 - i) := by
      rw [conn_comp_iff]
      have q₁ : Relation.EqvGen (CompStep ws listOne tsrc (.tensor (idsE e₀ us) (.cup a'))
          (.tensor T (.identity a))) (2, n + srcLen ws J + i) (1, u + n + i) := by
        have := eqvGen_tensor_right ws listOne tsrc (f := T) (Relation.EqvGen.rel _ _
          (conn_identity ws listOne tsrc (w := a) (i := i) (by omega)))
        simp only [shiftPlace_false, shiftPlace_true, hTsrc, hTtgt] at this
        have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc
          (f := .tensor (idsE e₀ us) (.cup a')) this)
        simp only [compSecond_true, compSecond_false] at e
        rw [show i + (n + srcLen ws J) = n + srcLen ws J + i by omega, show i + (u + n) = u + n + i by omega]
          at e
        exact e
      have q₂ : Relation.EqvGen (CompStep ws listOne tsrc (.tensor (idsE e₀ us) (.cup a'))
          (.tensor T (.identity a))) (1, u + n + i) (1, u + (n - 1 - i)) := by
        have hc := conn_cup ws listOne tsrc (w := a') (i := n + i) (by omega)
        rw [ha', show 2 * n - 1 - (n + i) = n - 1 - i by omega] at hc
        have := eqvGen_tensor_right ws listOne tsrc (f := idsE e₀ us) (Relation.EqvGen.rel _ _ hc)
        simp only [shiftPlace_true, tgtLen_idsE ws e₀ empty] at this
        have e := eqvGen_compFirst ws listOne tsrc (g := .tensor T (.identity a)) this
        simp only [compFirst_true] at e
        rw [show n + i + u = u + n + i by omega, show n - 1 - i + u = u + (n - 1 - i) by omega] at e
        exact e
      have q₃ : Relation.EqvGen (CompStep ws listOne tsrc (.tensor (idsE e₀ us) (.cup a'))
          (.tensor T (.identity a))) (1, u + (n - 1 - i)) (2, n - 1 - i) := by
        have := eqvGen_tensor_left ws listOne tsrc (g := .identity a) (hT (n - 1 - i) (by omega))
        exact eqvGen_compSecond ws listOne tsrc (f := .tensor (idsE e₀ us) (.cup a')) this
      exact Relation.EqvGen.trans _ _ _ q₁ (Relation.EqvGen.trans _ _ _ q₂ q₃)
    exact eqvGen_compFirst ws listOne tsrc (g := L3) (Relation.EqvGen.rel _ _ hBc)
  exact Relation.EqvGen.trans _ _ _ t₁ (Relation.EqvGen.trans _ _ _ t₂ t₃)

variable (ws listOne tsrc) in
/-- The identities of a list of words have no cap. -/
theorem capAddrs_idsE (e₀ : ℕ) : ∀ as : List ℕ, capAddrs (idsE e₀ as) = []
  | [] => rfl
  | a :: as => by simp [idsE, capAddrs, capAddrs_idsE e₀ as]

variable (ws listOne tsrc) in
/-- **The closed classes of a middle word are at most its letters.** -/
theorem closedMiddle_le_tgtLen (f g : SymPlGH.Record.Direct.Expr) :
    closedMiddle ws listOne tsrc f g ≤ tgtLen ws f := by
  classical
  unfold closedMiddle
  exact (List.length_filter_le _ _).trans_eq List.length_range

/-- **The first middle word of a rotation has no closed class**: a letter of the input of the factors reaches the
source, a letter of the copy of `Pᵛ` is joined by the cup to one of the copy of `P`, which reaches the target. -/
theorem closedMiddle_rotFirst {e₀ a a' n : ℕ} {us : List ℕ} {T : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) (ha : (ws.word a).length = n) (ha' : (ws.word a').length = n)
    (hTsrc : srcLen ws T = (us.flatMap ws.word).length + n) :
    closedMiddle ws listOne tsrc (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)) = 0 := by
  have htL : tgtLen ws (.tensor (idsE e₀ us) (.cup a')) = (us.flatMap ws.word).length + 2 * n := by
    simp only [tgtLen, tgtLen_idsE ws e₀ empty, ha']
  have hopen : ∀ k, k < (us.flatMap ws.word).length + 2 * n →
      (k < (us.flatMap ws.word).length ∨ (us.flatMap ws.word).length + n ≤ k) →
      MidOpen ws listOne tsrc (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)) k := by
    intro k hk hk'
    rcases hk' with hk' | hk'
    · exact Or.inl ⟨k, Or.inl (conn_symm ws listOne tsrc _ (conn_idsE ws listOne tsrc e₀ empty us hk'))⟩
    · refine Or.inr ⟨k - ((us.flatMap ws.word).length + n) + tgtLen ws T,
        Or.inr ⟨(false, k - ((us.flatMap ws.word).length + n)), (true, k - ((us.flatMap ws.word).length + n)),
          conn_identity ws listOne tsrc (by omega), ?_, rfl⟩⟩
      rw [shiftPlace_false, hTsrc, Nat.sub_add_cancel hk']
  refine Nat.eq_zero_of_le_zero (closedMiddle_le ws listOne tsrc [] fun k hk _ => ?_)
  rw [htL] at hk
  by_cases hk' : (us.flatMap ws.word).length ≤ k ∧ k < (us.flatMap ws.word).length + n
  · refine ⟨(us.flatMap ws.word).length + (2 * n - 1 - (k - (us.flatMap ws.word).length)),
      Relation.EqvGen.rel _ _ ⟨by rw [htL]; omega, by rw [htL]; omega,
        Or.inl (Or.inr ⟨(true, k - (us.flatMap ws.word).length),
          (true, 2 * n - 1 - (k - (us.flatMap ws.word).length)), ?_, ?_, ?_⟩)⟩,
      hopen _ (by omega) (Or.inr (by omega))⟩
    · have h := conn_cup ws listOne tsrc (w := a') (i := k - (us.flatMap ws.word).length) (by omega)
      rwa [ha'] at h
    · rw [shiftPlace_true, tgtLen_idsE ws e₀ empty, Nat.sub_add_cancel hk'.1]
    · rw [shiftPlace_true, tgtLen_idsE ws e₀ empty, Nat.add_comm]
  · exact ⟨k, Relation.EqvGen.refl _, hopen k hk (by omega)⟩

/-- **The closed classes of the second middle word of a rotation lie on the input of the map**: off it, the identities
of `Pᵛ` and `P` reach the target. -/
theorem closedMiddle_rotSecond {a a' n : ℕ} {f J : SymPlGH.Record.Direct.Expr} (ha : (ws.word a).length = n)
    (ha' : (ws.word a').length = n) (hf : tgtLen ws f = n + srcLen ws J + n) :
    closedMiddle ws listOne tsrc f (.tensor (.identity a') (.tensor J (.identity a))) ≤ srcLen ws J := by
  have h := closedMiddle_le ws listOne tsrc (f := f) (g := .tensor (.identity a') (.tensor J (.identity a)))
    (List.range' n (srcLen ws J)) fun k hk hkS => by
      rw [hf] at hk
      refine ⟨k, Relation.EqvGen.refl _, Or.inr ?_⟩
      by_cases hk' : k < n
      · exact ⟨k, Or.inl (conn_identity ws listOne tsrc (by omega))⟩
      · have hk'' : n + srcLen ws J ≤ k := by
          by_contra hc
          exact hkS (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        refine ⟨k - (n + srcLen ws J) + tgtLen ws J + n, Or.inr ⟨(false, k - (n + srcLen ws J) + srcLen ws J),
          (true, k - (n + srcLen ws J) + tgtLen ws J), Or.inr ⟨(false, k - (n + srcLen ws J)),
            (true, k - (n + srcLen ws J)), conn_identity ws listOne tsrc (by omega), rfl, rfl⟩, ?_, ?_⟩⟩
        · rw [shiftPlace_false]
          simp only [srcLen, ha']
          congr 1
          omega
        · rw [shiftPlace_true]
          simp only [tgtLen, ha']
  simpa using h

/-- **The third middle word of a rotation has no closed class**: a letter of `Pᵛ` is joined by the snake to the last
copy of `P`, a letter of the output `P` of the map is joined to one of `Pᵛ` by the cap, and the rest reaches the target
through the identities. -/
theorem closedMiddle_rotThird {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) {n : ℕ} (ha : (ws.word a).length = n) (ha' : (ws.word a').length = n)
    (hTsrc : srcLen ws T = (us.flatMap ws.word).length + n) (hTtgt : tgtLen ws T = n + srcLen ws J)
    (hJtgt : tgtLen ws J = n + (rs.flatMap ws.word).length)
    (hT : ∀ k < n, Relation.EqvGen (Conn ws listOne tsrc T) (false, (us.flatMap ws.word).length + k) (true, k)) :
    closedMiddle ws listOne tsrc (.comp (.comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
      (.tensor (.identity a') (.tensor J (.identity a)))) (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a))) =
      0 := by
  set A : SymPlGH.Record.Direct.Expr := .comp (.comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
    (.tensor (.identity a') (.tensor J (.identity a))) with hA
  have htA : tgtLen ws A = 3 * n + (rs.flatMap ws.word).length := by
    simp only [A, tgtLen, hJtgt, ha, ha']
    omega
  have hopen : ∀ k, k < 3 * n + (rs.flatMap ws.word).length → 2 * n ≤ k →
      MidOpen ws listOne tsrc A (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a))) k := by
    intro k hk hk'
    refine Or.inr ?_
    by_cases hkr : k < 2 * n + (rs.flatMap ws.word).length
    · refine ⟨k - 2 * n, Or.inr ⟨(false, k - 2 * n), (true, k - 2 * n),
        Or.inl (conn_idsE ws listOne tsrc e₀ empty rs (by omega)), ?_, ?_⟩⟩
      · rw [shiftPlace_false]
        simp only [srcLen, ha]
        congr 1
        omega
      · rw [shiftPlace_true]
        simp only [tgtLen, Nat.add_zero]
    · refine ⟨k - 2 * n, Or.inr ⟨(false, k - 2 * n), (true, k - 2 * n),
        Or.inr ⟨(false, k - 2 * n - (rs.flatMap ws.word).length), (true, k - 2 * n - (rs.flatMap ws.word).length),
          conn_identity ws listOne tsrc (by omega), ?_, ?_⟩, ?_, ?_⟩⟩
      · rw [shiftPlace_false, srcLen_idsE ws e₀ empty]
        congr 1
        omega
      · rw [shiftPlace_true, tgtLen_idsE ws e₀ empty]
        congr 1
        omega
      · rw [shiftPlace_false]
        simp only [srcLen, ha]
        congr 1
        omega
      · rw [shiftPlace_true]
        simp only [tgtLen, Nat.add_zero]
  have snake : ∀ k < n, Relation.EqvGen (MidRel ws listOne tsrc A
      (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a)))) k
      (2 * n + (rs.flatMap ws.word).length + (n - 1 - k)) := by
    intro k hk
    have hc := conn_rotSnake (listOne := listOne) (tsrc := tsrc) empty ha ha' hTsrc hTtgt hJtgt hT
      (i := n - 1 - k) (by omega)
    rw [show n - 1 - (n - 1 - k) = k by omega] at hc
    exact Relation.EqvGen.rel _ _ ⟨by rw [htA]; omega, by rw [htA]; omega,
      Or.inl (conn_symm ws listOne tsrc _ hc)⟩
  refine Nat.eq_zero_of_le_zero (closedMiddle_le ws listOne tsrc [] fun k hk _ => ?_)
  rw [htA] at hk
  by_cases h₁ : k < n
  · exact ⟨_, snake k h₁, hopen _ (by omega) (by omega)⟩
  · by_cases h₂ : k < 2 * n
    · refine ⟨2 * n + (rs.flatMap ws.word).length + (n - 1 - (2 * n - 1 - k)),
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
          ⟨by rw [htA]; omega, by rw [htA]; omega, Or.inr (Or.inl ?_)⟩) (snake _ (by omega)),
        hopen _ (by omega) (by omega)⟩
      have h := conn_cap ws listOne tsrc (w := a) (i := k) (by omega)
      rwa [ha] at h
    · exact ⟨k, Relation.EqvGen.refl _, hopen k hk (by omega)⟩

/-- **The circle cuts of a rotation** (Section 14): at most those of the transport and of the map, and one
for each letter of the input of the map. -/
theorem cutCount_rotPastE_le {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) {n : ℕ} (ha : (ws.word a).length = n) (ha' : (ws.word a').length = n)
    (hTsrc : srcLen ws T = (us.flatMap ws.word).length + n) (hTtgt : tgtLen ws T = n + srcLen ws J)
    (hJtgt : tgtLen ws J = n + (rs.flatMap ws.word).length)
    (hT : ∀ k < n, Relation.EqvGen (Conn ws listOne tsrc T) (false, (us.flatMap ws.word).length + k) (true, k))
    (hw : (rotPastE e₀ a a' us rs T J).Within ws.length) (hty : (rotPastE e₀ a a' us rs T J).Typed ws) :
    cutCount ws listOne tsrc rail (rotPastE e₀ a a' us rs T J) ≤
      cutCount ws listOne tsrc rail T + cutCount ws listOne tsrc rail J + srcLen ws J := by
  obtain ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := hw
  obtain ⟨tA, tL4, tAL4⟩ := hty
  have k1 := cutCount_comp_le ws listOne tsrc rail (f := .tensor (idsE e₀ us) (.cup a'))
    (g := .tensor T (.identity a)) ⟨hw1, hw2⟩ tA.1
  have k2 := cutCount_comp_le ws listOne tsrc rail
    (f := .comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
    (g := .tensor (.identity a') (.tensor J (.identity a))) ⟨⟨hw1, hw2⟩, hw3⟩ tA
  have k3 := cutCount_comp_le ws listOne tsrc rail
    (f := .comp (.comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)))
      (.tensor (.identity a') (.tensor J (.identity a))))
    (g := .tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a))) ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ ⟨tA, tL4, tAL4⟩
  have c1 : cutCount ws listOne tsrc rail (.tensor (idsE e₀ us) (.cup a')) = 0 :=
    cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (by simp [capAddrs, capAddrs_idsE])
  have c2 := cutCount_tensor_le ws listOne tsrc rail (f := T) (g := .identity a) hw2
  have c3 := cutCount_tensor_le ws listOne tsrc rail (f := .identity a') (g := .tensor J (.identity a)) hw3
  have c3' := cutCount_tensor_le ws listOne tsrc rail (f := J) (g := .identity a) hw3.2
  have c4 := cutCount_tensor_le ws listOne tsrc rail (f := .cap a) (g := .tensor (idsE e₀ rs) (.identity a)) hw4
  rw [cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (r := .identity a) rfl] at c2 c3'
  rw [cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (r := .identity a') rfl] at c3
  rw [cutCount_cap, cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail
    (r := .tensor (idsE e₀ rs) (.identity a)) (by simp [capAddrs, capAddrs_idsE])] at c4
  have m1 := closedMiddle_rotFirst (listOne := listOne) (tsrc := tsrc) (T := T) empty ha ha' hTsrc
  have m2 := closedMiddle_rotSecond (listOne := listOne) (tsrc := tsrc) (J := J)
    (f := .comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a))) ha ha'
    (by simp only [tgtLen, hTtgt, ha])
  have m3 := closedMiddle_rotThird (listOne := listOne) (tsrc := tsrc) empty ha ha' hTsrc hTtgt hJtgt hT
  show cutCount ws listOne tsrc rail (.comp (.comp (.comp (.tensor (idsE e₀ us) (.cup a'))
    (.tensor T (.identity a))) (.tensor (.identity a') (.tensor J (.identity a))))
    (.tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a)))) ≤ _
  omega

end Expr

end SymPlGH.Record.Direct
