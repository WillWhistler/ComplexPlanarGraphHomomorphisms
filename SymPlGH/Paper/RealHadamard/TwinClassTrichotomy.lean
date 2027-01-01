module

public import SymPlGH.Paper.RealHadamard.Marks
public import SymPlGH.Paper.RealHadamard.MarksReductionAgree

/-!
# Two left terminals of the twinned real Hadamard block: the value on twin classes

Let `H` be a real Hadamard matrix of order `q > 0` and `H^±` its twinned
block, `H^±((a,u),(a',u')) = (-1)^(u+u') H(a,a')` (`twinnedEdge`), a periodic
lift with classes the index `a` (`twinnedEdgeLift`). For a plane gadget of
`H^±` with two terminals on the row side, its value on twin classes
(`sortedClassValue` at the classes `a`, `a'` of the terminals) is, as a
`q × q` matrix, zero, an integer multiple of the identity matrix, or an
integer multiple of the matrix all of whose entries are `1`.

The proof evaluates the value on twin classes at the colours `(a, 0)`,
`(a', 0)`, whose phases are `1`, sums the twin bits (a factor `2` at a free
vertex of even degree, `0` at one of odd degree), and applies the Euler
reduction with two pins on one shore (`pinnedAgree_of_card_le`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.FiniteType SymPlGH SymPlGH.Assembly

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ} {V E : Type} [Fintype V] [Fintype E]

/-- The value on twin classes of a gadget of the twinned block `H^±` whose two
terminals are on the row side, as a matrix indexed by the classes of the two
terminals. The private vertices have the sides `sort`. -/
def twinClassTable (hH : IsRealHadamard H) (hq : 0 < q)
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (sort : V → Fin 2) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun a a' => sortedClassValue (Rat.castHom ℂ) (twinnedEdgeLift hH hq) G
    (Sum.elim (fun _ => 0) sort) ![Sum.inl a, Sum.inl a']

/-- With every shore prescribed, the weighted sum over the colours of `M(H)`
is the sum over the twin bits times the pinned sum over Hadamard indices. -/
theorem sorted_fullValue_eq {W : Type} [Fintype W] [DecidableEq W] [DecidableEq E]
    (G : MultiGraph W E) (P : W → Bool) (side₀ : W → Bool) (p : W → Fin q) (β : W → Bool) :
    ∑ g : W → Colour q,
        (∏ w, fullWeight (fun w s => if s = side₀ w then 1 else 0) P p β w (g w)) *
          ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)) =
      if G.ProperSide side₀ then bitFactor G P β * weightedValue G H side₀ (pinWeight P p)
        else 0 := by
  rw [fullValue_eq, Fintype.sum_eq_single side₀]
  · simp
  · intro side hne
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw]), zero_mul]

/-- The sorted table of the twinned edge at two row-shore marks, as the weighted
sum over the colours of `M(H)`. -/
theorem sorted_typedValue_eq_sum [DecidableEq V] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (sort : V → Fin 2) (x y : Fin (q * 2)) :
    typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of (twinnedEdge H))) shoreOf
        (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y] =
      ((∑ g : Fin 2 ⊕ V → Colour q,
          (∏ w, fullWeight
            (fun w s => if s = decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1) then 1 else 0)
            (fun w => w.isLeft) (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).1)
            (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).2) w (g w)) *
          ∏ e, twinnedDouble H (g ((fromPlanarHomGraph G).src e))
            (g ((fromPlanarHomGraph G).dst e)) : ℤ) : ℚ) := by
  classical
  rw [typedBoundaryGraphValue_eq_taggedSum, Int.cast_sum]
  refine (sum_subtype_eq_sum_ite (p := fun f : Fin 2 ⊕ V → Fin (q * 2) ⊕ Fin (q * 2) =>
      ∀ v, shoreOf (f v) = Sum.elim (fun _ => (0 : Fin 2)) sort v)
    (w := fun f => (∏ i, @ite ℚ (f (Sum.inl i) = ![Sum.inl x, Sum.inl y] i)
        (Classical.propDecidable _) 1 0) *
      ∏ e, doubleTable (Matrix.of (twinnedEdge H)) (f (G.src e)) (f (G.dst e)))).trans ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (twinColour q)) _ _ fun f => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
    fromPlanarHomGraph]
  have hw : ∀ w, fullWeight
      (fun w s => if s = decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1) then 1 else 0)
      (fun w => w.isLeft) (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).1)
      (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).2) w (twinColour q (f w)) =
      (if shoreOf (f w) = Sum.elim (fun _ => (0 : Fin 2)) sort w then 1 else 0) *
        markWeight (fun i => (Sum.inl (![x, y] i) : Fin (q * 2) ⊕ Fin (q * 2))) w (f w) :=
    fun w => fullWeight_twinColour sort ![x, y] w (f w)
  rw [Finset.prod_congr rfl fun w _ => hw w, Finset.prod_mul_distrib]
  by_cases hP : ∀ v, shoreOf (f v) = Sum.elim (fun _ => (0 : Fin 2)) sort v
  · have h1 : (∏ w, (if shoreOf (f w) = Sum.elim (fun _ => (0 : Fin 2)) sort w then (1 : ℤ)
        else 0)) = 1 := Finset.prod_eq_one fun w _ => by simp [hP w]
    rw [ite_eq_left hP, h1, one_mul, Fintype.prod_sum_type]
    simp only [markWeight, Finset.prod_const_one, mul_one]
    push_cast
    simp_rw [doubleTable_twinnedEdge]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i <;> first | (simp; done) | (simp; split_ifs <;> simp_all)
  · obtain ⟨v, hv⟩ := not_forall.mp hP
    have h0 : (∏ w, (if shoreOf (f w) = Sum.elim (fun _ => (0 : Fin 2)) sort w then (1 : ℤ)
        else 0)) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [ite_eq_right hP, h0, zero_mul, zero_mul, Int.cast_zero]

/-- The value on twin classes at two row-shore terminals, as the sum over the
twin bits times the pinned sum over Hadamard indices, the terminals pinned to
the indices `a`, `a'`. -/
theorem twinClassTable_apply [DecidableEq V] [DecidableEq E] (hH : IsRealHadamard H)
    (hq : 0 < q) (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (sort : V → Fin 2) (a a' : Fin q) :
    twinClassTable hH hq G sort a a' =
      ((if (fromPlanarHomGraph G).ProperSide
            (fun w => decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1)) then
          bitFactor (fromPlanarHomGraph G) (fun w => w.isLeft) (fun _ => false) *
            weightedValue (fromPlanarHomGraph G) H
              (fun w => decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1))
              (pinWeight (fun w => w.isLeft) (Sum.elim ![a, a'] (fun _ => a)))
        else 0 : ℤ) : ℂ) := by
  set x : Fin (q * 2) := (twinIndex q).symm (a, false) with hx
  set y : Fin (q * 2) := (twinIndex q).symm (a', false) with hy
  have hf := sorted_phase_factorization (Rat.castHom ℂ) (twinnedEdgeLift hH hq) G
    (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y] (fun i => by fin_cases i <;> rfl)
  have hscale : (twinnedEdgeLift hH hq).scale = 1 := rfl
  have hphase : ∀ i, sPhase (Rat.castHom ℂ) (twinnedEdgeLift hH hq)
      (![Sum.inl x, Sum.inl y] i) = 1 := by
    intro i
    fin_cases i <;> simp [sPhase, twinnedEdgeLift, x, y]
  have hclass : sClass (Rat.castHom ℂ) (twinnedEdgeLift hH hq) ∘ ![Sum.inl x, Sum.inl y] =
      ![Sum.inl a, Sum.inl a'] := by
    funext i
    fin_cases i <;> simp [sClass, twinnedEdgeLift, x, y]
  simp only [hscale, one_pow, hphase, Finset.prod_const_one, one_mul, hclass] at hf
  have hβ : (fun w : Fin 2 ⊕ V => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).2) =
      fun _ => false := by
    funext w
    rcases w with i | v
    · fin_cases i <;> simp [x, y]
    · simp [x]
  have hp : (fun w : Fin 2 ⊕ V => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).1) =
      Sum.elim ![a, a'] (fun _ => a) := by
    funext w
    rcases w with i | v
    · fin_cases i <;> simp [x, y]
    · simp [x]
  unfold twinClassTable
  refine Eq.trans hf.symm ?_
  rw [sorted_typedValue_eq_sum, hβ, hp, sorted_fullValue_eq]
  split_ifs <;> simp

/-- **The value on twin classes at two left terminals.** For a real Hadamard
matrix `H` of order `q > 0`, the value on twin classes of every plane gadget of
the twinned block `H^±` with two terminals on the row side is zero, an integer
multiple of the identity matrix, or an integer multiple of the matrix all of
whose entries are `1`. -/
theorem twinClassTable_trichotomy (hH : IsRealHadamard H) (hq : 0 < q)
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (hG : Nonempty (OrderedBoundaryDrawing G))
    (sort : V → Fin 2) :
    twinClassTable hH hq G sort = 0 ∨
      (∃ c : ℤ, twinClassTable hH hq G sort = (c : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) ∨
      (∃ c : ℤ, twinClassTable hH hq G sort = (c : ℂ) • Matrix.of fun _ _ => (1 : ℂ)) := by
  classical
  obtain ⟨d⟩ := hG
  set G' : MultiGraph (Fin 2 ⊕ V) E := fromPlanarHomGraph G with hG'
  have hplane : G'.IsPlane := fromPlanarHomGraph_isPlane ⟨d.drawing⟩
  have hpins : (Finset.univ.filter fun w : Fin 2 ⊕ V => w.isLeft = true).card ≤ 2 := by
    rw [card_isLeft]
  set side₀ : Fin 2 ⊕ V → Bool := fun w => decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1)
    with hside₀
  have happ := twinClassTable_apply hH hq G sort
  by_cases hs : G'.ProperSide side₀
  swap
  · left
    ext a a'
    rw [happ, ← hG', ← hside₀, ite_eq_right hs]
    simp
  by_cases heven : ∀ w : Fin 2 ⊕ V, w.isLeft = false → Even (degree G' w)
  swap
  · left
    ext a a'
    rw [happ, ← hG', ← hside₀, ite_eq_left hs, bitFactor_eq, freeBits_eq_zero heven]
    simp
  obtain ⟨N, b, hval⟩ := pinnedAgree_of_card_le hH _ G' (fun w => w.isLeft) le_rfl hplane
    hpins heven
  have hsh : ∀ x y : Fin 2 ⊕ V, x.isLeft = true → y.isLeft = true → side₀ x = side₀ y := by
    rintro (i | v) (j | v') hx hy
    · rfl
    · simp at hy
    · simp at hx
    · simp at hx
  have hagree : ∀ a a' : Fin q,
      PinIndicesAgree (fun w : Fin 2 ⊕ V => w.isLeft) (Sum.elim ![a, a'] (fun _ => a)) ↔ a = a' := by
    intro a a'
    constructor
    · intro h
      exact h (Sum.inl 0) (Sum.inl 1) rfl rfl
    · rintro rfl x y hx hy
      rcases x with i | v
      · rcases y with j | v'
        · fin_cases i <;> fin_cases j <;> rfl
        · simp at hy
      · simp at hx
  set F : ℤ := ∏ w : Fin 2 ⊕ V, if w.isLeft then (1 : ℤ) else if Even (degree G' w) then 2 else 0
    with hF
  have hbits : bitFactor G' (fun w => w.isLeft) (fun _ => false) = F := by
    rw [bitFactor_eq, hF]
    simp
  have hT : ∀ a a', twinClassTable hH hq G sort a a' =
      ((F * (if b = true ∧ ¬ a = a' then 0 else N) : ℤ) : ℂ) := by
    intro a a'
    rw [happ, ← hG', ← hside₀, ite_eq_left hs, hbits, hval side₀ hs hsh, hagree]
    congr!
  cases b
  · right; right
    refine ⟨F * N, ?_⟩
    ext a a'
    rw [hT]
    simp
  · right; left
    refine ⟨F * N, ?_⟩
    ext a a'
    rw [hT]
    by_cases h : a = a'
    · subst h
      simp
    · simp [h]

/-- **The twinned real Hadamard block has finite type, and its values on twin
classes at two left terminals are zero, a multiple of the identity matrix, or a
multiple of the all-ones matrix.** -/
theorem frt_twinnedEdge_and_twinClassTable (hH : IsRealHadamard H) (hq : 0 < q) :
    FRT (PhysicalMatrix.sorted (q * 2) (q * 2) (Matrix.of (twinnedEdge H))) ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (OrderedBoundaryDrawing G) → ∀ sort : V → Fin 2,
          twinClassTable hH hq G sort = 0 ∨
            (∃ c : ℤ, twinClassTable hH hq G sort = (c : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) ∨
            (∃ c : ℤ, twinClassTable hH hq G sort = (c : ℂ) • Matrix.of fun _ _ => (1 : ℂ)) :=
  ⟨frt_twinnedEdge hH hq, fun G hG sort => twinClassTable_trichotomy hH hq G hG sort⟩

end SymPlGH.Paper.RealHadamard
