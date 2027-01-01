module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordRead
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CommutantActual

/-!
# The expectations of the word factorization are actual

Lemma 15.21,
Theorem 15.22 (the projection onto the graded commutant of a factor is actual).

The expectation of `wordFact` onto the graded commutant of the factor of a slot `(p, i)` is read on
the word coordinates as the tensor product of the actual projection onto the graded commutant of
the factor `i` at the position `p` with the identity at the other positions (`slotProj`,
`slotProj_mulVec`). Hence every expectation `expect T` of the word factorization is the reading of
an actual endomorphism of the word (`exists_expect_actual`). The ingredients: the graded embedding
preserves the normalised trace (`ntr_embedAt`), it carries the expectation of a site factor to the
expectation of the embedded factor (`E_embedAt`), the actual projection onto the graded commutant
of a site factor acts as that expectation (`actOn_eq_cexp`), and tensor products of site vectors
span (`span_pureVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure ShiftClock
open Algebra.Super (IsHom evenPart oddPart gradingOp GradedStarSub ntr)

variable {S : SiteAlphabet}

/-! ### The normalised trace of an embedding -/

/-- The number of spin indices of `t :: w` is the spin of `t` times that of `w`. -/
theorem card_spinIdx_cons (t : Fin S.types) (w : List (Fin S.types)) :
    Fintype.card (SpinIdx S (t :: w)) = S.spin t * Fintype.card (SpinIdx S w) := by
  change Fintype.card (Fin (S.spin t) × SpinIdx S w) = _
  rw [Fintype.card_prod, Fintype.card_fin]

/-- The trace of a twisted lift is the spin of `t` times the trace. -/
theorem trace_twistUp (t : Fin S.types) {w : List (Fin S.types)}
    (Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    (twistUp t Y).trace = S.spin t * Y.trace := by
  rw [twistUp, trace_add, trace_kronecker, trace_kronecker, trace_one, Fintype.card_fin,
    Algebra.Super.trace_eq_zero_of_odd (Algebra.Super.isHom_oddPart Y), mul_zero, add_zero]
  conv_rhs => rw [← Algebra.Super.evenPart_add_oddPart (par := wpar w) Y, trace_add,
    Algebra.Super.trace_eq_zero_of_odd (Algebra.Super.isHom_oddPart Y), add_zero]

/-- The normalised trace of `x ⊗ 1` is the normalised trace of `x`. -/
theorem ntr_kron_one (t : Fin S.types) (w : List (Fin S.types)) [Nonempty (SpinIdx S w)]
    (x : SiteMat S t) :
    ntr (x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) = ntr x := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty (SpinIdx S w))
  have hw : (Fintype.card (SpinIdx S w) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨b0⟩).ne'
  unfold Algebra.Super.ntr
  rw [trace_kronecker, trace_one, Fintype.card_prod]
  push_cast; field_simp

/-- **The graded embedding preserves the normalised trace.** -/
theorem ntr_embedAt : ∀ (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (p : Fin w.length)
    (x : SiteMat S w[p]), ntr (embedAt w p x) = ntr x
  | [], _, p => Fin.elim0 p
  | t :: w, hne, p => by
    obtain ⟨⟨a0, b0⟩⟩ := hne
    have : Nonempty (SpinIdx S w) := ⟨b0⟩
    have hw : (Fintype.card (SpinIdx S w) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨b0⟩).ne'
    have ht : (S.spin t : ℂ) ≠ 0 := by
      have := a0.pos; exact_mod_cast this.ne'
    induction p using Fin.cases with
    | zero =>
      intro x
      have h : embedAt (t :: w) 0 x = (x : SiteMat S t) ⊗ₖ
          (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) := embedAt_cons_zero t (x : SiteMat S t)
      rw [h]
      exact ntr_kron_one t w (x : SiteMat S t)
    | succ p =>
      intro x
      rw [embedAt_cons_succ]
      have ih := ntr_embedAt w p x
      unfold Algebra.Super.ntr at ih ⊢
      rw [trace_twistUp, card_spinIdx_cons]
      have e : (S.spin t : ℂ) * (embedAt w p x).trace / ((S.spin t * Fintype.card (SpinIdx S w) : ℕ) : ℂ) =
          (embedAt w p x).trace / (Fintype.card (SpinIdx S w) : ℂ) := by
        push_cast; field_simp
      rw [e]
      exact ih

/-- The component at a position of an index tuple. -/
def spinComp : ∀ (w : List (Fin S.types)), SpinIdx S w → (p : Fin w.length) → Fin (S.spin w[p])
  | [], _, p => Fin.elim0 p
  | t :: w, a, p => Fin.cases (motive := fun p => Fin (S.spin (t :: w)[p])) a.1
      (fun q => spinComp w a.2 q) p

/-! ### Tensor products of site vectors span -/

/-- The pure vector of `t :: w` is the Kronecker product of the first site vector with the pure
    vector of `w`. -/
theorem pureVec_cons (t : Fin S.types) (w : List (Fin S.types)) (x0 : SiteMat S t)
    (x : (p : Fin w.length) → SiteMat S w[p]) :
    pureVec (t :: w) (Fin.cons (α := fun p => SiteMat S (t :: w)[p]) x0 x) =
      fun y => x0 y.1.1 y.1.2 * pureVec w x y.2 := rfl

/-- **Tensor products of site operators span the vectors of a word.** -/
theorem span_pureVec : ∀ w : List (Fin S.types),
    Submodule.span ℂ (Set.range (pureVec (S := S) w)) = ⊤
  | [] => by
    rw [eq_top_iff]
    intro v _
    have : v = v () • pureVec (S := S) [] (fun p => Fin.elim0 p) := by
      funext y; cases y; simp [pureVec]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | t :: w => by
    set V := Submodule.span ℂ (Set.range (pureVec (S := S) (t :: w)))
    have ih := span_pureVec w
    have prod : ∀ (x0 : SiteMat S t) (u : WordSiteIdx S w → ℂ),
        (fun y : WordSiteIdx S (t :: w) => x0 y.1.1 y.1.2 * u y.2) ∈ V := by
      intro x0 u
      have hu : u ∈ Submodule.span ℂ (Set.range (pureVec (S := S) w)) := by rw [ih]; trivial
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨x, rfl⟩ := hu
        exact Submodule.subset_span ⟨_, pureVec_cons t w x0 x⟩
      | zero =>
        have : (fun y : WordSiteIdx S (t :: w) => x0 y.1.1 y.1.2 * (0 : WordSiteIdx S w → ℂ) y.2) = 0 := by
          funext y; simp
        rw [this]; exact V.zero_mem
      | add u u' _ _ hu hu' =>
        have : (fun y : WordSiteIdx S (t :: w) => x0 y.1.1 y.1.2 * (u + u') y.2) =
            (fun y => x0 y.1.1 y.1.2 * u y.2) + (fun y => x0 y.1.1 y.1.2 * u' y.2) := by
          funext y; simp [mul_add]
        rw [this]; exact V.add_mem hu hu'
      | smul c u _ hu =>
        have : (fun y : WordSiteIdx S (t :: w) => x0 y.1.1 y.1.2 * (c • u) y.2) =
            c • (fun y => x0 y.1.1 y.1.2 * u y.2) := by
          funext y; simp; ring
        rw [this]; exact V.smul_mem c hu
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ y1 : SiteIdx S t, (fun y : WordSiteIdx S (t :: w) =>
        (Matrix.single y1.1 y1.2 (1 : ℂ) : SiteMat S t) y.1.1 y.1.2 * (fun y2 => v (y1, y2)) y.2) := by
      funext y
      rw [Finset.sum_apply, Finset.sum_eq_single y.1]
      · simp
      · intro y1 _ hy1
        have : ¬ (y1.1 = y.1.1 ∧ y1.2 = y.1.2) := fun h => hy1 (Prod.ext h.1 h.2)
        simp [this]
      · simp
    rw [hv]
    exact V.sum_mem fun y1 _ => prod (Matrix.single y1.1 y1.2 (1 : ℂ)) (fun y2 => v (y1, y2))

/-! ### The expectation of a slot -/

section Slot

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
  (F : ∀ t, SiteFactorization C t)

/-- The site factorization as a graded factorization. -/
def siteFact (t : Fin S.types) : Algebra.Super.Factorization (sitePar S t) where
  m := (F t).m
  factor := (F t).factor
  simple := (F t).simple
  supercommute := (F t).supercommute
  span := (F t).span

/-- The orthogonal projection onto the graded commutant of a site factor acts as the expectation. -/
theorem actOn_eq_cexp {t : Fin S.types} (i : Fin (F t).m) [Nonempty (Fin (S.spin t))]
    {Q : SiteMatrix ℂ S [t] [t]}
    (hQ : ProjectsOnto Q (Submodule.span ℂ (Algebra.Super.gradedCommutant (sitePar S t)
      ((F t).factor i).carrier))) (x : SiteMat S t) :
    actOn Q x = (siteFact F t).E i x := by
  set E := (siteFact F t).basis i
  have hsimple : Algebra.Super.GradedSimple ((siteFact F t).factor i) := (siteFact F t).simple i
  have a0 : Fin (S.spin t) := Classical.arbitrary _
  set U := Submodule.span ℂ (Algebra.Super.gradedCommutant (sitePar S t) ((F t).factor i).carrier)
  have hspan : ∀ z ∈ U, z ∈ Algebra.Super.gradedCommutant (sitePar S t) ((F t).factor i).carrier := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact Algebra.Super.gC_smul (S := (F t).factor i) Algebra.Super.gC_one 0 |>
        fun h => by simpa using h
    | add a b _ _ ha hb => exact Algebra.Super.gC_add ha hb
    | smul c a _ ha => exact Algebra.Super.gC_smul ha c
  obtain ⟨Qi, Qh, Qinto, Qfix⟩ := hQ
  -- both are the orthogonal projection onto `U`
  have hE_mem : (siteFact F t).E i x ∈ U := Submodule.subset_span (E.cexp_mem x)
  have hQ_mem : actOn Q x ∈ U := Qinto x
  have hdiff : actOn Q x - (siteFact F t).E i x ∈ U := U.sub_mem hQ_mem hE_mem
  -- orthogonality of `x - P x` to `U` for both projections
  have orthQ : ∀ u ∈ U, (uᴴ * (x - actOn Q x)).trace = 0 := by
    intro u hu
    have h1 : (uᴴ * actOn Q x).trace = (uᴴ * x).trace := by
      rw [trace_actOn_herm Qh u x, Qfix u hu]
    rw [Matrix.mul_sub, trace_sub, h1, sub_self]
  have orthE : ∀ u ∈ U, (uᴴ * (x - (siteFact F t).E i x)).trace = 0 := by
    intro u hu
    have h1 := Algebra.Super.HomBasis.trace_cexp_mul (b := E) hsimple a0 u x
    have hfix : E.cexp u = u := Algebra.Super.HomBasis.cexp_fix (b := E) hsimple a0 (hspan u hu)
    rw [hfix] at h1
    rw [Matrix.mul_sub, trace_sub]
    change (uᴴ * x).trace - (uᴴ * E.cexp x).trace = 0
    rw [← h1, sub_self]
  set d := actOn Q x - (siteFact F t).E i x
  have hzero : (dᴴ * d).trace = 0 := by
    have e : dᴴ * d = dᴴ * (x - (siteFact F t).E i x) - dᴴ * (x - actOn Q x) := by
      rw [← Matrix.mul_sub]; congr 1; simp only [d]; abel
    rw [e, trace_sub, orthE _ hdiff, orthQ _ hdiff, sub_zero]
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 hzero)

/-- The expectation of an embedded factor on an embedding at its position. -/
theorem E_embedAt (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (k : Fin (slotCount F w))
    (x : SiteMat S w[(slotEquiv F w k).1]) :
    (wordFact F w).E k (embedAt w (slotEquiv F w k).1 x) =
      embedAt w (slotEquiv F w k).1 ((siteFact F w[(slotEquiv F w k).1]).E (slotEquiv F w k).2 x) := by
  set s := slotEquiv F w k
  set X := (F w[s.1]).factor s.2
  have a0 : SpinIdx S w := Classical.arbitrary _
  have hsimple : Algebra.Super.GradedSimple ((wordFact F w).factor k) := (wordFact F w).simple k
  have hsimple' : Algebra.Super.GradedSimple ((siteFact F w[s.1]).factor s.2) :=
    (siteFact F w[s.1]).simple s.2
  have b0 : Fin (S.spin w[s.1]) := spinComp w a0 s.1
  -- the split of the site algebra
  obtain ⟨V, hV, -, -, hspan⟩ := Algebra.Super.graded_split (sitePar S w[s.1]) X ((F w[s.1]).simple s.2)
  have hx : x ∈ Submodule.span ℂ {z | ∃ a ∈ X.carrier, ∃ c ∈ V.carrier, z = a * c} := by
    rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, c, hc, rfl⟩ := hz
    have hcV : c ∈ Algebra.Super.gradedCommutant (sitePar S w[s.1]) X.carrier := by
      rw [← hV]; exact hc
    have hcw : embedAt w s.1 c ∈ Algebra.Super.gradedCommutant (wpar w)
        ((wordFact F w).factor k).carrier := by
      intro y hy
      obtain ⟨a', ha', rfl⟩ := Subalgebra.mem_map.1 hy
      exact (embedAt_supercommutes_iff w s.1 c a').2 (hcV a' ha')
    have haw : embedAt w s.1 a ∈ ((wordFact F w).factor k).carrier :=
      Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
    change ((wordFact F w).basis k).cexp (embedAt w s.1 (a * c)) =
      embedAt w s.1 (((siteFact F w[s.1]).basis s.2).cexp (a * c))
    rw [embedAt_mul, ((wordFact F w).basis k).cexp_mul_right _ hcw,
      Algebra.Super.HomBasis.cexp_of_mem hsimple a0 haw,
      ((siteFact F w[s.1]).basis s.2).cexp_mul_right _ hcV,
      Algebra.Super.HomBasis.cexp_of_mem hsimple' b0 ha]
    change ((embedAt w s.1 a).trace / Fintype.card (SpinIdx S w)) • 1 * embedAt w s.1 c =
      embedAt w s.1 ((a.trace / Fintype.card (Fin (S.spin w[s.1]))) • 1 * c)
    have hn := ntr_embedAt w s.1 a
    unfold Algebra.Super.ntr at hn
    rw [hn, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, embedAt_smul]
  | zero =>
    have h0 : embedAt w s.1 (0 : SiteMat S w[s.1]) = 0 := by
      have := embedAt_smul w s.1 0 0; rwa [zero_smul, zero_smul] at this
    rw [h0, map_zero, map_zero, h0]
  | add a b _ _ ha hb => rw [embedAt_add, map_add, ha, hb, map_add, embedAt_add]
  | smul c a _ ha => rw [embedAt_smul, map_smul, ha, map_smul, embedAt_smul]

end Slot

/-! ### Products split at one position -/

/-- An ordered product splits at position `p` into the part before, the factor at `p`, and the part
    after. -/
theorem ofFn_prod_split {M : Type} [Monoid M] {n : ℕ} (g : Fin n → M) (p : Fin n) :
    (List.ofFn g).prod = ((List.ofFn g).take p).prod * g p * ((List.ofFn g).drop (p + 1)).prod := by
  rw [Algebra.Super.list_prod_split _ p (by simp)]
  simp

/-- Updating position `p` of an ordered product replaces the middle factor in its split. -/
theorem ofFn_update_prod_split {M : Type} [Monoid M] {n : ℕ} (g : Fin n → M) (p : Fin n) (z : M) :
    (List.ofFn (Function.update g p z)).prod =
      ((List.ofFn g).take p).prod * z * ((List.ofFn g).drop (p + 1)).prod := by
  have take_eq : (List.ofFn (Function.update g p z)).take p = (List.ofFn g).take p := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_take, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro e
      have : j = p.val := congrArg Fin.val e
      simp at h1; omega
  have drop_eq : (List.ofFn (Function.update g p z)).drop (p + 1) = (List.ofFn g).drop (p + 1) := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_drop, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro e
      have : p.val + 1 + j = p.val := congrArg Fin.val e
      omega
  rw [Algebra.Super.list_prod_split _ p (by simp), take_eq, drop_eq]
  simp

/-- Every factor before position `p` is a factor at some other position. -/
theorem mem_take_ofFn {M : Type} {n : ℕ} {g : Fin n → M} {p : Fin n} {m : M}
    (h : m ∈ (List.ofFn g).take p) : ∃ q : Fin n, q ≠ p ∧ m = g q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_take, List.length_ofFn] at hj
  refine ⟨⟨j, by omega⟩, fun e => ?_, by simp⟩
  have : j = p.val := congrArg Fin.val e
  omega

/-- Every factor after position `p` is a factor at some other position. -/
theorem mem_drop_ofFn {M : Type} {n : ℕ} {g : Fin n → M} {p : Fin n} {m : M}
    (h : m ∈ (List.ofFn g).drop (p + 1)) : ∃ q : Fin n, q ≠ p ∧ m = g q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_drop, List.length_ofFn] at hj
  refine ⟨⟨p.val + 1 + j, by omega⟩, fun e => ?_, by simp⟩
  have : p.val + 1 + j = p.val := congrArg Fin.val e
  omega

/-! ### The actual projection of a slot -/

section Proj

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
  (F : ∀ t, SiteFactorization C t)

/-- The actual projection onto the graded commutant of the factor of a slot, at its site. -/
def slotQ (w : List (Fin S.types)) (k : Fin (slotCount F w)) :
    SiteMatrix ℂ S [w[(slotEquiv F w k).1]] [w[(slotEquiv F w k).1]] :=
  Classical.choose ((F w[(slotEquiv F w k).1]).commutantProj (slotEquiv F w k).2)

/-- The slot projection at slot `k` is actual and projects onto the span of the graded commutant of
    its factor. -/
theorem slotQ_spec (w : List (Fin S.types)) (k : Fin (slotCount F w)) :
    slotQ F w k ∈ CActual C [w[(slotEquiv F w k).1]] [w[(slotEquiv F w k).1]] ∧
      ProjectsOnto (slotQ F w k) (Submodule.span ℂ (Algebra.Super.gradedCommutant
        (sitePar S w[(slotEquiv F w k).1]) ((F w[(slotEquiv F w k).1]).factor
          (slotEquiv F w k).2).carrier)) :=
  Classical.choose_spec ((F w[(slotEquiv F w k).1]).commutantProj (slotEquiv F w k).2)

/-- The site maps of a slot: its projection at its position, the identity elsewhere. -/
def slotMaps (w : List (Fin S.types)) (k : Fin (slotCount F w)) :
    (q : Fin w.length) → Matrix (WordSiteIdx S [w[q]]) (WordSiteIdx S [w[q]]) ℂ :=
  Function.update (fun q => (1 : Matrix (WordSiteIdx S [w[q]]) (WordSiteIdx S [w[q]]) ℂ))
    (slotEquiv F w k).1 (slotQ F w k)

/-- **The actual projection of a slot on the word.** -/
def slotProj (w : List (Fin S.types)) (k : Fin (slotCount F w)) :
    Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ := kronAll w (slotMaps F w k)

/-- Each word slot projection is actual. -/
theorem slotProj_mem (w : List (Fin S.types)) (k : Fin (slotCount F w)) :
    slotProj F w k ∈ CActual C w w := by
  refine kronAll_mem C w _ fun q => ?_
  by_cases hq : q = (slotEquiv F w k).1
  · subst hq; rw [slotMaps, Function.update_self]; exact (slotQ_spec F w _).1
  · rw [slotMaps, Function.update_of_ne hq]; exact CActual.one_mem C _

/-- The word slot projection acts on a pure vector as the conditional expectation onto the slot
    factor. -/
theorem slotProj_pureVec (w : List (Fin S.types)) [Nonempty (SpinIdx S w)]
    (k : Fin (slotCount F w)) (x : (p : Fin w.length) → SiteMat S w[p]) :
    slotProj F w k *ᵥ pureVec w x = vecOfC ((wordFact F w).E k (opOf (pureVec w x))) := by
  set s := slotEquiv F w k
  have a0 : SpinIdx S w := Classical.arbitrary _
  have : Nonempty (Fin (S.spin w[s.1])) := ⟨spinComp w a0 s.1⟩
  have hact : (fun q => actOn (slotMaps F w k q) (x q)) =
      Function.update x s.1 ((siteFact F w[s.1]).E s.2 (x s.1)) := by
    funext q
    by_cases hq : q = s.1
    · subst hq
      rw [slotMaps, Function.update_self, Function.update_self]
      exact actOn_eq_cexp F s.2 (slotQ_spec F w k).2 (x s.1)
    · rw [slotMaps, Function.update_of_ne hq, Function.update_of_ne hq, actOn_one]
  rw [slotProj, kronAll_mulVec_pureVec, hact]
  set z := (siteFact F w[s.1]).E s.2 (x s.1)
  set g : Fin w.length → Matrix (SpinIdx S w) (SpinIdx S w) ℂ := fun q => embedAt w q (x q)
  have hg' : (fun q => embedAt w q (Function.update x s.1 z q)) = Function.update g s.1 (embedAt w s.1 z) := by
    funext q
    by_cases hq : q = s.1
    · subst hq; simp [g]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
  have memgC : ∀ q : Fin w.length, q ≠ s.1 → g q ∈ Algebra.Super.gradedCommutant (wpar w)
      ((wordFact F w).factor k).carrier := by
    intro q hq y hy
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.1 hy
    exact embedAt_supercommutes_ne w hq (x q) a
  have hA : ((List.ofFn g).take s.1).prod ∈ Algebra.Super.gradedCommutant (wpar w)
      ((wordFact F w).factor k).carrier := by
    apply Algebra.Super.list_prod_mem_gC
    intro m hm
    obtain ⟨q, hq, rfl⟩ := mem_take_ofFn hm
    exact memgC q hq
  have hB : ((List.ofFn g).drop (s.1 + 1)).prod ∈ Algebra.Super.gradedCommutant (wpar w)
      ((wordFact F w).factor k).carrier := by
    apply Algebra.Super.list_prod_mem_gC
    intro m hm
    obtain ⟨q, hq, rfl⟩ := mem_drop_ofFn hm
    exact memgC q hq
  have key : (wordFact F w).E k (List.ofFn g).prod =
      (List.ofFn fun q => embedAt w q (Function.update x s.1 z q)).prod := by
    rw [hg', ofFn_update_prod_split, ofFn_prod_split g s.1]
    change ((wordFact F w).basis k).cexp _ = _
    rw [((wordFact F w).basis k).cexp_mul_right _ hB, ((wordFact F w).basis k).cexp_mul_left _ hA]
    congr 2
    exact E_embedAt F w k (x s.1)
  rw [opOf_pureVec, key, ← opOf_pureVec, vecOfC_opOf]

/-- The operator of the zero vector is zero. -/
theorem opOf_zero {w : List (Fin S.types)} : opOf (0 : WordSiteIdx S w → ℂ) = 0 :=
  map_zero (opEquiv w)

/-- The vectorization of the zero operator is zero. -/
theorem vecOfC_zero {w : List (Fin S.types)} :
    vecOfC (0 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) = 0 :=
  map_zero (opEquiv w).symm

/-- **The reading of the actual projection of a slot.** -/
theorem slotProj_mulVec (w : List (Fin S.types)) [Nonempty (SpinIdx S w)]
    (k : Fin (slotCount F w)) (v : WordSiteIdx S w → ℂ) :
    slotProj F w k *ᵥ v = vecOfC ((wordFact F w).E k (opOf v)) := by
  have hv : v ∈ Submodule.span ℂ (Set.range (pureVec (S := S) w)) := by
    rw [span_pureVec]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    exact slotProj_pureVec F w k x
  | zero => rw [mulVec_zero, opOf_zero, map_zero, vecOfC_zero]
  | add v u _ _ hv hu => rw [mulVec_add, hv, hu, opOf_add, map_add, vecOfC_add]
  | smul c v _ hv => rw [mulVec_smul, hv, opOf_smul, map_smul, vecOfC_smul]

/-- The composite of the actual projections of a list of slots. -/
def listProj (w : List (Fin S.types)) (l : List (Fin (slotCount F w))) :
    Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ :=
  l.foldr (fun k M => slotProj F w k * M) 1

/-- Every product of slot projections is actual. -/
theorem listProj_mem (w : List (Fin S.types)) :
    ∀ l : List (Fin (slotCount F w)), listProj F w l ∈ CActual C w w
  | [] => CActual.one_mem C w
  | k :: l => CActual.mul_mem C (slotProj_mem F w k) (listProj_mem w l)

/-- A product of slot projections acts as the iterated conditional expectation. -/
theorem listProj_mulVec (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] :
    ∀ (l : List (Fin (slotCount F w))) (v : WordSiteIdx S w → ℂ),
      listProj F w l *ᵥ v = vecOfC ((wordFact F w).expectL l (opOf v))
  | [], v => by
    rw [listProj, List.foldr_nil, one_mulVec]
    exact (vecOfC_opOf v).symm
  | k :: l, v => by
    change (slotProj F w k * listProj F w l) *ᵥ v =
      vecOfC ((wordFact F w).E k ((wordFact F w).expectL l (opOf v)))
    rw [← mulVec_mulVec, listProj_mulVec w l v, slotProj_mulVec, opOf_vecOfC]

/-- **Every expectation of the word factorization is the reading of an actual endomorphism.** -/
theorem exists_expect_actual (w : List (Fin S.types)) [Nonempty (SpinIdx S w)]
    (T : Finset (Fin (wordFact F w).m)) :
    ∃ P ∈ CActual C w w, ∀ v, P *ᵥ v = vecOfC ((wordFact F w).expect T (opOf v)) :=
  ⟨listProj F w ((wordFact F w).outside T), listProj_mem F w _, listProj_mulVec F w _⟩

end Proj

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
