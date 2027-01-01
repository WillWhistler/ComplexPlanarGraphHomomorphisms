module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertSound
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder

/-!
# Theorem 43.4, the containment of the powers

The certificates of a nonzero moment at an odd degree are the shapes of the ordinary rows at the least period
`ℓ = ordL c` of the choice with unit diagonal. For a valid shape and matrices `A` with a model `M` and data `Dt`
making its sentence true (the literal tests, the further identities, the action and symmetry checks and the listed
checks), the certified space is the span of the decoded test values `testSpan M (rowsTests …)`, a space of tensors
at two terminals on tuples of twin classes of the synchronised power.

`ordOdd_certified_contains_powers`: read at the colours, through the twin class `π x` of each colour `x` (the class
`clsN c x` computed from the code), the space of decoded test values contains the complex conjugate of the power of
the value of every connected gadget with two distinct terminals whose degrees are a multiple `k ℓ` of the period,
taken for the choice with unit diagonal (`t = c' f`). The palette of the code carries the conjugate edge and weights
(`drawnTab`), while the given tensors of Section 43.1 are formed from the edge and the moments of the power
themselves; their certified space is the span of the conjugate test values (`printedSpace`).

`ordOdd_printed_contains_powers` is the second assertion of Theorem 43.4: for a gadget value `t` with values in
`ℚ(ζ_ℓ)` (the table `ft`), the certified space `printedSpace`, read at the colours, contains `pw(ft)`, the power
`pw(f)(w) = ∏ᵢ σ_(λᵢ)(f(wᵢ))` (`mixedReplica` at the exponents `mixedExp ℓ`); the scale is removed because the power
is homogeneous and the space is a span.

`ordOdd_theorem_containment` is Theorem 43.4: a valid shape with a true sentence gives finite type, and matrices
making the sentence true whose certified space contains the powers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Diagram SymPlGH.Decision.Replica SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators Classical

/-- **Theorem 43.4, second assertion: the certified space contains the powers.** At a code `c` of an ordinary sheet
(the nonbipartite kind), for a valid shape `s` and matrices `A`, a model `M` and data `Dt` that make its sentence
true, the following holds for every multiple `k ℓ` of the period `ℓ = ordL c` and the table `t` of every connected
gadget with two distinct terminals of degree `k ℓ`: the table is `c'` times the table `f` of the gadget for the
choice with unit diagonal, with values in `ℚ(ζ_ℓ)`, and the certified space contains a tensor whose reading at the
colours, through the twin classes `π x = clsN c x`, is the complex conjugate of the power `pw(f)`. -/
theorem ordOdd_certified_contains_powers {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode)
    (s : Shape) (L : List ℝ) (A : ℕ → FM) (M : Model s A) (Dt : M.WData)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : rowsValid (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least)) c s = true) (hLits : s.Lits L A) (hExtra : s.Extra A)
    (hAct : s.ActionChecks A) (hSym : s.SymChecks A) (hDt : Dt.Matches) (hck : M.ListedChecksAt Dt)
    [NeZero (nCls c)] :
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * ordLAt PeriodFn.least c) →
        ∃ (f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordLAt PeriodFn.least c)) (c' : ℂ), c' ≠ 0 ∧
          (∀ x y, P.field.complexEmbedding (t x y) = c' * (f (x, y) : ℂ)) ∧
          ∃ F ∈ Submodule.span ℂ (testSpan M (rowsTests (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least)) c s)),
            ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt PeriodFn.least c) + 1) → Fin q × Fin q,
              F (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                  (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                star (SymPlGH.Decision.Replica.mixedReplica (ordLAt PeriodFn.least c)
                  (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt PeriodFn.least c)) f w) := by
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) ≠ 0 := by
    intro x z
    have h1 := hD.2 x z
    have h2 := he x z
    refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
    rw [← h1.2]
    exact D_ne Lf.toPeriodicLift x z
  have hRC := ordRowContainment_ofAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least) (ordCertRows_moreAt PeriodFn.least)
  have hl : 0 < ordLAt PeriodFn.least c := by have := (ordLAt_even_one_lt PeriodFn.least c).2; omega
  have hl1 : 1 < ordLAt PeriodFn.least c := by have := ordL_half_posAt PeriodFn.least c; have := ordL_eqAt PeriodFn.least c; omega
  have hcop : ∀ i, (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt PeriodFn.least c) i).Coprime (ordLAt PeriodFn.least c) :=
    SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1
  have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
  have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
  refine ⟨clsOf Lf.toPeriodicLift hr hc hL' he, fun _ => rfl, fun k t ht => ?_⟩
  have hh : k * ordLAt PeriodFn.least c % ordLAt PeriodFn.least c = 0 := Nat.mul_mod_left _ _
  obtain ⟨V, E, hV, hE, G, hDr, hdeg, htab⟩ := exact_table_classesAt PeriodFn.least Lf.toPeriodicLift hL' hr hc he hcl hph
    P.field.complexEmbedding (Matrix.of P.interaction.table) (fun _ _ => rfl) hh ht
  obtain ⟨g, hg1, hgt⟩ := classTable_fieldAt PeriodFn.least Lf.toPeriodicLift hL' hr hc he hcl hph G
  refine ⟨fun p => g ![clsOf Lf.toPeriodicLift hr hc hL' he p.1, clsOf Lf.toPeriodicLift hr hc hL' he p.2],
    NumC.val (envOf L') (c0N c) ^ Fintype.card E, ?_, fun x y => ?_, drawnTabAt PeriodFn.least c (envOf L') G, ?_, fun w => ?_⟩
  · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
    refine pow_ne_zero _ ?_
    rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
    exact D_ne Lf.toPeriodicLift _ _
  · rw [htab x y, hg1]
  · rw [← drawnTab_agreeAt PeriodFn.least hr hag (hr ▸ hq) G]
    exact hRC q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck V E G (k * ordLAt PeriodFn.least c) hDr hdeg hh
  · refine (flat_apply_idx (C := Fin (ordDegAt PeriodFn.least c) → Fin (nCls c)) (m := 2) (n := 0) _
      [fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1), fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)]
      [] rfl rfl).trans ?_
    simp only [twoMarkTab]
    rw [gval_repBy G (fun t C C' => NumC.val (envOf L') (NumC.npow (hN c C C') (ordExpAt PeriodFn.least c t)))
      (fun t v C => NumC.val (envOf L') (momN c (ordExpAt PeriodFn.least c t) (G.degree (.inr v)) C)),
      SymPlGH.Decision.Replica.mixedReplica_apply, star_prod, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hgt _ (hcop i)]
    rfl

/-! ### The certified space of the given tensors of the matrix

The palette of the code carries the conjugate edge and the conjugate weights (`drawnTab`), whereas the given
tensors of Section 43.1 are formed from the edge `m^(-1/2) pw(H)` and the moments of the power themselves. The
certified space of those given tensors, for the conjugate matrices, is therefore the span of the conjugates of the
decoded test values (`printedSpace`). -/

/-- **The certified space of the given tensors of the matrix**: the span of the entrywise complex conjugates of the
decoded test values of the shape. -/
def printedSpace {s : Shape} {A : ℕ → FM} (M : Model s A) (ts : List TestSpec) : Submodule ℂ FM :=
  Submodule.span ℂ {G | ∃ T ∈ testSpan M ts, G = fun i j => star (T i j)}

theorem star_mem_printedSpace {s : Shape} {A : ℕ → FM} (M : Model s A) (ts : List TestSpec) {F : FM}
    (hF : F ∈ Submodule.span ℂ (testSpan M ts)) : (fun i j => star (F i j)) ∈ printedSpace M ts := by
  induction hF using Submodule.span_induction with
  | mem T hT => exact Submodule.subset_span ⟨T, hT, rfl⟩
  | zero =>
    have : (fun i j => star ((0 : FM) i j)) = (0 : FM) := by funext i j; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun i j => star ((x + y) i j)) = (fun i j => star (x i j)) + fun i j => star (y i j) := by
      funext i j; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (fun i j => star ((a • x) i j)) = star a • fun i j => star (x i j) := by
      funext i j; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

/-- **Theorem 43.4, second assertion, at the value of the gadget of the matrix.** At a code `c` of an ordinary sheet,
for a valid shape `s` and matrices `A`, a model `M` and data `Dt` that make its sentence true: for every multiple
`k ℓ` of the period `ℓ = ordL c` and every connected gadget with two distinct terminals of degree `k ℓ` whose value
`t` has its values in `ℚ(ζ_ℓ)` (the table `ft`), the certified space of the given tensors (`printedSpace`), read at
the colours through their twin classes `π x = clsN c x`, contains the power `pw(ft)`. -/
theorem ordOdd_printed_contains_powers {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode)
    (s : Shape) (L : List ℝ) (A : ℕ → FM) (M : Model s A) (Dt : M.WData)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : rowsValid (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least)) c s = true) (hLits : s.Lits L A) (hExtra : s.Extra A)
    (hAct : s.ActionChecks A) (hSym : s.SymChecks A) (hDt : Dt.Matches) (hck : M.ListedChecksAt Dt)
    [NeZero (nCls c)] :
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * ordLAt PeriodFn.least c) →
        ∀ ft : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordLAt PeriodFn.least c),
        (∀ x y, P.field.complexEmbedding (t x y) = (ft (x, y) : ℂ)) →
          ∃ G ∈ printedSpace M (rowsTests (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least)) c s),
            ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt PeriodFn.least c) + 1) → Fin q × Fin q,
              G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                  (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                SymPlGH.Decision.Replica.mixedReplica (ordLAt PeriodFn.least c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt PeriodFn.least c)) ft w := by
  obtain ⟨π, hπ, hall⟩ :=
    ordOdd_certified_contains_powers P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck
  refine ⟨π, hπ, fun k t ht ft hft => ?_⟩
  obtain ⟨f, c', hc', htf, F, hF, hread⟩ := hall k t ht
  have hG := star_mem_printedSpace M _ hF
  have hcoe : ∀ z, (ft z : ℂ) = c' * (f z : ℂ) := fun z => by rw [← hft z.1 z.2, htf]
  by_cases h0 : ∀ z, f z = 0
  · have hz : ∀ z, ft z = 0 := fun z => Subtype.ext (by rw [hcoe, h0]; simp)
    refine ⟨0, Submodule.zero_mem _, fun w => ?_⟩
    rw [SymPlGH.Decision.Replica.mixedReplica_apply,
      Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) (by rw [hz, map_zero]; rfl)]
    rfl
  · push Not at h0
    obtain ⟨z0, hz0⟩ := h0
    set u := ft z0 / f z0
    have hu : ∀ z, ft z = u * f z := fun z => Subtype.ext (by
      have hne : (f z0 : ℂ) ≠ 0 := fun h => hz0 (Subtype.ext (by simpa using h))
      have hu' : ((u : _) : ℂ) = c' := by
        simp only [u, IntermediateField.coe_div, hcoe z0]; field_simp
      rw [IntermediateField.coe_mul, hu', hcoe])
    set κ : ℂ := ∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (ordLAt PeriodFn.least c)
      (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt PeriodFn.least c) i) u : _) : ℂ)
    refine ⟨κ • fun i j => star (F i j), Submodule.smul_mem _ _ hG, fun w => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hread, star_star, SymPlGH.Decision.Replica.mixedReplica_apply,
      SymPlGH.Decision.Replica.mixedReplica_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hu, map_mul, IntermediateField.coe_mul]

/-- **Theorem 43.4, containment, nonzero moment at an odd degree.** At a code `c` of the branch of a nonzero moment
at an odd degree denoting an ordinary sheet (the nonbipartite kind), let a valid shape `s`, completed, have a true
sentence at the described numbers `L`. Then the matrix has finite type; and there are matrices `A`, a model `M` and
data `Dt` making the sentence true (the literal tests, the further identities, the action, symmetry and listed
checks) whose certified space of the given tensors (`printedSpace`), read at the colours through their twin
classes, contains the power `pw(f)` of the value `f` of every connected gadget with two distinct terminals whose
degrees are a multiple `k ℓ` of the period `ℓ = ordL c`, its values lying in `ℚ(ζ_ℓ)`
(`ordOdd_printed_contains_powers`). -/
theorem ordOdd_theorem_containment {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape)
    (L : List ℝ) (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : (rowsSpec (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least))).valid c s = true)
    (hcomp : (s.compileV ((rowsSpec (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least))).tests c s)).Holds (envOf L)) :
    (EdgeProblem.ordinary P).FRT ∧ 0 < nCls c ∧
      ∃ (A : ℕ → FM) (M : Model s A) (Dt : M.WData), s.Lits L A ∧ s.Extra A ∧ s.ActionChecks A ∧
        s.SymChecks A ∧ Dt.Matches ∧ M.ListedChecksAt Dt ∧
        ∀ [NeZero (nCls c)], ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
          ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
            t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * ordLAt PeriodFn.least c) →
            ∀ ft : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordLAt PeriodFn.least c),
            (∀ x y, P.field.complexEmbedding (t x y) = (ft (x, y) : ℂ)) →
              ∃ G ∈ printedSpace M (rowsTests (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least)) c s),
                ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt PeriodFn.least c) + 1) → Fin q × Fin q,
                  G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                      (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                    SymPlGH.Decision.Replica.mixedReplica (ordLAt PeriodFn.least c)
                      (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt PeriodFn.least c)) ft w := by
  have hfrt := ordOdd_branchSound_moreAt PeriodFn.least (fun _ => rowsSpec (ordDataAt PeriodFn.least (ordMoreAt PeriodFn.least) (ordMore_computableAt PeriodFn.least))) rfl
    c (.ordinary P) s L hb hd hS hD hv hcomp
  rw [rowsSpec_valid] at hv
  rw [rowsSpec_tests] at hcomp
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hk : 0 < nCls c :=
    (clsN_spec Lf.toPeriodicLift hL' hr hc he ⟨0, hq⟩).1.trans_le' (Nat.zero_le _)
  obtain ⟨A, -, hLits, hExtra, hAct, hSym, ⟨M, Dt, hDt, hck, -⟩, -⟩ := Shape.listed_of_compileV s _ L hcomp
  exact ⟨hfrt, hk, A, M, Dt, hLits, hExtra, hAct, hSym, hDt, hck, fun {_} =>
    ordOdd_printed_contains_powers P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck⟩

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
