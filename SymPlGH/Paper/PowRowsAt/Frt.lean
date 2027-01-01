module

public import SymPlGH.Paper.PowRowsAt.Tables
public import SymPlGH.Decision.Compile.Bal.OrdPal.Frt

/-!
# Finite type at a period `ℓ` of a choice with unit diagonal

The class tables over `ℚ(ζ_ℓ)` with the twists `σ_a` (`classTable_fieldL`), and finite type from a tested span
containing the conjugate drawn tables of the synchronised power at `ℓ` (`ordOdd_frt_of_drawnL`,
Theorem 41.3(a)), for any `ℓ > 1` even with `periodB c ℓ` (Section 43.1).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Diagram SymPlGH.Decision.Replica SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators Classical

section Field

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)
  (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)

include Lf hL hr hc he hcl hph hℓ1 hℓ2 hℓB in
/-- **The class table over `ℚ(ζ_ℓ)`**, with the twists `σ_a` for `a` coprime to `ℓ`. -/
theorem classTable_fieldL {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) :
    ∃ g : (Fin 2 → Fin (nCls c)) → cycField ℓ,
      (∀ x, (g x : ℂ) = Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C)) x) ∧
      ∀ a : ℕ, a.Coprime ℓ → ∀ x, ((cycTwist ℓ a (g x) : cycField ℓ) : ℂ) =
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (NumC.npow (hN c C C') a))
          (fun v C => NumC.val (envOf L) (momN c a (G.degree (.inr v)) C)) x := by
  have hl : 0 < ℓ := by omega
  have hH : ∀ C C' : Fin (nCls c), NumC.val (envOf L) (hN c C C') ^ ℓ = 1 := fun C C' =>
    hN_pow_ℓ Lf hL hr he hcl hph ℓ hℓ1 hℓ2 hℓB C.isLt C'.isLt
  have hα : ∀ z : Fin q, NumC.val (envOf L) (alphaN c z) ^ ℓ = 1 := fun z =>
    alpha_pow_ℓ Lf hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB z
  obtain ⟨HF, hHF⟩ : ∃ HF : Matrix (Fin (nCls c)) (Fin (nCls c)) (cycField ℓ),
      ∀ C C', (HF C C' : ℂ) = NumC.val (envOf L) (hN c C C') :=
    ⟨Matrix.of fun C C' => ⟨_, mem_cycField hl (hH C C')⟩, fun _ _ => rfl⟩
  obtain ⟨αF, hαF⟩ : ∃ αF : Fin q → cycField ℓ, ∀ z, (αF z : ℂ) = NumC.val (envOf L) (alphaN c z) :=
    ⟨fun z => ⟨_, mem_cycField hl (hα z)⟩, fun _ => rfl⟩
  have hHF1 : ∀ C C', HF C C' ^ ℓ = 1 := fun C C' => Subtype.ext (by
    rw [IntermediateField.coe_pow, hHF, IntermediateField.coe_one]; exact hH C C')
  have hαF1 : ∀ z, αF z ^ ℓ = 1 := fun z => Subtype.ext (by
    rw [IntermediateField.coe_pow, hαF, IntermediateField.coe_one]; exact hα z)
  obtain ⟨wF, hwF⟩ : ∃ wF : V → Fin (nCls c) → cycField ℓ, ∀ v C,
      wF v C = ∑ z, if clsOf Lf hr hc hL he z = C then αF z ^ G.degree (.inr v) else 0 := ⟨_, fun _ _ => rfl⟩
  have hw1 : ∀ v C, ((wF v C : cycField ℓ) : ℂ) =
      NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C) := by
    intro v C
    rw [← fiber_momN Lf hL hr hc he 1 (G.degree (.inr v)) C, hwF, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : clsOf Lf hr hc hL he z = C
    · simp only [h, ↓reduceIte, IntermediateField.coe_pow, hαF, pow_one]
    · simp only [h, ↓reduceIte, IntermediateField.coe_zero]
  have hwa : ∀ a, a.Coprime ℓ → ∀ v C, ((cycTwist ℓ a (wF v C) : cycField ℓ) : ℂ) =
      NumC.val (envOf L) (momN c a (G.degree (.inr v)) C) := by
    intro a ha v C
    rw [← fiber_momN Lf hL hr hc he a (G.degree (.inr v)) C, hwF, map_sum, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : clsOf Lf hr hc hL he z = C
    · simp only [h, ↓reduceIte, map_pow, cycTwist_root hl ha (hαF1 z), IntermediateField.coe_pow, hαF]
    · simp only [h, ↓reduceIte, map_zero, IntermediateField.coe_zero]
  refine ⟨fun x => Negative.gval G HF wF x, fun x => ?_, fun a ha x => ?_⟩
  · rw [show ((Negative.gval G HF wF x : cycField ℓ) : ℂ) =
      (cycField ℓ).val.toRingHom (Negative.gval G HF wF x) from rfl, gval_map]
    congr 1
    · refine Matrix.ext fun C C' => ?_
      simp only [Matrix.map_apply, Matrix.of_apply]
      exact hHF C C'
    · funext v C
      exact hw1 v C
  · rw [← gval_pow_twist hl ha G HF hHF1 wF x, show ((Negative.gval G (HF.map (· ^ a))
      (fun v C => cycTwist ℓ a (wF v C)) x : cycField ℓ) : ℂ) =
      (cycField ℓ).val.toRingHom (Negative.gval G (HF.map (· ^ a))
        (fun v C => cycTwist ℓ a (wF v C)) x) from rfl, gval_map]
    congr 1
    · refine Matrix.ext fun C C' => ?_
      simp only [Matrix.map_apply, Matrix.of_apply, NumC.val_npow, ← hHF C C']
      exact map_pow _ _ _
    · funext v C
      exact hwa a ha v C

end Field

theorem half_sheetPeriod_modL {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) {ℓ : ℕ} (hℓ2 : ℓ % 2 = 0) :
    ℓ / 2 * (EdgeProblem.ordinary P).sheetPeriod hS % ℓ = 0 := by
  obtain ⟨u, hu⟩ := sheetPeriod_even P hS
  rw [hu, show ℓ / 2 * (2 * u) = ℓ * u by
    rw [← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hℓ2)]]
  exact Nat.mul_mod_right _ _

/-- **FRT from the tested span at the period `ℓ`** (Theorem 41.3(a)): if the linear tests at the
coordinate pairs of the mixed tests hold on `T` and the conjugate drawn digit product of the class tables
at the digit exponents of every two-mark graph with marks of degree `(ℓ/2) h_S` lies in the span of `T`, the
sheet has FRT. -/
theorem ordOdd_frt_of_drawnL {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y))
    [NeZero (nCls c)] (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0)
    (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true) (T : Set FM)
    (htest : ∀ v ∈ T, ∀ p ∈ mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix ℓ),
      v p.1.1 p.1.2 = v p.2.1 p.2.2)
    (hcont : ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) →
      (∀ i, G.degree (.inl i) = ℓ / 2 * (EdgeProblem.ordinary P).sheetPeriod hS) →
      flat (C := Fin (degL ℓ) → Fin (nCls c)) 2 0
        (fun y _ => star (twoMarkTab G (Matrix.of fun a b : Fin (degL ℓ) → Fin (nCls c) =>
            ∏ t : Fin (degL ℓ), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (expL ℓ t)))
          (fun v col => ∏ t : Fin (degL ℓ), NumC.val (envOf L) (momN c (expL ℓ t) (G.degree (.inr v)) (col t)))
          y)) ∈
        Submodule.span ℂ T) :
    (EdgeProblem.ordinary P).FRT := by
  have hl : 0 < ℓ := by omega
  have hev : Even ℓ := even_iff_two_dvd.mpr ⟨ℓ / 2, by omega⟩
  have hcop : ∀ i, (SymPlGH.Decision.Arithmetic.mixedExp ℓ i).Coprime ℓ :=
    SymPlGH.Decision.Arithmetic.mixedExp_coprime hℓ1
  have hm : ℓ / 2 - 1 + 1 = ℓ / 2 := by omega
  refine ordinary_frt_of_replica_span_star P hS (SymPlGH.Decision.Arithmetic.detectsTorsion_mixedExp hl hev)
    (posRep (SymPlGH.Decision.Arithmetic.mixedPrefix ℓ + 1) (nCls c)) T
    (fun v hv x y => htest v hv _ (posRep_mixedPairs_mem x y)) (ℓ / 2 - 1) fun t ht => ?_
  rw [hm] at ht
  have hh := half_sheetPeriod_modL P hS hℓ2
  have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
  have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
  have h1 := exact_table_classesL Lf.toPeriodicLift hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB
    P.field.complexEmbedding (Matrix.of P.interaction.table) (fun _ _ => rfl) hh ht
  obtain ⟨V, E, hV, hE, G, hD, hdeg, htab⟩ := h1
  have h2 := classTable_fieldL Lf.toPeriodicLift hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB G
  obtain ⟨g, hg1, hgt⟩ := h2
  refine ⟨_, hcont V E G hD hdeg,
    fun p => Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
      (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C)) ![p.1, p.2],
    fun p => SymPlGH.Decision.Arithmetic.cycConj ℓ (g ![p.1, p.2]),
    clsOf Lf.toPeriodicLift hr hc hL he, 1, 1, NumC.val (envOf L) (c0N c) ^ Fintype.card E, one_ne_zero,
    one_ne_zero, ?_, fun z => ?_, fun w => ?_, fun x y => htab x y⟩
  · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
    refine pow_ne_zero _ ?_
    rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
    exact D_ne Lf.toPeriodicLift _ _
  · rw [one_mul, SymPlGH.Decision.Arithmetic.coe_cycConj hl, hg1]
  · simp only [posRep, one_mul]
    refine (flat_apply_idx (C := Fin (degL ℓ) → Fin (nCls c)) (m := 2) (n := 0) _
      [fun t => (w t).1, fun t => (w t).2] [] rfl rfl).trans ?_
    simp only [twoMarkTab]
    rw [gval_repBy G (fun t C C' => NumC.val (envOf L) (NumC.npow (hN c C C') (expL ℓ t)))
      (fun t v C => NumC.val (envOf L) (momN c (expL ℓ t) (G.degree (.inr v)) C)), star_prod,
      mixedReplica_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [SymPlGH.Decision.Arithmetic.cycTwist_cycConj hl (hcop i), SymPlGH.Decision.Arithmetic.coe_cycConj hl,
      hgt _ (hcop i)]
    rfl

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
