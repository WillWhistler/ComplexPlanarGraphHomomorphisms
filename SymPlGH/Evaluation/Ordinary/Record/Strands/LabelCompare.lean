module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelGlue

/-!
# The four-copy comparison at label paths

See Lemma 17.26
and Lemma 12.8.

* **The four layers of a comparison at label paths** (`lkval_four`): a state `P₀` on `L U R` at the exterior label
  `x`; a state `R₁` on `U R L` inserted after `L`; the reflection of a state `R₂` on `R L U` removing `R L U` after
  `L U`; the reflection of `P₀`. The closed value sums over the three label paths and strand lists of `L U R` read by
  the reflection of `P₀`, glued at common labels, and over the three label paths and strand lists of `R L U` read by
  the reflection of `R₂`, glued at common labels whose ends are the end label of the middle path of the first
  triple; the state `R₁` is read at the glued path of the middle path of the first triple and the first two paths of
  the second triple, when its two ends agree, and `P₀` at the glued path of the first and the last path of the first
  triple around the last path of the second triple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Glue3

variable {α : Type}

/-- The head of three glued paths is the head of the first. -/
theorem head?_glue3 {a b c : ℕ} (p : Fin (a + 1) → α) (q : Fin (b + 1) → α) (r : Fin (c + 1) → α) :
    (glueP (glueP (List.ofFn p) (List.ofFn q)) (List.ofFn r)).head? = some (p 0) := by
  rw [head?_glueP _ (by rw [glueP]; exact List.append_ne_nil_of_left_ne_nil (ne_nil_ofFn_succ p) _),
    head?_glueP _ (ne_nil_ofFn_succ p), head?_ofFn_succ]

/-- The last entry of three glued paths is the last entry of the third. -/
theorem getLast?_glue3 {a b c : ℕ} (p : Fin (a + 1) → α) (q : Fin (b + 1) → α) (r : Fin (c + 1) → α)
    (h1 : p (Fin.last a) = q 0) (h2 : q (Fin.last b) = r 0) :
    (glueP (glueP (List.ofFn p) (List.ofFn q)) (List.ofFn r)).getLast? = some (r (Fin.last c)) := by
  rw [getLast?_glueP, getLast?_ofFn_succ]
  rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, h1]), getLast?_ofFn_succ, head?_ofFn_succ, h2]

/-- The first entry of three glued paths is the first entry `p 0` of the first path. -/
theorem take_one_glue3 {a b c : ℕ} (p : Fin (a + 1) → α) (q : Fin (b + 1) → α) (r : Fin (c + 1) → α) :
    (glueP (glueP (List.ofFn p) (List.ofFn q)) (List.ofFn r)).take 1 = [p 0] := by
  rw [(singleton_eq_take_one_iff _ _).mpr (head?_glue3 p q r)]

/-- Gluing three paths of lengths `a + 1`, `b + 1` and `c + 1` gives a list of length `a + b + c +
    1`. -/
theorem length_glue3 {a b c : ℕ} (p : Fin (a + 1) → α) (q : Fin (b + 1) → α) (r : Fin (c + 1) → α) :
    (glueP (glueP (List.ofFn p) (List.ofFn q)) (List.ofFn r)).length = a + b + c + 1 := by
  rw [length_glueP _ _ List.length_ofFn, length_glueP _ _ List.length_ofFn, List.length_ofFn]
  omega

end Glue3

section Four

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)

/-- The labelled kernel of a composite is a sum over the glued middle paths. -/
theorem lkval_comp_eq {B : Type} {inpB outB : B → List (Fin n)}
    (g : B → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {u v w : List (Fin n)}
    (e₁ : PExpr B inpB outB u v) (e₂ : PExpr B inpB outB v w) (ql : List Λ) (ys : List (Fin d)) (pl : List Λ)
    (xs : List (Fin d)) :
    PExpr.lkval s g (.comp e₁ e₂) ql ys pl xs =
      ∑ r : Fin (v.length + 1) → Λ, ∑ zs : Fin (strandLen s v) → Fin d,
        PExpr.lkval s g e₂ ql ys (List.ofFn r) (List.ofFn zs) * PExpr.lkval s g e₁ (List.ofFn r) (List.ofFn zs) pl xs :=
  rfl

/-- The second and third layers of the comparison at a glued path of `L U R`. -/
theorem lkval_four_inner (hσ : ∀ z, σ (σ z) = z) {lw uw rw luw M0 M1 : List (Fin n)} (hluw : luw = lw ++ uw)
    (P0 : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] M0)
    (R1 : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] ((uw ++ rw) ++ lw))
    (R2 : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (rw ++ luw))
    (hu2 : lw ++ ([] ++ (uw ++ rw)) = M0) (hv2 : lw ++ (((uw ++ rw) ++ lw) ++ (uw ++ rw)) = M1)
    (hu3 : luw ++ ((rw ++ luw) ++ rw) = M1) (hv3 : luw ++ ([] ++ rw) = M0) (x : Λ)
    (pl1 : Fin (lw.length + 1) → Λ) (pu_e : Fin (uw.length + 1) → Λ) (pr1 : Fin (rw.length + 1) → Λ)
    (dl : Fin (strandLen s lw) → Fin d) (eu : Fin (strandLen s uw) → Fin d) (dr : Fin (strandLen s rw) → Fin d)
    (h1 : pl1 (Fin.last _) = pu_e 0) (h2 : pu_e (Fin.last _) = pr1 0) :
    PExpr.lkval s (kerRL σ f) (.comp (.comp P0 (castP hu2 hv2 (.tensor (.id lw) (.tensor R1 (.id (uw ++ rw))))))
        (castP hu3 hv3 (.tensor (.id luw) (.tensor (PExpr.flipR R2) (.id rw)))))
      (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) (List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr))
      [x] [] =
    ∑ pr2 : Fin (rw.length + 1) → Λ, ∑ pl2 : Fin (lw.length + 1) → Λ, ∑ pu_d : Fin (uw.length + 1) → Λ,
    ∑ er : Fin (strandLen s rw) → Fin d, ∑ el : Fin (strandLen s lw) → Fin d, ∑ du : Fin (strandLen s uw) → Fin d,
      if (pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
          pu_d (Fin.last _) = pu_e (Fin.last _) then
        σ (PExpr.lkval s (kerRL σ f) R2 (glueP (glueP (List.ofFn pr2) (List.ofFn pl2)) (List.ofFn pu_d))
            (List.ofFn er ++ (List.ofFn el ++ List.ofFn du)) [pu_e (Fin.last _)] []) *
          (if pu_e 0 = pl2 (Fin.last _) then
            PExpr.lkval s (kerRL σ f) R1 (glueP (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2))
                (List.ofFn eu ++ (List.ofFn er ++ List.ofFn el)) [pu_e 0] [] *
              PExpr.lkval s (kerRL σ f) P0 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_d)) (List.ofFn pr1))
                (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) [x] []
          else 0)
      else 0 := by
  subst hluw
  set G2 := PExpr.lkval s (kerRL σ f) (.comp P0 (castP hu2 hv2 (.tensor (.id lw) (.tensor R1 (.id (uw ++ rw))))))
    with hG2
  have eL : glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1) =
      glueP (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) [pu_e (Fin.last _)]) (List.ofFn pr1) := by
    simp [glueP]
  have eS : List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr) =
      (List.ofFn dl ++ List.ofFn eu) ++ ([] ++ List.ofFn dr) := by
    simp
  rw [eL, eS, lkval_comp_midP s (kerRL σ f) hu3 hv3 _ (PExpr.flipR R2) (glueP (List.ofFn pl1) (List.ofFn pu_e))
    [pu_e (Fin.last _)] (List.ofFn pr1)
    (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn, List.length_append]; omega) rfl List.length_ofFn
    (by rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, h1]), getLast?_ofFn_succ]; rfl)
    (by rw [head?_ofFn_succ, ← h2]; rfl) _ [] _
    (by rw [List.length_append, List.length_ofFn, List.length_ofFn, strandLen_append])
    (by rw [strandLen_nil]; rfl) List.length_ofFn [x] [], ← hG2]
  set β := pu_e (Fin.last uw.length) with hβ
  set Φ : List Λ → List (Fin d) → K := fun Lp Lz => if Lp.head? = some β ∧ Lp.getLast? = some β then
    σ (PExpr.lkval s (kerRL σ f) R2 Lp Lz [β] []) *
      G2 (glueP (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) Lp) (List.ofFn pr1))
        (List.ofFn dl ++ List.ofFn eu ++ (Lz ++ List.ofFn dr)) [x] [] else 0 with hΦ
  have hlenV : (rw ++ (lw ++ uw)).length + 1 = rw.length + lw.length + uw.length + 1 := by
    simp only [List.length_append]
    omega
  have hsV : strandLen s (rw ++ (lw ++ uw)) = strandLen s rw + (strandLen s lw + strandLen s uw) := by
    rw [strandLen_append, strandLen_append]
  calc _ = ∑ p : Fin ((rw ++ (lw ++ uw)).length + 1) → Λ, ∑ z : Fin (strandLen s (rw ++ (lw ++ uw))) → Fin d,
        Φ (List.ofFn p) (List.ofFn z) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun z _ => ?_
        rw [lkval_flipR σ hσ f R2 _ _ _ _ rfl List.length_ofFn rfl List.length_ofFn]
        rfl
    _ = ∑ pr2 : Fin (rw.length + 1) → Λ, ∑ pl2 : Fin (lw.length + 1) → Λ, ∑ pu_d : Fin (uw.length + 1) → Λ,
        if pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0 then
          ∑ er : Fin (strandLen s rw) → Fin d, ∑ el : Fin (strandLen s lw) → Fin d,
            ∑ du : Fin (strandLen s uw) → Fin d,
              Φ (glueP (glueP (List.ofFn pr2) (List.ofFn pl2)) (List.ofFn pu_d))
                (List.ofFn er ++ (List.ofFn el ++ List.ofFn du))
        else 0 := by
        rw [sum_ofFnL_cast hlenV (fun Lp => ∑ z : Fin (strandLen s (rw ++ (lw ++ uw))) → Fin d, Φ Lp (List.ofFn z)),
          sum_glueP3 _ _ _ (fun Lp => ∑ z : Fin (strandLen s (rw ++ (lw ++ uw))) → Fin d, Φ Lp (List.ofFn z))]
        refine Finset.sum_congr rfl fun pr2 _ => Finset.sum_congr rfl fun pl2 _ =>
          Finset.sum_congr rfl fun pu_d _ => ?_
        rw [sum_ofFnL_cast hsV, sum_ofFnL_split3]
    _ = _ := by
        refine Finset.sum_congr rfl fun pr2 _ => Finset.sum_congr rfl fun pl2 _ =>
          Finset.sum_congr rfl fun pu_d _ => ?_
        by_cases hj : pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
          refine Finset.sum_congr rfl fun er _ => Finset.sum_congr rfl fun el _ =>
            Finset.sum_congr rfl fun du _ => ?_
          rw [hΦ]
          dsimp only
          rw [head?_glue3, getLast?_glue3 _ _ _ hj.1 hj.2]
          by_cases he : pr2 0 = β ∧ pu_d (Fin.last _) = β
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (show some (pr2 0) = some β ∧ some (pu_d (Fin.last _)) = some β
                from ⟨by rw [he.1], by rw [he.2]⟩)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hj, he⟩)]
            congr 1
            have eL6 : glueP (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e))
                (glueP (glueP (List.ofFn pr2) (List.ofFn pl2)) (List.ofFn pu_d))) (List.ofFn pr1) =
                glueP (glueP (List.ofFn pl1) (glueP (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2)))
                  (glueP (List.ofFn pu_d) (List.ofFn pr1)) := by
              simp only [glueP, tail_ofFn_succ, tail_ofFn_succ_append, List.append_assoc]
            have eS6 : List.ofFn dl ++ List.ofFn eu ++ ((List.ofFn er ++ (List.ofFn el ++ List.ofFn du)) ++
                List.ofFn dr) = List.ofFn dl ++ ((List.ofFn eu ++ (List.ofFn er ++ List.ofFn el)) ++
                  (List.ofFn du ++ List.ofFn dr)) := by
              simp only [List.append_assoc]
            have hgl : pu_e (Fin.last _) = pr2 0 := by rw [he.1]
            rw [eL6, eS6, hG2, lkval_comp_insP s (kerRL σ f) hu2 hv2 P0 R1 (List.ofFn pl1)
              (glueP (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2)) (glueP (List.ofFn pu_d) (List.ofFn pr1))
              List.length_ofFn (by rw [length_glue3]; simp only [List.length_append])
              (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn, List.length_append]; omega)
              (by rw [getLast?_ofFn_succ, head?_glue3, h1])
              (by rw [getLast?_glue3 _ _ _ hgl hj.1, head?_glueP _ (ne_nil_ofFn_succ pu_d), head?_ofFn_succ, hj.2])
              _ _ _ List.length_ofFn
              (by rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
                strandLen_append, strandLen_append]; omega)
              (by rw [List.length_append, List.length_ofFn, List.length_ofFn, strandLen_append]) [x] [],
              head?_glue3, getLast?_glue3 _ _ _ hgl hj.1, take_one_glue3,
              ← glueP_assoc _ _ (ne_nil_ofFn_succ pu_d)]
            simp only [Option.some.injEq]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (some (pr2 0) = some β ∧
                some (pu_d (Fin.last _)) = some β) from fun h => he ⟨Option.some.inj h.1, Option.some.inj h.2⟩)),
              ite_eq_right_of_eq_false _ _ (eq_false fun h => he h.2)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
          symm
          refine Finset.sum_eq_zero fun er _ => Finset.sum_eq_zero fun el _ => Finset.sum_eq_zero fun du _ => ?_
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hj h.1)

/-- **The four layers of a comparison at label paths.** -/
theorem lkval_four (hσ : ∀ z, σ (σ z) = z) {lw uw rw luw M0 M1 : List (Fin n)} (hluw : luw = lw ++ uw)
    (P0 : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] M0)
    (R1 : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] ((uw ++ rw) ++ lw))
    (R2 : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (rw ++ luw))
    (hu2 : lw ++ ([] ++ (uw ++ rw)) = M0) (hv2 : lw ++ (((uw ++ rw) ++ lw) ++ (uw ++ rw)) = M1)
    (hu3 : luw ++ ((rw ++ luw) ++ rw) = M1) (hv3 : luw ++ ([] ++ rw) = M0) (x : Λ) :
    PExpr.lkval s (kerRL σ f) (.comp (.comp (.comp P0 (castP hu2 hv2 (.tensor (.id lw) (.tensor R1 (.id (uw ++ rw))))))
        (castP hu3 hv3 (.tensor (.id luw) (.tensor (PExpr.flipR R2) (.id rw))))) (PExpr.flipR P0)) [x] [] [x] [] =
    ∑ pl1 : Fin (lw.length + 1) → Λ, ∑ pu_e : Fin (uw.length + 1) → Λ, ∑ pr1 : Fin (rw.length + 1) → Λ,
    ∑ dl : Fin (strandLen s lw) → Fin d, ∑ eu : Fin (strandLen s uw) → Fin d, ∑ dr : Fin (strandLen s rw) → Fin d,
      if pl1 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr1 0 then
        σ (PExpr.lkval s (kerRL σ f) P0 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1))
            (List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr)) [x] []) *
        ∑ pr2 : Fin (rw.length + 1) → Λ, ∑ pl2 : Fin (lw.length + 1) → Λ, ∑ pu_d : Fin (uw.length + 1) → Λ,
        ∑ er : Fin (strandLen s rw) → Fin d, ∑ el : Fin (strandLen s lw) → Fin d, ∑ du : Fin (strandLen s uw) → Fin d,
          if (pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
              pu_d (Fin.last _) = pu_e (Fin.last _) then
            σ (PExpr.lkval s (kerRL σ f) R2 (glueP (glueP (List.ofFn pr2) (List.ofFn pl2)) (List.ofFn pu_d))
                (List.ofFn er ++ (List.ofFn el ++ List.ofFn du)) [pu_e (Fin.last _)] []) *
              (if pu_e 0 = pl2 (Fin.last _) then
                PExpr.lkval s (kerRL σ f) R1 (glueP (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2))
                    (List.ofFn eu ++ (List.ofFn er ++ List.ofFn el)) [pu_e 0] [] *
                  PExpr.lkval s (kerRL σ f) P0 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_d)) (List.ofFn pr1))
                    (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) [x] []
              else 0)
          else 0
      else 0 := by
  rw [lkval_comp_eq]
  set G3 := PExpr.lkval s (kerRL σ f) (.comp (.comp P0 (castP hu2 hv2 (.tensor (.id lw) (.tensor R1
    (.id (uw ++ rw)))))) (castP hu3 hv3 (.tensor (.id luw) (.tensor (PExpr.flipR R2) (.id rw))))) with hG3
  have hlen : M0.length + 1 = lw.length + uw.length + rw.length + 1 := by
    rw [← hu2]
    simp only [List.length_append, List.length_nil]
    omega
  have hsl : strandLen s M0 = strandLen s lw + (strandLen s uw + strandLen s rw) := by
    rw [← hu2, strandLen_append, List.nil_append, strandLen_append]
  calc _ = ∑ L : Fin (M0.length + 1) → Λ, ∑ D : Fin (strandLen s M0) → Fin d,
        σ (PExpr.lkval s (kerRL σ f) P0 (List.ofFn L) (List.ofFn D) [x] []) *
          G3 (List.ofFn L) (List.ofFn D) [x] [] := by
        refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun D _ => ?_
        rw [lkval_flipR σ hσ f P0 _ _ _ _ rfl List.length_ofFn rfl List.length_ofFn]
    _ = ∑ pl1 : Fin (lw.length + 1) → Λ, ∑ pu_e : Fin (uw.length + 1) → Λ, ∑ pr1 : Fin (rw.length + 1) → Λ,
        if pl1 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr1 0 then
          ∑ dl : Fin (strandLen s lw) → Fin d, ∑ eu : Fin (strandLen s uw) → Fin d,
            ∑ dr : Fin (strandLen s rw) → Fin d,
              σ (PExpr.lkval s (kerRL σ f) P0 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1))
                (List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr)) [x] []) *
              G3 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1))
                (List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr)) [x] []
        else 0 := by
        rw [sum_ofFnL_cast hlen (fun Lp => ∑ D : Fin (strandLen s M0) → Fin d,
            σ (PExpr.lkval s (kerRL σ f) P0 Lp (List.ofFn D) [x] []) * G3 Lp (List.ofFn D) [x] []),
          sum_glueP3 _ _ _ (fun Lp => ∑ D : Fin (strandLen s M0) → Fin d,
            σ (PExpr.lkval s (kerRL σ f) P0 Lp (List.ofFn D) [x] []) * G3 Lp (List.ofFn D) [x] [])]
        refine Finset.sum_congr rfl fun pl1 _ => Finset.sum_congr rfl fun pu_e _ =>
          Finset.sum_congr rfl fun pr1 _ => ?_
        rw [sum_ofFnL_cast hsl (fun Ds => σ (PExpr.lkval s (kerRL σ f) P0
            (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) Ds [x] []) *
            G3 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) Ds [x] []),
          sum_ofFnL_split3 _ _ _ (fun Ds => σ (PExpr.lkval s (kerRL σ f) P0
            (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) Ds [x] []) *
            G3 (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) Ds [x] [])]
    _ = _ := by
        refine Finset.sum_congr rfl fun pl1 _ => Finset.sum_congr rfl fun pu_e _ =>
          Finset.sum_congr rfl fun pr1 _ => ?_
        by_cases hj : pl1 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr1 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
          refine Finset.sum_congr rfl fun dl _ => Finset.sum_congr rfl fun eu _ =>
            Finset.sum_congr rfl fun dr _ => ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true hj), hG3,
            lkval_four_inner s σ f hσ hluw P0 R1 R2 hu2 hv2 hu3 hv3 x pl1 pu_e pr1 dl eu dr hj.1 hj.2]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
          symm
          exact Finset.sum_eq_zero fun dl _ => Finset.sum_eq_zero fun eu _ => Finset.sum_eq_zero fun dr _ =>
            ite_eq_right_of_eq_false _ _ (eq_false hj)

end Four

end SymPlGH.Evaluation.Ordinary.TypedRecord
