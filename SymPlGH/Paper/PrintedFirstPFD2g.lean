module

public import SymPlGH.Paper.ThreadStepDegreesExact
public import SymPlGH.Paper.ThreadStep.Pairing
public import SymPlGH.Paper.ThreadStep.Contribution
public import SymPlGH.Paper.ShiftRuleOnce
public import SymPlGH.Paper.Walk.Lemma
public import SymPlGH.Paper.ThreadWalkVertices

/-!
# Lemmas 29.3 and 29.4 as printed, each as one theorem

Each theorem below states one numbered statement of the paper clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_29_3_printed_full`: Lemma 29.3 (one step), with part (iv) for every shift `δ` such that
  `κ^δ` is taken once.
* `lemma_29_4_printed_full`: Lemma 29.4 (the walk; one face; the couplings are carried along),
  with part (iii) on the threaded gadget of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstPFD2

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadParts
open SymPlGH.Paper.ThreadStep SymPlGH.Source
open SymPlGH.Paper.ShiftRule (TakenOnce shift)
open scoped ComplexConjugate BigOperators

/-- **Lemma 29.3 (one step)**, as printed. Under the hypothesis on the quotients (a ratio cube
`R` of the Hadamard factor for `I_p ⊗ W_κ ⊗ J_a`, `0 < κ_t < 1`), consider a step at a corner of
`c` between edges to `a` and `a'`, with the rows `r` and `r'`.
(i) Under the conditions of Lemma 51.1 (a) (`StageHyp`) the step can be drawn and the map stays
plane; and in every case `c*` has degree `2h`, `r'` has degree `h`, the degree of `r` grows by
`h`, and the degree of `c` does not change (on the plane map and on the column parts).
(ii) At a column vertex with four edges forming two pairs of an edge and a conjugate edge, to
rows `b₁, b₂` and `b₃, b₄`: if `b₁, b₂` have the same summand, the sum over the indices of the
vertex in its class of the product of its four edges vanishes unless `b₃, b₄` have the same
summand and `κ^{s(b₁)+s(b₂)} = κ^{s(b₃)+s(b₄)}`; in particular for `c*` and its pairs.
(iii) If `r` is a duplicate of `a` and `r'` a duplicate of `a'` (`i(r) = i(a)`, `i(r') = i(a')`),
the product of the contributions of `c` and of `c*`, summed over their indices in the class, is
`t' m / a` times the contribution of `c` before the step (`m / a = k 2^e`), whether `c` is a
column vertex of the gadget (a trunk) or one made by an earlier step.
(iv) The same holds if, for a bit vector `δ` such that `κ^δ` is taken once, `r` is a duplicate of
`a` shifted by `δ` and `r'` a duplicate of `a'` shifted by `δ` (`i(r) = (j, s(a) + δ)`); in
particular if `r` is an opposite duplicate of `a` and `r'` an opposite duplicate of `a'`.
In (iii) and (iv) the hypotheses are on the labels `(j, s)` only, so the result does not depend on
the third coordinates `u` of the labels of `r` and `r'`. -/
theorem lemma_29_3_printed_full :
    (∀ {α : Type} [Fintype α] [DecidableEq α] {S : PermutationSystem α} {d : α} {bm : Option α}
      {vc : α → ℕ} {nx : ℕ}, StageHyp S d bm → (∀ a b, S.left.SameCycle a b ↔ vc a = vc b) →
      (∀ z, vc z < nx) → ∀ {isK sg : α → Bool}, isK (fOf S d) = true → isK (tOf S d) = true →
      ∀ (h : ℕ), 1 ≤ h →
      ((stage S d bm).planarEulerMeasure = 0 ∧
        vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (.inl (tOf S d)) = 2 * h ∧
        vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 5 false) =
          vertexDeg h S isK sg (tOf S d) ∧
        vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 4 true) = h ∧
        (bm = none → vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 1 true) = h) ∧
        (∀ b0, bm = some b0 → vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (.inl b0) =
          vertexDeg h S isK sg b0 + h)) ∧
      ∀ {ι κ : Type} {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}, Step N N' f t r r' →
        r ≠ r' → (∀ p ∈ N, ∀ y ∈ edges p, y.1 ≠ r') →
        (∃ (p p' : Part ι κ) (rest : List (Part ι κ)) (col : κ) (fz : Bool),
          N.Perm (p :: rest) ∧ N' = p' :: .empty col fz t (r, !t.2) (r', !f.2) f :: rest ∧
          colOf p = col ∧ colOf p' = col ∧
          partDeg h (Part.empty (ι := ι) col fz t (r, !t.2) (r', !f.2) f) = 2 * h ∧
          partDeg h p' = partDeg h p) ∧
        rowDeg h N' r = rowDeg h N r + h ∧ rowDeg h N' r' = h) ∧
    (∀ {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
      {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K), (∀ t, 0 < ρ t ∧ ρ t < 1) →
      ∀ (L : ℕ → ι) (cl : κ → R.J),
        (∀ {col : κ} {fz : Bool} {e₁ e₂ e₃ e₄ x y z w : Edge},
          [x, y, z, w].Perm [e₁, e₂, e₃, e₄] → x.2 ≠ y.2 → z.2 ≠ w.2 →
          summand (lab := lab) L x.1 = summand (lab := lab) L y.1 →
          ¬ (summand (lab := lab) L z.1 = summand (lab := lab) L w.1 ∧
            kappaPow ρ (bitAdd (bits (lab := lab) L x.1) (bits (lab := lab) L y.1)) =
              kappaPow ρ (bitAdd (bits (lab := lab) L z.1) (bits (lab := lab) L w.1))) →
          partK R L cl (.empty col fz e₁ e₂ e₃ e₄) = 0) ∧
        ∀ {col : κ} {fz : Bool} {f t : Edge} {r r' : ℕ},
          summand (lab := lab) L t.1 = summand (lab := lab) L r →
          ¬ (summand (lab := lab) L r' = summand (lab := lab) L f.1 ∧
            kappaPow ρ (bitAdd (bits (lab := lab) L t.1) (bits (lab := lab) L r)) =
              kappaPow ρ (bitAdd (bits (lab := lab) L r') (bits (lab := lab) L f.1))) →
          partK R L cl (.empty col fz t (r, !t.2) (r', !f.2) f) = 0) ∧
    (∀ {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
      {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K) {tw h : ℕ}, 1 ≤ h →
      ∀ {φ : ι → Fin tw → ℂ}, (∀ c τ, φ c τ ^ h = 1) → ∀ (L : ℕ → ι) (cl : κ → R.J),
        (∀ {col : κ} {fld : ι → ℂ} {es : List Edge} {f t : Edge} {r r' : ℕ} (fz : Bool),
          f ∈ es → t ∈ es.erase f →
          lbl (lab := lab) L r = lbl (lab := lab) L t.1 →
          lbl (lab := lab) L r' = lbl (lab := lab) L f.1 →
          partContr R h φ L cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) *
              partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
            ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl (.trunk col fld es)) ∧
        ∀ {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ} (fz : Bool),
          HasPair p o₁ o₂ f t → (∃ fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄) →
          lbl (lab := lab) L r = lbl (lab := lab) L t.1 →
          lbl (lab := lab) L r' = lbl (lab := lab) L f.1 →
          partContr R h φ L cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) *
              partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
            ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl p) ∧
    (∀ {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
      {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K), (∀ t, 0 < ρ t ∧ ρ t < 1) →
      ∀ {tw h : ℕ}, 1 ≤ h → ∀ {φ : ι → Fin tw → ℂ}, (∀ c τ, φ c τ ^ h = 1) →
      ∀ (L : ℕ → ι) (cl : κ → R.J),
      (∀ δ : Fin e → Bool, TakenOnce ρ δ →
        (∀ {col : κ} {fld : ι → ℂ} {es : List Edge} {f t : Edge} {r r' : ℕ} (fz : Bool),
          f ∈ es → t ∈ es.erase f →
          lbl (lab := lab) L r = shift δ (lbl (lab := lab) L t.1) →
          lbl (lab := lab) L r' = shift δ (lbl (lab := lab) L f.1) →
          partContr R h φ L cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) *
              partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
            ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl (.trunk col fld es)) ∧
        ∀ {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ} (fz : Bool),
          HasPair p o₁ o₂ f t → (∃ fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄) →
          lbl (lab := lab) L r = shift δ (lbl (lab := lab) L t.1) →
          lbl (lab := lab) L r' = shift δ (lbl (lab := lab) L f.1) →
          partContr R h φ L cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) *
              partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
            ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl p) ∧
      (∀ {col : κ} {fld : ι → ℂ} {es : List Edge} {f t : Edge} {r r' : ℕ} (fz : Bool),
          f ∈ es → t ∈ es.erase f →
          lbl (lab := lab) L r = anti (lbl (lab := lab) L t.1) →
          lbl (lab := lab) L r' = anti (lbl (lab := lab) L f.1) →
          partContr R h φ L cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) *
              partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
            ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl (.trunk col fld es)) ∧
        ∀ {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ} (fz : Bool),
          HasPair p o₁ o₂ f t → (∃ fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄) →
          lbl (lab := lab) L r = anti (lbl (lab := lab) L t.1) →
          lbl (lab := lab) L r' = anti (lbl (lab := lab) L f.1) →
          partContr R h φ L cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) *
              partContr R h φ L cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
            ((tw * (k * 2 ^ e) : ℕ) : ℂ) * partContr R h φ L cl p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ _ S d bm vc nx hS hvc hnx isK sg hKf hKt h hh
    exact SymPlGH.Paper.ThreadStepDegreesExact.one_step_plane_and_degrees hS hvc hnx hKf hKt h hh
  · intro k e a ι κ _ _ lab ρ K R hρ L cl
    refine ⟨?_, ?_⟩
    · intro col fz e₁ e₂ e₃ e₄ x y z w hperm hxy hzw hsum hne
      exact partK_empty_eq_zero R hρ L cl hperm hxy hzw hsum hne
    · intro col fz f t r r' hsum hne
      exact partK_cstar_eq_zero R hρ L cl hsum hne
  · intro k e a ι κ _ _ lab ρ K R tw h hh φ hφ L cl
    refine ⟨?_, ?_⟩
    · intro col fld es f t r r' fz hf ht hr hr'
      exact contr_trunk_step (Twist.copy R) hh hφ L cl fz hf ht hr hr'
    · intro p col o₁ o₂ f t r r' fz hp hcol hr hr'
      exact contr_resplit_step (Twist.copy R) hh hφ L cl fz hp hcol hr hr'
  · intro k e a ι κ _ _ lab ρ K R hρ tw h hh φ hφ L cl
    obtain ⟨TA⟩ := Twist.exists_anti R hρ
    refine ⟨fun δ hδ => ?_, ?_, ?_⟩
    · obtain ⟨T⟩ := SymPlGH.Paper.ShiftRule.Twist.exists_shift R hρ hδ
      refine ⟨?_, ?_⟩
      · intro col fld es f t r r' fz hf ht hr hr'
        exact contr_trunk_step T hh hφ L cl fz hf ht hr hr'
      · intro p col o₁ o₂ f t r r' fz hp hcol hr hr'
        exact contr_resplit_step T hh hφ L cl fz hp hcol hr hr'
    · intro col fld es f t r r' fz hf ht hr hr'
      exact contr_trunk_step TA hh hφ L cl fz hf ht hr hr'
    · intro p col o₁ o₂ f t r r' fz hp hcol hr hr'
      exact contr_resplit_step TA hh hφ L cl fz hp hcol hr hr'

open SymPlGH.Paper.Walk SymPlGH.Paper.ThreadWalkHistory in
/-- **Lemma 29.4 (the walk; one face; the couplings are carried along)**, as printed. Let `G` be
a plane connected gadget with two distinct left terminals and chosen corners on the outer face
(`Walk.Gadget`).
(i) The walk ends after at most `3|E|` steps; at every step the conditions of Lemma 51.1 (a)
hold, so that every step can be drawn (each insertion is a move keeping the map plane); the
conditions at the end hold, so that the last inserted equality can be drawn; and the threaded
gadget is a plane map (part of `OneFace`).
(ii) One face of the threaded gadget carries its four terminals, in the cyclic order
`(x₁, r₀, r_k, x₂)` if the walk ends at `x₂` and `(x₁, r₀, x₂, r_k)` if it ends at `x₁`.
(Lemma 51.1 (e) on the new column vertices is included.)
(iii) Suppose that the Hadamard factor satisfies the hypothesis on the quotients (a ratio cube
`R`). On a thread history (the networks of the steps, the thread rows `r_n = base + n` and the
rows `a_n` to which they are attached, the hubs `H.hub' n`), fix the labels `L` of all rows and
the classes `cl` of the indices of the column vertices (the class of `c*` is that of `c`, by the
inserted equality `E_col`), and suppose that no inserted equality `E_bl` between `r_n` and `a_n`
vanishes and that, for every new column vertex (an empty part), the sum over its indices in its
class of the product of its edges is not zero. Then each `r_n` has the summand of `a_n` and, with
`δ_n = s(r_n) + s(a_n)`, `κ^{δ_n} = κ^{δ_0}` for every `n`.
The walk gives such a history: at the end of the walk of `G` the networks of its steps form a
thread history whose first network is `G` (one trunk for each column vertex) and whose last
network is the threaded gadget (one part for each column vertex, with the edges of the vertex);
the rows of `G` have numbers below `base`, the new rows the numbers `base, …, base + k`, and two
darts at rows have the same number exactly when they are at the same row; `a_0 = x₁`, and `a_k`
is the row at which the walk ends (`x₁` or `x₂`); the inserted equalities at the rows are those
joining `r_n` to `a_n` for `n < k` and, at the end, `r_k` to `a_k`; the empty parts of the last
network are exactly the parts at the new column vertices `c*_n` (`State.cst`); and a function on
the column vertices is a class function at which no inserted equality `E_col` vanishes exactly when
it is read off a class of the column of each part. Hence, fixing the labels of all rows of the
threaded gadget and the classes of the indices of all its column vertices, if no inserted equality
vanishes at them (`E_col` and `E_bl`) and, for every new column vertex, the sum over its indices in
its class of the product of its edges is not zero, then each `r_n` has the summand of `a_n` and
`κ^{δ_0} = κ^{δ_1} = ⋯ = κ^{δ_k}`. -/
theorem lemma_29_4_printed_full :
    (∀ G : Gadget,
      (∀ n, ¬ (walk G n).Ended → ¬ (walk G n).IsPass → StepConditions (walk G n)) ∧
      (∀ n, (walk G n).Ended → EndConditions (walk G n)) ∧
      (∀ n, ¬ (walk G n).Ended → ¬ (walk G n).IsPass →
        StageMoves (walk G n).T (walk G n).d (walk G n).bm ∧ walk G (n + 1) = (walk G n).step ∧
        (ThreadFace.phi (walk G n).step.T).SameCycle ((walk G n).step.T.left (walk G n).step.d)
          ((walk G n).step.T.left (nd 5 true))) ∧
      (∃ N ≤ 3 * numEdges G, (walk G N).Ended ∧ (∀ k < N, ¬ (walk G k).Ended) ∧
        (walk G N).past.Nodup ∧ (walk G N).past.length = N ∧
        ((walk G N).d = (walk G N).d2 ↔ (ThreadWalk.tauP G.T).SameCycle G.d0 G.d2) ∧
        ((walk G N).d = (walk G N).d0 ↔ ¬ (ThreadWalk.tauP G.T).SameCycle G.d0 G.d2)) ∧
      (∀ n, (walk G n).Ended → OneFace (walk G n)) ∧
      (∀ n, (¬ (walk G n).Ended → ¬ (walk G n).IsPass → StepAtPair (walk G n)) ∧
        NewColumnVertices (walk G n))) ∧
    (∀ {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
      {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} {h base : ℕ}
      (H : History κ R h base) (L : ℕ → ι) (cl : κ → R.J),
      (∀ n ≤ h, Pump.blockTie lab (L (base + n)) (L (H.hub' n)) ≠ 0) →
      (∀ p ∈ H.N h, (∃ col fz e₁ e₂ e₃ e₄, p = Part.empty col fz e₁ e₂ e₃ e₄) →
        partK R L cl p ≠ 0) →
      ∀ n ≤ h, summand (lab := lab) L (base + n) = summand (lab := lab) L (H.hub' n) ∧
        kappaPow ρ (bitAdd (bits (lab := lab) L (base + n)) (bits (lab := lab) L (H.hub' n))) =
          kappaPow ρ (bitAdd (bits (lab := lab) L base) (bits (lab := lab) L (H.hub' 0)))) ∧
    (∀ (G : Gadget) (n : ℕ), (walk G n).Ended →
      ∃ (base : ℕ) (rowIdx : (walk G n).D → ℕ) (VL : List ((walk G n).D × Part Unit ℕ))
        (Hist : ℕ → List (Part Unit ℕ)) (fs ts : ℕ → Edge) (tieD : ℕ → (walk G n).D)
        (b0 : (walk G n).D),
        1 ≤ (walk G n).steps ∧
        (∀ m < (walk G n).steps, Step (Hist m) (Hist (m + 1)) (fs (m + 1)) (ts (m + 1)) (base + m)
          (base + m + 1)) ∧
        (∀ m, 1 ≤ m → m < (walk G n).steps → (ts (m + 1)).1 = (fs m).1) ∧
        Hist 0 = (trunks G).map Prod.snd ∧ Hist (walk G n).steps = VL.map Prod.snd ∧
        (∀ q ∈ VL, (walk G n).row q.1 = false) ∧
        VL.Pairwise (fun q q' => ¬ (walk G n).T.left.SameCycle q.1 q'.1) ∧
        (∀ z, (walk G n).isK z = true → (walk G n).row z = false →
          ∃ q ∈ VL, (walk G n).T.left.SameCycle z q.1) ∧
        (∀ q ∈ VL, ∃ Lz : List (walk G n).D, Lz.Nodup ∧
          (∀ z, z ∈ Lz ↔ (walk G n).isK z = true ∧ (walk G n).T.left.SameCycle z q.1) ∧
          (Lz.map (edgeOf (walk G n).T rowIdx (walk G n).sg)).Perm (partEdges q.2)) ∧
        base = nV G ∧
        (∀ z, (walk G n).row z = true →
          rowIdx z < base ∨ (base ≤ rowIdx z ∧ rowIdx z ≤ base + (walk G n).steps)) ∧
        (∀ z z', (walk G n).row z = true → (walk G n).row z' = true →
          (rowIdx z = rowIdx z' ↔ (walk G n).T.left.SameCycle z z')) ∧
        ((walk G n).d = (walk G n).d0 ∨ (walk G n).d = (walk G n).d2) ∧
        (walk G n).bm = some b0 ∧ (walk G n).row b0 = true ∧
        rowIdx b0 = base + (walk G n).steps ∧
        (∀ m < (walk G n).steps, (walk G n).isK (tieD m) = false ∧
          (walk G n).row (tieD m) = true ∧ rowIdx (tieD m) = base + m ∧
          rowIdx ((walk G n).T.right (tieD m)) = (ts (m + 1)).1) ∧
        (∀ z, (walk G n).isK z = false → (walk G n).row z = true →
          ∃ m < (walk G n).steps, z = tieD m ∨ z = (walk G n).T.right (tieD m)) ∧
        (∀ q ∈ VL, (∃ col fz e₁ e₂ e₃ e₄, q.2 = Part.empty col fz e₁ e₂ e₃ e₄) ↔
          ∃ c ∈ (walk G n).cst, (walk G n).T.left.SameCycle q.1 c.j) ∧
        (∀ c ∈ (walk G n).cst, ∃ q ∈ VL, (walk G n).T.left.SameCycle q.1 c.j) ∧
        (∀ {J : Type} (cv : (walk G n).D → J),
          ((∀ z z', (walk G n).row z = false → (walk G n).T.left.SameCycle z z' → cv z = cv z') ∧
            ∀ z, (walk G n).isK z = false → (walk G n).row z = false →
              cv z = cv ((walk G n).T.right z)) ↔
          ∃ cl : ℕ → J, ∀ q ∈ VL, ∀ z, (walk G n).T.left.SameCycle z q.1 → cv z = cl (partCol q.2)) ∧
        ∀ {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
          {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K) (F : ℕ → ι → ℂ),
          ∃ H : History ℕ R (walk G n).steps base,
            H.N = (fun m => (Hist m).map (Part.withFld F)) ∧ H.f = fs ∧ H.t = ts ∧
            H.hub' 0 = rowIdx (walk G n).d0 ∧ H.hub' (walk G n).steps = rowIdx (walk G n).d ∧
            ∀ (L : ℕ → ι) (cv : (walk G n).D → R.J),
              (∀ z z', (walk G n).row z = false → (walk G n).T.left.SameCycle z z' → cv z = cv z') →
              (∀ z, (walk G n).isK z = false → (walk G n).row z = false →
                cv z = cv ((walk G n).T.right z)) →
              (∀ z, (walk G n).isK z = false → (walk G n).row z = true →
                Pump.blockTie lab (L (rowIdx z)) (L (rowIdx ((walk G n).T.right z))) ≠ 0) →
              Pump.blockTie lab (L (rowIdx b0)) (L (rowIdx (walk G n).d)) ≠ 0 →
              (∀ c ∈ (walk G n).cst, ∑ x ∈ cols R (cv c.j),
                ∏ z ∈ Finset.univ.filter (fun z => (walk G n).isK z = true ∧
                  (walk G n).T.left.SameCycle z c.j),
                  kev K L x (edgeOf (walk G n).T rowIdx (walk G n).sg z) ≠ 0) →
              ∀ m ≤ (walk G n).steps,
                summand (lab := lab) L (base + m) = summand (lab := lab) L (H.hub' m) ∧
                kappaPow ρ (bitAdd (bits (lab := lab) L (base + m)) (bits (lab := lab) L (H.hub' m))) =
                  kappaPow ρ (bitAdd (bits (lab := lab) L base) (bits (lab := lab) L (H.hub' 0)))) := by
  refine ⟨fun G => walk_lemma G, fun H L cl hE hv =>
    SymPlGH.Paper.ThreadWalkHistory.History.summand_coupling H L cl hE hv,
    fun G n hE => SymPlGH.Paper.ThreadWalkHistory.walk_couplings G n hE⟩

end SymPlGH.Paper.PrintedFirstPFD2
