module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPads
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCompare

/-!
# Expressions acting on one interval of a word

See Lemma 17.26.

* **An expression acts on the interval `V` of a word `W V W'` with the matrix `P`** (`BlockAt`) when, at glued paths,
  its labelled list kernel is the indicator of equal outer paths and strand lists times `P` at the middle paths; `P`
  keeps the end labels (`EndsPres`).
* After such an expression, the composite reads the expression before at the glued paths with the middle path and
  strand list summed against `P` (`lkval_comp_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Sums

variable {K : Type} [CommRing K]

/-- A reordering of a sixfold sum. -/
theorem sum_reorder6 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (F : α → β → γ → δ → ε → ζ → K) :
    ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z = ∑ b, ∑ y, ∑ a, ∑ c, ∑ x, ∑ z, F a b c x y z := by
  calc ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z = ∑ b, ∑ a, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z :=
        Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c, ∑ y, ∑ x, ∑ z, F a b c x y z :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ y, ∑ c, ∑ x, ∑ z, F a b c x y z :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ a, ∑ c, ∑ x, ∑ z, F a b c x y z := Finset.sum_congr rfl fun b _ => Finset.sum_comm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A sum over tuples restricted to one list. -/
theorem sum_ofFn_eq_ind {m : ℕ} (v : List α) (hv : v.length = m) (c : K) :
    ∑ z : Fin m → α, (if List.ofFn z = v then c else 0) = c := by
  rw [sum_ofFnL_ite v m (fun _ => c), ite_eq_left_of_eq_true _ _ (eq_true hv)]

end Sums

section GlueLists

variable {α : Type}

/-- **Glued paths are equal exactly when their pieces are**, for first pieces of equal lengths. -/
theorem glueP_eq_iff {a b a' b' : List α} (hlen : a.length = a'.length) (hab : a.getLast? = b.head?)
    (ha'b' : a'.getLast? = b'.head?) (hb : b ≠ []) (hb' : b' ≠ []) :
    glueP a b = glueP a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h hlen
    refine ⟨h1, ?_⟩
    rw [← List.cons_head?_tail (show b.head?.get (Option.isSome_iff_ne_none.mpr (by
        rw [Ne, List.head?_eq_none_iff]; exact hb)) ∈ b.head? from Option.get_mem _),
      ← List.cons_head?_tail (show b'.head?.get (Option.isSome_iff_ne_none.mpr (by
        rw [Ne, List.head?_eq_none_iff]; exact hb')) ∈ b'.head? from Option.get_mem _), h2]
    congr 1
    simp only [← hab, ← ha'b', h1]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Gluing five paths is associative. -/
theorem glue5_assoc {qa q1 qg q2 qc : List α} (h1 : q1 ≠ []) (h2 : q2 ≠ []) :
    glueP (glueP qa (glueP (glueP q1 qg) q2)) qc = glueP (glueP (glueP qa q1) qg) (glueP q2 qc) := by
  simp only [glueP]
  rw [List.tail_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil h1 _), List.tail_append_of_ne_nil h1,
    List.tail_append_of_ne_nil h2]
  simp only [List.append_assoc]

end GlueLists

section Blocks

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)

/-- **A matrix on label and strand lists of the words `V'` and `V` keeps the end labels.** -/
def EndsPres (V V' : List (Fin n)) (P : List Λ → List (Fin d) → List Λ → List (Fin d) → K) : Prop :=
  ∀ qb sb pb xb, qb.length = V'.length + 1 → pb.length = V.length + 1 → P qb sb pb xb ≠ 0 →
    qb.head? = pb.head? ∧ qb.getLast? = pb.getLast?

/-- **An expression acts on the interval `V` of the word `W V W'` with the matrix `P`**: at glued paths its labelled
list kernel is the indicator of equal outer paths and strand lists times `P` at the middle paths. -/
def BlockAt {M M' : List (Fin n)} (X : PExpr A inp out M M') (W W' V V' : List (Fin n))
    (P : List Λ → List (Fin d) → List Λ → List (Fin d) → K) : Prop :=
  ∀ (qa qb qc pa pb pc : List Λ) (sa sb sc xa xb xc : List (Fin d)),
    qa.length = W.length + 1 → qb.length = V'.length + 1 → qc.length = W'.length + 1 → pa.length = W.length + 1 →
    pb.length = V.length + 1 → pc.length = W'.length + 1 →
    qa.getLast? = qb.head? → qb.getLast? = qc.head? → pa.getLast? = pb.head? → pb.getLast? = pc.head? →
    sa.length = strandLen s W → sb.length = strandLen s V' → sc.length = strandLen s W' → xa.length = strandLen s W →
    xb.length = strandLen s V → xc.length = strandLen s W' →
    PExpr.lkval s f X (glueP (glueP qa qb) qc) (sa ++ (sb ++ sc)) (glueP (glueP pa pb) pc) (xa ++ (xb ++ xc)) =
      if qa = pa ∧ sa = xa ∧ qc = pc ∧ sc = xc then P qb sb pb xb else 0

variable {s f}

/-- The labelled kernel of an expression preserves the end labels. -/
theorem endsPres_lkval {V V' : List (Fin n)} (g : PExpr A inp out V V') : EndsPres V V' (PExpr.lkval s f g) :=
  fun qb sb pb xb hqb hpb h => lkval_ends s f g qb sb pb xb hqb hpb h

/-- **An expression beside identities acts on the middle interval** with its labelled list kernel. -/
theorem blockAt_padE {W W' V V' : List (Fin n)} (g : PExpr A inp out V V') :
    BlockAt s f (padE W W' g) W W' V V' (PExpr.lkval s f g) :=
  fun qa qb qc pa pb pc sa sb sc xa xb xc hqa hqb _ hpa hpb _ hq₁ hq₂ hp₁ hp₂ hsa hsb _ hxa hxb _ =>
    lkval_padE s f g qa qb qc pa pb pc sa sb sc xa xb xc hqa hqb hpa hpb hq₁ hq₂ hp₁ hp₂ hsa hsb hxa hxb

/-- **After an expression acting on one interval**, the composite reads the expression before at glued paths, with the
middle path and strand list summed against the matrix. -/
theorem lkval_comp_block {u M M' W W' V V' : List (Fin n)} (hM : M.length = W.length + V.length + W'.length)
    (hsM : strandLen s M = strandLen s W + (strandLen s V + strandLen s W'))
    (e : PExpr A inp out u M) (X : PExpr A inp out M M') {P : List Λ → List (Fin d) → List Λ → List (Fin d) → K}
    (hX : BlockAt s f X W W' V V' P) (hP : EndsPres V V' P) (qa qb qc : List Λ) (sa sb sc : List (Fin d))
    (hqa : qa.length = W.length + 1) (hqb : qb.length = V'.length + 1) (hqc : qc.length = W'.length + 1)
    (hq₁ : qa.getLast? = qb.head?) (hq₂ : qb.getLast? = qc.head?) (hsa : sa.length = strandLen s W)
    (hsb : sb.length = strandLen s V') (hsc : sc.length = strandLen s W') (pl : List Λ) (xs : List (Fin d)) :
    PExpr.lkval s f (.comp e X) (glueP (glueP qa qb) qc) (sa ++ (sb ++ sc)) pl xs =
      ∑ pb : Fin (V.length + 1) → Λ, ∑ xb : Fin (strandLen s V) → Fin d,
        P qb sb (List.ofFn pb) (List.ofFn xb) *
          PExpr.lkval s f e (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (List.ofFn xb ++ sc)) pl xs := by
  have hlen : M.length + 1 = W.length + V.length + W'.length + 1 := by omega
  set G : List Λ := glueP (glueP qa qb) qc with hG
  set S : List (Fin d) := sa ++ (sb ++ sc) with hS
  set V0 : List Λ → List (Fin d) → K := fun Lb Zb =>
    P qb sb Lb Zb * PExpr.lkval s f e (glueP (glueP qa Lb) qc) (sa ++ (Zb ++ sc)) pl xs with hV0
  calc PExpr.lkval s f (.comp e X) G S pl xs
      = ∑ R : Fin (M.length + 1) → Λ, ∑ Z : Fin (strandLen s M) → Fin d,
          PExpr.lkval s f X G S (List.ofFn R) (List.ofFn Z) * PExpr.lkval s f e (List.ofFn R) (List.ofFn Z) pl xs :=
        lkval_comp_eq s f e X G S pl xs
    _ = ∑ ra : Fin (W.length + 1) → Λ, ∑ rb : Fin (V.length + 1) → Λ, ∑ rc : Fin (W'.length + 1) → Λ,
          if ra (Fin.last _) = rb 0 ∧ rb (Fin.last _) = rc 0 then
            ∑ za : Fin (strandLen s W) → Fin d, ∑ zb : Fin (strandLen s V) → Fin d,
              ∑ zc : Fin (strandLen s W') → Fin d,
                PExpr.lkval s f X G S (glueP (glueP (List.ofFn ra) (List.ofFn rb)) (List.ofFn rc))
                    (List.ofFn za ++ (List.ofFn zb ++ List.ofFn zc)) *
                  PExpr.lkval s f e (glueP (glueP (List.ofFn ra) (List.ofFn rb)) (List.ofFn rc))
                    (List.ofFn za ++ (List.ofFn zb ++ List.ofFn zc)) pl xs
          else 0 := by
        rw [sum_ofFnL_cast hlen (fun Lr => ∑ Z : Fin (strandLen s M) → Fin d,
            PExpr.lkval s f X G S Lr (List.ofFn Z) * PExpr.lkval s f e Lr (List.ofFn Z) pl xs),
          sum_glueP3 _ _ _ (fun Lr => ∑ Z : Fin (strandLen s M) → Fin d,
            PExpr.lkval s f X G S Lr (List.ofFn Z) * PExpr.lkval s f e Lr (List.ofFn Z) pl xs)]
        refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun rc _ => ?_
        rw [sum_ofFnL_cast hsM (fun Lz => PExpr.lkval s f X G S (glueP (glueP (List.ofFn ra) (List.ofFn rb))
            (List.ofFn rc)) Lz * PExpr.lkval s f e (glueP (glueP (List.ofFn ra) (List.ofFn rb)) (List.ofFn rc)) Lz
              pl xs),
          sum_ofFnL_split3 _ _ _ (fun Lz => PExpr.lkval s f X G S (glueP (glueP (List.ofFn ra) (List.ofFn rb))
            (List.ofFn rc)) Lz * PExpr.lkval s f e (glueP (glueP (List.ofFn ra) (List.ofFn rb)) (List.ofFn rc)) Lz
              pl xs)]
    _ = ∑ ra : Fin (W.length + 1) → Λ, ∑ rb : Fin (V.length + 1) → Λ, ∑ rc : Fin (W'.length + 1) → Λ,
          ∑ za : Fin (strandLen s W) → Fin d, ∑ zb : Fin (strandLen s V) → Fin d,
            ∑ zc : Fin (strandLen s W') → Fin d,
              if List.ofFn ra = qa ∧ List.ofFn rc = qc ∧ List.ofFn za = sa ∧ List.ofFn zc = sc then
                V0 (List.ofFn rb) (List.ofFn zb) else 0 := by
        refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun rc _ => ?_
        by_cases hj : ra (Fin.last _) = rb 0 ∧ rb (Fin.last _) = rc 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
          refine Finset.sum_congr rfl fun za _ => Finset.sum_congr rfl fun zb _ => Finset.sum_congr rfl fun zc _ => ?_
          rw [hG, hS, hX qa qb qc _ _ _ sa sb sc _ _ _ hqa hqb hqc List.length_ofFn List.length_ofFn List.length_ofFn
            hq₁ hq₂
            (by rw [getLast?_ofFn_succ, head?_ofFn_succ, hj.1]) (by rw [getLast?_ofFn_succ, head?_ofFn_succ, hj.2])
            hsa hsb hsc List.length_ofFn List.length_ofFn List.length_ofFn]
          by_cases hc : qa = List.ofFn ra ∧ sa = List.ofFn za ∧ qc = List.ofFn rc ∧ sc = List.ofFn zc
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true
              (show List.ofFn ra = qa ∧ List.ofFn rc = qc ∧ List.ofFn za = sa ∧ List.ofFn zc = sc from
                ⟨hc.1.symm, hc.2.2.1.symm, hc.2.1.symm, hc.2.2.2.symm⟩)), hV0, ← hc.1, ← hc.2.1, ← hc.2.2.1, ← hc.2.2.2]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false
              (show ¬ (List.ofFn ra = qa ∧ List.ofFn rc = qc ∧ List.ofFn za = sa ∧ List.ofFn zc = sc) from
                fun h => hc ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩)), zero_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
          symm
          refine Finset.sum_eq_zero fun za _ => Finset.sum_eq_zero fun zb _ => Finset.sum_eq_zero fun zc _ => ?_
          by_cases hc : List.ofFn ra = qa ∧ List.ofFn rc = qc ∧ List.ofFn za = sa ∧ List.ofFn zc = sc
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
            simp only [hV0]
            by_cases hP0 : P qb sb (List.ofFn rb) (List.ofFn zb) = 0
            · rw [hP0, zero_mul]
            · exfalso
              obtain ⟨e1, e2⟩ := hP qb sb _ _ hqb List.length_ofFn hP0
              apply hj
              rw [← hc.1, getLast?_ofFn_succ] at hq₁
              rw [← hc.2.1, head?_ofFn_succ] at hq₂
              rw [head?_ofFn_succ] at e1
              rw [getLast?_ofFn_succ] at e2
              constructor
              · have := hq₁.trans e1
                exact Option.some.inj this
              · have := (e2.symm.trans hq₂)
                exact Option.some.inj this
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    _ = ∑ rb : Fin (V.length + 1) → Λ, ∑ zb : Fin (strandLen s V) → Fin d,
          ∑ ra : Fin (W.length + 1) → Λ, ∑ rc : Fin (W'.length + 1) → Λ, ∑ za : Fin (strandLen s W) → Fin d,
            ∑ zc : Fin (strandLen s W') → Fin d,
              if List.ofFn ra = qa ∧ List.ofFn rc = qc ∧ List.ofFn za = sa ∧ List.ofFn zc = sc then
                V0 (List.ofFn rb) (List.ofFn zb) else 0 :=
        sum_reorder6 (fun ra rb rc za zb zc => if List.ofFn ra = qa ∧ List.ofFn rc = qc ∧ List.ofFn za = sa ∧
          List.ofFn zc = sc then V0 (List.ofFn rb) (List.ofFn zb) else 0)
    _ = _ := by
        refine Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun zb _ => ?_
        simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
        rw [sum_ofFn_eq_ind qa hqa, sum_ofFn_eq_ind qc hqc, sum_ofFn_eq_ind sa hsa, sum_ofFn_eq_ind sc hsc]

variable (s) in
/-- The composite of two matrices on label and strand lists, summed over the middle paths and strand lists. -/
def compM (V' : List (Fin n)) (P₂ P₁ : List Λ → List (Fin d) → List Λ → List (Fin d) → K) :
    List Λ → List (Fin d) → List Λ → List (Fin d) → K :=
  fun qb sb pb xb => ∑ rb : Fin (V'.length + 1) → Λ, ∑ zb : Fin (strandLen s V') → Fin d,
    P₂ qb sb (List.ofFn rb) (List.ofFn zb) * P₁ (List.ofFn rb) (List.ofFn zb) pb xb

/-- **An expression beside identities, the left identity tensored first, acts on the middle interval** with its
labelled list kernel. -/
theorem blockAt_padE_left {M M' W W' V V' : List (Fin n)} (hu : (W ++ V) ++ W' = M) (hv : (W ++ V') ++ W' = M')
    (g : PExpr A inp out V V') :
    BlockAt s f (castP hu hv (.tensor (.tensor (.id W) g) (.id W'))) W W' V V' (PExpr.lkval s f g) := by
  intro qa qb qc pa pb pc sa sb sc xa xb xc hqa hqb hqc hpa hpb hpc hq₁ hq₂ hp₁ hp₂ hsa hsb hsc hxa hxb hxc
  rw [lkval_castP, lkval_tensor_assoc]
  exact blockAt_padE g qa qb qc pa pb pc sa sb sc xa xb xc hqa hqb hqc hpa hpb hpc hq₁ hq₂ hp₁ hp₂ hsa hsb hsc hxa
    hxb hxc

/-- **An expression acting on an interval inside a larger interval acts on the larger interval** with the matrix of
the expression beside the identities of the rest of the larger interval. -/
theorem blockAt_inner {M M' W W' W₁ W₂ V V' : List (Fin n)} {X : PExpr A inp out M M'} (g : PExpr A inp out V V')
    (hX : BlockAt s f X (W ++ W₁) (W₂ ++ W') V V' (PExpr.lkval s f g)) :
    BlockAt s f X W W' (W₁ ++ (V ++ W₂)) (W₁ ++ (V' ++ W₂)) (PExpr.lkval s f (padE W₁ W₂ g)) := by
  intro qa qb qc pa pb pc sa sb sc xa xb xc hqa hqb hqc hpa hpb hpc hq₁ hq₂ hp₁ hp₂ hsa hsb hsc hxa hxb hxc
  simp only [List.length_append] at hqb hpb
  rw [strandLen_append, strandLen_append] at hsb hxb
  have hlq : qb.length = W₁.length + V'.length + W₂.length + 1 := by omega
  have hlp : pb.length = W₁.length + V.length + W₂.length + 1 := by omega
  obtain ⟨q₁, qg, q₂, rfl, lq₁, lqg, lq₂, jq₁, jq₂⟩ : ∃ q₁ qg q₂ : List Λ, qb = glueP (glueP q₁ qg) q₂ ∧
      q₁.length = W₁.length + 1 ∧ qg.length = V'.length + 1 ∧ q₂.length = W₂.length + 1 ∧
      q₁.getLast? = qg.head? ∧ qg.getLast? = q₂.head? :=
    ⟨_, _, _, (glue3_split qb _ _).symm, by rw [List.length_take]; omega,
      by rw [List.length_take, List.length_drop]; omega, by rw [List.length_drop]; omega,
      glue3_split_junction₁ qb _ _ _ hlq, glue3_split_junction₂ qb _ _ _ hlq⟩
  obtain ⟨p₁, pg, p₂, rfl, lp₁, lpg, lp₂, jp₁, jp₂⟩ : ∃ p₁ pg p₂ : List Λ, pb = glueP (glueP p₁ pg) p₂ ∧
      p₁.length = W₁.length + 1 ∧ pg.length = V.length + 1 ∧ p₂.length = W₂.length + 1 ∧
      p₁.getLast? = pg.head? ∧ pg.getLast? = p₂.head? :=
    ⟨_, _, _, (glue3_split pb _ _).symm, by rw [List.length_take]; omega,
      by rw [List.length_take, List.length_drop]; omega, by rw [List.length_drop]; omega,
      glue3_split_junction₁ pb _ _ _ hlp, glue3_split_junction₂ pb _ _ _ hlp⟩
  obtain ⟨s₁, sg, s₂, rfl, ls₁, lsg, ls₂⟩ : ∃ s₁ sg s₂ : List (Fin d), sb = s₁ ++ (sg ++ s₂) ∧
      s₁.length = strandLen s W₁ ∧ sg.length = strandLen s V' ∧ s₂.length = strandLen s W₂ :=
    ⟨_, _, _, split3_strands sb (strandLen s W₁) (strandLen s V'), by rw [List.length_take]; omega,
      by rw [List.length_take, List.length_drop]; omega, by rw [List.length_drop]; omega⟩
  obtain ⟨x₁, xg, x₂, rfl, lx₁, lxg, lx₂⟩ : ∃ x₁ xg x₂ : List (Fin d), xb = x₁ ++ (xg ++ x₂) ∧
      x₁.length = strandLen s W₁ ∧ xg.length = strandLen s V ∧ x₂.length = strandLen s W₂ :=
    ⟨_, _, _, split3_strands xb (strandLen s W₁) (strandLen s V), by rw [List.length_take]; omega,
      by rw [List.length_take, List.length_drop]; omega, by rw [List.length_drop]; omega⟩
  have nq₁ : q₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have nq₂ : q₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have np₁ : p₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have np₂ : p₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have nqc : qc ≠ [] := List.ne_nil_of_length_pos (by omega)
  have npc : pc ≠ [] := List.ne_nil_of_length_pos (by omega)
  have nq₁g : glueP q₁ qg ≠ [] := by
    rw [glueP]
    exact List.append_ne_nil_of_left_ne_nil nq₁ _
  have np₁g : glueP p₁ pg ≠ [] := by
    rw [glueP]
    exact List.append_ne_nil_of_left_ne_nil np₁ _
  have hq₁' : qa.getLast? = q₁.head? := by rw [hq₁, head?_glueP _ nq₁g, head?_glueP _ nq₁]
  have hq₂' : q₂.getLast? = qc.head? := by
    rw [← hq₂, getLast?_glueP (by rw [getLast?_glueP jq₁]; exact jq₂)]
  have hp₁' : pa.getLast? = p₁.head? := by rw [hp₁, head?_glueP _ np₁g, head?_glueP _ np₁]
  have hp₂' : p₂.getLast? = pc.head? := by
    rw [← hp₂, getLast?_glueP (by rw [getLast?_glueP jp₁]; exact jp₂)]
  rw [glue5_assoc nq₁ nq₂, glue5_assoc np₁ np₂,
    show sa ++ ((s₁ ++ (sg ++ s₂)) ++ sc) = (sa ++ s₁) ++ (sg ++ (s₂ ++ sc)) by simp only [List.append_assoc],
    show xa ++ ((x₁ ++ (xg ++ x₂)) ++ xc) = (xa ++ x₁) ++ (xg ++ (x₂ ++ xc)) by simp only [List.append_assoc],
    hX (glueP qa q₁) qg (glueP q₂ qc) (glueP pa p₁) pg (glueP p₂ pc) (sa ++ s₁) sg (s₂ ++ sc) (xa ++ x₁) xg (x₂ ++ xc)
      (by rw [length_glueP _ _ lq₁, hqa, List.length_append]; omega) lqg
      (by rw [length_glueP _ _ hqc, lq₂, List.length_append]; omega)
      (by rw [length_glueP _ _ lp₁, hpa, List.length_append]; omega) lpg
      (by rw [length_glueP _ _ hpc, lp₂, List.length_append]; omega)
      (by rw [getLast?_glueP hq₁', jq₁]) (by rw [head?_glueP _ nq₂, jq₂])
      (by rw [getLast?_glueP hp₁', jp₁]) (by rw [head?_glueP _ np₂, jp₂])
      (by rw [List.length_append, hsa, ls₁, strandLen_append]) lsg
      (by rw [List.length_append, hsc, ls₂, strandLen_append])
      (by rw [List.length_append, hxa, lx₁, strandLen_append]) lxg
      (by rw [List.length_append, hxc, lx₂, strandLen_append]),
    lkval_padE s f g q₁ qg q₂ p₁ pg p₂ s₁ sg s₂ x₁ xg x₂ lq₁ lqg lp₁ lpg jq₁ jq₂ jp₁ jp₂ ls₁ lsg lx₁ lxg]
  have c₁ : glueP qa q₁ = glueP pa p₁ ↔ qa = pa ∧ q₁ = p₁ :=
    glueP_eq_iff (by rw [hqa, hpa]) hq₁' hp₁' nq₁ np₁
  have c₂ : glueP q₂ qc = glueP p₂ pc ↔ q₂ = p₂ ∧ qc = pc :=
    glueP_eq_iff (by rw [lq₂, lp₂]) hq₂' hp₂' nqc npc
  have c₃ : sa ++ s₁ = xa ++ x₁ ↔ sa = xa ∧ s₁ = x₁ :=
    ⟨fun h => List.append_inj h (by rw [hsa, hxa]), fun h => by rw [h.1, h.2]⟩
  have c₄ : s₂ ++ sc = x₂ ++ xc ↔ s₂ = x₂ ∧ sc = xc :=
    ⟨fun h => List.append_inj h (by rw [ls₂, lx₂]), fun h => by rw [h.1, h.2]⟩
  by_cases hall : (qa = pa ∧ sa = xa ∧ qc = pc ∧ sc = xc) ∧ (q₁ = p₁ ∧ s₁ = x₁ ∧ q₂ = p₂ ∧ s₂ = x₂)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨c₁.mpr ⟨hall.1.1, hall.2.1⟩, c₃.mpr ⟨hall.1.2.1, hall.2.2.1⟩,
      c₂.mpr ⟨hall.2.2.2.1, hall.1.2.2.1⟩, c₄.mpr ⟨hall.2.2.2.2, hall.1.2.2.2⟩⟩),
      ite_eq_left_of_eq_true _ _ (eq_true hall.1), ite_eq_left_of_eq_true _ _ (eq_true hall.2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hall ⟨⟨(c₁.mp h.1).1, (c₃.mp h.2.1).1, (c₂.mp h.2.2.1).2,
      (c₄.mp h.2.2.2).2⟩, ⟨(c₁.mp h.1).2, (c₃.mp h.2.1).2, (c₂.mp h.2.2.1).1, (c₄.mp h.2.2.2).1⟩⟩))]
    by_cases h1 : qa = pa ∧ sa = xa ∧ qc = pc ∧ sc = xc
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false fun h2 => hall ⟨h1, h2⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

end Blocks

end SymPlGH.Evaluation.Ordinary.TypedRecord
