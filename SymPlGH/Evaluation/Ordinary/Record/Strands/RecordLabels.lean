module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# The propagation lemma for blocks read at the labels of the faces

See Lemma 17.27: for a complete assignment one exterior fibre label is fixed and labels are propagated through the
planar dual graph on a tree, checking all remaining edges, since the relative product is zero on mismatched ends; for
each of the constantly many exterior choices the region labels are propagated, rejecting inconsistent
contributions. The remaining arrays are the local arrays; once the region labels are
fixed the remaining indices are contracted as an ordinary tensor, and the tables may depend on the specified labels
and tags (Lemma 17.27).

The labelled tables of a set of atoms (`LabelledTables`) give every atom a law (the propagated labels of its output
word from those of its input word, or a rejection) and a block at every pair of label paths, vanishing off the law;
the blocks may depend on the labels. An atom carries a **local matrix** (`Mloc`): the matrix it uses at the labels it
is met at. The local matrices are **coherent along the propagation** from an input path (`LocalOK`) when every atom
met by the propagation has as local matrix its block at its propagated paths, or zero where the law rejects its
propagated input path. Then the labelled evaluation of an expression is the value of the expression with every atom
at its local matrix, at the propagated output path, and zero elsewhere (`lval_local`); for a closed expression its
value with the local matrices is the labelled evaluation at the exterior label (`value_eq_lvalB_local`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K] (T : LabelledTables A inp out dim K Λ)
  (Mloc : ∀ k, Matrix (WordIdx dim (out k)) (WordIdx dim (inp k)) K)

/-- **The local matrices are coherent along the propagation** from an input path: every atom met by the propagation
has as local matrix its block at its propagated paths, or zero where the law rejects its propagated input path. -/
def LocalOK : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Path Λ u → Prop
  | _, _, .atom k, p => match T.law k p with
    | some q => Mloc k = T.blk k p q
    | none => Mloc k = 0
  | _, _, .id _, _ => True
  | _, _, .comp f g, p => LocalOK f p ∧ ∀ r, prop T f p = some r → LocalOK g r
  | _, _, .tensor (u := u) (u' := u') f g, p => LocalOK f (pathL u u' p) ∧ LocalOK g (pathR u u' p)

/-- **The propagation lemma for blocks read at the labels of the faces** (for Lemma 17.26): with
local matrices coherent along the propagation from `p`, the expression vanishes with its local matrices where the
labels are rejected, the labelled evaluation vanishes there, and at the propagated output path it is the value of the
expression with the local matrices. -/
theorem lval_local : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (p : Path Λ u), LocalOK T Mloc e p →
    (prop T e p = none → PExpr.value dim Mloc e = 0 ∧ ∀ (q' : Path Λ v) (j : WordIdx dim v) (i : WordIdx dim u),
      lval T e (q', j) (p, i) = 0) ∧
    ∀ q, prop T e p = some q → ∀ (q' : Path Λ v) (j : WordIdx dim v) (i : WordIdx dim u),
      lval T e (q', j) (p, i) = if q' = q then PExpr.value dim Mloc e j i else 0
  | _, _, .atom k, p, h => by
    refine ⟨fun hn => ⟨?_, fun q' j i => ?_⟩, fun q hq q' j i => ?_⟩
    · simp only [prop] at hn
      simp only [LocalOK, hn] at h
      exact h
    · simp only [prop] at hn
      simp only [lval]
      rw [T.blk_zero k p q' (fun h' => by rw [hn] at h'; exact absurd h' (by simp))]
      simp
    · simp only [prop] at hq
      simp only [LocalOK, hq] at h
      simp only [lval, PExpr.value]
      by_cases hqq : q' = q
      · subst hqq
        simp only [T.law_left k p q' hq, T.law_right k p q' hq, and_self, ↓reduceIte, h]
      · simp only [hqq, ↓reduceIte, T.blk_zero k p q' (fun h' => hqq (Option.some.inj (hq.symm.trans h')).symm)]
        simp
  | _, _, .id _, p, _ => by
    refine ⟨fun hn => by simp [prop] at hn, fun q hq q' j i => ?_⟩
    simp only [prop, Option.some.injEq] at hq
    subst hq
    simp only [lval, PExpr.value, Matrix.one_apply, Prod.mk.injEq]
    by_cases hq' : q' = p <;> simp [hq']
  | _, _, .comp (v := w) f g, p, h => by
    obtain ⟨hf, hg⟩ := h
    obtain ⟨hf₁, hf₂⟩ := lval_local f p hf
    refine ⟨fun hn => ?_, fun q hq q' j i => ?_⟩
    · cases hfp : prop T f p with
      | none =>
        obtain ⟨hv, hl⟩ := hf₁ hfp
        refine ⟨?_, fun q' j i => ?_⟩
        · show PExpr.value dim Mloc g * PExpr.value dim Mloc f = 0
          rw [hv, Matrix.mul_zero]
        · simp only [lval, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun x _ => by rw [hl, mul_zero]
      | some r =>
        have hgr : prop T g r = none := by simpa [prop, hfp] using hn
        obtain ⟨hv, hl⟩ := (lval_local g r (hg r hfp)).1 hgr
        refine ⟨?_, fun q' j i => ?_⟩
        · show PExpr.value dim Mloc g * PExpr.value dim Mloc f = 0
          rw [hv, Matrix.zero_mul]
        · simp only [lval, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun ⟨r', t⟩ _ => ?_
          rw [hf₂ r hfp r' t i]
          by_cases hr : r' = r
          · subst hr; rw [hl, zero_mul]
          · simp [hr]
    · simp only [prop, Option.bind_eq_some_iff] at hq
      obtain ⟨r, hr, hq⟩ := hq
      have hg₂ := (lval_local g r (hg r hr)).2 q hq
      simp only [lval, PExpr.value, Matrix.mul_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp only [hf₂ r hr, hg₂, ↓reduceIte]
        split_ifs <;> simp
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hf₂ r hr]; simp [hr']
      · intro hm; exact absurd (Finset.mem_univ r) hm
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, p, h => by
    obtain ⟨hf, hg⟩ := h
    obtain ⟨hf₁, hf₂⟩ := lval_local f _ hf
    obtain ⟨hg₁, hg₂⟩ := lval_local g _ hg
    refine ⟨fun hn => ?_, fun q hq q' j i => ?_⟩
    · cases h₁ : prop T f (pathL u u' p) with
      | none =>
        obtain ⟨hv, hl⟩ := hf₁ h₁
        refine ⟨?_, fun q' j i => ?_⟩
        · ext y x
          simp [PExpr.value, Matrix.submatrix_apply, hv]
        · simp only [lval]
          rw [hl, zero_mul]
      | some q₁ =>
        cases h₂ : prop T g (pathR u u' p) with
        | none =>
          obtain ⟨hv, hl⟩ := hg₁ h₂
          refine ⟨?_, fun q' j i => ?_⟩
          · ext y x
            simp [PExpr.value, Matrix.submatrix_apply, hv]
          · simp only [lval]
            rw [hl, mul_zero]
        | some q₂ => simp [prop, h₁, h₂] at hn
    · simp only [prop] at hq
      split at hq
      · rename_i q₁ q₂ h₁ h₂
        simp only [Option.some.injEq] at hq
        subst hq
        have hm : q₁ (Fin.last _) = q₂ 0 := by
          rw [(prop_ends T f _ _ h₁).2, (prop_ends T g _ _ h₂).1, pathL_last]
        simp only [lval, PExpr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
        rw [hf₂ _ h₁, hg₂ _ h₂]
        by_cases hq : q' = join v v' q₁ q₂
        · subst hq
          rw [pathL_join, pathR_join v v' q₁ q₂ hm]
          simp
        · have hne : ¬ (pathL v v' q' = q₁ ∧ pathR v v' q' = q₂) := by
            rintro ⟨a, b⟩
            apply hq
            exact path_ext_append v v' (by rw [a, pathL_join]) (by rw [b, pathR_join v v' q₁ q₂ hm])
          simp only [hq, ↓reduceIte]
          by_cases ha : pathL v v' q' = q₁
          · have hb : ¬ pathR v v' q' = q₂ := fun hb => hne ⟨ha, hb⟩
            simp [hb]
          · simp [ha]
      · exact absurd hq (by simp)

/-- **The value of a closed expression with local matrices coherent along the propagation from the exterior label
is its labelled evaluation at that label** (Lemma 17.27). -/
theorem value_eq_lvalB_local (e : PExpr A inp out [] []) (x : Λ) (h : LocalOK T Mloc e (atLabel x)) :
    PExpr.value dim Mloc e () () = lvalB T.blk e (atLabel x, ()) (atLabel x, ()) := by
  rw [← lval_eq_lvalB]
  obtain ⟨h₁, h₂⟩ := lval_local T Mloc e (atLabel x) h
  cases hp : prop T e (atLabel x) with
  | none =>
    obtain ⟨hv, hl⟩ := h₁ hp
    rw [hv, hl]
    rfl
  | some q =>
    have e0 : q = atLabel x := by
      funext i
      have : i = 0 := Fin.ext (by
        have h' := i.isLt
        simp only [List.length_nil, zero_add, Nat.lt_one_iff] at h'
        simp)
      subst this
      exact (prop_ends T e _ _ hp).1
    subst e0
    rw [h₂ _ hp]
    simp

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
