module

public import SymPlGH.Even.Direct.TransportSplit
public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Evaluation.Odd.Record.TransportRead

/-!
# The transport of a current through a word read relative to the current

Section 14 (the transport `β_{X,M}` of a current through a whole word, letter by letter), Lemma 14.37
(the transport read at its new current) and Lemma 13.25 (at the typed datum every letter of a word is
typed at its own left lift; a current passing a letter carries the lift on the right of the letter).

The letters of a word passed by a current are read by a letter map depending on the current on their right
(`lo : ℕ → Letter → Fin n`): the letter `x` with the current `M` on its right is `lo M x`. The word of `X` before the
current `M` reads every letter relative to the running current on its right (`foldWord`; `foldWord_append` at a
concatenation). The letter transports `[lo M x, cl M] → [cl (tr x M), lo M x]` (`transportLeafS`) fold to the
transport of the current through the word (`transportFoldS`), which represents the entries `transportEntry` of the
transport (`mapRep_transportFoldS`), splits at a concatenation (`transportSplitS`) with the value of the fold
(`value_transportFoldS_append`), and is read at its new current (`transportReadS`, `value_transportReadS`).

At a letter map ignoring the current the word is the word of the letters and these are the transport fold and the
transport read across that equality of words (`foldWord_const`, `heq_transportFoldS_const`,
`heq_transportReadS_const`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-! ## The word before a current -/

section Words

variable {n : ℕ} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ)

/-- **The word before a current** (Lemma 14.24): every letter read relative to the running current on its
right. -/
def foldWord : Word → ℕ → List (Fin n)
  | [], _ => []
  | x :: X, M => lo (trW tr X M) x :: foldWord X M

/-- Folding the empty word gives the empty word. -/
@[simp] theorem foldWord_nil (M : ℕ) : foldWord lo tr [] M = [] := rfl

/-- Folding a word headed by `x` reads `x` at the transported current of the rest. -/
theorem foldWord_cons (x : Letter) (X : Word) (M : ℕ) :
    foldWord lo tr (x :: X) M = lo (trW tr X M) x :: foldWord lo tr X M := rfl

/-- Folding a word keeps its length. -/
theorem length_foldWord : ∀ (X : Word) (M : ℕ), (foldWord lo tr X M).length = X.length
  | [], _ => rfl
  | _ :: X, M => by simp [foldWord, length_foldWord X M]

/-- **The word of a concatenation before a current** is the word of the first part before the running current
after the second part, then the word of the second part. -/
theorem foldWord_append : ∀ (X₁ X₂ : Word) (M : ℕ),
    foldWord lo tr (X₁ ++ X₂) M = foldWord lo tr X₁ (trW tr X₂ M) ++ foldWord lo tr X₂ M
  | [], _, _ => rfl
  | x :: X₁, X₂, M => by
      rw [List.cons_append, foldWord_cons, foldWord_cons, foldWord_append X₁ X₂ M, trW_append, List.cons_append]

/-- **At a letter map ignoring the current** the word before a current is the word of the letters. -/
theorem foldWord_const (lo₀ : Letter → Fin n) : ∀ (X : Word) (M : ℕ), foldWord (fun _ => lo₀) tr X M = X.map lo₀
  | [], _ => rfl
  | x :: X, M => by rw [foldWord_cons, foldWord_const lo₀ X M, List.map_cons]

end Words

/-! ## The transport through a word read relative to the current -/

section Fold

variable {n : ℕ} {S : CouponSignature n} (lo : ℕ → Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons) (tin : ∀ x M, S.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo M x])

/-- The coupon of the transport of the current `M` through one letter, on `[lo M x, M] → [N, lo M x]`. -/
def transportLeafS (x : Letter) (M : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr S [lo M x, cl M] [cl (tr x M), lo M x] :=
  tout x M ▸ tin x M ▸ SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)

/-- **The transport of a current through a word read relative to the current** (Section 14): the fold of the letter
transports, the current passing the last letter first. -/
def transportFoldS : (X : Word) → (M : ℕ) →
    SymPlGH.Evaluation.Odd.Record.Expr S (foldWord lo tr X M ++ [cl M]) (cl (trW tr X M) :: foldWord lo tr X M)
  | [], M => SymPlGH.Evaluation.Odd.Record.Expr.id [cl M]
  | x :: X, M => SymPlGH.Evaluation.Odd.Record.Expr.comp
      (u := [lo (trW tr X M) x] ++ (foldWord lo tr X M ++ [cl M]))
      (v := [lo (trW tr X M) x] ++ (cl (trW tr X M) :: foldWord lo tr X M))
      (w := [cl (tr x (trW tr X M)), lo (trW tr X M) x] ++ foldWord lo tr X M)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (trW tr X M) x]) (v := [lo (trW tr X M) x])
        (u' := foldWord lo tr X M ++ [cl M]) (v' := cl (trW tr X M) :: foldWord lo tr X M)
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (trW tr X M) x]) (transportFoldS X M))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (trW tr X M) x, cl (trW tr X M)])
        (v := [cl (tr x (trW tr X M)), lo (trW tr X M) x]) (u' := foldWord lo tr X M) (v' := foldWord lo tr X M)
        (transportLeafS lo cl tr tp tin tout x (trW tr X M))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr X M)))

/-- **The transport read at its new current** (Lemmas 14.24 and 14.37): the transport of the current through
the word, then the bounded read of the running current beside the identity of the word. -/
def transportReadS (X : Word) (M : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr S (foldWord lo tr X M ++ [cl M]) (cl (trW tr X M) :: foldWord lo tr X M) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := foldWord lo tr X M ++ [cl M])
    (v := cl (trW tr X M) :: foldWord lo tr X M) (w := [cl (trW tr X M)] ++ foldWord lo tr X M)
    (transportFoldS lo cl tr tp tin tout X M)
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [cl (trW tr X M)]) (v := [cl (trW tr X M)])
      (u' := foldWord lo tr X M) (v' := foldWord lo tr X M) (boundedRead (cl (trW tr X M)))
      (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr X M)))

/-- Appending the closing letter and then the second folded word to the first folded word is
    placing the closing letter in front of the second folded word. -/
theorem transportSplitS_mid (X₁ X₂ : Word) (M : ℕ) :
    (foldWord lo tr X₁ (trW tr X₂ M) ++ [cl (trW tr X₂ M)]) ++ foldWord lo tr X₂ M =
      foldWord lo tr X₁ (trW tr X₂ M) ++ (cl (trW tr X₂ M) :: foldWord lo tr X₂ M) := by
  simp

/-- The source of a split transport is the source of the transport of the concatenation. -/
theorem transportSplitS_source (X₁ X₂ : Word) (M : ℕ) :
    foldWord lo tr X₁ (trW tr X₂ M) ++ (foldWord lo tr X₂ M ++ [cl M]) = foldWord lo tr (X₁ ++ X₂) M ++ [cl M] := by
  rw [foldWord_append, List.append_assoc]

/-- The target of a split transport is the target of the transport of the concatenation. -/
theorem transportSplitS_target (X₁ X₂ : Word) (M : ℕ) :
    (cl (trW tr X₁ (trW tr X₂ M)) :: foldWord lo tr X₁ (trW tr X₂ M)) ++ foldWord lo tr X₂ M =
      cl (trW tr (X₁ ++ X₂) M) :: foldWord lo tr (X₁ ++ X₂) M := by
  rw [trW_append, foldWord_append, List.cons_append]

/-- The composite of the split transport, before retyping: the current through `X₂`, then through `X₁`. -/
def transportSplitCoreS (X₁ X₂ : Word) (M : ℕ) :
    OExpr S (foldWord lo tr X₁ (trW tr X₂ M) ++ (foldWord lo tr X₂ M ++ [cl M]))
      ((cl (trW tr X₁ (trW tr X₂ M)) :: foldWord lo tr X₁ (trW tr X₂ M)) ++ foldWord lo tr X₂ M) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr X₁ (trW tr X₂ M)))
      (transportFoldS lo cl tr tp tin tout X₂ M))
    (castSource (transportSplitS_mid lo cl tr X₁ X₂ M)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (transportFoldS lo cl tr tp tin tout X₁ (trW tr X₂ M))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr X₂ M))))

/-- **The transport through a concatenation, split at the concatenation** (Section 14). -/
def transportSplitS (X₁ X₂ : Word) (M : ℕ) :
    OExpr S (foldWord lo tr (X₁ ++ X₂) M ++ [cl M]) (cl (trW tr (X₁ ++ X₂) M) :: foldWord lo tr (X₁ ++ X₂) M) :=
  castTarget (transportSplitS_target lo cl tr X₁ X₂ M)
    (castSource (transportSplitS_source lo cl tr X₁ X₂ M) (transportSplitCoreS lo cl tr tp tin tout X₁ X₂ M))

section Values

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

variable {lo cl tr tp tin tout}

/-- **The transport represents its entries** (Section 14): if every letter transport represents `leafE`, the transport
through `X` represents `transportEntry`. -/
theorem mapRep_transportFoldS (leafE : Letter → ℕ → List ℕ → List ℕ → K)
    (leaf : ∀ x M, MapRep dim mat (transportLeafS lo cl tr tp tin tout x M) (leafE x M)) :
    ∀ (X : Word) (M : ℕ), MapRep dim mat (transportFoldS lo cl tr tp tin tout X M)
      (transportEntry cl tr dim leafE X M)
  | [], M => mapRep_id (S := S) (dim := dim) (mat := mat) [cl M]
  | x :: X, M => by
      have h₁ := mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo (trW tr X M) x])
        (mapRep_transportFoldS leafE leaf X M)
      have h₂ := mapRep_tensor (leaf x (trW tr X M))
        (mapRep_id (S := S) (dim := dim) (mat := mat) (foldWord lo tr X M))
      have step := mapRep_comp h₁ h₂
      refine step.congr fun yo yi => ?_
      rcases yo with ⟨nn, a', yo⟩
      rcases yi with ⟨a, yi⟩
      have e₁ : idxList dim ([cl (tr x (trW tr X M)), lo (trW tr X M) x] ++ foldWord lo tr X M) (nn, a', yo) =
          nn.val :: a'.val :: idxList dim (foldWord lo tr X M) yo := rfl
      have e₂ : idxList dim ([lo (trW tr X M) x] ++ (foldWord lo tr X M ++ [cl M])) (a, yi) =
          a.val :: idxList dim (foldWord lo tr X M ++ [cl M]) yi := rfl
      have e₃ : [lo (trW tr X M) x] ++ cl (trW tr X M) :: foldWord lo tr X M =
          lo (trW tr X M) x :: cl (trW tr X M) :: foldWord lo tr X M := rfl
      simp only [List.length_cons, List.length_nil, transportEntry, e₁, e₂, e₃, lsum_cons]
      simp only [zero_add, Nat.reduceAdd, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons.injEq, and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      simp only [Fin.val_inj]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, lsum_ite]
      · intro b _ hb
        simp only [hb, ↓reduceIte]
        unfold lsum
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h

end Values

end Fold

/-! ## At a letter map ignoring the current -/

section Const

variable {n : ℕ} {S : CouponSignature n} (lo₀ : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons) (tin : ∀ x M, S.input (tp x M) = [lo₀ x, cl M])
  (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo₀ x])

/-- Identities on equal words are heterogeneously equal. -/
theorem heq_id_of_eq {w w' : List (Fin n)} (h : w = w') :
    HEq (SymPlGH.Evaluation.Odd.Record.Expr.id (S := S) w) (SymPlGH.Evaluation.Odd.Record.Expr.id (S := S) w') := by
  subst h
  rfl

/-- **At a letter map ignoring the current the transport is the transport fold** (across the equality of their
words, `foldWord_const`). -/
theorem heq_transportFoldS_const : ∀ (X : Word) (M : ℕ),
    HEq (transportFoldS (fun _ => lo₀) cl tr tp tin tout X M) (transportFold lo₀ cl tr tp tin tout X M)
  | [], _ => HEq.rfl
  | x :: X, M => by
      have hw := foldWord_const tr lo₀ X M
      refine heq_comp_of_heq ?_ ?_ ?_ ?_ ?_
      · simp only [hw]
      · simp only [hw]
      · simp only [hw]
      · refine heq_tensor_of_heq rfl rfl ?_ ?_ HEq.rfl (heq_transportFoldS_const X M)
        · simp only [hw]
        · simp only [hw]
      · exact heq_tensor_of_heq rfl rfl hw hw HEq.rfl (heq_id_of_eq hw)

/-- **At a letter map ignoring the current the transport read is the transport read of the fold** (across the
equality of their words). -/
theorem heq_transportReadS_const (X : Word) (M : ℕ) :
    HEq (transportReadS (fun _ => lo₀) cl tr tp tin tout X M) (transportRead lo₀ cl tr tp tin tout X M) := by
  have hw := foldWord_const tr lo₀ X M
  refine heq_comp_of_heq ?_ ?_ ?_ ?_ ?_
  · simp only [hw]
  · simp only [hw]
  · simp only [hw]
  · exact heq_transportFoldS_const lo₀ cl tr tp tin tout X M
  · exact heq_tensor_of_heq rfl rfl hw hw HEq.rfl (heq_id_of_eq hw)

end Const

end SymPlGH.Record.Direct
