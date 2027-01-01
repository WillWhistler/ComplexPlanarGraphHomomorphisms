module

public import SymPlGH.Even.Direct.Table.TableWordFolds
public import SymPlGH.Even.Direct.Compile.CompileCalculus
public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Evaluation.Odd.Record.TransportRead

/-!
# The transport entries of the list-`1` table

Section 14 (the transport through a word is the sequential passage of its letters,
`beta_(X (x) Y, M) = (beta_(X,N) (x) I_Y)(I_X (x) beta_(Y,M))`), Lemma 14.34 (the transports carry the list `1`) and
Lemma 14.37 (the two current ends of a transport are bounded ends, the projection at the new current a bounded
operation after the strip).

The entry of the list-`1` table at the transport label between the words `u` and `v` is the transport read through `Y`
of the current `N` (the fold of the letter transports, then the bounded read of the new current, `transportRead`) when
`u = Y N` and `v = N' Y` with `N'` the running current `trW tr Y N`, the travelling word `Y` is a word of old letters
and every running current through a suffix of `Y` is off the rails (`TransportGuard`: the replay transports old words,
and its currents are bank letters, never rails); there is no entry otherwise (`transportTableAt`). Every entry is the
transport read at such a shape (`transportTableAt_shape`) and satisfies the guard (`transportTableAt_guard`), and the
entry at the shape of a guarded `X` and `M` is the transport read through `X` (`transportTableAt_word`). Currents of a
class closed under the letter transports and off the rails satisfy the guard on every old word
(`transportGuard_of_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

/-- **The guard of a transport entry** (for Lemma 14.13): the travelling word `Y` is a word of old letters, and the
running current through every suffix of `Y`, the current `N` itself included, is off the rails. -/
def TransportGuard (tr : Letter → ℕ → ℕ) (old : List ℕ) (rail : Letter → Bool) (Y : Word) (N : ℕ) : Prop :=
  (∀ y ∈ Y, y.1 ∈ old) ∧ ∀ Y₁ Y₂, Y = Y₁ ++ Y₂ → rail (trW tr Y₂ N, false) = false

/-- **Currents of a closed class off the rails are guarded** (Section 14): when the class `cur` holds at `N`, is closed
under the letter transports and lies off the rails, every running current through a suffix of an old word is off the
rails. -/
theorem transportGuard_of_closed {tr : Letter → ℕ → ℕ} {old : List ℕ} {rail : Letter → Bool} {cur : ℕ → Prop}
    (closed : ∀ M, cur M → ∀ x : Letter, cur (tr x M)) (offRail : ∀ M, cur M → rail (M, false) = false)
    {Y : Word} {N : ℕ} (hY : ∀ y ∈ Y, y.1 ∈ old) (hN : cur N) : TransportGuard tr old rail Y N := by
  have hcur : ∀ Z : Word, cur (trW tr Z N) := by
    intro Z
    induction Z with
    | nil => exact hN
    | cons x Z ih => exact closed _ ih x
  exact ⟨hY, fun _ Y₂ _ => offRail _ (hcur Y₂)⟩

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (tr : Letter → ℕ → ℕ) (old : List ℕ)
  (rail : Letter → Bool) (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, lo (M, false)])
  (tout : ∀ x M, S.output (tp x M) = [lo (tr x M, false), lo x])

/-- The transport shape of two words: `u = Y ++ [(N, false)]` and `v = (trW tr Y N, false) :: Y`. -/
def TransportShape (u v : Word) (p : Word × ℕ) : Prop :=
  u = p.1 ++ [(p.2, false)] ∧ v = (trW tr p.1 p.2, false) :: p.1

/-- The source of a transport shape is the word followed by the current. -/
theorem transportShape_source {u v : Word} {p : Word × ℕ} (h : TransportShape tr u v p) :
    p.1.map lo ++ [lo (p.2, false)] = u.map lo := by
  rw [h.1, List.map_append]
  rfl

/-- The target of a transport shape is the transported current followed by the word. -/
theorem transportShape_target {u v : Word} {p : Word × ℕ} (h : TransportShape tr u v p) :
    lo (trW tr p.1 p.2, false) :: p.1.map lo = v.map lo := by
  rw [h.2]
  rfl

/-- A transport shape is determined by its words. -/
theorem transportShape_unique {u v : Word} {p p' : Word × ℕ} (h : TransportShape tr u v p)
    (h' : TransportShape tr u v p') : p = p' := by
  have e : p.1 ++ [(p.2, false)] = p'.1 ++ [(p'.2, false)] := h.1.symm.trans h'.1
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  have e2' : p.2 = p'.2 := congrArg Prod.fst (List.singleton_inj.mp e2)
  exact Prod.ext e1 e2'

open Classical in
/-- **The transport entry of the list-`1` table** (Section 14 and Lemma 14.37): the transport read through `Y` of the
current
`N` at the shape `Y N → N' Y` of a guarded pair (`TransportGuard`), no entry elsewhere. -/
def transportTableAt (u v : Word) : Option (SymPlGH.Evaluation.Odd.Record.Expr S (u.map lo) (v.map lo)) :=
  if h : ∃ p, TransportShape tr u v p ∧ TransportGuard tr old rail p.1 p.2 then
    some (castTarget (transportShape_target lo tr h.choose_spec.1)
      (castSource (transportShape_source lo tr h.choose_spec.1)
        (transportRead lo (fun M => lo (M, false)) tr tp tin tout h.choose.1 h.choose.2)))
  else none

/-- Casting the source and target gives a heterogeneously equal expression. -/
theorem heq_castTarget_castSource {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : SymPlGH.Evaluation.Odd.Record.Expr S u v) : HEq (castTarget hv (castSource hu e)) e := by
  subst hu hv
  rfl

/-- Casting the source gives a heterogeneously equal expression. -/
theorem heq_castSource {u u' v : List (Fin n)} (hu : u = u') (e : SymPlGH.Evaluation.Odd.Record.Expr S u v) :
    HEq (castSource hu e) e := by
  subst hu
  rfl

/-- **Every transport entry is the transport read at a transport shape** (Section 14 and Lemma 14.37). -/
theorem transportTableAt_shape {u v : Word} {e : SymPlGH.Evaluation.Odd.Record.Expr S (u.map lo) (v.map lo)}
    (he : transportTableAt lo tr old rail tp tin tout u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW tr Y N, false) :: Y ∧
      HEq e (transportRead lo (fun M => lo (M, false)) tr tp tin tout Y N) := by
  unfold transportTableAt at he
  split_ifs at he with h
  cases he
  exact ⟨h.choose.1, h.choose.2, h.choose_spec.1.1, h.choose_spec.1.2, heq_castTarget_castSource _ _ _⟩

/-- **Every transport entry is a guarded transport read** (Section 14 and Lemma 14.37): its
travelling word is old and its
running currents are off the rails. -/
theorem transportTableAt_guard {u v : Word} {e : SymPlGH.Evaluation.Odd.Record.Expr S (u.map lo) (v.map lo)}
    (he : transportTableAt lo tr old rail tp tin tout u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW tr Y N, false) :: Y ∧ TransportGuard tr old rail Y N ∧
      HEq e (transportRead lo (fun M => lo (M, false)) tr tp tin tout Y N) := by
  unfold transportTableAt at he
  split_ifs at he with h
  cases he
  exact ⟨h.choose.1, h.choose.2, h.choose_spec.1.1, h.choose_spec.1.2, h.choose_spec.2,
    heq_castTarget_castSource _ _ _⟩

/-- **The transport entry at the shape of a guarded word** (Section 14 and Lemma 14.37): the
transport read through `X` of
the current `M`. -/
theorem transportTableAt_word (X : Word) (M : ℕ) (hg : TransportGuard tr old rail X M) :
    transportTableAt lo tr old rail tp tin tout (X ++ [(M, false)]) ((trW tr X M, false) :: X) =
      some (castSource List.map_append.symm (transportRead lo (fun M => lo (M, false)) tr tp tin tout X M)) := by
  have hx : TransportShape tr (X ++ [(M, false)]) ((trW tr X M, false) :: X) (X, M) := ⟨rfl, rfl⟩
  have h : ∃ p, TransportShape tr (X ++ [(M, false)]) ((trW tr X M, false) :: X) p ∧
      TransportGuard tr old rail p.1 p.2 := ⟨_, hx, hg⟩
  unfold transportTableAt
  rw [dite_eq_left h]
  have hp : h.choose = (X, M) := transportShape_unique tr h.choose_spec.1 hx
  congr 1
  apply eq_of_heq
  refine (heq_castTarget_castSource _ _ _).trans (HEq.trans ?_ (heq_castSource _ _).symm)
  rw [hp]

end SymPlGH.Record.Direct
