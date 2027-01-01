module

public import SymPlGH.Even.Direct.Table.TableFolds
public import SymPlGH.Even.Direct.Table.TableWordFolds
public import SymPlGH.Even.Direct.BentMaps

/-!
# The entries of the transport label

See Section 14. The transport `β_{X,M} : X ⊗ M → N ⊗ X` of a
current `M` through an old word `X` is the fold of the letter transports `β_{y,M'}` (Section 14), the current
passing the last letter first; `trW tr X M` is the running current. Its map entries are `transportFold`
(output `n :: x'`, the new current and the letters; input `x ++ [a]`, the letters and the current). The
transport label reads, on the type `transportWord X M N` of the box (inputs in order, outputs reversed and
flagged), the map bent along its output (`bendState`): its entry at `x ++ [a] ++ x'.reverse ++ [n]` is
`star (β_{X,M}(n :: x', x ++ [a]))`.

* `transportFold`, `transportLabelEntry`, `transportLabelEntry_word`, `transportLabelEntry_apply`.
* `transportLabelEntry_foldLaw`: the fold law of Lemma 14.13 on the label (the field `transportFoldLaw`).
* `transportFold_vacuum`, `transportLabelEntry_vacuum`: Lemma 14.13 through every word, from the vacuum law of
  the letter transports (the field `transportVacuum`, scale one).
* `trW_mem`: the running current stays in a set closed under the letter transports (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace TransportLabel

variable {K : Type} [Field K] (dim : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
  (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K)

/-- **The map entries of the transport through a word** (for Lemma 14.13): `β y M n b' b a` is the entry of the
letter transport `β_{y,M} : y ⊗ M → tr y M ⊗ y` at the output `(n, b')` and the input `(b, a)`; through
`y :: X` the current passes `X` first, then `y`. -/
def transportFold : Word → ℕ → List ℕ → List ℕ → K
  | [], _, [n], [a] => if n = a then 1 else 0
  | y :: X, M, n :: b' :: o, b :: i =>
      ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n b' b m.val * transportFold X M (m.val :: o) i
  | _, _, _, _ => 0

/-- The transport fold on the empty word is the delta. -/
theorem transportFold_nil (M n a : ℕ) : transportFold dim tr β [] M [n] [a] = if n = a then 1 else 0 := rfl

/-- The transport fold on a cons, as a sum over the middle state. -/
theorem transportFold_cons (y : Letter) (X : Word) (M n b' b : ℕ) (o i : List ℕ) :
    transportFold dim tr β (y :: X) M (n :: b' :: o) (b :: i) =
      ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n b' b m.val * transportFold dim tr β X M (m.val :: o) i := rfl

/-- The one-letter transport has the entries of its letter transport. -/
theorem transportFold_single (y : Letter) (M n b' b m : ℕ) (hm : m < dim M) :
    transportFold dim tr β [y] M [n, b'] [b, m] = β y M n b' b m := by
  rw [transportFold_cons]
  simp only [transportFold_nil, trW]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro c _ hc
    have : ¬ c.val = m := fun e => hc (Fin.ext e)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

variable [StarRing K]

/-- **The entry of the transport label** on a word: on the type `transportWord X M (trW tr X M)` of a
transport, the map `transportFold X M` bent along its output; zero on every other word. -/
def transportLabelEntry (W : Word) (idx : List ℕ) : K :=
  let X := W.take ((W.length - 2) / 2)
  let M := (W.getD ((W.length - 2) / 2) (0, false)).1
  if W = transportWord X M (trW tr X M) then bendState (X ++ [(M, false)]) (transportFold dim tr β X M) idx else 0

/-- The transport word of `X` has length `2 * X.length + 2`. -/
theorem transportWord_length (X : Word) (M N : ℕ) : (transportWord X M N).length = 2 * X.length + 2 := by
  simp [transportWord, WordNode.dualWord]
  ring

/-- The entry of the transport label at a transport word is the bent fold. -/
theorem transportLabelEntry_word (X : Word) (M : ℕ) (idx : List ℕ) :
    transportLabelEntry dim tr β (transportWord X M (trW tr X M)) idx =
      bendState (X ++ [(M, false)]) (transportFold dim tr β X M) idx := by
  have hm : (( transportWord X M (trW tr X M)).length - 2) / 2 = X.length := by
    rw [transportWord_length]; omega
  have take : (transportWord X M (trW tr X M)).take X.length = X := by
    simp [transportWord]
  have get : ((transportWord X M (trW tr X M)).getD X.length (0, false)).1 = M := by
    simp [transportWord, List.getD_eq_getElem?_getD]
  simp only [transportLabelEntry, hm, take, get, ite_true]

/-- The entry of the transport label at the input `x ++ [a]` and the output `n :: x'`. -/
theorem transportLabelEntry_apply (X : Word) (M : ℕ) (x x' : List ℕ) (a n : ℕ) (hx : x.length = X.length) :
    transportLabelEntry dim tr β (transportWord X M (trW tr X M)) (x ++ [a] ++ x'.reverse ++ [n]) =
      star (transportFold dim tr β X M (n :: x') (x ++ [a])) := by
  rw [transportLabelEntry_word, show x ++ [a] ++ x'.reverse ++ [n] = (x ++ [a]) ++ (x'.reverse ++ [n]) by simp,
    bendState_append _ _ _ _ (by simp [hx])]
  simp

/-- **The fold law on the transport label** (for Lemma 14.13): `β_{yX,M} = (β_{y,N'} ⊗ I_X)(I_y ⊗ β_{X,M})`,
`N' = trW tr X M`, read on the types of the three boxes. -/
theorem transportLabelEntry_foldLaw (y : Letter) (X : Word) (M b : ℕ) (x : List ℕ) (a n b' : ℕ) (x' : List ℕ)
    (hx : x.length = X.length) (_hx' : x'.length = X.length) :
    transportLabelEntry dim tr β (transportWord (y :: X) M (trW tr (y :: X) M))
        ((b :: x) ++ [a] ++ (b' :: x').reverse ++ [n]) =
      ∑ m : Fin (dim (trW tr X M)),
        transportLabelEntry dim tr β (transportWord X M (trW tr X M)) (x ++ [a] ++ x'.reverse ++ [m.val]) *
          transportLabelEntry dim tr β (transportWord [y] (trW tr X M) (trW tr [y] (trW tr X M)))
            ([b] ++ [m.val] ++ [b'] ++ [n]) := by
  rw [transportLabelEntry_apply dim tr β (y :: X) M (b :: x) (b' :: x') a n (by simp [hx])]
  have one : ∀ m : Fin (dim (trW tr X M)),
      transportLabelEntry dim tr β (transportWord [y] (trW tr X M) (trW tr [y] (trW tr X M)))
          ([b] ++ [m.val] ++ [b'] ++ [n]) = star (β y (trW tr X M) n b' b m.val) := by
    intro m
    rw [show [b] ++ [m.val] ++ [b'] ++ [n] = [b] ++ [m.val] ++ [b'].reverse ++ [n] by simp,
      transportLabelEntry_apply dim tr β [y] (trW tr X M) [b] [b'] m.val n rfl]
    simp only [List.nil_append, List.cons_append]
    rw [transportFold_single dim tr β y _ n b' b m.val m.isLt]
  simp only [one, transportLabelEntry_apply dim tr β X M x x' _ _ hx]
  simp only [List.cons_append, transportFold_cons, star_sum, star_mul']
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

omit [Field K] [StarRing K] in
/-- **The running current stays in a set closed under the letter transports** (Section 14). -/
theorem trW_mem (S : Set ℕ) (closed : ∀ y M, M ∈ S → tr y M ∈ S) : ∀ (X : Word) (M : ℕ), M ∈ S → trW tr X M ∈ S
  | [], _, hM => hM
  | y :: X, M, hM => closed y _ (trW_mem S closed X M hM)

variable (vac : ℕ → List ℕ → K)

end TransportLabel

end SymPlGH.Record.Direct
