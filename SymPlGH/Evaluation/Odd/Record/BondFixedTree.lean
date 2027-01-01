module

public import SymPlGH.Evaluation.Odd.Record.DTreeBonds
public import SymPlGH.Problem.Record.RecordFixedTree
public import SymPlGH.Evaluation.Odd.Record.SumRangeMul

/-!
# Trees of bounded tensors with bonds as fixed-table record trees

Lemma 15.23 (the tree rule: for any pins, keep at each edge a linearly independent list of actual
messages with their assignments; at a node take all permitted local choices and all combinations of child list
members, and extract a basis), Theorem 15.20 and Lemma 15.23.

The bond value of a tree of bounded tensors (`semB`) is the message of a fixed-table record tree (`fixedOf`): a leaf
reads its matrix at its local choice; a node with children `c₁, …, cₙ` multiplies the bond values of its children one
after the other in binary nodes, the partial index of the first children written in the mixed radix of their edge
dimensions (`digits`), and a unary node applies the coefficient of the node. The messages are vectors on the indices
below `N` with the two bonds (`bondVec`). The permitted choices at the leaves give completions of the record tree
(`compOf`) whose messages are the bond values (`message_compOf`), every completion is of this form (`exists_compOf`),
and so a reading of the root message is nonzero at some completion exactly when it is nonzero at the bond value of
some permitted choices (`exists_message_iff`). Further unary and binary tables (`uX`, `bX`) close the tree.

* `digits`, `sum_range_digits`.
* `bondTables`, `fixedOf`, `fixedChain`, `ChoicesOK`, `compOf`.
* `message_compOf`, `exists_compOf`, `exists_message_iff`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record
open scoped BigOperators

namespace DTree

/-! ## Mixed radix -/

/-- **The digits of a number** in the mixed radix of the dimensions `ds`, the least significant first. -/
def digits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, J => J % d :: digits ds (J / d)

/-- A sum over `range (d * P)` splits as a double sum by the radix `d`. -/
theorem sum_range_mul_radix {M : Type} [AddCommMonoid M] (d : ℕ) (g : ℕ → M) :
    ∀ P : ℕ, ∑ J ∈ Finset.range (d * P), g J = ∑ j ∈ Finset.range d, ∑ J' ∈ Finset.range P, g (j + d * J') :=
  SymPlGH.Evaluation.Odd.Record.sum_range_mul_eq d g

/-- **Sums over the numbers below the product of the dimensions** are sums over the code lists, read by their
digits. -/
theorem sum_range_digits {M : Type} [AddCommMonoid M] :
    ∀ (ds : List ℕ) (f : List ℕ → M), ∑ J ∈ Finset.range ds.prod, f (digits ds J) = ∑ js ∈ codeSet ds, f js
  | [], f => by simp [digits, sum_codeSet_nil]
  | d :: ds, f => by
    rw [List.prod_cons, sum_range_mul_radix, sum_codeSet_cons]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j < d := Finset.mem_range.mp hj
    rw [← sum_range_digits ds (fun js => f (j :: js))]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp only [digits]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjd, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hjd, zero_add]

/-! ## Expansion of a node -/

variable {K : Type} [Field K] (A : DAlphabet K) {β : Type} [Fintype β] [DecidableEq β]
variable (M : ℕ → ℕ → Matrix β β K)

/-- The product of the bond values of children at given indices, the leaves of the first child from `p` on. -/
def prodChildren : List A.edge → List (DTree A.node) → ℕ → List ℕ → Matrix β β K
  | t :: ts, c :: cs, p, j :: js => semB A M (A.dim t) c p j * prodChildren ts cs (p + c.leaves) js
  | _, _, _, _ => 1

/-- **The bond value of a node from its first children** is the sum over the indices of the remaining children of
the coefficient times the product of their bond values. -/
theorem semBL_eq_sum (k : A.node) (e : ℕ) :
    ∀ (pre : List ℕ) (ts : List A.edge) (cs : List (DTree A.node)) (p : ℕ), ts.length = cs.length → WFL A cs →
      semBL A M k e pre ts cs p =
        ∑ js ∈ codeSet (ts.map A.dim), A.coeff k e (pre ++ js) • prodChildren A M ts cs p js
  | pre, [], [], p, _, _ => by
    rw [semBL_nil, List.map_nil, sum_codeSet_nil]
    simp [prodChildren]
  | pre, t :: ts, c :: cs, p, h, hw => by
    rw [semBL_cons A M k e pre t ts c cs p hw.1, List.map_cons, sum_codeSet_cons]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [semBL_eq_sum k e (pre ++ [j]) ts cs (p + c.leaves) (by simpa using h) hw.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun js _ => ?_
    rw [prodChildren, mul_smul_comm, List.append_assoc, List.singleton_append]
  | _, [], _ :: _, _, h, _ => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h

/-- The product of the leaf matrices depends on the matrices of its positions only. -/
theorem prodL_congr (M' : ℕ → ℕ → Matrix β β K) :
    ∀ (ls : List ℕ) (p : ℕ), (∀ q, p ≤ q → q < p + ls.length → M q = M' q) → prodL M p ls = prodL M' p ls
  | [], _, _ => rfl
  | j :: ls, p, h => by
    simp only [List.length_cons] at h
    rw [prodL, prodL, h p le_rfl (by omega),
      prodL_congr M' ls (p + 1) fun q h1 h2 => h q (by omega) (by omega)]

/-- **The bond value depends on the leaf matrices of its leaves only.** -/
theorem semB_congr (M' : ℕ → ℕ → Matrix β β K) (d : ℕ) (T : DTree A.node) (hT : WF A T) (p : ℕ)
    (h : ∀ q, p ≤ q → q < p + T.leaves → M q = M' q) (e : ℕ) :
    semB A M d T p e = semB A M' d T p e := by
  unfold semB
  refine Finset.sum_congr rfl fun ls hls => ?_
  have hlen : ls.length = T.leaves := by rw [length_of_mem_codeSet _ hls, length_leafDims A d T hT]
  rw [prodL_congr M M' ls p (by rw [hlen]; exact h)]

/-! ## Messages on bonds -/

/-- **The numbering of the indices of the messages**: a number below `n` and the two bonds. -/
def bondEquiv (n : ℕ) (γ : Type) [Fintype γ] : Fin n × γ × γ ≃ Fin (Fintype.card (Fin n × γ × γ)) :=
  Fintype.equivFin _

/-- **The message of a family of bond matrices**, read at the numbers below `N`. -/
def bondVec (N : ℕ) (f : ℕ → Matrix β β K) : Fin (Fintype.card (Fin N × β × β)) → K :=
  fun i => f ((bondEquiv N β).symm i).1.val ((bondEquiv N β).symm i).2.1 ((bondEquiv N β).symm i).2.2

omit [DecidableEq β] [Field K] in
/-- The bond vector depends only on the first `N` values. -/
theorem bondVec_congr {N : ℕ} {f g : ℕ → Matrix β β K} (h : ∀ J < N, f J = g J) : bondVec N f = bondVec N g := by
  funext i
  simp only [bondVec, h _ ((bondEquiv N β).symm i).1.isLt]

omit [DecidableEq β] in
/-- Sums over the numbered indices are sums over the indices. -/
theorem sum_bondIdx {N : ℕ} (F : Fin N × β × β → K) :
    ∑ x : Fin (Fintype.card (Fin N × β × β)), F ((bondEquiv N β).symm x) = ∑ x : Fin N × β × β, F x :=
  Equiv.sum_comp (bondEquiv N β).symm F

/-- Sums of a diagonal reading of the bonds. -/
theorem sum_bond_diag {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (σL σR : β) (C : Fin N → K)
    (H : Fin N → β → β → K) :
    ∑ x : Fin N × β × β, (if P x.1 ∧ x.2.1 = σL ∧ x.2.2 = σR then C x.1 else 0) * H x.1 x.2.1 x.2.2 =
      ∑ j : Fin N, if P j then C j * H j σL σR else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hj : P j
  · rw [Finset.sum_eq_single σL (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp),
      Finset.sum_eq_single σR (fun b _ hb => by simp [hb]) (by simp)]
    simp [hj]
  · simp [hj]

omit [Fintype β] [DecidableEq β] in
/-- Sums over the numbers below `N` of a function cut below `P` are sums below `P`. -/
theorem sum_fin_lt {M : Type} [AddCommMonoid M] {N P : ℕ} (h : P ≤ N) (g : ℕ → M) :
    ∑ j : Fin N, (if j.val < P then g j.val else 0) = ∑ c ∈ Finset.range P, g c := by
  rw [Fin.sum_univ_eq_sum_range (fun c => if c < P then g c else 0) N, ← Finset.sum_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

omit [Fintype β] [DecidableEq β] in
/-- **Pairs of digits**: the number `J'` is `a + r b` with `a < r`, `b < d` for exactly one pair when `J' < r d`. -/
theorem sum_pair_radix {M : Type} [AddCommMonoid M] {N r d : ℕ} (hr : r ≤ N) (hd : d ≤ N) (J' : ℕ)
    (F : ℕ → ℕ → M) :
    ∑ a : Fin N, ∑ b : Fin N, (if a.val < r ∧ b.val < d ∧ J' = a.val + r * b.val then F a.val b.val else 0) =
      if J' < r * d then F (J' % r) (J' / r) else 0 := by
  by_cases hJ : J' < r * d
  · have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hJ
    have hmod : J' % r < N := lt_of_lt_of_le (Nat.mod_lt _ hr0) hr
    have hdiv : J' / r < N := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hr0).mpr (by rwa [mul_comm])) hd
    rw [ite_eq_left hJ, Finset.sum_eq_single ⟨J' % r, hmod⟩, Finset.sum_eq_single ⟨J' / r, hdiv⟩]
    · rw [ite_eq_left ⟨Nat.mod_lt _ hr0, (Nat.div_lt_iff_lt_mul hr0).mpr (by rwa [mul_comm]),
        (Nat.mod_add_div J' r).symm⟩]
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨-, -, he⟩
      apply hb
      ext
      simp only
      rw [he, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (Nat.mod_lt _ hr0), zero_add]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right]
      rintro ⟨har, -, he⟩
      apply ha
      ext
      simp only
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt har]
    · simp
  · rw [ite_eq_right hJ]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    rintro ⟨har, hbd, he⟩
    apply hJ
    rw [he]
    calc a.val + r * b.val < r + r * b.val := by omega
      _ = r * (b.val + 1) := by ring
      _ ≤ r * d := Nat.mul_le_mul_left _ hbd

/-- The dimensions of the children of a node. -/
abbrev childDims (k : A.node) : List ℕ := (A.outputs k).map A.dim

variable {Ch Lf : Type} (tagDim : Lf → ℕ) (leafMat : Lf → Ch → ℕ → Matrix β β K) (N B : ℕ)
variable {U Bx : Type} (uX : U → Ch → Fin (Fintype.card (Fin N × β × β)) → Fin (Fintype.card (Fin N × β × β)) → K)
  (bX : Bx → Ch → Fin (Fintype.card (Fin N × β × β)) → Fin (Fintype.card (Fin N × β × β)) →
    Fin (Fintype.card (Fin N × β × β)) → K)

open Classical in
/-- **The tables of the trees with bonds**: a leaf reads its matrix at its choice; a binary node `(k, i)` multiplies
the partial product of the first `i` children of `k` (on the right) by the bond value of the next child (on the
left), the partial index in mixed radix; a unary node `k` applies the coefficient of `k` to the full product; the
further unary and binary nodes read the given tables. -/
def bondTables : FixedRecordTables K Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)
    (Fintype.card (Fin N × β × β)) where
  leaf tag ch i :=
    if ((bondEquiv N β).symm i).1.val < tagDim tag then
      leafMat tag ch ((bondEquiv N β).symm i).1.val ((bondEquiv N β).symm i).2.1 ((bondEquiv N β).symm i).2.2
    else 0
  unary tag ch o x := match tag with
    | Sum.inl k =>
      if ((bondEquiv N β).symm x).1.val < (childDims A k).prod ∧
          ((bondEquiv N β).symm x).2.1 = ((bondEquiv N β).symm o).2.1 ∧
          ((bondEquiv N β).symm x).2.2 = ((bondEquiv N β).symm o).2.2 then
        A.coeff k ((bondEquiv N β).symm o).1.val (digits (childDims A k) ((bondEquiv N β).symm x).1.val)
      else 0
    | Sum.inr u => uX u ch o x
  binary tag ch o l r := match tag with
    | Sum.inl ki =>
      if ((bondEquiv N β).symm r).1.val < ((childDims A ki.1).take ki.2.val).prod ∧
          ((bondEquiv N β).symm l).1.val < (childDims A ki.1).getD ki.2.val 0 ∧
          ((bondEquiv N β).symm o).1.val = ((bondEquiv N β).symm r).1.val +
            ((childDims A ki.1).take ki.2.val).prod * ((bondEquiv N β).symm l).1.val ∧
          ((bondEquiv N β).symm r).2.1 = ((bondEquiv N β).symm o).2.1 ∧
          ((bondEquiv N β).symm r).2.2 = ((bondEquiv N β).symm l).2.1 ∧
          ((bondEquiv N β).symm l).2.2 = ((bondEquiv N β).symm o).2.2 then 1 else 0
    | Sum.inr b => bX b ch o l r

/-- The leaf table of the bond tables at `tag` and `ch` is the bond vector of the entries of the
    leaf matrix, set to zero from `tagDim tag` on. -/
theorem bondTables_leaf (tag : Lf) (ch : Ch) :
    (bondTables A tagDim leafMat N B uX bX).leaf tag ch =
      bondVec N (fun j => if j < tagDim tag then leafMat tag ch j else 0) := by
  funext i
  simp only [bondTables, bondVec]
  split_ifs <;> rfl

/-- **The unary node applies the coefficient** to the full products. -/
theorem unaryMap_bondVec (k : A.node) (ch : Ch) (hN : (childDims A k).prod ≤ N) (f : ℕ → Matrix β β K) :
    (bondTables A tagDim leafMat N B uX bX).unaryMap (Sum.inl k) ch (bondVec N f) =
      bondVec N (fun e => ∑ J ∈ Finset.range (childDims A k).prod,
        A.coeff k e (digits (childDims A k) J) • f J) := by
  classical
  funext o
  rw [FixedRecordTables.unaryMap_apply]
  simp only [bondTables, bondVec]
  rw [sum_bondIdx (F := fun x => (if x.1.val < (childDims A k).prod ∧ x.2.1 = ((bondEquiv N β).symm o).2.1 ∧
      x.2.2 = ((bondEquiv N β).symm o).2.2 then
      A.coeff k ((bondEquiv N β).symm o).1.val (digits (childDims A k) x.1.val) else 0) * f x.1.val x.2.1 x.2.2),
    sum_bond_diag (fun j : Fin N => j.val < (childDims A k).prod) ((bondEquiv N β).symm o).2.1
      ((bondEquiv N β).symm o).2.2 (fun j => A.coeff k ((bondEquiv N β).symm o).1.val (digits (childDims A k) j.val))
      (fun j a b => f j.val a b),
    sum_fin_lt hN (fun c => A.coeff k ((bondEquiv N β).symm o).1.val (digits (childDims A k) c) *
      f c ((bondEquiv N β).symm o).2.1 ((bondEquiv N β).symm o).2.2)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **The binary node `(k, i)` multiplies** the partial product of the first `i` children (on the right) by the
bond value of the next child (on the left), the index of the next child the next digit. -/
theorem binaryMap_bondVec (k : A.node) (i : Fin (B + 1)) (ch : Ch)
    (hr : ((childDims A k).take i.val).prod ≤ N) (hd : (childDims A k).getD i.val 0 ≤ N)
    (f g : ℕ → Matrix β β K) :
    (bondTables A tagDim leafMat N B uX bX).binaryMap (Sum.inl (k, i)) ch (bondVec N g) (bondVec N f) =
      bondVec N (fun J => if J < ((childDims A k).take i.val).prod * (childDims A k).getD i.val 0 then
        f (J % ((childDims A k).take i.val).prod) * g (J / ((childDims A k).take i.val).prod) else 0) := by
  classical
  set r := ((childDims A k).take i.val).prod
  set d := (childDims A k).getD i.val 0
  funext o
  rw [FixedRecordTables.binaryMap_apply]
  set J' := ((bondEquiv N β).symm o).1.val
  set σL := ((bondEquiv N β).symm o).2.1
  set σR := ((bondEquiv N β).symm o).2.2
  have hsum : ∀ (F : Fin N × β × β → Fin N × β × β → K),
      ∑ p : Fin (Fintype.card (Fin N × β × β)) × Fin (Fintype.card (Fin N × β × β)),
        F ((bondEquiv N β).symm p.1) ((bondEquiv N β).symm p.2) =
          ∑ xl : Fin N × β × β, ∑ xr : Fin N × β × β, F xl xr := by
    intro F
    rw [Fintype.sum_prod_type, ← sum_bondIdx (fun xl => ∑ xr : Fin N × β × β, F xl xr)]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_bondIdx (fun xr => F ((bondEquiv N β).symm x) xr)
  simp only [bondTables, bondVec]
  rw [hsum (fun xl xr => (if xr.1.val < r ∧ xl.1.val < d ∧ J' = xr.1.val + r * xl.1.val ∧ xr.2.1 = σL ∧
      xr.2.2 = xl.2.1 ∧ xl.2.2 = σR then 1 else 0) * (g xl.1.val xl.2.1 xl.2.2 * f xr.1.val xr.2.1 xr.2.2))]
  have hcore : ∀ (xl : Fin N × β × β),
      ∑ xr : Fin N × β × β, (if xr.1.val < r ∧ xl.1.val < d ∧ J' = xr.1.val + r * xl.1.val ∧ xr.2.1 = σL ∧
        xr.2.2 = xl.2.1 ∧ xl.2.2 = σR then (1 : K) else 0) * (g xl.1.val xl.2.1 xl.2.2 * f xr.1.val xr.2.1 xr.2.2) =
      ∑ a : Fin N, if a.val < r ∧ xl.1.val < d ∧ J' = a.val + r * xl.1.val ∧ xl.2.2 = σR then
        f a.val σL xl.2.1 * g xl.1.val xl.2.1 xl.2.2 else 0 := by
    intro xl
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single σL (fun ρ _ hρ => Finset.sum_eq_zero fun ρ' _ => by simp [hρ])
      (by simp), Finset.sum_eq_single xl.2.1 (fun ρ' _ hρ' => by simp [hρ']) (by simp)]
    by_cases hc : a.val < r ∧ xl.1.val < d ∧ J' = a.val + r * xl.1.val ∧ xl.2.2 = σR
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1, rfl, rfl, hc.2.2.2⟩]
      ring
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩, zero_mul]
  rw [Finset.sum_congr rfl fun xl _ => hcore xl]
  have hsplit : ∀ (G : Fin N × β × β → K),
      ∑ xl : Fin N × β × β, G xl = ∑ b : Fin N, ∑ τ : β, ∑ τ' : β, G (b, τ, τ') := by
    intro G
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type _
  rw [hsplit (fun xl => ∑ a : Fin N, if a.val < r ∧ xl.1.val < d ∧ J' = a.val + r * xl.1.val ∧ xl.2.2 = σR then
    f a.val σL xl.2.1 * g xl.1.val xl.2.1 xl.2.2 else 0)]
  have hτ' : ∀ (b : Fin N) (τ : β), ∑ τ' : β, ∑ a : Fin N,
      (if a.val < r ∧ b.val < d ∧ J' = a.val + r * b.val ∧ τ' = σR then f a.val σL τ * g b.val τ τ' else 0) =
      ∑ a : Fin N, (if a.val < r ∧ b.val < d ∧ J' = a.val + r * b.val then f a.val σL τ * g b.val τ σR else 0) := by
    intro b τ
    rw [Finset.sum_eq_single σR (fun τ' _ hτ' => Finset.sum_eq_zero fun a _ => by simp [hτ']) (by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : a.val < r ∧ b.val < d ∧ J' = a.val + r * b.val
    · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, rfl⟩, ite_eq_left hc]
    · rw [ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩, ite_eq_right hc]
  simp only [hτ']
  rw [Finset.sum_comm]
  have hpair : ∀ τ : β, ∑ b : Fin N, ∑ a : Fin N,
      (if a.val < r ∧ b.val < d ∧ J' = a.val + r * b.val then f a.val σL τ * g b.val τ σR else 0) =
      if J' < r * d then f (J' % r) σL τ * g (J' / r) τ σR else 0 := by
    intro τ
    rw [Finset.sum_comm]
    exact sum_pair_radix hr hd J' (fun a b => f a σL τ * g b τ σR)
  simp only [hpair]
  show _ = (if J' < r * d then f (J' % r) * g (J' / r) else 0) σL σR
  by_cases hJ : J' < r * d
  · simp only [hJ, ↓reduceIte, Matrix.mul_apply]
  · simp only [hJ, ↓reduceIte, Finset.sum_const_zero, Matrix.zero_apply]

/-! ## The record tree of a tree with bonds -/

variable {A tagDim leafMat N B uX bX}
variable (tagAt : ℕ → Lf) (allowed : Lf → List Ch) (c₀ : Ch)

mutual
/-- **The record tree of a tree with bonds**, its leaves numbered from `p` on: a leaf with its permitted choices, a
node with the binary nodes of its children and the unary node of its coefficient. -/
def fixedOf : DTree A.node → ℕ → FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)
  | leaf, p => .leaf (tagAt p) (allowed (tagAt p))
  | node _ [], p => .leaf (tagAt p) []
  | node k (c :: cs), p => .unary (Sum.inl k) [c₀] (fixedChain k 1 (fixedOf c p) cs (p + c.leaves))
/-- The binary nodes of the children of `k` from its `i`-th child on, after the partial product `acc`. -/
def fixedChain (k : A.node) : ℕ → FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx) →
    List (DTree A.node) → ℕ → FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)
  | i, acc, c :: cs, p => fixedChain k (i + 1)
      (.binary (Sum.inl (k, ⟨i % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩)) [c₀] (fixedOf c p) acc) cs (p + c.leaves)
  | _, acc, [], _ => acc
end

mutual
/-- **Permitted choices at the leaves**, the leaves numbered from `p` on. -/
def ChoicesOK (y : ℕ → Ch) : DTree A.node → ℕ → Prop
  | leaf, p => y p ∈ allowed (tagAt p)
  | node _ [], _ => False
  | node _ (c :: cs), p => ChoicesOK y c p ∧ ChoicesOKL y cs (p + c.leaves)
/-- Permitted choices at the leaves of a list of trees. -/
def ChoicesOKL (y : ℕ → Ch) : List (DTree A.node) → ℕ → Prop
  | c :: cs, p => ChoicesOK y c p ∧ ChoicesOKL y cs (p + c.leaves)
  | [], _ => True
end

mutual
/-- **The completion of the choices** at the leaves. -/
def compOf (y : ℕ → Ch) : (T : DTree A.node) → (p : ℕ) → ChoicesOK tagAt allowed y T p →
    (fixedOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ T p).Completion
  | leaf, p, h => ⟨y p, h⟩
  | node _ [], _, h => h.elim
  | node k (c :: cs), p, h => (⟨c₀, List.mem_singleton_self _⟩,
      compChain y k 1 (fixedOf tagAt allowed c₀ c p) (compOf y c p h.1) cs (p + c.leaves) h.2)
/-- The completion of the choices at the leaves of the children after a partial product. -/
def compChain (y : ℕ → Ch) (k : A.node) : (i : ℕ) →
    (acc : FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)) →
    acc.Completion → (cs : List (DTree A.node)) → (p : ℕ) → ChoicesOKL tagAt allowed y cs p →
    (fixedChain tagAt allowed c₀ k i acc cs p).Completion
  | i, acc, a, c :: cs, p, h => compChain y k (i + 1)
      (.binary (Sum.inl (k, ⟨i % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩)) [c₀] (fixedOf tagAt allowed c₀ c p) acc)
      (⟨c₀, List.mem_singleton_self _⟩, compOf y c p h.1, a) cs (p + c.leaves) h.2
  | _, _, a, [], _, _ => a
end

/-! ## The messages of the record tree -/

variable (leafMat) in
/-- The leaf matrices of the choices. -/
def leafMats (y : ℕ → Ch) : ℕ → ℕ → Matrix β β K := fun q j => leafMat (tagAt q) (y q) j

variable (A N B) in
/-- **The bounds of the record trees**: the edge dimensions and the products of the dimensions of the first children
of every node are at most `N`, and every node has at most `B + 1` children. -/
def BondBounds : Prop :=
  (∀ t : A.edge, A.dim t ≤ N) ∧ ∀ k : A.node, (∀ i, ((childDims A k).take i).prod ≤ N) ∧ (A.outputs k).length ≤ B + 1

variable (tagDim) in
mutual
/-- **The tags fit the leaves**: the dimension of the tag of a leaf is that of its edge. -/
def TagsFit : DTree A.node → ℕ → A.edge → Prop
  | leaf, p, t => tagDim (tagAt p) = A.dim t
  | node k cs, p, _ => TagsFitL (A.outputs k) cs p
/-- The tags fit the leaves of a list of trees. -/
def TagsFitL : List A.edge → List (DTree A.node) → ℕ → Prop
  | t :: ts, c :: cs, p => TagsFit c p t ∧ TagsFitL ts cs (p + c.leaves)
  | _, _, _ => True
end

/-- The product of the first `i + 1` entries is the product of the first `i` times the `i`-th. -/
theorem prod_take_succ_getD (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (l.take (i + 1)).prod = (l.take i).prod * l.getD i 0 := by
  rw [List.take_add_one, List.prod_append, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
  simp

mutual
/-- **The message of the completion of the choices is the bond value** of the tree, read below `N`. -/
theorem message_compOf (hb : BondBounds A N B) (y : ℕ → Ch) :
    ∀ (T : DTree A.node) (p : ℕ) (t : A.edge) (h : ChoicesOK tagAt allowed y T p), WF A T →
      TagsFit tagDim tagAt T p t →
      (fixedOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ T p).message (bondTables A tagDim leafMat N B uX bX)
          (compOf tagAt allowed c₀ y T p h) = bondVec N (semB A (leafMats leafMat tagAt y) (A.dim t) T p)
  | leaf, p, t, h, _, hfit => by
    change (bondTables A tagDim leafMat N B uX bX).leaf (tagAt p) (y p) = _
    rw [bondTables_leaf]
    refine bondVec_congr fun j _ => ?_
    rw [semB_leaf, show tagDim (tagAt p) = A.dim t from hfit]
    rfl
  | node _ [], _, _, h, _, _ => h.elim
  | node k (c :: cs), p, t, h, hw, hfit => by
    obtain ⟨hlen, hwc, hwcs⟩ := hw
    cases hout : A.outputs k with
    | nil => rw [hout] at hlen; simp at hlen
    | cons t₀ ts =>
      rw [hout] at hlen
      have hfit' : TagsFitL tagDim tagAt (t₀ :: ts) (c :: cs) p := by rw [← hout]; exact hfit
      obtain ⟨hfit₀, hfits⟩ := hfit'
      have hc := message_compOf hb y c p t₀ h.1 hwc hfit₀
      obtain ⟨G, hG, hGv⟩ := message_compChain hb y k ts cs 1 (p + c.leaves) (fixedOf tagAt allowed c₀ c p)
        (compOf tagAt allowed c₀ y c p h.1) h.2 _ _ (by rw [hout]; rfl) (by simpa using hlen) hwcs hfits
        hc (fun J _ => rfl)
      have hmsg : (fixedOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ (node k (c :: cs)) p).message
          (bondTables A tagDim leafMat N B uX bX) (compOf tagAt allowed c₀ y (node k (c :: cs)) p h) =
            (bondTables A tagDim leafMat N B uX bX).unaryMap (Sum.inl k) c₀ (bondVec N G) := by
        rw [← hG]
        rfl
      have hprodN : (childDims A k).prod ≤ N := by
        have := (hb.2 k).1 (childDims A k).length
        rwa [List.take_length] at this
      rw [hmsg, unaryMap_bondVec _ _ _ _ _ _ _ _ _ hprodN]
      refine bondVec_congr fun e _ => ?_
      rw [semB_node, semBL_eq_sum A (leafMats leafMat tagAt y) k e [] (A.outputs k) (c :: cs) p
        (by rw [hout]; simpa using hlen) ⟨hwc, hwcs⟩, ← sum_range_digits]
      simp only [List.nil_append]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [Finset.mem_range] at hJ
      have hd0 : (childDims A k).take 1 = [A.dim t₀] := by simp [childDims, hout]
      have hprod : (childDims A k).prod = (childDims A k |>.take 1).prod * (ts.map A.dim).prod := by
        rw [hd0]; simp [childDims, hout]
      rw [hGv J (by rw [← hprod]; exact hJ), hd0, List.prod_singleton]
      simp only [childDims, hout, List.map_cons, digits, prodChildren]
/-- **The message of the binary nodes** after a partial product of the first children. -/
theorem message_compChain (hb : BondBounds A N B) (y : ℕ → Ch) (k : A.node) :
    ∀ (ts : List A.edge) (cs : List (DTree A.node)) (i p : ℕ)
      (acc : FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)) (a : acc.Completion)
      (h : ChoicesOKL tagAt allowed y cs p) (F P : ℕ → Matrix β β K),
      ts = (A.outputs k).drop i → ts.length = cs.length → WFL A cs → TagsFitL tagDim tagAt ts cs p →
      acc.message (bondTables A tagDim leafMat N B uX bX) a = bondVec N F →
      (∀ J < ((childDims A k).take i).prod, F J = P J) →
      ∃ G, (fixedChain tagAt allowed c₀ k i acc cs p).message (bondTables A tagDim leafMat N B uX bX)
          (compChain tagAt allowed c₀ y k i acc a cs p h) = bondVec N G ∧
        ∀ J < ((childDims A k).take i).prod * (ts.map A.dim).prod,
          G J = P (J % ((childDims A k).take i).prod) *
            prodChildren A (leafMats leafMat tagAt y) ts cs p
              (digits (ts.map A.dim) (J / ((childDims A k).take i).prod))
  | [], [], i, p, acc, a, h, F, P, _, _, _, _, ha, hFP => by
    refine ⟨F, ha, fun J hJ => ?_⟩
    simp only [List.map_nil, List.prod_nil, mul_one] at hJ
    simp only [prodChildren, Matrix.mul_one, Nat.mod_eq_of_lt hJ]
    exact hFP J hJ
  | t :: ts, c :: cs, i, p, acc, a, h, F, P, hts, hlen, hw, hfit, ha, hFP => by
    have hlt : i < (A.outputs k).length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hts
      exact List.cons_ne_nil _ _ hts
    have hiB : i % (B + 1) = i := Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (hb.2 k).2)
    have hlt' : i < (childDims A k).length := by simpa [childDims] using hlt
    have hd : (childDims A k).getD i 0 = A.dim t := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, childDims, ← List.map_drop, ← hts]
      rfl
    obtain ⟨r, hr⟩ : ∃ r, ((childDims A k).take i).prod = r := ⟨_, rfl⟩
    rw [hr] at hFP ⊢
    have hrN : r ≤ N := hr ▸ (hb.2 k).1 i
    have hdN : (childDims A k).getD i 0 ≤ N := by rw [hd]; exact hb.1 t
    have hc := message_compOf hb y c p t h.1 hw.1 hfit.1
    obtain ⟨i', hi'⟩ : ∃ i' : Fin (B + 1), i' = ⟨i % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩ := ⟨_, rfl⟩
    have hi'v : i'.val = i := by rw [hi']; exact hiB
    have hacc : (FixedRecordTree.binary (Sum.inl (k, ⟨i % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩)) [c₀]
        (fixedOf tagAt allowed c₀ c p) acc).message (bondTables A tagDim leafMat N B uX bX)
        (⟨c₀, List.mem_singleton_self _⟩, compOf tagAt allowed c₀ y c p h.1, a) =
        bondVec N (fun J => if J < r * A.dim t then
          F (J % r) * semB A (leafMats leafMat tagAt y) (A.dim t) c p (J / r) else 0) := by
      change (bondTables A tagDim leafMat N B uX bX).binaryMap _ c₀ _ _ = _
      rw [hc, ha, ← hi']
      have := binaryMap_bondVec (A := A) tagDim leafMat N B uX bX k i' c₀
        (by rw [hi'v, hr]; exact hrN) (by rw [hi'v]; exact hdN) F
        (semB A (leafMats leafMat tagAt y) (A.dim t) c p)
      rw [hi'v, hd, hr] at this
      exact this
    have hts' : ts = (A.outputs k).drop (i + 1) := by
      rw [← List.drop_drop, ← hts]
      rfl
    have hr1 : ((childDims A k).take (i + 1)).prod = r * A.dim t := by
      rw [prod_take_succ_getD _ _ hlt', hd, hr]
    obtain ⟨G, hG, hGv⟩ := message_compChain hb y k ts cs (i + 1) (p + c.leaves) _ _ h.2 _
      (fun J => P (J % r) * semB A (leafMats leafMat tagAt y) (A.dim t) c p (J / r)) hts'
      (by simpa using hlen) hw.2 hfit.2 hacc (fun J hJ => by
        rw [hr1] at hJ
        have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hJ
        show (if J < r * A.dim t then F (J % r) * _ else 0) = _
        rw [ite_eq_left hJ, hFP _ (Nat.mod_lt _ hr0)])
    refine ⟨G, hG, fun J hJ => ?_⟩
    rw [hr1] at hGv
    have hJ' : J < r * A.dim t * (ts.map A.dim).prod := by
      simpa [List.map_cons, List.prod_cons, mul_assoc] using hJ
    rw [hGv J hJ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul]
    simp only [List.map_cons, digits, prodChildren, Matrix.mul_assoc]
  | [], _ :: _, _, _, _, _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
end

/-! ## Every completion is a choice at the leaves -/

omit [Field K] in
mutual
/-- The permitted choices at the leaves depend on the choices at the leaves only. -/
theorem choicesOK_congr (y y' : ℕ → Ch) : ∀ (T : DTree A.node) (p : ℕ),
    (∀ q, p ≤ q → q < p + T.leaves → y q = y' q) → ChoicesOK tagAt allowed y T p → ChoicesOK tagAt allowed y' T p
  | leaf, p, he, h => by
    change y' p ∈ allowed (tagAt p)
    rw [← he p le_rfl (by simp [leaves])]
    exact h
  | node _ [], _, _, h => h.elim
  | node k (c :: cs), p, he, h => by
    have hl : (node k (c :: cs) : DTree A.node).leaves = c.leaves + leavesL cs := rfl
    exact ⟨choicesOK_congr y y' c p (fun q h1 h2 => he q h1 (by rw [hl]; omega)) h.1,
      choicesOKL_congr y y' cs (p + c.leaves) (fun q h1 h2 => he q (by omega) (by rw [hl]; omega)) h.2⟩
/-- The permitted choices at the leaves of a list of trees depend on the choices at their leaves only. -/
theorem choicesOKL_congr (y y' : ℕ → Ch) : ∀ (cs : List (DTree A.node)) (p : ℕ),
    (∀ q, p ≤ q → q < p + leavesL cs → y q = y' q) → ChoicesOKL tagAt allowed y cs p →
      ChoicesOKL tagAt allowed y' cs p
  | [], _, _, _ => trivial
  | c :: cs, p, he, h => by
    have hl : leavesL (c :: cs) = c.leaves + leavesL cs := rfl
    exact ⟨choicesOK_congr y y' c p (fun q h1 h2 => he q h1 (by rw [hl]; omega)) h.1,
      choicesOKL_congr y y' cs (p + c.leaves) (fun q h1 h2 => he q (by omega) (by rw [hl]; omega)) h.2⟩
end

omit [Field K] in
mutual
/-- **The completion of the choices depends on the choices at the leaves only.** -/
theorem compOf_congr (y y' : ℕ → Ch) : ∀ (T : DTree A.node) (p : ℕ) (h : ChoicesOK tagAt allowed y T p)
    (h' : ChoicesOK tagAt allowed y' T p), (∀ q, p ≤ q → q < p + T.leaves → y q = y' q) →
      compOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ y T p h = compOf tagAt allowed c₀ y' T p h'
  | leaf, p, h, h', he => Subtype.ext (he p le_rfl (by simp [leaves]))
  | node _ [], _, h, _, _ => h.elim
  | node k (c :: cs), p, h, h', he => by
    have hl : (node k (c :: cs) : DTree A.node).leaves = c.leaves + leavesL cs := rfl
    change (_, compChain tagAt allowed c₀ y k 1 _ (compOf tagAt allowed c₀ y c p h.1) cs (p + c.leaves) h.2) =
      (_, compChain tagAt allowed c₀ y' k 1 _ (compOf tagAt allowed c₀ y' c p h'.1) cs (p + c.leaves) h'.2)
    rw [compChain_congr y y' k 1 _ _ _ cs (p + c.leaves) h.2 h'.2
      (compOf_congr y y' c p h.1 h'.1 fun q h1 h2 => he q h1 (by rw [hl]; omega))
      (fun q h1 h2 => he q (by omega) (by rw [hl]; omega))]
/-- The completion of the choices after a partial product depends on the choices at the leaves only. -/
theorem compChain_congr (y y' : ℕ → Ch) (k : A.node) : ∀ (i : ℕ)
    (acc : FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)) (a a' : acc.Completion)
    (cs : List (DTree A.node))
    (p : ℕ) (h : ChoicesOKL tagAt allowed y cs p) (h' : ChoicesOKL tagAt allowed y' cs p), a = a' →
    (∀ q, p ≤ q → q < p + leavesL cs → y q = y' q) →
      compChain tagAt allowed c₀ y k i acc a cs p h = compChain tagAt allowed c₀ y' k i acc a' cs p h'
  | _, _, a, a', [], _, _, _, ha, _ => ha
  | i, acc, a, a', c :: cs, p, h, h', ha, he => by
    have hl : leavesL (c :: cs) = c.leaves + leavesL cs := rfl
    exact compChain_congr y y' k (i + 1) _ _ _ cs (p + c.leaves) h.2 h'.2
      (by rw [ha, compOf_congr y y' c p h.1 h'.1 fun q h1 h2 => he q h1 (by rw [hl]; omega)])
      (fun q h1 h2 => he q (by omega) (by rw [hl]; omega))
end

/-- The choices of `y₁` on `[p, p + n)` and of `y₂` elsewhere. -/
def glue (p n : ℕ) (y₁ y₂ : ℕ → Ch) : ℕ → Ch := fun q => if p ≤ q ∧ q < p + n then y₁ q else y₂ q

omit [Field K] in
mutual
/-- **Every completion of the record tree is the completion of some choices** at the leaves. -/
theorem exists_compOf : ∀ (T : DTree A.node) (p : ℕ)
    (a : (fixedOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ T p).Completion),
    ∃ (y : ℕ → Ch) (h : ChoicesOK tagAt allowed y T p), compOf tagAt allowed c₀ y T p h = a
  | leaf, p, a => ⟨fun _ => a.val, a.property, rfl⟩
  | node _ [], _, a => absurd a.property (List.not_mem_nil)
  | node k (c :: cs), p, a => by
    obtain ⟨⟨u, hu⟩, b⟩ := a
    obtain ⟨y, ac, h, hb⟩ := exists_compChain k 1 (fixedOf tagAt allowed c₀ c p) cs (p + c.leaves) b
    obtain ⟨y₂, h₂, hac⟩ := exists_compOf c p ac
    have hu' : u = c₀ := List.mem_singleton.mp hu
    let y' := glue p c.leaves y₂ y
    have e₁ : ∀ q, p ≤ q → q < p + c.leaves → y₂ q = y' q := fun q h1 h2 => by simp [y', glue, h1, h2]
    have e₂ : ∀ q, p + c.leaves ≤ q → q < p + c.leaves + leavesL cs → y q = y' q := fun q h1 _ => by
      simp only [y', glue]
      rw [ite_eq_right (by omega)]
    have h₂' := choicesOK_congr tagAt allowed y₂ y' c p e₁ h₂
    have h' := choicesOKL_congr tagAt allowed y y' cs (p + c.leaves) e₂ h
    refine ⟨y', ⟨h₂', h'⟩, ?_⟩
    change ((⟨c₀, List.mem_singleton_self _⟩ : {x : Ch // x ∈ [c₀]}),
      compChain tagAt allowed c₀ y' k 1 (fixedOf tagAt allowed c₀ c p) (compOf tagAt allowed c₀ y' c p h₂') cs
        (p + c.leaves) h') = (⟨u, hu⟩, b)
    rw [← compOf_congr tagAt allowed c₀ y₂ y' c p h₂ h₂' e₁, hac,
      ← compChain_congr tagAt allowed c₀ y y' k 1 _ ac ac cs (p + c.leaves) h h' rfl e₂, hb]
    exact Prod.ext (Subtype.ext hu'.symm) rfl
/-- Every completion of the binary nodes after a partial product is the completion of some choices. -/
theorem exists_compChain (k : A.node) : ∀ (i : ℕ)
    (acc : FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)) (cs : List (DTree A.node))
    (p : ℕ) (b : (fixedChain tagAt allowed c₀ k i acc cs p).Completion),
    ∃ (y : ℕ → Ch) (a : acc.Completion) (h : ChoicesOKL tagAt allowed y cs p),
      compChain tagAt allowed c₀ y k i acc a cs p h = b
  | _, _, [], _, b => ⟨fun _ => c₀, b, trivial, rfl⟩
  | i, acc, c :: cs, p, b => by
    obtain ⟨y, a', h, hb⟩ := exists_compChain k (i + 1) _ cs (p + c.leaves) b
    obtain ⟨⟨u, hu⟩, ac, aa⟩ := a'
    obtain ⟨y₂, h₂, hac⟩ := exists_compOf c p ac
    have hu' : u = c₀ := List.mem_singleton.mp hu
    let y' := glue p c.leaves y₂ y
    have e₁ : ∀ q, p ≤ q → q < p + c.leaves → y₂ q = y' q := fun q h1 h2 => by simp [y', glue, h1, h2]
    have e₂ : ∀ q, p + c.leaves ≤ q → q < p + c.leaves + leavesL cs → y q = y' q := fun q h1 _ => by
      simp only [y', glue]
      rw [ite_eq_right (by omega)]
    have h₂' := choicesOK_congr tagAt allowed y₂ y' c p e₁ h₂
    have h' := choicesOKL_congr tagAt allowed y y' cs (p + c.leaves) e₂ h
    refine ⟨y', aa, ⟨h₂', h'⟩, ?_⟩
    change compChain tagAt allowed c₀ y' k (i + 1)
      (.binary (Sum.inl (k, ⟨i % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩)) [c₀] (fixedOf tagAt allowed c₀ c p) acc)
      ((⟨c₀, List.mem_singleton_self _⟩ : {x : Ch // x ∈ [c₀]}), compOf tagAt allowed c₀ y' c p h₂', aa) cs
        (p + c.leaves) h' = b
    rw [← compOf_congr tagAt allowed c₀ y₂ y' c p h₂ h₂' e₁, hac, ← hb]
    exact compChain_congr tagAt allowed c₀ y' y k (i + 1) _ _ _ cs (p + c.leaves) h' h
      (Prod.ext (Subtype.ext hu'.symm) rfl) fun q h1 h2 => (e₂ q h1 h2).symm
end

/-- **Support of the record tree**: some completion has a nonzero root reading exactly when some permitted choices
at the leaves give a bond value with a nonzero reading. -/
theorem exists_message_iff (hb : BondBounds A N B) (T : DTree A.node) (p : ℕ) (t : A.edge) (hT : WF A T)
    (hfit : TagsFit tagDim tagAt T p t) (read : (Fin (Fintype.card (Fin N × β × β)) → K) → K) :
    (∃ a : (fixedOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ T p).Completion,
        read ((fixedOf tagAt allowed c₀ T p).message (bondTables A tagDim leafMat N B uX bX) a) ≠ 0) ↔
      ∃ y : ℕ → Ch, ChoicesOK tagAt allowed y T p ∧
        read (bondVec N (semB A (leafMats leafMat tagAt y) (A.dim t) T p)) ≠ 0 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨y, h, rfl⟩ := exists_compOf tagAt allowed c₀ T p a
    exact ⟨y, h, by rwa [message_compOf tagAt allowed c₀ hb y T p t h hT hfit] at ha⟩
  · rintro ⟨y, h, hy⟩
    exact ⟨compOf tagAt allowed c₀ y T p h, by rwa [message_compOf tagAt allowed c₀ hb y T p t h hT hfit]⟩

end DTree

end SymPlGH.Evaluation.Odd.Record
