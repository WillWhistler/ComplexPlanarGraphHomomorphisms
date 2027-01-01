module

public import SymPlGH.Paper.Section14PlusDiscC1Given

/-!
# The facts of a key of Rule 1 at the tuples (Lemma 14.50, in the proof of Lemma 14.36)

At a key of Rule 1 with right lift `ρ`, station `c`, local tensor in its port `Λ'` and the arrangement of the code
`(l₀, t₀)` of its body, and at the labels `μΛ z` of `Λ'`, the list `kk z`, the local labels `lab z` and the filling
`fill z` of the arrangement at the tuples `z`:

* `C1InnerValsHyp`: the value of the key of the disc `j` of the body at the station `b` is the station row of the disc
  `j` of the filling at its lift (`c1HoleRows`);
* `C1InnerTopsHyp`: the top label of the key of the disc `j` is the list of the disc `j` in the local labels;
* `C1DecodeHyp`: the labels of `Λ'`, the legs (items with their holes erased) and the last leg are functions of the
  local label `loc z`;
* `c1Cond`, `C1CondIffHyp`: the condition of `rule1Lam` is read off the local label and the codes of the keys of the
  discs of the body at their stations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

/-- The items with the lists and left blocks of their holes erased (the legs and the shape). -/
def eraseHoles (rl : List 𝐈) : List 𝐈 := setHolesF (fun _ => (1, fun _ => none)) 0 rl

variable {Z : Type} (dom : Z → Prop) (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  (μΛ : Z → Expr.Labels R.Perms readers Λ') (kk : Z → R.Perms)
  (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)
  (fill : Z → (decodeArr S l₀ t₀).2.2.Filling readers R.Perms)

/-- **The values of the keys of the discs of the body** (the discs `j` of the arrangement, from the left, at every
station `b`): the station row of the disc `j` of the filling at its lift (the left lift of the fronts to its right). -/
def C1InnerValsHyp (innerV : Fin (decodeArr S l₀ t₀).2.2.holes → Fin M.blocks → Z → M.PRow) : Prop :=
  ∀ z, dom z → ∀ j b, innerV j b z = c1HoleRows ML T mat A hreaders ρ l₀ t₀ (lab z) (fill z) j b

/-- **The top labels of the keys of the discs of the body** are the lists of the discs in the local labels. -/
def C1InnerTopsHyp (innerTop : Fin (decodeArr S l₀ t₀).2.2.holes → Z → R.Perms) : Prop :=
  ∀ z, dom z → ∀ j, innerTop j z = (holeGR (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))).getD j 1

/-- **The local data are functions of the local label** `loc z`: the labels of `Λ'`, the legs of the arrangement
with their labels and numbers (the items with their holes erased) and the last leg. -/
def C1DecodeHyp {Λs : Type} (loc : Z → Λs) (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈)
    (tailL : Λs → 𝐓𝐥) : Prop :=
  ∀ z, dom z → μΛ z = μΛF (loc z) ∧ eraseHoles (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)) = itemsL (loc z) ∧
    c1RTailOf l₀ t₀ (lab z) = tailL (loc z)

/-- The condition of `rule1Lam` at a tuple. -/
def c1Cond (z : Z) : Prop :=
  R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' (μΛ z) ∧
    C1Front.ListsAgree laws T mat A readers act ρ (decodeArr S l₀ t₀).2.2 (lab z) ∧
    kk z = (decodeArr S l₀ t₀).2.2.topList (lab z) *
      act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (Expr.top Λ' (μΛ z))

/-- **The condition of `rule1Lam` is read off the local label and the codes of the keys of the discs of the body at
their stations**, where the values of these keys do not vanish. -/
def C1CondIffHyp {r : ℕ} {Λs : Type} (loc : Z → Λs) (condOf : Λs → (Fin (decodeArr S l₀ t₀).2.2.holes → Fin r) → Prop)
    (innerV : Fin (decodeArr S l₀ t₀).2.2.holes → Fin M.blocks → Z → M.PRow)
    (code : Fin (decodeArr S l₀ t₀).2.2.holes → Fin M.blocks → Z → Fin r) : Prop :=
  ∀ z, dom z → (∀ j, innerV j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z ≠ 0) →
    (c1Cond (laws := laws) T mat A act ρ l₀ t₀ Λ' μΛ kk lab z ↔
      condOf (loc z) fun j => code j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z)

end Lifted

end SymPlGH.Paper.Section14Record
