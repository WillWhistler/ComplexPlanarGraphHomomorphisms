module

public import SymPlGH.Paper.Section14PlusDiscFamilySafeFacts

/-!
# The top label of a key of Rule 1 read off its local label and the codes of its discs (proof of Lemma 14.36)

Where the value of a key of Rule 1 does not vanish, the condition of `rule1Lam` holds, so its list is the list at the
top of its arrangement times the twisted top of its local tensor (`g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`). The lists of the holes
are the top labels of the keys of the discs of the body, read off their codes at their stations, and the rest of the
arrangement and the labels of `Λ'` are functions of the local label. So the list of the key is the function `c1TopK`
of the local label and of the codes of the discs of the body at their stations (`SafeC1Facts.kk_eq`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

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

variable {r : ℕ} (dir : Fin r → M.PRow) (topC : Fin r → R.Perms)
  (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  {Λs : Type} (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
  (condOf : Λs → (Fin (decodeArr S l₀ t₀).2.2.holes → Fin r) → Prop)

set_option hygiene false in
local notation "𝐤" => (decodeArr S l₀ t₀).2.2.holes

/-- **The list of a key of Rule 1 at a local label and directions**: the list at the top of the items of `(l, κ)` (the
lists of the directions at the holes) times the top of `Λ'` at the labels of `l`, moved by the twist of the key. -/
def c1TopK (l : Λs) (κ : Fin 𝐤 → Fin r) : R.Perms :=
  rTop T act (tailL l) ρ (c1ItemsK dir topC l₀ t₀ itemsL l κ) *
    act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (Expr.top Λ' (μΛF l))

variable {Z : Type} (dom : Z → Prop) (val : Z → M.PRow) (μΛ : Z → Expr.Labels R.Perms readers Λ') (kk : Z → R.Perms)
  (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)
  (fill : Z → (decodeArr S l₀ t₀).2.2.Filling readers R.Perms) (loc : Z → Λs)
  (innerV : Fin 𝐤 → Fin M.blocks → Z → M.PRow) (innerTop : Fin 𝐤 → Z → R.Perms)
  (code : Fin 𝐤 → Fin M.blocks → Z → Fin r)
  (ok : Fin 𝐤 → Fin M.blocks → Prop)

variable {ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc innerV
  innerTop code ok}

/-- **The list of a key of Rule 1 is read off its local label and the codes of the discs of its body at their
stations**, where its value does not vanish (the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`). -/
theorem SafeC1Facts.kk_eq
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (hne : val z ≠ 0) :
    kk z = c1TopK T act dir topC ρ l₀ t₀ Λ' μΛF itemsL tailL (loc z)
      (fun j => code j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z) := by
  have hJ : ∀ j, innerV j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z ≠ 0 := fun j h0 => hne (F.zero hz ⟨j, h0⟩)
  have ho := F.hvisit z hz hne
  have hc : c1Cond (laws := laws) T mat A act ρ l₀ t₀ Λ' μΛ kk lab z := by
    by_contra hc
    apply hne
    have hc' := hc
    unfold c1Cond at hc'
    rw [F.hval z hz]
    unfold rule1Lam
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
    rfl
  obtain ⟨hμ, -, htl⟩ := F.hdec z hz
  have htop := (topList_leftOf_of_rel T mat A hreaders act ρ l₀ t₀ (lab z) _ _
    (c1Rel_canon (M := M) T hreaders ρ l₀ t₀ (lab z)) hc.2.1).1
  have hom := (omEq_rTree T hreaders act _ ρ c 1 1 _ _ (F.omEq hz ho hJ)).2.1
  unfold c1TopK
  rw [hc.2.2, htop, hom, htl, hμ]

end Lifted

end SymPlGH.Paper.Section14Record
