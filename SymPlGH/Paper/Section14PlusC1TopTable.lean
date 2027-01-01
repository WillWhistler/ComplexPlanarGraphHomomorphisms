module

public import SymPlGH.Paper.Section14PlusC1TopDecode

/-!
# The table of the list of a key of Rule 1 (proof of Lemma 14.36)

The list of a key of Rule 1 is `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ` (Lemma 14.45, NR3). The table `c1TopTab` computes it from a
local label, the codes of all the candidate keys inside (hole by hole, station by station) and a table `g` of the lists
of `Λ'` at the local labels: the list at the top of the items of the local label with the lists of the codes read off
by the chain at their holes, times the twisted list of `g` at the local label. Where the value of the key does not
vanish and `g` is the list of `Λ'` at the local label of the tuple, it is the list of the key (`SafeC1Facts.kk_eq_tab`).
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

variable {r : ℕ} [NeZero r] (dir : Fin r → M.PRow) (topC : Fin r → R.Perms)
  (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {Λs : Type} (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)

set_option hygiene false in
local notation "𝐤" => (decodeArr S l₀ t₀).2.2.holes

/-- **The table of the list of a key of Rule 1**: at a local label `l`, the codes `cs` of all the candidate keys
inside and the table `g` of the lists of `Λ'`, the list at the top of the items of `l` with the lists of the codes read
off by the chain at their holes, times the list `g l` moved by the twist of the key. -/
def c1TopTab (g : Λs → R.Perms) (l : Λs) (cs : Fin 𝐤 → Fin M.blocks → Fin r) : R.Perms :=
  rTop T act (tailL l) ρ (c1ItemsK dir topC l₀ t₀ itemsL l
      (c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL l cs)) *
    act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (g l)

variable {u : List (Fin n)} {Λ' : Expr S u (decodeArr S l₀ t₀).1}
  {μΛF : Λs → Expr.Labels R.Perms readers Λ'}
  {condOf : Λs → (Fin (decodeArr S l₀ t₀).2.2.holes → Fin r) → Prop}
  {Z : Type} {dom : Z → Prop} {val : Z → M.PRow} {μΛ : Z → Expr.Labels R.Perms readers Λ'} {kk : Z → R.Perms}
  {lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms}
  {fill : Z → (decodeArr S l₀ t₀).2.2.Filling readers R.Perms} {loc : Z → Λs}
  {innerV : Fin 𝐤 → Fin M.blocks → Z → M.PRow} {innerTop : Fin 𝐤 → Z → R.Perms}
  {code : Fin 𝐤 → Fin M.blocks → Z → Fin r} {ok : Fin 𝐤 → Fin M.blocks → Prop}

variable {ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL}

/-- **The list of a key of Rule 1 is its table** at the local label of a tuple and the codes of all the candidate keys
inside, where its value does not vanish, the codes agree with those of the keys of the discs of the body at their
stations, and the table of the lists of `Λ'` is the list of `Λ'` at the local label (`g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`). -/
theorem SafeC1Facts.kk_eq_tab
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (hne : val z ≠ 0) (cs : Fin 𝐤 → Fin M.blocks → Fin r)
    (hcs : ∀ j, cs j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) = code j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z)
    (g : Λs → R.Perms) (hg : g (loc z) = Expr.top Λ' (μΛF (loc z))) :
    kk z = c1TopTab T hreaders act dir topC ρ c l₀ t₀ itemsL tailL g (loc z) cs := by
  have hJ : ∀ j, innerV j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z ≠ 0 := fun j h0 => hne (F.zero hz ⟨j, h0⟩)
  have ho := F.hvisit z hz hne
  rw [F.kk_eq hz hne]
  unfold c1TopTab c1TopK
  rw [F.codesC hz ho hJ cs hcs, hg]

section Congr

variable {g : Λs → R.Perms}

private def c1tt_top (g : Λs → R.Perms) (l : Λs) (cs : ℕ → Fin M.blocks → Fin r) (k : ℕ) (tw : H) : R.Perms :=
  let κ : Fin k → Fin r := fun j =>
    (c1BuildK T hreaders dir topC ρ c (tailL l) (fun m b => if _ : m < k then cs m b else 0) 0 (itemsL l)).2.getD j 0
  rTop T act (tailL l) ρ (setHolesF (fun m => if h : m < k then (topC (κ ⟨m, h⟩), fun _ => rowBlock (dir (κ ⟨m, h⟩)))
    else (1, fun _ => none)) 0 (itemsL l)) * act tw (g l)

variable (g) in
/-- **A change of code preserving the port, the permutation of the front and the hole count gives the same table of
the list.** -/
theorem c1TopTab_congr_code (l : Λs) (cs : ℕ → Fin M.blocks → Fin r)
    (l₁ : List (ArrItem n)) (t₁ : List (List (Fin n)))
    (hp : (decodeArr S l₀ t₀).1 = (decodeArr S l₁ t₁).1)
    (hv : wordPerm T.σ (decodeArr S l₀ t₀).2.1 = wordPerm T.σ (decodeArr S l₁ t₁).2.1)
    (hh : (decodeArr S l₀ t₀).2.2.holes = (decodeArr S l₁ t₁).2.2.holes) :
    c1TopTab T hreaders act dir topC ρ c l₀ t₀ itemsL tailL g l (fun j b => cs j.val b) =
      c1TopTab T hreaders act dir topC ρ c l₁ t₁ itemsL tailL g l (fun j b => cs j.val b) := by
  have htw : nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ =
      nodeTwist T.σ (decodeArr S l₁ t₁).1 (decodeArr S l₁ t₁).2.1 ρ := by
    simp only [nodeTwist, leftLift, hv, hp]
  exact congrArg₂ (fun k tw => c1tt_top (T := T) (hreaders := hreaders) (act := act) (dir := dir) (topC := topC)
    (ρ := ρ) (c := c) (itemsL := itemsL) (tailL := tailL) g l cs k tw) hh htw

end Congr

end Lifted

end SymPlGH.Paper.Section14Record
