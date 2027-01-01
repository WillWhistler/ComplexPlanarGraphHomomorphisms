module

public import SymPlGH.Paper.Section14PlusC1BankFm
public import SymPlGH.Paper.Section14PlusDiscC1CondReduced
public import SymPlGH.Paper.Section14PlusDiscFamilySafeFacts

/-!
# The facts `hgiven` and `hstep` of a key of Rule 1 from the members of a family (proof of Lemma 14.36)

With the facts of a key of Rule 1 restricted to the earlier stations (`SafeC1Facts`, at the condition `c1CondOf`), when
every local matrix of `Λ'` at the labels of a local label is a nonzero multiple of a matrix `Lm l`, the set of the
nonzero values is the union of the pieces of the symbolic pieces `c1KeySymM` at `Lm` and the reduced condition, those
using a later row dropped (`safeC1_given_sym`), and every nonzero value is a nonzero multiple of the direction of the
code `c1ChainLineM` at `Lm` and the reduced condition (`safeC1_step_M`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

variable {r : ℕ} {dir : Fin r → M.PRow} {topC : Fin r → R.Perms}
  {ρ : H} {c : Fin M.blocks} {l₀ : List (ArrItem n)} {t₀ : List (List (Fin n))}
  {u : List (Fin n)} {Λ' : Expr S u (decodeArr S l₀ t₀).1}
  {Λs : Type} {μΛF : Λs → Expr.Labels R.Perms readers Λ'} {itemsL : Λs → List 𝐈} {tailL : Λs → 𝐓𝐥}

set_option hygiene false in
local notation "𝐤" => (decodeArr S l₀ t₀).2.2.holes

/-- The pieces of a key of Rule 1 depend on its map only. -/
theorem c1KeyPieces_congr_fm [Fintype Λs] {condOf condOf' : Λs → (Fin 𝐤 → Fin r) → Prop}
    (h : ∀ l κ, c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ =
      c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf' l κ)
    (idxL : Λs → ℕ) (idxD : Fin 𝐤 → Fin M.blocks → Fin r → ℕ) :
    c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD =
      c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf' idxL idxD := by
  unfold c1KeyPieces
  congr 1
  exact List.filter_congr fun p _ => by rw [h p.1 p.2]

variable {Z : Type} {dom : Z → Prop} {val : Z → M.PRow} {μΛ : Z → Expr.Labels R.Perms readers Λ'} {kk : Z → R.Perms}
  {lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms}
  {fill : Z → (decodeArr S l₀ t₀).2.2.Filling readers R.Perms} {loc : Z → Λs}
  {innerV : Fin 𝐤 → Fin M.blocks → Z → M.PRow} {innerTop : Fin 𝐤 → Z → R.Perms}
  {code : Fin 𝐤 → Fin M.blocks → Z → Fin r} {ok : Fin 𝐤 → Fin M.blocks → Prop}

/-- **The fact `hgiven` of a key of Rule 1 at the members of a family**: where every local matrix of `Λ'` is a nonzero
multiple of `Lm l`, the set of the nonzero values is the union of the pieces of the symbolic pieces at `Lm` and the
reduced condition, with the index maps `idxL'`, `idxD'`, those using a later row dropped. -/
theorem safeC1_given_sym [Fintype Λs] (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL
      (fun x _ => c1CondOf laws T mat A act ρ l₀ t₀ Λ' μΛF itemsL tailL x) dom val μΛ kk lab fill loc innerV innerTop
      code ok)
    (Lm : Λs → M.LMat)
    (hLm : ∀ l, ∃ a : L.K, a ≠ 0 ∧
      ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' (μΛF l) 1 1) = a • Lm l)
    (encL : Λs → ℕ) (idxL' : ℕ → ℕ) (idxD' : ℕ × ℕ × ℕ → ℕ) (Rl : ℕ → Z → Prop) (cut : ℕ)
    (hlabel : ∀ l, idxL' (encL l) < cut)
    (hearlier : ∀ (j : Fin 𝐤) (b : Fin M.blocks) (κ : Fin r), idxD' ((j : ℕ), (b : ℕ), (κ : ℕ)) < cut ↔ ok j b)
    (hL : ∀ l z, Rl (idxL' (encL l)) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j b, ok j b → ∀ (κ : Fin r) z, Rl (idxD' ((j : ℕ), (b : ℕ), (κ : ℕ))) z ↔
      dom z ∧ innerV j b z ≠ 0 ∧ code j b z = κ) :
    let pcs := safeC1Pieces cut
      ((c1KeySymM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL
        (fun x _ => c1CondOfR laws T mat A act ρ itemsL tailL x) Lm encL).map (c1SymPiece idxL' idxD'))
    (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ i ∈ pc.2, i < cut) ∧
    ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ i ∈ pc.2, Rl i z := by
  have h := F.pieces Rl (fun l => idxL' (encL l)) (fun j b κ => idxD' ((j : ℕ), (b : ℕ), (κ : ℕ))) cut hlabel
    hearlier hL hD
  rw [c1KeyPieces_congr_fm (fun l κ => c1Fm_condOf_eq_condR (ML := ML) (ρ := ρ) (c := c) (l₀ := l₀) (t₀ := t₀) (Λ' := Λ') (hA := hA) (hT := hT) (dir := dir) (topC := topC) (μΛF := μΛF) (itemsL := itemsL) (tailL := tailL) (l := l) (κ := κ)),
    c1KeyPieces_eq_sym hLm encL idxL' idxD'] at h
  exact h

/-- **The fact `hstep` of a key of Rule 1 at the members of a family**: every nonzero value is a nonzero multiple of
the direction of the code computed by the chain at `Lm` and the reduced condition, from codes agreeing with the codes
of the keys at the stations of the actual chain. -/
theorem safeC1_step_M [NeZero r] (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL
      (fun x _ => c1CondOf laws T mat A act ρ l₀ t₀ Λ' μΛF itemsL tailL x) dom val μΛ kk lab fill loc innerV innerTop
      code ok)
    (Lm : Λs → M.LMat)
    (hLm : ∀ l, ∃ a : L.K, a ≠ 0 ∧
      ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' (μΛF l) 1 1) = a • Lm l)
    (hrange : ∀ z, dom z → lineDir L.K (val z) ∈ Set.range dir) {z : Z} (hz : dom z) (hne : val z ≠ 0)
    (cs : Fin 𝐤 → Fin M.blocks → Fin r)
    (hcs : ∀ j, cs j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) = code j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z) :
    ∃ a : L.K, a ≠ 0 ∧
      val z = a • dir (c1ChainLineM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL
        (fun x _ => c1CondOfR laws T mat A act ρ itemsL tailL x) Lm (loc z) cs) := by
  obtain ⟨-, a, ha, hv⟩ := F.step hrange hz hne cs hcs
  obtain ⟨b, hb, hl⟩ := hLm (loc z)
  refine ⟨a, ha, ?_⟩
  rw [hv, ← c1ChainLine_eq_M hb hl]
  unfold c1ChainLine
  rw [c1Fm_condOf_eq_condR (ML := ML) (ρ := ρ) (c := c) (l₀ := l₀) (t₀ := t₀) (Λ' := Λ') (hA := hA) (hT := hT) (dir := dir) (topC := topC) (μΛF := μΛF) (itemsL := itemsL) (tailL := tailL)]

end SymPlGH.Paper.Section14Record
