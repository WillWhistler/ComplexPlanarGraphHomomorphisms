module

public import SymPlGH.Paper.Section14PlusDiscC1CondFactor
public import SymPlGH.Paper.Section14Rule2Lemma
public import SymPlGH.Paper.Section14PlusDiscC1KeyData
public import SymPlGH.Paper.Section14PlusDiscC1Key

/-!
# The condition of the map of Rule 1 without the local tensor (Lemma 14.50, in the proof of Lemma 14.36)

The value of a term vanishes at labels that are not consistent at a lift (`typedVal_eq_zero_of_not_consistent`). So
the map `rule1Map` of Rule 1 vanishes where the labels of the local tensor `Λ'` are not consistent, and the map
`Λ_𝐥 = rule1Lam` is the map `rule1Map` where the lists of the arrangement compose and the list of the disc is the
product of the list of the arrangement and of `Λ'`, zero elsewhere (`rule1Lam_eq_condR`): the consistency of `Λ'` is
carried by the map itself. This condition is read off the local label through the legs alone
(`c1CondR_iff_of_decode`, `c1CondIffHypR_of_decode`).

* `c1CondR`, `C1CondIffHypR`: the condition without the local tensor, and its reading off the local label;
* `rule1Lam_eq_condR`: **`Λ_𝐥` is `rule1Map` where the reduced condition holds, zero elsewhere**;
* `c1CondIffHypR_of_decode`: **the reduced condition is `rLegsOK` at the local label**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section CastOut

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {X : Type}

/-- **A function of an expression and its labels does not see a cast of the output word** (`castOut`): the local tensor
`c1KeyLam` of a key, read on the source of the decoded arrangement, has the values of the local tensor itself. -/
theorem castOut_apply {u w w' : List (Fin n)} (h : w = w') (e : Expr S u w) (μ : Expr.Labels G readers e)
    (F : ∀ {w : List (Fin n)} (e : Expr S u w), Expr.Labels G readers e → X) :
    F (castOut h e) (castOutLab h e μ) = F e μ := by
  subst h
  rfl

end CastOut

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

omit [Group H] in
/-- The composite step at the zero local matrix is zero. -/
theorem compPL_zero (v : List (Fin R.letters)) : compPL (M := M) v 0 = 0 := by
  refine LinearMap.ext fun G => funext fun p => funext fun o => funext fun q => ?_
  simp [compPL, MoritaLines.compP]

variable {ML T mat A hreaders act}

/-- **The map of Rule 1 vanishes where the labels of the local tensor are not consistent.** -/
theorem rule1Map_eq_zero_of_not_consistent (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (c : Fin M.blocks) {u w v : List (Fin n)} (Λ' : Expr S u w) (μΛ : Expr.Labels R.Perms readers Λ')
    (F : C1Front S w v) (lab : F.Local readers R.Perms)
    (hn : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' μΛ) :
    rule1Map ML T mat A readers hreaders act ρ c Λ' μΛ F lab = 0 := by
  unfold rule1Map
  rw [typedVal_eq_zero_of_not_consistent hA hT _ ρ Λ' μΛ 1 1 hn, lmatM_zero, compPL_zero]
  exact LinearMap.zero_compMultilinearMap _

open Classical in
/-- **`Λ_𝐥` is `rule1Map` where the reduced condition holds, zero elsewhere** (Lemma 14.50): where the lists of the
arrangement compose and the list of the disc is the product of the list of the arrangement and of `Λ'`; the
consistency of the labels of `Λ'` is carried by `rule1Map`, which vanishes without it. -/
theorem rule1Lam_eq_condR (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (c : Fin M.blocks)
    {u w v : List (Fin n)} (Λ' : Expr S u w) (μΛ : Expr.Labels R.Perms readers Λ') (k : R.Perms) (F : C1Front S w v)
    (lab : F.Local readers R.Perms) :
    rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ k F lab =
      if C1Front.ListsAgree laws T mat A readers act ρ F lab ∧
          k = F.topList lab * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ) then
        rule1Map ML T mat A readers hreaders act ρ c Λ' μΛ F lab
      else 0 := by
  unfold rule1Lam
  by_cases hL : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' μΛ
  · simp only [hL, true_and]
  · simp only [hL, false_and, ite_false]
    split_ifs
    · exact (rule1Map_eq_zero_of_not_consistent hA hT ρ c Λ' μΛ F lab hL).symm
    · rfl

variable (T mat A hreaders act)

variable {Z : Type} (dom : Z → Prop) (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  (μΛ : Z → Expr.Labels R.Perms readers Λ') (kk : Z → R.Perms)
  (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)

variable (laws) in
/-- **The reduced condition of the map of Rule 1** at a tuple: the lists of the arrangement compose and the list of
the disc is the product of the list of the arrangement and of `Λ'`. -/
def c1CondR (z : Z) : Prop :=
  C1Front.ListsAgree laws T mat A readers act ρ (decodeArr S l₀ t₀).2.2 (lab z) ∧
    kk z = (decodeArr S l₀ t₀).2.2.topList (lab z) *
      act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (Expr.top Λ' (μΛ z))

variable (laws) in
/-- **The reduced condition is read off the local label** `loc z` on the domain. -/
def C1CondIffHypR {Λs : Type} (loc : Z → Λs) (condOf : Λs → Prop) : Prop :=
  ∀ z, dom z → (c1CondR laws T mat A act ρ l₀ t₀ Λ' μΛ kk lab z ↔ condOf (loc z))

variable (laws) in
/-- **The reduced condition at a local label**: the legs at consistent labels. -/
def c1CondOfR {Λs : Type} (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥) (x : Λs) : Prop :=
  rLegsOK laws T mat A act (tailL x) ρ (itemsL x)

/-- **The reduced condition is `rLegsOK` at the local label** (the fact `C1CondIffHypR`): where the local data are
functions of the local label (`C1DecodeHyp`), the tensor products of the arrangement compose and the list of the disc
is the product of the list of the arrangement and of `Λ'`. -/
theorem c1CondIffHypR_of_decode {Λs : Type} (loc : Z → Λs) (μΛF : Λs → Expr.Labels R.Perms readers Λ')
    (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
    (hdec : C1DecodeHyp T hreaders dom ρ l₀ t₀ Λ' μΛ lab loc μΛF itemsL tailL)
    (htens : ∀ z, dom z → c1TensorsAgree T act ρ (decodeArr S l₀ t₀).2.2 (lab z))
    (hk : ∀ z, dom z → kk z = (decodeArr S l₀ t₀).2.2.topList (lab z) *
      act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (Expr.top Λ' (μΛ z))) :
    C1CondIffHypR laws T mat A act dom ρ l₀ t₀ Λ' μΛ kk lab loc (c1CondOfR laws T mat A act ρ itemsL tailL) := by
  intro z hz
  obtain ⟨-, hit, htl⟩ := hdec z hz
  have hlegs : c1LegsAgree laws T mat A act ρ (decodeArr S l₀ t₀).2.2 (lab z) ↔
      rLegsOK laws T mat A act (tailL (loc z)) ρ (itemsL (loc z)) := by
    rw [legsAgree_iff_rLegsOK T mat A hreaders act ρ l₀ t₀ (lab z) _ _
      (c1Rel_canon (M := M) T hreaders ρ l₀ t₀ (lab z)), ← rLegsOK_eraseHoles, hit, htl]
  unfold c1CondR c1CondOfR
  rw [listsAgree_iff_tensors_legs, hlegs]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨htens z hz, h⟩, hk z hz⟩⟩

variable {T mat A hreaders act} in
/-- **The map of a key of Rule 1 at the condition with the local tensor is the map at the reduced condition**: where
the labels `μΛF l` of `Λ'` are not consistent the local matrix vanishes, so the consistency of `Λ'` may be dropped
from the condition of `c1Fm` (`c1CondOf` against `c1CondOfR`, which reads the legs alone). -/
theorem c1Fm_condOf_eq_condR (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {r : ℕ} (dir : Fin r → M.PRow)
    (topC : Fin r → R.Perms) {Λs : Type} (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈)
    (tailL : Λs → 𝐓𝐥) (l : Λs) (κ : Fin (decodeArr S l₀ t₀).2.2.holes → Fin r) :
    c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL
        (fun x _ => c1CondOf laws T mat A act ρ l₀ t₀ Λ' μΛF itemsL tailL x) l κ =
      c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL
        (fun x _ => c1CondOfR laws T mat A act ρ itemsL tailL x) l κ := by
  unfold c1Fm
  by_cases hL : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' (μΛF l)
  · split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.1.2, h1.2⟩ h2
    · exact absurd ⟨⟨hL, h2.1⟩, h2.2⟩ h1
    · rfl
  · have hn : ¬ c1CondOf laws T mat A act ρ l₀ t₀ Λ' μΛF itemsL tailL l := fun h => hL h.1
    split_ifs with h1 h2
    · exact absurd h1.1 hn
    · exact absurd h1.1 hn
    · rw [typedVal_eq_zero_of_not_consistent hA hT _ ρ Λ' (μΛF l) 1 1 hL, lmatM_zero, compPL_zero]
      exact (LinearMap.zero_compMultilinearMap _).symm
    · rfl

end Lifted

end SymPlGH.Paper.Section14Record
