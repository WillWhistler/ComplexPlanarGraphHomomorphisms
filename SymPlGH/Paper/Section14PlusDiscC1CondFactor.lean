module

public import SymPlGH.Paper.Section14PlusDiscC1Hyps

/-!
# The condition of the map of Rule 1 read off the local label (Lemma 14.50, in the proof of Lemma 14.36)

The map `Λ_𝐥` of Rule 1 is zero where the lists do not compose (Lemma 14.50). The condition of `rule1Lam` splits into
the tensor products of the arrangement, whose lists compose at the top labels of their parts, and the legs of the
arrangement at consistent labels (`listsAgree_iff_tensors_legs`). The legs are read off the reduced items of the
arrangement (`legsAgree_iff_rLegsOK`), and there they do not depend on the lists and left blocks of the holes
(`rLegsOK_setHolesF`). So, where the labels of `Λ'`, the legs and the last leg are functions of the local label and the
tensor products and the list of the disc compose, the condition is a function of the local label
(`c1Cond_iff_of_decode`, `c1CondIffHyp_of_decode`).

* `c1TensorsAgree`, `c1LegsAgree`: the tensor clauses and the leg clauses of `C1Front.ListsAgree`;
* `listsAgree_iff_tensors_legs`: **the lists agree exactly where the tensor products and the legs agree**;
* `rLegsOK`: the legs of reduced items at consistent labels, each at its lift;
* `legsAgree_iff_rLegsOK`: **the legs of an arrangement of a code agree exactly where those of its reduced items do**;
* `c1CondOf`, `c1Cond_iff_of_decode`: **the condition of the map of Rule 1 is a function of the local label**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

/-! ## The tensor clauses and the leg clauses -/

/-- **The tensor products of an arrangement compose** at the right offset `ρ`: at every tensor product the list of the
local labels is the product `top F₁ · act t (top F₂)` of the lists of its parts. -/
def c1TensorsAgree : H → ∀ {u v : List (Fin n)} (F : C1Front S u v), F.Local readers R.Perms → Prop
  | _, _, _, .disc _ _, _ => True
  | _, _, _, .leg _, _ => True
  | ρ, _, _, .tensor (u := u) (v := v) (v' := v') F₁ F₂, lab =>
      c1TensorsAgree (leftLift T.σ v' ρ) F₁ lab.2.1 ∧ c1TensorsAgree ρ F₂ lab.2.2 ∧
        lab.1 = F₁.topList lab.2.1 * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (F₂.topList lab.2.2)

variable (laws) in
/-- **The legs of an arrangement are at consistent labels** at the right offset `ρ`, each at its lift. -/
def c1LegsAgree : H → ∀ {u v : List (Fin n)} (F : C1Front S u v), F.Local readers R.Perms → Prop
  | _, _, _, .disc _ _, _ => True
  | ρ, _, _, .leg E, lab => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E lab.1
  | ρ, _, _, .tensor (v' := v') F₁ F₂, lab =>
      c1LegsAgree (leftLift T.σ v' ρ) F₁ lab.2.1 ∧ c1LegsAgree ρ F₂ lab.2.2

/-- **The lists of an arrangement agree exactly where its tensor products compose and its legs are at consistent
labels.** -/
theorem listsAgree_iff_tensors_legs : ∀ (ρ : H) {u v : List (Fin n)} (F : C1Front S u v)
    (lab : F.Local readers R.Perms),
    C1Front.ListsAgree laws T mat A readers act ρ F lab ↔
      c1TensorsAgree T act ρ F lab ∧ c1LegsAgree laws T mat A act ρ F lab
  | _, _, _, .disc _ _, _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | _, _, _, .leg _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | ρ, _, _, .tensor (v' := v') F₁ F₂, lab => by
      have ih₁ := listsAgree_iff_tensors_legs (leftLift T.σ v' ρ) F₁ lab.2.1
      have ih₂ := listsAgree_iff_tensors_legs ρ F₂ lab.2.2
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨(ih₁.mp h₁).1, (ih₂.mp h₂).1, h₃⟩, (ih₁.mp h₁).2, (ih₂.mp h₂).2⟩
      · rintro ⟨⟨t₁, t₂, t₃⟩, l₁, l₂⟩
        exact ⟨ih₁.mpr ⟨t₁, l₁⟩, ih₂.mpr ⟨t₂, l₂⟩, t₃⟩

/-! ## The legs of reduced items -/

variable (laws) in
/-- **The legs of reduced items at consistent labels** at the right lift `ρ`: every leg at the lift of the items to its
right, and the last leg at `ρ`. -/
def rLegsOK (tl : 𝐓𝐥) (ρ : H) : List 𝐈 → Prop
  | [] => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (idE S tl.1) tl.2.1
  | .hole _ _ _ _ :: l => rLegsOK tl ρ l
  | .leg ws lab _ :: l =>
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ((rPerm T tl l)⁻¹ * ρ) (idE S ws) lab ∧
        rLegsOK tl ρ l

/-- **The legs of an arrangement of a code are at consistent labels exactly where those of its reduced items are.** -/
theorem legsAgree_iff_rLegsOK : ∀ (ρ : H) (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (rl : List 𝐈) (tl : 𝐓𝐥),
    C1Rel (M := M) T hreaders ρ l t lab rl tl →
      (c1LegsAgree laws T mat A act ρ (decodeArr S l t).2.2 lab ↔ rLegsOK laws T mat A act tl ρ rl)
  | ρ, [], t, lab, rl, tl, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact Iff.rfl
  | ρ, .hole u v _ _ :: l, t, lab, rl, tl, h => by
      obtain ⟨rl', rfl, h'⟩ := h
      have ih := legsAgree_iff_rLegsOK ρ l t lab.2.2 rl' tl h'
      change (True ∧ c1LegsAgree laws T mat A act ρ (decodeArr S l t).2.2 lab.2.2) ↔ rLegsOK laws T mat A act tl ρ rl'
      rw [ih, true_and]
  | ρ, .leg ws _ :: l, t, lab, rl, tl, h => by
      obtain ⟨rl', rfl, h'⟩ := h
      have ih := legsAgree_iff_rLegsOK ρ l t lab.2.2 rl' tl h'
      obtain ⟨-, e2⟩ := rPort_rPerm_of_rel T hreaders ρ l t lab.2.2 rl' tl h'
      change (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
          (leftLift T.σ (decodeArr S l t).2.1 ρ) (idE S ws) lab.2.1.1 ∧
          c1LegsAgree laws T mat A act ρ (decodeArr S l t).2.2 lab.2.2) ↔
        (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ((rPerm T tl rl')⁻¹ * ρ) (idE S ws)
          lab.2.1.1 ∧ rLegsOK laws T mat A act tl ρ rl')
      rw [ih, e2]
      rfl

/-- New lists and left blocks at the holes do not change the permutation of the front of reduced items. -/
theorem rPerm_setHolesF (tl : 𝐓𝐥) (f : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) :
    ∀ (m : ℕ) (rl : List 𝐈), rPerm T tl (setHolesF f m rl) = rPerm T tl rl
  | _, [] => rfl
  | m, .hole _ _ _ _ :: l => congrArg (· * _) (rPerm_setHolesF tl f (m + 1) l)
  | m, .leg _ _ _ :: l => congrArg (· * _) (rPerm_setHolesF tl f m l)

/-- **The legs of reduced items do not read the lists and left blocks of their holes.** -/
theorem rLegsOK_setHolesF (tl : 𝐓𝐥) (ρ : H) (f : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) :
    ∀ (m : ℕ) (rl : List 𝐈), rLegsOK laws T mat A act tl ρ (setHolesF f m rl) ↔ rLegsOK laws T mat A act tl ρ rl
  | _, [] => Iff.rfl
  | m, .hole _ _ _ _ :: l => rLegsOK_setHolesF tl ρ f (m + 1) l
  | m, .leg ws lab tw :: l => by
      change (_ ∧ rLegsOK laws T mat A act tl ρ (setHolesF f m l)) ↔ (_ ∧ rLegsOK laws T mat A act tl ρ l)
      rw [rLegsOK_setHolesF tl ρ f m l, rPerm_setHolesF T tl f m l]

/-- The legs of reduced items with their holes erased are those of the items. -/
theorem rLegsOK_eraseHoles (tl : 𝐓𝐥) (ρ : H) (rl : List 𝐈) :
    rLegsOK laws T mat A act tl ρ (eraseHoles rl) ↔ rLegsOK laws T mat A act tl ρ rl :=
  rLegsOK_setHolesF T mat A act tl ρ _ 0 rl

/-! ## The condition as a function of the local label -/

variable {Z : Type} (dom : Z → Prop) (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  (μΛ : Z → Expr.Labels R.Perms readers Λ') (kk : Z → R.Perms)
  (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)

variable (laws) in
/-- **The condition of the map of Rule 1 at a local label** `v`, from the labels `μΛF v` of `Λ'`, the items `itemsL v`
with their holes erased and the last leg `tailL v`: `Λ'` at consistent labels and the legs at consistent labels. -/
def c1CondOf {Λs : Type} (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
    (v : Λs) : Prop :=
  R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' (μΛF v) ∧
    rLegsOK laws T mat A act (tailL v) ρ (itemsL v)

/-- **The condition of the map of Rule 1 is a function of the local label** (Lemma 14.50: `Λ_𝐥` is zero where the lists
do not compose): where the labels of `Λ'`, the legs and the last leg are functions of the local label `loc z`
(`C1DecodeHyp`), the tensor products of the arrangement compose at the local labels, and the list of the disc is the
product of the list of the arrangement and of `Λ'` (the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`), the condition of `rule1Lam`
holds exactly where `c1CondOf` holds at the local label. -/
theorem c1Cond_iff_of_decode {Λs : Type} (loc : Z → Λs) (μΛF : Λs → Expr.Labels R.Perms readers Λ')
    (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
    (hdec : C1DecodeHyp T hreaders dom ρ l₀ t₀ Λ' μΛ lab loc μΛF itemsL tailL)
    (htens : ∀ z, dom z → c1TensorsAgree T act ρ (decodeArr S l₀ t₀).2.2 (lab z))
    (hk : ∀ z, dom z → kk z = (decodeArr S l₀ t₀).2.2.topList (lab z) *
      act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (Expr.top Λ' (μΛ z))) :
    ∀ z, dom z → (c1Cond (laws := laws) T mat A act ρ l₀ t₀ Λ' μΛ kk lab z ↔
      c1CondOf laws T mat A act ρ l₀ t₀ Λ' μΛF itemsL tailL (loc z)) := by
  intro z hz
  obtain ⟨hμ, hit, htl⟩ := hdec z hz
  have hlegs : c1LegsAgree laws T mat A act ρ (decodeArr S l₀ t₀).2.2 (lab z) ↔
      rLegsOK laws T mat A act (tailL (loc z)) ρ (itemsL (loc z)) := by
    rw [legsAgree_iff_rLegsOK T mat A hreaders act ρ l₀ t₀ (lab z) _ _
      (c1Rel_canon (M := M) T hreaders ρ l₀ t₀ (lab z)), ← rLegsOK_eraseHoles, hit, htl]
  unfold c1CondOf c1Cond
  rw [listsAgree_iff_tensors_legs, hlegs, ← hμ]
  exact ⟨fun h => ⟨h.1, h.2.1.2⟩, fun h => ⟨h.1, ⟨htens z hz, h.2⟩, hk z hz⟩⟩

/-- **The fact `C1CondIffHyp` from the decoding of the local data** (Lemma 14.50, in the proof of Lemma 14.36): under
the hypotheses of `c1Cond_iff_of_decode`, the condition of `rule1Lam` is read off the local label alone, at every
inner value and every code. -/
theorem c1CondIffHyp_of_decode {r : ℕ} {Λs : Type} (loc : Z → Λs) (μΛF : Λs → Expr.Labels R.Perms readers Λ')
    (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
    (hdec : C1DecodeHyp T hreaders dom ρ l₀ t₀ Λ' μΛ lab loc μΛF itemsL tailL)
    (htens : ∀ z, dom z → c1TensorsAgree T act ρ (decodeArr S l₀ t₀).2.2 (lab z))
    (hk : ∀ z, dom z → kk z = (decodeArr S l₀ t₀).2.2.topList (lab z) *
      act (nodeTwist T.σ (decodeArr S l₀ t₀).1 (decodeArr S l₀ t₀).2.1 ρ) (Expr.top Λ' (μΛ z)))
    (innerV : Fin (decodeArr S l₀ t₀).2.2.holes → Fin M.blocks → Z → M.PRow)
    (code : Fin (decodeArr S l₀ t₀).2.2.holes → Fin M.blocks → Z → Fin r) :
    C1CondIffHyp T mat A hreaders act dom ρ c l₀ t₀ Λ' μΛ kk lab loc
      (fun v _ => c1CondOf laws T mat A act ρ l₀ t₀ Λ' μΛF itemsL tailL v) innerV code :=
  fun z hz _ => c1Cond_iff_of_decode T mat A hreaders act dom ρ l₀ t₀ Λ' μΛ kk lab loc μΛF itemsL tailL hdec htens hk
    z hz

end Lifted

end SymPlGH.Paper.Section14Record
