module

public import SymPlGH.Paper.Section17TensorListField

/-! # Lemma 17.29 at occurrences with references, both orientations and every face -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open scoped Matrix BigOperators

section Face

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {dim : Fin n → ℕ} {J : Type} [Fintype J]
  [DecidableEq J] (L : PlanarCounting.Statement.ExactFieldPresentation) (σ : L.K →+* L.K)
  (M : ∀ a, Path J (inp a) → Path J (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K)
  (C : ∀ a, Path J (inp a) → Path J (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)

set_option hygiene false in
local notation "FExpr" => PExpr (A ⊕ A) (inpR inp out) (outR inp out)

/-- Evaluation in the one field agrees with evaluation in complex coordinates,
including the reflected copies. The last two clauses use the outer face first
at a single label and then with the labels averaged. -/
structure ListFaceReadings : Prop where
  atom : ∀ a p q, (M a p q).map L.complexEmbedding = C a p q
  reflected : ∀ a p q, (matRL σ M (.inr a) q p).map L.complexEmbedding = (C a p q)ᴴ
  diagrams : ∀ {u v} (E : FExpr u v),
    (lvalB (matRL σ M) E).map L.complexEmbedding = lvalB (matRL (starRingEnd ℂ) C) E
  closed : ∀ (E : FExpr [] []) (l : J) (κ₁ κ₂ : ℂ),
    κ₁ * lvalB (matRL (starRingEnd ℂ) C) E (atLabel l, ()) (atLabel l, ()) = κ₂ →
    κ₁ * L.complexEmbedding (lvalB (matRL σ M) E (atLabel l, ()) (atLabel l, ())) = κ₂
  mean : ∀ (E : FExpr [] []),
    L.complexEmbedding ((Fintype.card J : L.K)⁻¹ * ∑ l : J, lvalB (matRL σ M) E (atLabel l, ()) (atLabel l, ())) =
      (Fintype.card J : ℂ)⁻¹ * ∑ l : J, lvalB (matRL (starRingEnd ℂ) C) E (atLabel l, ()) (atLabel l, ())

theorem listFaceReadings_of_atoms (hσ : ∀ z, L.complexEmbedding (σ z) = star (L.complexEmbedding z))
    (h : ∀ a p q, (M a p q).map L.complexEmbedding = C a p q) : ListFaceReadings L σ M C := by
  have he : (fun a p q => (matRL σ M a p q).map L.complexEmbedding) = matRL (starRingEnd ℂ) C := by
    funext a p q
    cases a with
    | inl a => exact h a p q
    | inr a =>
      change ((M a q p)ᵀ.map σ).map L.complexEmbedding = (C a q p)ᴴ
      rw [← h]
      ext i j
      exact hσ _
  have hd : ∀ {u v} (E : FExpr u v),
      (lvalB (matRL σ M) E).map L.complexEmbedding = lvalB (matRL (starRingEnd ℂ) C) E := by
    intro u v E
    rw [← lvalB_map, he]
  have hc (E : FExpr [] []) (l : J) :
      L.complexEmbedding (lvalB (matRL σ M) E (atLabel l, ()) (atLabel l, ())) =
        lvalB (matRL (starRingEnd ℂ) C) E (atLabel l, ()) (atLabel l, ()) :=
    congrFun (congrFun (hd E) _) _
  refine ⟨h, fun a p q => congrFun (congrFun (congrFun he (.inr a)) q) p, hd, ?_, ?_⟩
  · intro E l κ₁ κ₂ hE
    rwa [hc]
  · intro E
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => hc E l)

end Face

section Occurrences

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} [NeZero T.letters] (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

set_option hygiene false in
local notation "S₀" => (withReaders T.signature)

open Classical in
/-- Reading the list by its configurations. The propagated labels determine whether
the array is used or the block is zero. The three references can point to arbitrary
entries in the tuple of tags. -/
def cfgOccurrence {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom S₀)
    (p : Path J₀ ((S₀).input a.1)) (q : Path J₀ ((S₀).output a.1)) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((S₀).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((S₀).input a.1)) ℂ :=
  if fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q then
    cfgMat ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
      (refConfig (List.ofFn t, List.ofFn t) a.2) (p 0) a.1
  else 0

theorem cfgOccurrence_reads (hσ : ∀ z, Lp.complexEmbedding (σc z) = star (Lp.complexEmbedding z))
    {kt : ℕ} (t : Fin kt → Fin d) :
    ListFaceReadings Lp σc
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (cfgOccurrence ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) := by
  refine listFaceReadings_of_atoms _ _ _ _ hσ ?_
  intro a p q
  unfold cfgOccurrence
  split_ifs with h
  · rw [compiledMLP_of_law _ _ _ _ _ _ _ _ _ _ _ _ _ _ h, atomMatAtP_eq_cfg]
    rfl
  · rw [compiledMLP_of_not _ _ _ _ _ _ _ _ _ _ _ _ _ _ h]
    ext
    simp

end Occurrences

end SymPlGH.Paper.Section17
