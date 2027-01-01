module

public import SymPlGH.Even.Direct.ProbeHypsMapSig

/-!
# The top labels of the leaves along a map of coupon signatures

Lemmas 14.34 and 14.37, along a map of coupon signatures
keeping the words and the matrices of the coupons (as the embedding of a datum into the datum with mirrors).

A leaf of a compressed expression other than an occurrence names no coupon, so it is the map of the same leaf
(`exists_mapSig_of_leaf`). Its expansion at an expansion whose mapped nodes have the mapped expansions is the mapped
expansion of the leaf, every labelling of it is the image of a labelling, consistent exactly when that labelling is,
with the same top label. So the leaves other than the occurrences carry the label `1` at every consistent labelling
after the map when they do before it (`leafTop_mapSig`); at lifted letters, with the consistency read at the matrices of
the coupons (`leafTop_mapSigL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaves

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- **A leaf other than an occurrence is the map of the same leaf.** -/
theorem exists_mapSig_of_leaf {c' : CExpr S'} (h : IsLeafC c') (hne : ∀ k, c' ≠ .occ k) :
    ∃ c, CExpr.mapSig f c = c' ∧ IsLeafC c ∧ ∀ k, c ≠ .occ k := by
  rcases c' with k | a | ⟨l, s, t⟩ | w | w | w | ws | _ | _
  · exact absurd rfl (hne k)
  · exact ⟨.read a, rfl, trivial, fun _ h => by cases h⟩
  · exact ⟨.table l s t, rfl, trivial, fun _ h => by cases h⟩
  · exact ⟨.identity w, rfl, trivial, fun _ h => by cases h⟩
  · exact ⟨.cup w, rfl, trivial, fun _ h => by cases h⟩
  · exact ⟨.cap w, rfl, trivial, fun _ h => by cases h⟩
  · exact ⟨.select ws, rfl, trivial, fun _ h => by cases h⟩
  · exact h.elim
  · exact h.elim

variable {f} {hin : ∀ k, S'.input (f k) = S.input k} {hout : ∀ k, S'.output (f k) = S.output k}
  {G H : Type} {readers : Fin n → ℕ} [One G] {X : CompressedExpansion S} {X' : CompressedExpansion S'}
  {ws : WordProgram}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → Prop}
  {Cons' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels G readers e → Prop}

/-- **The leaves other than the occurrences carry the label `1` at every consistent labelling after the map** when
they do before it, at an expansion whose mapped nodes have the mapped expansions and consistencies agreeing on the
images of the labellings. -/
theorem leafTop_mapSig
    (hX : ∀ c, CExpr.expandVars X' ws (CExpr.mapSig f c) = (CExpr.expandVars X ws c).map (mapRes f hin hout))
    (hcons : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      Cons' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) ↔ Cons ρ e ℓ)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels G readers E.2.2), Cons ρ E.2.2 ℓ →
        Expr.top E.2.2 ℓ = 1) :
    ∀ c' : CExpr S', IsLeafC c' → (∀ k, c' ≠ .occ k) → ∀ {E' : Σ u v, OExpr S' u v} {ps : List ℕ},
      CExpr.expandVars X' ws c' = some (E', ps) → ∀ (ρ : H) (ℓ' : Expr.Labels G readers E'.2.2),
        Cons' ρ E'.2.2 ℓ' → Expr.top E'.2.2 ℓ' = 1 := by
  intro c' hl hne E' ps hE ρ ℓ' hc
  obtain ⟨c, rfl, hlc, hnc⟩ := exists_mapSig_of_leaf f hl hne
  obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
  obtain ⟨ℓ, rfl⟩ := Expr.exists_labelsMap f hin hout E.2.2 ℓ'
  rw [Expr.top_labelsMap]
  exact htop c hlc hnc hE₀ ρ ℓ ((hcons ρ E.2.2 ℓ).mp hc)

end Leaves

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons}
  {hin : ∀ k, S'.input (f k) = S.input k} {hout : ∀ k, S'.output (f k) = S.output k}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  {B : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {X : CompressedExpansion S} {X' : CompressedExpansion S'} {ws : WordProgram}

/-- **The leaves other than the occurrences carry the label `1` at every consistent labelling at the lifts after the
map** (the premise `hleafTop` of the native facts of the island cores over the datum with mirrors) when they do before
it, the matrix of every image coupon being that of the coupon. -/
theorem leafTop_mapSigL (hmat : ∀ k, HEq (mat' (f k)) (mat k))
    (hX : ∀ c, CExpr.expandVars X' ws (CExpr.mapSig f c) = (CExpr.expandVars X ws c).map (mapRes f hin hout))
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1) :
    ∀ c' : CExpr S', IsLeafC c' → (∀ k, c' ≠ .occ k) → ∀ {E' : Σ u v, OExpr S' u v} {ps : List ℕ},
      CExpr.expandVars X' ws c' = some (E', ps) → ∀ (ρ : H) (ℓ' : Expr.Labels R.Perms readers E'.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat' B act readers ρ E'.2.2 ℓ' →
          Expr.top E'.2.2 ℓ' = 1 :=
  leafTop_mapSig hX (fun ρ _ _ e ℓ => T.cons_mapSig f hin hout hmat B ρ e ℓ) htop

end Lifted

end SymPlGH.Evaluation.Odd.Record
