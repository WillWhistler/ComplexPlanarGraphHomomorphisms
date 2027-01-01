module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabels
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitComap
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafSupport

/-!
# Labelled nodes read through a map of the tuples

Lemmas 14.34 and 14.36 (the labellings of the nodes of the walk on the tuples of the record, read off the
labellings on the tuples of the text through the cast of the tuples).

A map `φ` of the tuples that commutes with the combination of three tuples by the operation carries families of
labellings whose legs commute with the operation to such families (`LiftedLetters.CommutingLegs.comap`): the maps of
the legs are read through `φ`. So a labelled node read through `φ`, on a domain whose tuples have their images in the
domain, is labelled at the oracle, the selection algebras and the codes read through `φ`
(`NodeLabelled.comap`, `RowVisit.Labelled.comap`); and entries representing the full rows of a node read through `φ`
represent the full rows of the node read through `φ` (`RowVisit.RepresentsRows.comap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section LegsComap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ} {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q)

/-- **Legs commuting with the operation, read through a map of the tuples commuting with the combination**: on a
domain whose tuples have their images in the domain, the maps of the legs read through the map. -/
theorem LiftedLetters.CommutingLegs.comap {N N' : ℕ} (φ : (Fin N' → Fin q) → Fin N → Fin q)
    (hφ : ∀ z₁ z₂ z₃, φ (combineTuple op z₁ z₂ z₃) = combineTuple op (φ z₁) (φ z₂) (φ z₃))
    {D : (Fin N → Fin q) → Prop} {D' : (Fin N' → Fin q) → Prop} (hD : ∀ a, D' a → D (φ a)) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) {lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e}
    (h : T.CommutingLegs CL code hr mat A op ρ e D lab) :
    T.CommutingLegs CL code hr mat A op ρ e D' (fun a => lab (φ a)) := by
  intro j hj hf
  obtain ⟨B, hB, hc⟩ := h j hj hf
  refine ⟨fun a => B (φ a), fun z₁ z₂ z₃ h₁ h₂ h₃ => ?_, fun z hz => hc (φ z) (hD z hz)⟩
  show B (φ (combineTuple op z₁ z₂ z₃)) = _
  rw [hφ]
  exact hB _ _ _ (hD _ h₁) (hD _ h₂) (hD _ h₃)

end LegsComap

section LabelsComap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (op : Fin q → Fin q → Fin q → Fin q) (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram)
  (wp : CExpr S → List ℕ) (Asel : SelAlg R) {N N' : ℕ} (O : (Fin N → Fin q) → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv) (D : (Fin N → Fin q) → Prop)
  (φ : (Fin N' → Fin q) → Fin N → Fin q)
  (hφ : ∀ z₁ z₂ z₃, φ (combineTuple op z₁ z₂ z₃) = combineTuple op (φ z₁) (φ z₂) (φ z₃))
  {D' : (Fin N' → Fin q) → Prop} (hD : ∀ a, D' a → D (φ a))

include hφ hD in
/-- **A labelled node read through a map of the tuples** commuting with the combination, on a domain whose tuples have
their images in the domain: the labellings, the codes and the oracle read through the map. -/
theorem NodeLabelled.comap {ρ : H} {c : CExpr S} {y : (Fin N → Fin q) → List (Fin d)} {off : ℕ}
    (h : NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D
      (fun ρ _ _ e ℓ => T.CommutingLegs CL code hrL mat A op ρ e D ℓ) ρ c y off) :
    NodeLabelled laws T mat A act code hr hrL X ws wp Asel (fun a => O (φ a)) D'
      (fun ρ _ _ e ℓ => T.CommutingLegs CL code hrL mat A op ρ e D' ℓ) ρ c (fun a => y (φ a)) off := by
  obtain ⟨E, ps, hE, ℓ, hl, hP⟩ := h
  exact ⟨E, ps, hE, fun a => ℓ (φ a), fun a ha => hl (φ a) (hD a ha),
    LiftedLetters.CommutingLegs.comap T CL code hrL mat A op φ hφ hD ρ E.2.2 hP⟩

include hφ hD in
/-- **A labelled node of the walk read through a map of the tuples** commuting with the combination, on a domain whose
tuples have their images in the domain (`NodeLabelled.comap`). -/
theorem RowVisit.Labelled.comap (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)
    (h : v.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D) :
    (v.comap φ).Labelled T mat A act CL code hr hrL op X ws wp Asel (fun a => O (φ a)) (fun a => AL (φ a)) D' :=
  NodeLabelled.comap T mat A act CL code hr hrL op X ws wp Asel O D φ hφ hD h

end LabelsComap

section RowsComap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {q d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ) (Asel : SelAlg R)
  {N N' : ℕ} (O : (Fin N → Fin q) → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv) (D : (Fin N → Fin q) → Prop)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **Entries representing the full rows of a node, read through a map of the tuples**, represent the full rows of the
node read through the map, on a domain whose tuples have their images in the domain. -/
theorem RowVisit.RepresentsRows.comap (φ : (Fin N' → Fin q) → Fin N → Fin q) {D' : (Fin N' → Fin q) → Prop}
    (hD : ∀ a, D' a → D (φ a)) (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)
    (Tb : EvenTables M hsize Λ val) (ent : (Fin N → Fin q) → Fin M.blocks → Tb.Entry)
    (h : v.RepresentsRows W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D Tb ent) :
    (v.comap φ).RepresentsRows W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel
      (fun a => O (φ a)) (fun a => AL (φ a)) D' Tb (fun a => ent (φ a)) :=
  fun z hz => h (φ z) (hD z hz)

end RowsComap

end SymPlGH.Evaluation.Odd.Record
