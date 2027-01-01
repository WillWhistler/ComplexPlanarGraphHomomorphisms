module
public import SymPlGH.Paper.Section14PlusGateOne
public import SymPlGH.Paper.Section14PlusCrossChiShape
public import SymPlGH.Paper.Section14RecordPlusDatumForcedTwist
public import SymPlGH.Paper.Section14PlusWrapCrossBandExpand
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S S' : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ}

open SymPlGH.NativeOwner EvenProg

theorem gate_forced_empty {X : CompressedExpansion S} {ws : WordProgram} {c : CExpr S}
    (h : c.Forced) : ∀ E ps, CExpr.expandVars X ws c = some (E, ps) → ps = [] := by
  have hv : CExpr.varKinds c = [] := by
    induction c with
    | comp f g ih jh | tensor f g ih jh =>
      simp only [CExpr.varKinds, ih h.1, jh h.2, List.append_nil]
    | occ | read | select => exact h.elim
    | _ => rfl
  intro E ps he
  have hp := CExpr.length_varKinds X ws c he
  rw [hv] at hp
  exact List.eq_nil_of_length_eq_zero hp.symm

section Shape
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem gate_forced_ids : ∀ ps : List (ℕ × Bool), (Cat.idPorts ws ps).Forced
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, gate_forced_ids (q :: qs)⟩

theorem gate_forced_cups : ∀ ps : List (ℕ × Bool), (Cat.cupPorts ws ps).Forced
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, trivial, gate_forced_cups (q :: qs), trivial⟩

theorem gate_forced_chi {port Y : Word} {chi : Term Letter (Section14Composite.Piece P)}
    (hs : PlusCrossChiShape Cat ws port chi Y) : (flatten Cat ws chi).Forced := by
  have hr : ∀ s q, (Cat.crossRight ws s false [q]).Forced := by
    intro s q
    simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
      PlusCatalogue.crossProgram, PlusCatalogue.idPorts, CExpr.Forced]
  have hd : ∀ s q, (crossDualExpr Cat ws s [q]).Forced := by
    intro s q
    simp [crossDualExpr, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1,
      PlusCatalogue.crossProgram, PlusCatalogue.idPorts, CExpr.Forced]
  have ha : ∀ q o, (flatten Cat ws (sideChi Cat ws q o)).Forced := by
    intro q o
    cases o <;> simp [sideChi, flatten, Section14Composite.crossPiece, crossDualPiece, CExpr.Forced,
      gate_forced_ids, hr, hd]
  rcases hs with ⟨s,q,_,rfl,_⟩ | ⟨oR,oL,q,_,rfl,_⟩
  · simp [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece, CExpr.Forced, gate_forced_ids, hr, hd]
  · simp [rotChi, flatten, CExpr.Forced, gate_forced_ids, ha]

end Shape

theorem wrapGateOne_of_forced {P : PlusData} {d : ℕ} {Z : Type}
    (σ : Fin P.R.letters → H) (code : R.Perms ↪ Fin d)
    {rd : Fin P.R.letters → ℕ} (hpos : ∀ a, 0 < rd a)
    (act : H → R.Perms → R.Perms) (X : CompressedExpansion P.R.signature) (ws : WordProgram)
    (hone : ∀ l, act l 1 = 1) (z : Z) (y : List (Fin d))
    {p : List Step} {c g₁ g₂ b : CExpr P.R.signature}
    {E : Σ u v, OExpr P.R.signature u v} {ps : List ℕ} {ρ : H}
    {lab : Z → Expr.Labels R.Perms rd E.2.2} (vb : ℕ) (pres : ℕ → Option (Fin d))
    (hE : CExpr.expandVars X ws c = some (E, ps))
    (hp : compressedSub c p = some (.comp g₁ (.comp g₂ b)))
    (hlab : lab z = fillL σ code hpos act pres ρ E.2.2)
    (hy : WrapTopData ps (Expr.couponLifts σ ρ E.2.2) pres (yseg y vb c))
    (hg₁ : g₁.Forced) (hg₂ : g₂.Forced)
    {wP wP' Lw Rd Cw up vd : List (Fin P.R.letters)} {eP : Expr P.R.signature wP wP'}
    {cupE : Expr P.R.signature [] Cw} {IL : Expr P.R.signature Lw Lw} {IR : Expr P.R.signature Rd Rd}
    {chiE : Expr P.R.signature (wP' ++ Lw) (Lw ++ up)} {ed : Expr P.R.signature up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    {μ : Z → Expr.Labels R.Perms rd (wrapYE eP cupE IL IR chiE ed h₁)}
    {W : List (Fin P.R.letters)} {o : ℕ} {ρ' : H}
    (ha : DiscAt σ (wrapYE eP cupE IL IR chiE ed h₁) μ ρ E.2.2 lab p W o ρ') :
    WrapGateOne (μ z) := by
  have h1 : compressedSub c (p ++ [Step.compL]) = some g₁ := by
    rw [compressedSub_append (P := P) _ hp]
    simp [compressedSub]
  have h2 : compressedSub c (p ++ [Step.compR, Step.compL]) = some g₂ := by
    rw [compressedSub_append (P := P) _ hp]
    simp [compressedSub]
  have hA : DiscAt σ (Expr.tensor eP cupE) (fun z => (μ z).2.1) ρ'
      (wrapYE eP cupE IL IR chiE ed h₁) μ [Step.compL] _ _ _ :=
    DiscAt.compL (DiscAt.here _)
  have hB : DiscAt σ (Expr.tensor chiE IR) (fun z => (castSourceLabInv h₁ _ (μ z).2.2).2.1) ρ'
      (wrapYE eP cupE IL IR chiE ed h₁) μ [Step.compR, Step.compL] _ _ _ :=
    DiscAt.compR (discAt_castSrc _ _ _ (DiscAt.compL (DiscAt.here _)))
  exact ⟨fill_labOne_of_noVars σ code hpos act X ws hone z y vb pres hE h1 hlab hy
      (gate_forced_empty hg₁) (DiscAt.trans hA ha).subAt_eq,
    fill_labOne_of_noVars σ code hpos act X ws hone z y vb pres hE h2 hlab hy
      (gate_forced_empty hg₂) (DiscAt.trans hB ha).subAt_eq⟩

end SymPlGH.Paper.Section14Record
