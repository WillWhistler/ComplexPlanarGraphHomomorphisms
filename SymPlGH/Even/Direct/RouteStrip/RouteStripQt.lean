module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes

/-!
# A condition at every node of the text at the visits of the walk with the coupons mapped

See Lemmas 14.36 and 14.37 (the nodes of the text reached from a root), read in the labelled frame of
Lemma 13.25 (the expressions with the mirrors of the coupon types).

A condition at every node of an expression (`NodesFit`), at the part of the tuple, the offset and the right lift of the
node, holds at every node visited by the walk from a visit where it holds, when the walk moves the right lift over the
outputs of the right arms of the tensor products as the condition does (`nodesFit_rowVisits`). Read along a map of the
coupon types (`PushQ`: the condition at the expressions of which a node is the map), it holds at the mapped expression
with the mapped permutations (`nodesFit_mapSig`). A table node is the map of a table node only (`pushQ_table`). So at
a visit of the walk with the coupons mapped from a mapped root where the condition holds at every node of the text, the
strip coupon of a word subdivision satisfies the condition, at the offset and the right lift of the visit
(`table_of_rowVisits_mapSig`): the condition `routeQt` of the walk at the strip coupon of the relift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Visits

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}

/-- **A condition at every node holds at every visit of the walk** from a visit where it holds, at the part of the
tuple, the offset and the right lift of the visit, when the walk moves the right lift over the outputs of the right arms
of the tensor products as the condition does (`houtP`). -/
theorem nodesFit_rowVisits (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
    (ws : WordProgram) (AL : Z → LiftSelAlg n readers R.Perms H mv)
    (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {outP' : CExpr S → H}
    {Q : CExpr S → List (Fin d) → ℕ → H → Prop} (houtP : ∀ g, outP g = outP' g) (z : Z)
    {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (h : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    (h₀ : NodesFit outP' Q v₀.node (v₀.y z) v₀.off v₀.ρ) : NodesFit outP' Q v.node (v.y z) v.off v.ρ := by
  induction h with
  | root => exact h₀
  | compL _ hn _ ih =>
      rw [hn] at ih
      exact ih.2.1
  | compR _ hn _ ih =>
      rw [hn] at ih
      exact ih.2.2
  | @tensorL v f g _ hn ih =>
      rw [hn] at ih
      show NodesFit outP' Q f ((v.y z).take (nVars f)) v.off (permLift (outP g) v.ρ)
      rw [houtP]
      exact ih.2.1
  | tensorR _ hn ih =>
      rw [hn] at ih
      exact ih.2.2

end Visits

section Map

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons) {H : Type} [Group H] {d : ℕ}

omit [Group H] in
/-- **A condition at the expressions read at their maps**: at a node, the condition at an expression of which it is
the map. -/
def PushQ (Q : CExpr S → List (Fin d) → ℕ → H → Prop) (c' : CExpr S') (y : List (Fin d)) (off : ℕ) (ρ : H) :
    Prop :=
  ∃ c, CExpr.mapSig f c = c' ∧ Q c y off ρ

/-- **A condition at every node of an expression holds, read at the maps, at every node of the mapped expression**,
with the mapped permutations of the output words (`ho`). -/
theorem nodesFit_mapSig {outP : CExpr S → H} {o : CExpr S' → H} (ho : ∀ g, o (CExpr.mapSig f g) = outP g)
    {Q : CExpr S → List (Fin d) → ℕ → H → Prop} (c : CExpr S) :
    ∀ (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q c y off ρ →
      NodesFit o (PushQ f Q) (CExpr.mapSig f c) y off ρ := by
  induction c with
  | comp a b iha ihb =>
      intro y off ρ h
      refine ⟨⟨.comp a b, rfl, h.1⟩, ?_, ?_⟩
      · rw [nVars_mapSig]
        exact iha _ _ _ h.2.1
      · rw [nVars_mapSig, nWord_mapSig]
        exact ihb _ _ _ h.2.2
  | tensor a b iha ihb =>
      intro y off ρ h
      refine ⟨⟨.tensor a b, rfl, h.1⟩, ?_, ?_⟩
      · rw [nVars_mapSig, permLift, ho]
        exact iha _ _ _ h.2.1
      · rw [nVars_mapSig, nWord_mapSig]
        exact ihb _ _ _ h.2.2
  | occ k => exact fun y off ρ h => ⟨.occ k, rfl, h⟩
  | read a => exact fun y off ρ h => ⟨.read a, rfl, h⟩
  | table l a b => exact fun y off ρ h => ⟨.table l a b, rfl, h⟩
  | identity w => exact fun y off ρ h => ⟨.identity w, rfl, h⟩
  | cup w => exact fun y off ρ h => ⟨.cup w, rfl, h⟩
  | cap w => exact fun y off ρ h => ⟨.cap w, rfl, h⟩
  | select ls => exact fun y off ρ h => ⟨.select ls, rfl, h⟩

omit [Group H] in
/-- **A table node is the map of a table node only**: the condition read at the maps at a table node is the condition
there. -/
theorem pushQ_table {Q : CExpr S → List (Fin d) → ℕ → H → Prop} {l : ℕ} {a b : ℕ × Bool} {y : List (Fin d)}
    {off : ℕ} {ρ : H} (h : PushQ f Q (.table l a b) y off ρ) : Q (.table l a b) y off ρ := by
  obtain ⟨c, hc, hq⟩ := h
  cases c with
  | table l' a' b' =>
      simp only [CExpr.mapSig, CExpr.table.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact hq
  | _ => simp [CExpr.mapSig] at hc

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}

/-- **At a visit of the walk with the coupons mapped, the strip coupon of a word subdivision satisfies a condition
holding at every node of the text** (Lemmas 14.36 and 14.37): from a root whose node is the map of the text `c₀` and at
which the condition holds at every node of `c₀`, at the part of the tuple, the offset and the right lift of the root,
when the walk reads the output permutations of the text at the mapped expressions (`ho`), at a visit whose node is the
strip coupon followed by the rest of the subdivision, the condition holds at the strip coupon at the offset and the
right lift of the visit. -/
theorem table_of_rowVisits_mapSig (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram o : CExpr S' → H)
    (ws : WordProgram) (AL : Z → LiftSelAlg n readers R.Perms H mv)
    (HoutL : (z : Z) → CExpr S' → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
    (carries : Fin S'.coupons → Bool) (island : CExpr S' → Bool) {outP : CExpr S → H}
    (ho : ∀ g, o (CExpr.mapSig f g) = outP g) {Q : CExpr S → List (Fin d) → ℕ → H → Prop} (z : Z)
    {v₀ w : RowVisit S' H Z (fun z => (AL z).Sel) d} {c₀ : CExpr S} (hn₀ : v₀.node = CExpr.mapSig f c₀)
    (hroot : NodesFit outP Q c₀ (v₀.y z) v₀.off v₀.ρ)
    (hv : RowVisits code act inProgram o ws AL HoutL carries island v₀ w) {l : ℕ} {a b : ℕ × Bool} {g : CExpr S'}
    (hw : w.node = .comp (.table l a b) g) :
    Q (.table l a b) ((w.y z).take (nVars (CExpr.table (S := S') l a b))) w.off w.ρ := by
  have h₀ : NodesFit o (PushQ f Q) v₀.node (v₀.y z) v₀.off v₀.ρ := by
    rw [hn₀]
    exact nodesFit_mapSig f ho c₀ _ _ _ hroot
  have h := nodesFit_rowVisits code act inProgram o ws AL HoutL carries island (fun _ => rfl) z hv h₀
  rw [hw] at h
  exact pushQ_table f h.2.1

end Map

end SymPlGH.Record.Direct
