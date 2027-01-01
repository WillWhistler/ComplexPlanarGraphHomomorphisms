module

public import SymPlGH.Paper.Section14PlusKeyGateAt

/-!
# Keeping the shape of a port in the state of a crossing wrap

When the shape is fixed, projecting away the shape commutes with the
station update. The maps on the row are unchanged, and the final lift and
station are read off the same state.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {α D D' Q : Type*} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem threadNext_embed (κ : D → D') {next : α → D → D} {next' : α → D' → D'}
    (hn : ∀ x st, next' x (κ st) = κ (next x st)) (xs : List α) (st : D) :
    threadNext next' xs (κ st) = κ (threadNext next xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => rw [threadNext, hn, ih, threadNext]

theorem threadMaps_embed (κ : D → D') {next : α → D → D} {next' : α → D' → D'}
    {Ω : α → D → V →ₗ[K] V} {Ω' : α → D' → V →ₗ[K] V}
    (hn : ∀ x st, next' x (κ st) = κ (next x st)) (hm : ∀ x st, Ω' x (κ st) = Ω x st)
    (xs : List α) (st : D) :
    threadMaps next' Ω' xs (κ st) = threadMaps next Ω xs st := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => rw [threadMaps, hm, hn, ih, threadMaps]

theorem threadNext_shape (q : Q) (next' : α → Q × D → Q × D)
    (hfix : ∀ x st, (next' x (q,st)).1 = q) (xs : List α) (st : D) :
    threadNext next' xs (q,st) = (q, threadNext (fun x s => (next' x (q,s)).2) xs st) :=
  threadNext_embed (Prod.mk q) (fun x s => Prod.ext (hfix x s) rfl) xs st

theorem threadMaps_shape (q : Q) (next' : α → Q × D → Q × D) (Ω' : α → Q × D → V →ₗ[K] V)
    (hfix : ∀ x st, (next' x (q,st)).1 = q) (xs : List α) (st : D) :
    threadMaps next' Ω' xs (q,st) =
      threadMaps (fun x s => (next' x (q,s)).2) (fun x s => Ω' x (q,s)) xs st :=
  threadMaps_embed (Prod.mk q) (fun x s => Prod.ext (hfix x s) rfl) (fun _ _ => rfl) xs st

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs.GateValue

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
    {T : LiftedLetters R n H} {S : CouponSignature n} {C : GateData T S}
    {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
    {α : Type} {D Q : Type*} {next : α → H × Fin M.blocks → H × Fin M.blocks}
    {Ω : α → H × Fin M.blocks → M.PRow →ₗ[L.K] M.PRow}
    {u w p : List (Fin n)} {φ : R.Perms} {tL tR : TSel C.readers}
    {xs : List α} {g : GateValue C} {ρ : H}

theorem PeelsAt.next_embed (h : PeelsAt ML next Ω u w φ ρ p tL tR g xs)
    (κ : H × Fin M.blocks → D) (next' : α → D → D)
    (hn : ∀ x st, next' x (κ st) = κ (next x st)) (c : Fin M.blocks) :
    threadNext next' xs (κ (ρ,c)) =
      κ (bandInLift T C.readers tR ρ, bandInStation T C.readers C.hr tR ρ c) := by
  rw [threadNext_embed κ hn, h.next_eq c]

theorem PeelsAt.row_embed
    (κ : H × Fin M.blocks → D) (drop : D → H × Fin M.blocks)
    (next' : α → D → D) (Ω' : α → D → M.PRow →ₗ[L.K] M.PRow)
    (hn : ∀ x st, next' x (κ st) = κ (next x st)) (hm : ∀ x st, Ω' x (κ st) = Ω x st)
    (hdrop : ∀ st, drop (κ st) = st)
    (X : Expr S u w) (ξ : Expr.Labels R.Perms C.readers X) (t : TSel C.readers) (ht : t.letters = w)
    (h : PeelsAt ML next Ω u w (Expr.top X ξ) ρ p tL tR g xs)
    (F : Rep C p (tL.letters ++ (u ++ TSel.letters tR.reverse))) (hF : F.toValue = g)
    (c : Fin M.blocks) (hX : Good C (leftLift T.σ (TSel.letters tR.reverse) ρ) X ξ)
    (hl : ∀ x ∈ T.selWord C.readers C.hr (bandFront tL t tR)
        (leftLift T.σ (tL.letters ++ (w ++ TSel.letters tR.reverse)) ρ), M.isLine x.1)
    (hch : BandChain T C.readers C.hr tR ρ c) :
    F.row ML ρ _ _ X ξ _ (letters_front tL tR t ht) c =
      linComp (threadMaps next' Ω' xs (κ (ρ,c)))
        (stationRow ML T C.mat C.A C.readers C.hr (drop (threadNext next' xs (κ (ρ,c)))).1
          X ξ t ht (drop (threadNext next' xs (κ (ρ,c)))).2) := by
  rw [threadMaps_embed κ hn hm, h.next_embed κ next' hn c, hdrop]
  exact h.row X ξ t ht F hF c hX hl hch

section Product

variable (q : Q) (next' : α → Q × (H × Fin M.blocks) → Q × (H × Fin M.blocks))
    (Ω' : α → Q × (H × Fin M.blocks) → M.PRow →ₗ[L.K] M.PRow)
    (hfix : ∀ x st, (next' x (q,st)).1 = q)
include hfix

theorem PeelsAt.next_shape
    (h : PeelsAt ML (fun x st => (next' x (q,st)).2) (fun x st => Ω' x (q,st)) u w φ ρ p tL tR g xs)
    (c : Fin M.blocks) :
    threadNext next' xs (q,ρ,c) =
      (q, bandInLift T C.readers tR ρ, bandInStation T C.readers C.hr tR ρ c) := by
  rw [threadNext_shape q next' hfix, h.next_eq c]

theorem PeelsAt.row_shape
    (X : Expr S u w) (ξ : Expr.Labels R.Perms C.readers X) (t : TSel C.readers) (ht : t.letters = w)
    (h : PeelsAt ML (fun x st => (next' x (q,st)).2) (fun x st => Ω' x (q,st))
        u w (Expr.top X ξ) ρ p tL tR g xs)
    (F : Rep C p (tL.letters ++ (u ++ TSel.letters tR.reverse))) (hF : F.toValue = g)
    (c : Fin M.blocks) (hX : Good C (leftLift T.σ (TSel.letters tR.reverse) ρ) X ξ)
    (hl : ∀ x ∈ T.selWord C.readers C.hr (bandFront tL t tR)
        (leftLift T.σ (tL.letters ++ (w ++ TSel.letters tR.reverse)) ρ), M.isLine x.1)
    (hch : BandChain T C.readers C.hr tR ρ c) :
    F.row ML ρ _ _ X ξ _ (letters_front tL tR t ht) c =
      linComp (threadMaps next' Ω' xs (q,ρ,c))
        (stationRow ML T C.mat C.A C.readers C.hr (threadNext next' xs (q,ρ,c)).2.1
          X ξ t ht (threadNext next' xs (q,ρ,c)).2.2) :=
  h.row_embed (Prod.mk q) Prod.snd next' Ω' (fun x st => Prod.ext (hfix x st) rfl) (fun _ _ => rfl)
    (fun _ => rfl) X ξ t ht F hF c hX hl hch

end Product


end SymPlGH.Paper.StepsDiscs.GateValue
