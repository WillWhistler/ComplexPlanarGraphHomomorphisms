module

public import SymPlGH.Paper.Section14PlusKeyGateCups
public import SymPlGH.Paper.Section14PlusKeyGateBuild

public import SymPlGH.Paper.Section14PlusGateMapped

/-! # The actual cup slots of a crossing and their split -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


variable (C) {S₀ : CouponSignature n} (f : Fin S₀.coupons → Fin S.coupons)
  (hi : ∀ k, S.input (f k) = S₀.input k) (ho : ∀ k, S.output (f k) = S₀.output k)
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S₀ [] [fa x,fb x])
  (hr : ∀ x, wordPerm T.σ [] = wordPerm T.σ [fa x,fb x])

def CupSlots : List ι → (ℕ → ℕ) → Prop
  | [], _ => True
  | x :: xs, ns =>
    (∃ ℓ : Expr.Labels R.Perms C.readers (rc x), LabOne _ ℓ ∧ CrossAllReads (ns 0) (rc x) ℓ) ∧
      CupSlots xs (fun k => ns (k+1))

theorem cupSlots_of_reads : ∀ (xs : List ι) (ns : ℕ → ℕ) (ℓ : Expr.Labels R.Perms C.readers (bandCupE rc xs)),
    LabOne (bandCupE rc xs) ℓ → BandCupsReads rc xs ns ℓ → CupSlots C rc xs ns
  | [], _, _, _, _ => trivial
  | [_], _, ℓ, h, hj => ⟨⟨ℓ,h,hj⟩,trivial⟩
  | _ :: x' :: xs, _, ℓ, h, hj =>
    ⟨⟨ℓ.2.1,h.2.1,hj.1⟩, cupSlots_of_reads (x' :: xs) _ _ h.2.2.2.2.2.1 hj.2⟩

theorem cups_on (xs : List ι) (ns : ℕ → ℕ) {v : List (Fin n)} (e : Expr S₀ [] v)
    (he : (⟨[],v,e⟩ : Σ u v, Expr S₀ u v) = ⟨[],_,bandCupE rc xs⟩)
    (ν : Expr.Labels R.Perms C.readers e) (ℓ : Expr.Labels R.Perms C.readers (Expr.mapSig f hi ho e))
    (hm : Expr.labelsMap _ _ f hi ho e ν = ℓ)
    (h : LabOne _ ℓ) (hp : wordPerm T.σ [] = wordPerm T.σ v)
    (hj : ∀ ν' : Expr.Labels R.Perms C.readers (bandCupE rc xs), HEq ν' ν → BandCupsReads rc xs ns ν') :
    eval C (Expr.mapSig f hi ho e) ℓ h hp = cups C f hi ho rc hr xs ns ∧ CupSlots C rc xs ns := by
  cases he
  subst ℓ
  have h' := labOne_of_labelsMap f hi ho _ _ h
  exact ⟨mapped_cups C f hi ho rc hr xs ns ν h' (hj ν HEq.rfl),cupSlots_of_reads C rc xs ns ν h' (hj ν HEq.rfl)⟩

theorem cups_parts {x : ι} {xs : List ι} {ns : ℕ → ℕ} (h : CupSlots C rc (x :: xs) ns) :
    let b := readAt C f hi ho (rc x) (hr x) (ns 0)
    b.src = [] ∧ b.tgt = [fa x,fb x] ∧ CupSlots C rc xs (fun k => ns (k+1)) := by
  obtain ⟨⟨ℓ,hℓ,hj⟩,ht⟩ := h
  dsimp only
  rw [← mapped_eq_readAt C f hi ho _ ℓ hℓ _ hj]
  exact ⟨rfl,rfl,ht⟩

theorem cups_boundary : ∀ (xs : List ι) (ns : ℕ → ℕ), CupSlots C rc xs ns →
    (cups C f hi ho rc hr xs ns).src = [] ∧
    (cups C f hi ho rc hr xs ns).tgt = bandLeftW fa xs ++ bandRightW fb xs
  | [], _, _ => ⟨rfl,rfl⟩
  | x :: xs, ns, h => by
    obtain ⟨hb,hb',hs⟩ := cups_parts C f hi ho rc hr h
    obtain ⟨hc,hc'⟩ := cups_boundary xs _ hs
    rw [cups, src_comp (by simp [hb',hc]),tgt_comp (by simp [hb',hc])]
    simp [hb,hc',bandRightW,bandLeftW]


end GateValue
end SymPlGH.Paper.StepsDiscs
