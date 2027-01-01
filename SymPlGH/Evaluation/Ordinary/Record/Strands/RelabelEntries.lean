module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledTemplatePhysical

/-!
# Relabelled letter tables

See Lemma 17.19. A program of local entries reads its letters from a letter table `Tab` and its
tabled letters from tables `tab`. Relabelling the letters by `fl` and the tables by `ft`
(`mapEntry`) into a second pair of tables `Tab'`, `tab'` with `Tab' (fl a) = Tab a` and
`tab' (ft κ) τ = (fl (tab κ τ).1, (tab κ τ).2)` leaves every move unchanged
(`localMove_mapEntry`). Hence the shapes of the coupon and reader programs, their homogeneity, the
nonvanishing of their bent coupons and the kernels of the atoms are those of the original programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand SymPlGH.Evaluation.Odd.Record

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] {m R m' R' D : ℕ} [NeZero R] [NeZero R'] [NeZero D]
  (fl : Fin m → Fin m') (ft : Fin R → Fin R')

/-- **The relabelled entry**: its letter and its table relabelled. -/
def mapEntry (e : LocalEntry m R) : LocalEntry m' R' :=
  ((e.1.1, e.1.2.1, fl e.1.2.2.1, e.1.2.2.2), (e.2.1, ft e.2.2))

variable (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tab : Fin R → Config D → Fin m × ZMod 2)
  (Tab' : Fin m' → Matrix (Fin sd) (Fin sd) K) (tab' : Fin R' → Config D → Fin m' × ZMod 2)
  (hT : ∀ a, Tab' (fl a) = Tab a) (ht : ∀ κ τ, tab' (ft κ) τ = (fl (tab κ τ).1, (tab κ τ).2))

include hT ht in
/-- **Relabelling leaves every move unchanged.** -/
theorem localMove_mapEntry (τ : Config D) (e : LocalEntry m R) :
    localMove Tab' tab' τ (mapEntry fl ft e) = localMove Tab tab τ e := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  cases b
  · simp only [localMove, mapEntry, instLocal, Bool.false_eq_true, ↓reduceIte, codeMove, MoveCode.decode]
    split_ifs <;> simp [SMove.toMove, hT]
  · simp only [localMove, mapEntry, instLocal, ↓reduceIte, codeMove, MoveCode.decode, ht]
    split_ifs <;> simp [SMove.toMove, hT]

include hT ht in
/-- Relabelling entries does not change their local moves under the relabelled tables. -/
theorem map_localMove_mapEntry (P : List (LocalEntry m R)) (τ : Config D) :
    (P.map (mapEntry fl ft)).map (localMove Tab' tab' τ) = P.map (localMove Tab tab τ) := by
  rw [List.map_map]
  exact List.map_congr_left fun e _ => localMove_mapEntry fl ft Tab tab Tab' tab' hT ht τ e

include hT ht in
/-- The first components of the local moves of relabelled entries. -/
theorem map_localMove_mapEntry_fst (P : List (LocalEntry m R)) (τ : Config D) :
    (P.map (mapEntry fl ft)).map (fun e => (localMove Tab' tab' τ e).1) =
      P.map fun e => (localMove Tab tab τ e).1 := by
  rw [List.map_map]
  exact List.map_congr_left fun e _ => by
    simp only [Function.comp_apply, localMove_mapEntry fl ft Tab tab Tab' tab' hT ht τ e]

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R)) (readerL : Fin T.letters → List (LocalEntry m R))
  (par : Fin sd → ZMod 2)

include hT ht in
/-- **The coupon shape is unchanged by relabelling.** -/
theorem couponShape_mapEntry (hc : CouponShape s couponL Tab tab) :
    CouponShape s (fun c => (couponL c).map (mapEntry fl ft)) Tab' tab' := by
  intro c τ
  simp only
  rw [map_localMove_mapEntry_fst fl ft Tab tab Tab' tab' hT ht]
  exact hc c τ

include hT ht in
/-- **The reader shape is unchanged by relabelling.** -/
theorem readerShape_mapEntry (hr : ReaderShape s readerL Tab tab) :
    ReaderShape s (fun a => (readerL a).map (mapEntry fl ft)) Tab' tab' := by
  intro a τ
  simp only
  rw [map_localMove_mapEntry_fst fl ft Tab tab Tab' tab' hT ht]
  exact hr a τ

include hT ht in
/-- **Homogeneity is unchanged by relabelling.** -/
theorem homog_mapEntry (P : List (LocalEntry m R)) (h : ∀ e ∈ P, ∀ τ, MoveHomog par (localMove Tab tab τ e)) :
    ∀ e ∈ P.map (mapEntry fl ft), ∀ τ, MoveHomog par (localMove Tab' tab' τ e) := by
  intro e he τ
  obtain ⟨e₀, h₀, rfl⟩ := List.mem_map.mp he
  rw [localMove_mapEntry fl ft Tab tab Tab' tab' hT ht]
  exact h e₀ h₀ τ

include hT ht in
/-- **The kernels of the atoms are unchanged by relabelling.** -/
theorem matWithReaders_mapEntry :
    matWithReaders s (fun c => (couponL c).map (mapEntry fl ft)) (fun a => (readerL a).map (mapEntry fl ft))
      Tab' tab' par = matWithReaders s couponL readerL Tab tab par := by
  funext τ c y x
  unfold matWithReaders
  congr 2
  induction c using Fin.addCases with
  | left c =>
    rw [progAt_withReaders_coupon, progAt_withReaders_coupon, map_localMove_mapEntry fl ft Tab tab Tab' tab' hT ht]
  | right a =>
    rw [progAt_withReaders_reader, progAt_withReaders_reader, map_localMove_mapEntry fl ft Tab tab Tab' tab' hT ht]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
