module

public import SymPlGH.Even.Direct.Route.RouteTable
public import SymPlGH.Even.Direct.Table.TableWordFoldReps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransportFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed
public import SymPlGH.Evaluation.Odd.Record.RowsSummed

/-!
# The entries of the list-`1` table of the route

Section 14 (words), Theorem 14.1 (COPY) and Lemma 14.34.

A transport entry of the table, the transport read, represents the fold of the entries of the letter transports
(`transportEntry`): its bounded read does not change its value (`mapRep_trRead`). So it has the entries of the
transport coupon of the table where the table's transport label is that fold (`routeTable_transport_mapRep`). A COPY
entry has the COPY entries (`routeTable_copy_mapRep`). The entries other than the transports keep the selected parts
at every node (`routeTable_selNodes`) when the COPY coupons of the rails carry positions and the strip entries keep
them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A coupon carrying positions read at its output keeps the selected parts at every node.** -/
theorem selNodes_couponRead_of_carries {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool)
    (c : Fin S.coupons) {u v : List (Fin n)} (hin : S.input c = u) (hout : S.output c = v) (h : carries c = true) :
    Expr.SelNodes carries (couponRead c hin hout) :=
  Or.inr ⟨(selNodes_castTarget' carries hout _).mpr ((selNodes_castSource carries hin _).mpr h),
    selNodes_of_isReads carries _ (isReads_readsOn v)⟩

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup) (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- The entries of the letter transports of the route: those of the canonical letter and name. -/
def leafE (x : Letter) (M : ℕ) : List ℕ → List ℕ → L.K := κ.transE (canonLetter κ.names x) (canonName κ.names M)

/-- **A letter transport represents the entries of the canonical key** (Section 14). -/
theorem mapRep_transportLeaf (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (x : Letter) (M : ℕ) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (transportLeaf C.lo (fun M => C.lo (M, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj)
        x M) (leafE (κ := κ) x M) := by
  refine (mapRep_castTarget (H.tp_output f conj x M) _ _).mpr ((mapRep_castSource (H.tp_input f conj x M) _ _).mpr ?_)
  exact H.mapRep_idx hf _ _

/-- **The transport fold of the route represents the fold of the letter entries** (Section 14). -/
theorem mapRep_fold (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (X : Word) (M : ℕ) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.fold f conj X M)
      (transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (leafE (κ := κ)) X M) :=
  mapRep_transportFold C.lo _ (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) _ _
    (H.mapRep_transportLeaf f conj hf) X M

/-- **The transport read of the route represents the fold of the letter entries** (Section 14 and Lemma 14.37): the
bounded read of the new current does not change the value. -/
theorem mapRep_trRead (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (X : Word) (M : ℕ) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.trRead f conj X M)
      (transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (leafE (κ := κ)) X M) :=
  fun y x => by
    have h := value_transportRead (lo := C.lo) (cl := fun M => C.lo (M, false)) (tr := routeTr κ)
      (tp := H.tp f conj) (tin := H.tp_input f conj) (tout := H.tp_output f conj) (C.datum f conj).letterDim
      (C.datum f conj).signatureMat X M
    exact (congrFun (congrFun h y) x).trans (H.mapRep_fold f conj hf X M y x)

/-- **A transport entry of the table has the entries of the transport coupon** (Section 14) at a word of old letters,
when the table's transport label is the fold of the letter entries there. -/
theorem routeTable_transport_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {cur : ℕ → Prop}
    (transportEntries : ∀ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) → cur M →
      T.alphabet.coupon transportLabel (X ++ [(M, false)]) ((trW (routeTr κ) X M, false) :: X) =
        transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (leafE (κ := κ)) X M)
    {u v : Word} {e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeTable f conj nodup rail transportLabel stripAt transportLabel u v = some e)
    (hold : ∀ a ∈ u.dropLast, a.1 ∈ T.oldLetters) (hcur : ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon transportLabel u v) := by
  simp only [routeTable, ↓reduceIte] at he
  obtain ⟨Y, N, rfl, rfl, hE⟩ := transportTableAt_shape _ _ _ _ _ _ _ he
  have hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters := by
    intro a ha
    exact hold a (by rw [List.dropLast_concat]; exact ha)
  rw [transportEntries Y N hY (hcur Y N rfl)]
  have key : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (hu : u' = Y.map C.lo ++ [C.lo (N, false)])
      (hv : v' = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo)
      (e' : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u' v'), HEq e' (H.trRead f conj Y N) →
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e'
        (transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (leafE (κ := κ)) Y N) := by
    intro u' v' hu hv e' h'
    subst hu hv
    cases h'
    exact H.mapRep_trRead f conj hf Y N
  exact key (by exact List.map_append) rfl e hE

/-- **COPY of the datum on a word of rail letters has the COPY entries** (Theorem 14.1). -/
theorem mapRep_copyRoute (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (A : ℕ) (W : List (Fin (C.datum f conj).letters)) (hW : ∀ j ∈ W, IsRailOn (κ := κ) A j) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (H.copyRoute f conj nodup A W hW)
      (fun o _ => if AllEqual o then 1 else 0) := by
  unfold copyRoute
  refine mapRep_copyFoldOn (IsRailOn (κ := κ) A) _ _ (fun j hj => mapRep_couponRead _ _ _ ?_)
    (fun j j' hj hj' => mapRep_couponRead _ _ _ ?_) W hW
  · exact (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf (H.oneIdx j hj.1)).congr
      fun y x => by rw [RingHom.id_apply, H.oneIdx_table]
  · exact (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf
      (H.dupIdx j j' hj.1 hj'.1 (hj'.2.trans hj.2.symm))).congr
      fun y x => by rw [RingHom.id_apply, H.dupIdx_table]

/-- **A COPY entry of the table has the COPY entries** (Theorem 14.1). -/
theorem routeTable_copy_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hct : T.L.copy ≠ transportLabel) {u v : Word}
    {e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeTable f conj nodup rail transportLabel stripAt T.L.copy u v = some e) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon T.L.copy u v) := by
  simp only [routeTable, hct, ↓reduceIte, copyAt] at he
  by_cases hcp : u = [] ∧ v.all rail = true ∧ ∀ a ∈ v, nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo a)).1 = railName (C := C) v
  · simp only [dite_eq_left hcp] at he
    cases he
    rw [mapRep_castSource]
    refine (H.mapRep_copyRoute f conj nodup hf _ (v.map C.lo) _).congr ?_
    intro o i
    rw [ReplayTable.alphabet_copy]
  · simp only [dite_eq_right hcp] at he
    cases he

end RouteCoupons

end SymPlGH.Record.Direct
