module

public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift
public import SymPlGH.Even.Direct.Even.EvenRouteCompile

/-!
# The readers of the entries of the table of the route

Theorem 14.1 and Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.24). Every entry of the
table of the route with the island cores reads one run from the left lift of its output, except the enlarged leaf of
an island, which reads the lifts of a leaf on its target word (`routeCoreTable_lifts`):
* a transport read (`readsInRunAt_transportTableAt`);
* COPY on the rail letters of one strand, when the rail letters have the trivial permutation (`readsInRunAt_copyAt`);
* the unit and the split of the enlarged COPY and the closures, which read nothing (`readsInRunAt_cuEntry`,
  `readsInRunAt_dpEntry`);
* the enlarged strip, the read gate of its word on the leg of its shore, when the rail letters of the strand have the
  trivial permutation (`readsInRunAt_slEntry`);
* the enlarged leaf, when moreover the dual letters have the inverse permutations (`leafReads_dlEntry`).

At the table of the route side (`routeSideTable`, the table of `EvenTableSide.ofRoute`) the strip gates read nothing,
so its entries read so under the permutation laws alone (`routeSideTable_lifts`), and the typed oracle table at the left
lifts and the leaf flags of the island cores holds the typed oracle at the lifts of the turn coordinates
(`otAt_tdOTabMix_routeSide`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Casts -/

section Casts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {G : Type} [Group G]
  (TL : LiftedLetters RT R₀.letters G)

/-- Casting the source keeps reading in one run. -/
theorem readsInRunAt_castSource {u u' v : List (Fin R₀.letters)} (h : u = u') {e : OExpr R₀.signature u v}
    (he : ReadsInRunAt TL e) : ReadsInRunAt TL (castSource h e) := by
  subst h
  exact he

/-- Casting the target keeps reading in one run. -/
theorem readsInRunAt_castTarget {u v v' : List (Fin R₀.letters)} (h : v = v') {e : OExpr R₀.signature u v}
    (he : ReadsInRunAt TL e) : ReadsInRunAt TL (castTarget h e) := by
  subst h
  exact he

/-- Reading in one run transfers along heterogeneous equality. -/
theorem readsInRunAt_of_heq {u v u' v' : List (Fin R₀.letters)} {e : OExpr R₀.signature u v}
    {e' : OExpr R₀.signature u' v'} (hu : u = u') (hv : v = v') (h : HEq e e') (he : ReadsInRunAt TL e') :
    ReadsInRunAt TL e := by
  subst hu
  subst hv
  rw [eq_of_heq h]
  exact he

/-- Casting the source keeps the leaf reads. -/
theorem leafReads_castSource (lo : Letter → Fin R₀.letters) {u u' v : List (Fin R₀.letters)} (h : u = u')
    {e : OExpr R₀.signature u v} {Z : Word} (he : LeafReads TL lo e Z) : LeafReads TL lo (castSource h e) Z := by
  subst h
  exact he

end Casts

/-! ## The transports -/

section Transports

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {G : Type} [Group G]
  (TL : LiftedLetters RT R₀.letters G)

/-- **A transport entry reads one run from the left lift of its output** (Lemma 14.37). -/
theorem readsInRunAt_transportTableAt (lo : Letter → Fin R₀.letters) (tr : Letter → ℕ → ℕ) (old : List ℕ)
    (rail : Letter → Bool) (tp : Letter → ℕ → Fin R₀.signature.coupons)
    (tin : ∀ x M, R₀.signature.input (tp x M) = [lo x, lo (M, false)])
    (tout : ∀ x M, R₀.signature.output (tp x M) = [lo (tr x M, false), lo x]) {u v : Word}
    {e : OExpr R₀.signature (u.map lo) (v.map lo)} (he : transportTableAt lo tr old rail tp tin tout u v = some e) :
    ReadsInRunAt TL e := by
  obtain ⟨Y, N, hu, hv, -, hheq⟩ := transportTableAt_guard lo tr old rail tp tin tout he
  refine readsInRunAt_of_heq TL ?_ ?_ hheq
    (readsInRunAt_transportRead TL lo (fun M => lo (M, false)) tr tp tin tout Y N)
  · rw [hu, List.map_append]
    rfl
  · rw [hv]
    rfl

end Transports

/-! ## The coupons read at their output -/

section Coupons

variable {n : ℕ} {S : CouponSignature n}

/-- A cast coupon read has no read slots. -/
theorem readSlots_castCoupon (c : Fin S.coupons) {u v : List (Fin n)} (hu : S.input c = u) (hv : S.output c = v) :
    readSlots (castTarget hv (castSource hu (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) c))) = [] := by
  rw [readSlots_castTarget, readSlots_castSource]
  rfl

/-- The read letters of a coupon read are its outputs. -/
theorem readLetters_couponRead (c : Fin S.coupons) {u v : List (Fin n)} (hin : S.input c = u) (hout : S.output c = v) :
    Expr.readLetters (couponRead c hin hout) = v := by
  change Expr.readLetters (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) c))) ++
    Expr.readLetters (readsOn (S := S) v) = v
  rw [readLetters_castTarget, readLetters_castSource, readLetters_readsOn]
  rfl

/-- A read letter of a coupon read is an output letter. -/
theorem mem_readLetters_couponRead (c : Fin S.coupons) {u v : List (Fin n)} (hin : S.input c = u)
    (hout : S.output c = v) {x : Fin n} (hx : x ∈ Expr.readLetters (couponRead c hin hout)) : x ∈ v := by
  rwa [readLetters_couponRead] at hx

end Coupons

/-! ## The entries of the island cores -/

section Cores

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {RT : RecordDatum L} {G : Type} [Group G] (TL : LiftedLetters RT (C.datum f conj).letters G)

/-- The leg one entry has no read slots. -/
theorem readSlots_legOne {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (nodup : κ.names.Nodup) (A : ℕ)
    (hj : RouteCoupons.IsRailOn (κ := κ) A (C.lo (A, true))) : readSlots (H.legOne f conj nodup A hj) = [] :=
  readSlots_castCoupon _ _ _

/-- The leg duplication entry has no read slots. -/
theorem readSlots_legDup {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (nodup : κ.names.Nodup) (A : ℕ)
    (hj : RouteCoupons.IsRailOn (κ := κ) A (C.lo (A, true))) : readSlots (H.legDup f conj nodup A hj) = [] :=
  readSlots_castCoupon _ _ _

/-- The cup entry reads in one run. -/
theorem readsInRunAt_cuEntry {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (nodup : κ.names.Nodup) (A : ℕ)
    (hj : RouteCoupons.IsRailOn (κ := κ) A (C.lo (A, true))) : ReadsInRunAt TL (H.cuEntry f conj nodup A hj) :=
  readsInRunAt_of_readSlots TL (by simp [RouteCoupons.cuEntry, readSlots, readSlots_legOne])

/-- The duplication entry reads in one run. -/
theorem readsInRunAt_dpEntry {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (nodup : κ.names.Nodup) (A : ℕ)
    (hj : RouteCoupons.IsRailOn (κ := κ) A (C.lo (A, true))) : ReadsInRunAt TL (H.dpEntry f conj nodup A hj) := by
  have h0 := readSlots_letterCupOf (R := C.datum f conj) C.lo (C.lo_dualLetter (f := f) (conj := conj)) (A, false)
  exact readsInRunAt_of_readSlots TL (by simp [RouteCoupons.dpEntry, readSlots, readSlots_legDup, h0])

/-- **The enlarged strip of an island reads one run from the left lift of its output** (Lemma 14.37) when the
rail letters of its strand have the trivial permutation: the read gate of its word on the leg of its shore, whose
inner port is the leg. -/
theorem readsInRunAt_slEntry (nodup : κ.names.Nodup) (T : ReplayTable L.K) (rotIdx : Bool → Letter → Fin C.coupons)
    (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
    (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
    (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
    (hgR : ∀ a Q, readSlots (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) = []) (s : Bool) (Y : Word)
    (hY : ∀ y ∈ Y, line (loD C f conj y) = true) (hA : TL.σ (loD C f conj (T.L.strand s, true)) = 1)
    (hA' : TL.σ (loD C f conj (T.L.strand s, false)) = 1) :
    ReadsInRunAt TL (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y hY) := by
  unfold slEntry
  refine readsInRunAt_castTarget TL _ (readsInRunAt_readFold TL _ _ _ _ hgR _ _ ?_)
  rw [innerPort_fixed _ (portNext_leg (C.datum f conj) line ℓ₀ _ (legW_mem_legPorts C f conj T s))]
  change wordPerm TL.σ [loD C f conj (T.L.strand s, true), loD C f conj (T.L.strand s, true),
    loD C f conj (T.L.strand s, false)] = 1
  rw [wordPerm_cons, wordPerm_cons, wordPerm_cons, wordPerm_nil, hA, hA', one_mul, mul_one, mul_one]

omit [StarRing L.K] in
/-- The read cup of a letter reads at its right lift and after the letter, the dual letters having the inverse
permutations. -/
theorem readLifts_cupLR (hmate : ∀ y, TL.σ (loD C f conj (dualLetter y)) = (TL.σ (loD C f conj y))⁻¹)
    (b : Letter) (ρ : G) : TL.readLifts ρ (cupLR C f conj b) = [ρ, TL.σ (loD C f conj b) * ρ] := by
  have h0 := readSlots_letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b
  change TL.readLifts ρ (letterCupOf (loD C f conj) (loD_dualLetter C f conj) b) ++
    TL.readLifts ρ (readsOn [loD C f conj b, loD C f conj (dualLetter b)]) = _
  rw [readLifts_eq_nil TL h0, TL.readLifts_readsOn, List.nil_append]
  simp only [List.map_cons, List.map_nil, runLifts, leftLift, wordPerm_cons, wordPerm_nil, hmate, one_mul,
    inv_mul_cancel, inv_one]

omit [StarRing L.K] in
/-- The read cap of a letter reads at its right lift and after the dual letter, the dual letters having the inverse
permutations. -/
theorem readLifts_capLR (hmate : ∀ y, TL.σ (loD C f conj (dualLetter y)) = (TL.σ (loD C f conj y))⁻¹)
    (b : Letter) (ρ : G) : TL.readLifts ρ (capLR C f conj b) = [ρ, TL.σ (loD C f conj (dualLetter b)) * ρ] := by
  have h0 : readSlots (capL C f conj b) = [] :=
    readSlots_letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b
  change TL.readLifts ρ (readsOn [loD C f conj (dualLetter b), loD C f conj b]) ++
    TL.readLifts ρ (capL C f conj b) = _
  rw [readLifts_eq_nil TL h0, TL.readLifts_readsOn, List.append_nil]
  simp only [List.map_cons, List.map_nil, runLifts, leftLift, wordPerm_cons, wordPerm_nil, hmate, one_mul,
    mul_inv_cancel, inv_one]

omit [StarRing L.K] in
/-- The read letters of the read cup are the letter and its dual. -/
theorem readLetters_cupLR (b : Letter) :
    Expr.readLetters (cupLR C f conj b) = [loD C f conj b, loD C f conj (dualLetter b)] :=
  readLetters_letterCupRead (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b

omit [StarRing L.K] in
/-- The read letters of the read cap are the dual letter and the letter. -/
theorem readLetters_capLR (b : Letter) :
    Expr.readLetters (capLR C f conj b) = [loD C f conj (dualLetter b), loD C f conj b] := by
  have h0 : readSlots (capL C f conj b) = [] :=
    readSlots_letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b
  change Expr.readLetters (readsOn (S := (C.datum f conj).signature) [loD C f conj (dualLetter b), loD C f conj b]) ++
    Expr.readLetters (capL C f conj b) = _
  rw [readLetters_eq_nil h0, readLetters_readsOn, List.append_nil]

omit [StarRing L.K] in
/-- **The read letters of the enlarged leaf over the rails are the blocks `y, yᵛ, yᵛ, y` of its target letters**, when
the cups and caps of its letters read their two legs and the rail coupons and the cap of the rail read nothing. -/
theorem readLetters_leafFold (lo : Letter → Fin (C.datum f conj).letters) (A : ℕ)
    (rot : ∀ z : Letter, OExpr (C.datum f conj).signature [lo z, lo (A, true)] [lo (A, true), lo z])
    (cup : ∀ b : Letter, OExpr (C.datum f conj).signature [] [lo b, lo (dualLetter b)])
    (cap : ∀ b : Letter, OExpr (C.datum f conj).signature [lo (dualLetter b), lo b] [])
    (railCap : OExpr (C.datum f conj).signature [lo (A, true), lo (A, false)] [])
    (hcup : ∀ b, Expr.readLetters (cup b) = [lo b, lo (dualLetter b)])
    (hcap : ∀ b, Expr.readLetters (cap b) = [lo (dualLetter b), lo b])
    (hrot : ∀ z, Expr.readLetters (rot z) = []) (hrail : Expr.readLetters railCap = []) :
    ∀ Z : Word, Expr.readLetters (leafFold lo A rot cup cap railCap Z) =
      Z.flatMap fun y => [lo y, lo (dualLetter y), lo (dualLetter y), lo y]
  | [] => hrail
  | y :: Z => by
      simp only [leafFold, leftPass, Expr.readLetters, hcup, hcap, hrot,
        readLetters_leafFold lo A rot cup cap railCap hcup hcap hrot hrail Z, List.nil_append, List.append_nil,
        List.flatMap_cons]
      rfl

/-- **The enlarged leaf of an island reads the lifts of a leaf on its target word** (Lemma 14.37) when the rail letters
of its strand have the trivial permutation and the dual letters the inverse permutations. -/
theorem leafReads_dlEntry (T : ReplayTable L.K) (s : Bool) (rotIdx : Letter → Fin C.coupons)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
    (hmate : ∀ y, TL.σ (loD C f conj (dualLetter y)) = (TL.σ (loD C f conj y))⁻¹)
    (hA : TL.σ (loD C f conj (T.L.strand s, true)) = 1) (hA' : TL.σ (loD C f conj (T.L.strand s, false)) = 1)
    (Z : Word) : LeafReads TL (loD C f conj) (dlEntry C f conj T s rotIdx rotIn rotOut Z) Z := by
  have hrot : ∀ z, readSlots (rotC C f conj T s rotIdx rotIn rotOut z) = [] := fun z => by
    rw [rotC, readSlots_castTarget, readSlots_castSource]
    rfl
  have hrail : readSlots (capL C f conj (T.L.strand s, false)) = [] :=
    readSlots_letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) (T.L.strand s, false)
  unfold dlEntry
  refine leafReads_castSource TL (loD C f conj) _ ⟨fun ρ => ?_, ?_⟩
  · exact readLifts_leafFold TL (loD C f conj) (T.L.strand s) _ _ _ _ hA hA' hmate (readLifts_cupLR f conj TL hmate)
      (readLifts_capLR f conj TL hmate) (fun z ρ => readLifts_eq_nil TL (hrot z) ρ)
      (fun ρ => readLifts_eq_nil TL hrail ρ) Z ρ
  · exact readLetters_leafFold f conj (loD C f conj) (T.L.strand s) _ _ _ _ (readLetters_cupLR f conj)
      (readLetters_capLR f conj) (fun z => readLetters_eq_nil (hrot z)) (readLetters_eq_nil hrail) Z

end Cores

/-! ## COPY on the rail letters -/

section Copy

variable {n : ℕ} {S : CouponSignature n}

variable (P : Fin n → Prop) (oneE : ∀ a : Fin n, P a → OExpr S [] [a])
  (dupE : ∀ a b : Fin n, P a → P b → OExpr S [a] [a, b])

/-- **The read letters of COPY on letters satisfying `P` satisfy `P`** when those of its unit states and duplications
do. -/
theorem mem_readLetters_copyFoldOn (hone : ∀ a ha, ∀ x ∈ Expr.readLetters (oneE a ha), P x)
    (hdup : ∀ a b ha hb, ∀ x ∈ Expr.readLetters (dupE a b ha hb), P x) :
    ∀ (W : List (Fin n)) (hW : ∀ a ∈ W, P a), ∀ x ∈ Expr.readLetters (copyFoldOn P oneE dupE W hW), P x
  | [], _ => fun _ hx => absurd hx (by simp [copyFoldOn, Expr.readLetters])
  | a :: W, hW => by
      have ha : P a := hW a List.mem_cons_self
      have aux : ∀ (W : List (Fin n)) (hW : ∀ b ∈ W, P b), ∀ x ∈ Expr.readLetters (copyFoldAuxOn P oneE dupE a ha W hW),
          P x := by
        intro W
        induction W with
        | nil => exact fun _ => hone a ha
        | cons b W ih =>
            intro hW x hx
            have hW' : ∀ c ∈ W, P c := fun c hc => hW c (List.mem_cons_of_mem b hc)
            change x ∈ Expr.readLetters (copyFoldAuxOn P oneE dupE a ha W hW') ++
              (Expr.readLetters (dupE a b ha (hW b List.mem_cons_self)) ++
                Expr.readLetters (SymPlGH.Evaluation.Odd.Record.Expr.id (S := S) W)) at hx
            simp only [Expr.readLetters, List.append_nil, List.mem_append] at hx
            rcases hx with hx | hx
            · exact ih hW' x hx
            · exact hdup a b ha _ x hx
      exact aux W _

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)
  {RT : RecordDatum L} {G : Type} [Group G] (TL : LiftedLetters RT (C.datum f conj).letters G)

/-- **COPY of a rail word reads one run from the left lift of its output** (Theorem 14.1) when the rail letters have the
trivial permutation: its readers sit at the right lift. -/
theorem readsInRunAt_copyAt (rail : Letter → Bool)
    (hσ : ∀ j : Fin (C.datum f conj).letters, RouteCoupons.IsRail (κ := κ) j → TL.σ j = 1) {u v : Word}
    {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)} (he : H.copyAt f conj nodup rail u v = some e) :
    ReadsInRunAt TL e := by
  unfold RouteCoupons.copyAt at he
  split_ifs at he with h
  cases he
  apply readsInRunAt_castSource
  have hP : ∀ j, RouteCoupons.IsRailOn (κ := κ) (RouteCoupons.railName (C := C) v) j → TL.σ j = 1 :=
    fun j hj => hσ j hj.1
  unfold RouteCoupons.copyRoute
  refine readsInRunAt_of_const TL ?_ (fun x hx => hP x ?_) ?_
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hσ _ (h.2.2 b hb).1
  · refine mem_readLetters_copyFoldOn _ _ _ (fun a ha x hx => ?_) (fun a b ha hb x hx => ?_) _ _ x hx
    · obtain rfl := List.mem_singleton.mp (mem_readLetters_couponRead _ _ _ hx)
      exact ha
    · rcases List.mem_pair.mp (mem_readLetters_couponRead _ _ _ hx) with rfl | rfl
      · exact ha
      · exact hb
  · intro ρ
    refine readLifts_copyFoldOn TL _ _ _ hP (fun a ha ρ => ?_) (fun a b ha hb ρ => ?_) _ _ ρ
    · exact readLifts_couponRead TL _ _ _ (fun x hx => by rw [List.mem_singleton.mp hx]; exact hP a ha) ρ
    · exact readLifts_couponRead TL _ _ _ (fun x hx => by
        rcases List.mem_pair.mp hx with rfl | rfl
        · exact hP _ ha
        · exact hP _ hb) ρ

end Copy

/-! ## The table of the route with the island cores -/

section Table

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)
  {RT : RecordDatum L} {G : Type} [Group G] (TL : LiftedLetters RT (C.datum f conj).letters G)

/-- **The leaf labels** of the island cores: the labels of the enlarged leaves. -/
def leafOfCore (coreOf : ℕ → Option CoreKind) (l : ℕ) : Bool :=
  match coreOf l with
  | some (.dl _) => true
  | _ => false

/-- **Every entry of the table of the route with the island cores reads one run from the left lift of its output, an
enlarged leaf the lifts of a leaf on its target word** (Theorem 14.1 and Lemmas 14.34 and 14.37): when no chart
and no plain strip has an entry, the strip and leaf entries read so, the closures read nothing, and the rail letters
have the trivial permutation. -/
theorem routeCoreTable_lifts
    (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
      ((enlargedLegWord (T.L.strand s)).map C.lo)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)))
    (dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo)))
    (clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (rail : Letter → Bool) (transportLabel : ℕ)
    (stripAt : Bool → (u v : Word) →
      Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (coreOf : ℕ → Option CoreKind)
    (hchart : ∀ l u v, chartAt l u v = none) (hstrip : ∀ s u v, stripAt s u v = none)
    (hsl : ∀ s Y e, slAt s Y = some e → ReadsInRunAt TL e)
    (hdl : ∀ s Z e, dlAt s Z = some e → LeafReads TL (loD C f conj) e Z)
    (hcl : ∀ s ch u v e, clAt s ch u v = some e → readSlots e = [])
    (hσ : ∀ j : Fin (C.datum f conj).letters, RouteCoupons.IsRail (κ := κ) j → TL.σ j = 1)
    {l : ℕ} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeCoreTable f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf l u v = some e) :
    (leafOfCore coreOf l = false → ReadsInRunAt TL e) ∧
      (leafOfCore coreOf l = true → ∃ Z, LeafReads TL (loD C f conj) e Z) := by
  cases hk : coreOf l with
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf hk] at he
      refine ⟨fun _ => ?_, fun h => absurd h (by simp [leafOfCore, hk])⟩
      by_cases hc : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hc, hchart] at he
        cases he
      · rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hc] at he
        by_cases h₁ : l = transportLabel
        · subst h₁
          simp only [RouteCoupons.routeTable, ↓reduceIte] at he
          exact readsInRunAt_transportTableAt TL _ _ _ _ _ _ _ he
        by_cases h₂ : l = T.L.copy
        · subst h₂
          simp only [RouteCoupons.routeTable, h₁, ↓reduceIte] at he
          exact readsInRunAt_copyAt H f conj nodup TL rail hσ he
        simp [RouteCoupons.routeTable, h₁, h₂, hstrip] at he
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf hk] at he
      cases k with
      | cu s =>
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [leafOfCore, hk])⟩
          simp only [RouteCoupons.coreAt] at he
          split_ifs at he
          cases he
          exact readsInRunAt_castSource TL _ (readsInRunAt_castTarget TL _ (readsInRunAt_cuEntry f conj TL H nodup _ _))
      | dp s =>
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [leafOfCore, hk])⟩
          simp only [RouteCoupons.coreAt] at he
          split_ifs at he
          cases he
          exact readsInRunAt_castSource TL _ (readsInRunAt_castTarget TL _ (readsInRunAt_dpEntry f conj TL H nodup _ _))
      | cl s ch =>
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [leafOfCore, hk])⟩
          exact readsInRunAt_of_readSlots TL (hcl s ch u v e he)
      | sl s =>
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [leafOfCore, hk])⟩
          simp only [RouteCoupons.coreAt] at he
          split_ifs at he
          obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
          exact readsInRunAt_castSource TL _ (readsInRunAt_castTarget TL _ (hsl s _ e₀ he₀))
      | dl s =>
          refine ⟨fun h => absurd h (by simp [leafOfCore, hk]), fun _ => ?_⟩
          simp only [RouteCoupons.coreAt] at he
          split_ifs at he
          obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
          exact ⟨v, leafReads_castSource TL (loD C f conj) _ (hdl s v e₀ he₀)⟩

end Table

/-! ## The table of the route side -/

section RouteSide

/-- An expression forced by a law of its coupons reads nothing. -/
theorem readSlots_of_forcedBy {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop} :
    ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy good e → readSlots e = []
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by simp [readSlots, readSlots_of_forcedBy f h.1, readSlots_of_forcedBy g h.2]
  | _, _, .tensor f g, h => by simp [readSlots, readSlots_of_forcedBy f h.1, readSlots_of_forcedBy g h.2]

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool)
  (stripAt : Bool → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **The table of the route side** (Lemmas 14.34 and 14.37): the table of the route with the strip, leaf and closure
entries of the island cores, the table of `EvenTableSide.ofRoute`. -/
abbrev routeSideTable : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)) :=
  H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
    (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) rail T.transportLabel stripAt
    (routeCoreOf T T.islandLabel)

/-- The expansion of the table of the route side. -/
abbrev routeSideX : CompressedExpansion (C.datum f conj).signature :=
  C.routeExpansion f conj rail (routeSideTable H f conj nodup rotIdx rotIn rotOut line ℓ₀ chartAt rail stripAt)

local notation "𝒳" => routeSideX H f conj nodup rotIdx rotIn rotOut line ℓ₀ chartAt rail stripAt

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] (TL : LiftedLetters RT (C.datum f conj).letters G)

/-- **Every entry of the table of the route side reads one run from the left lift of its output, an enlarged leaf the
lifts of a leaf on its target word** (Theorem 14.1 and Lemmas 14.34 and 14.37), when no chart and no plain strip
has an entry, the rail letters have the trivial permutation and the dual letters the inverse permutations. -/
theorem routeSideTable_lifts (hchart : ∀ l u v, chartAt l u v = none) (hstrip : ∀ s u v, stripAt s u v = none)
    (hσ : ∀ j : Fin (C.datum f conj).letters, RouteCoupons.IsRail (κ := κ) j → TL.σ j = 1)
    (hA : ∀ s, TL.σ (loD C f conj (T.L.strand s, true)) = 1)
    (hA' : ∀ s, TL.σ (loD C f conj (T.L.strand s, false)) = 1)
    (hmate : ∀ y, TL.σ (loD C f conj (dualLetter y)) = (TL.σ (loD C f conj y))⁻¹)
    {l : ℕ} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : routeSideTable H f conj nodup rotIdx rotIn rotOut line ℓ₀ chartAt rail stripAt l u v = some e) :
    (leafOfCore (routeCoreOf T T.islandLabel) l = false → ReadsInRunAt TL e) ∧
      (leafOfCore (routeCoreOf T T.islandLabel) l = true → ∃ Z, LeafReads TL (loD C f conj) e Z) := by
  have hgR : ∀ a Q, readSlots (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) = [] := fun a Q =>
    readSlots_of_forcedBy _ (forcedBy_stripGate (good := fun _ => True) (fun _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) a Q)
  refine routeCoreTable_lifts H f conj nodup TL chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
    (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) rail T.transportLabel stripAt
    (routeCoreOf T T.islandLabel) hchart hstrip (fun s Y e he => ?_) (fun s Z e he => ?_)
    (fun s ch u v e he => H.readSlots_clAtOf he) hσ he
  · obtain ⟨h, rfl⟩ := slAtOf_eq he
    exact readsInRunAt_slEntry f conj TL nodup T rotIdx rotIn rotOut line ℓ₀ hgR s Y h.2 (hA s) (hA' s)
  · obtain ⟨-, rfl⟩ := dlAtOf_eq he
    exact leafReads_dlEntry f conj TL T s (rotIdx s) (rotIn s) (rotOut s) hmate (hA s) (hA' s) Z

end RouteSide

/-! ## The permutation laws of the lifted letters of the route -/

section RouteLifted

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K} {V : Type}
  [Fintype V] [DecidableEq V] {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {s : Letter → Equiv.Perm V}

/-- **A rail letter has the trivial permutation at the lifted letters of the route** when the rail letters of the key
data do. -/
theorem routeLifted_σ_isRail (hrail : ∀ a ∈ κ.railLetters, s a = 1) (j : Fin (C.datum f conj).letters)
    (hj : RouteCoupons.IsRail (κ := κ) j) : (routeLifted TD f conj s).σ j = 1 :=
  hrail _ hj

/-- **The dual letters have the inverse permutations at the lifted letters of the route**, under the mate law. -/
theorem routeLifted_σ_loD_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (y : Letter) :
    (routeLifted TD f conj s).σ (loD C f conj (dualLetter y)) = ((routeLifted TD f conj s).σ (loD C f conj y))⁻¹ := by
  change s (untypedLetter (C.lo (dualLetter y))) = (s (untypedLetter (C.lo y)))⁻¹
  rw [C.lo_dual y, untypedLetter_dualAt]
  exact mate _

end RouteLifted

end SymPlGH.Record.Direct
