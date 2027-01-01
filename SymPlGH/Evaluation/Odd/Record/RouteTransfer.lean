module

public import SymPlGH.Evaluation.Odd.Record.RouteExchange

/-!
# The coordinates of an element along the adjacent exchanges of a routing

See Section 15.

The exchange of the letters at the positions `i, i + 1` of a word (`swapN`) is the cut of the neutral exchange
`exchMap` of the pair (`swapN_val_heq`). On elements (`swapL`) it is multiplicative when the exchanges are
multiplicative for the products of the neutral algebras of the words (`SwapMul`), so it carries a corner projection to
the corner projection by the exchanged corner (`swapL_cornerL`). On the projected monomials of the chain of a word it
is the bounded exchange of `CChain.exch` into the chain of the exchanged word (`swapL_monoL`), and the coordinates of
an element over the flagged members follow a list of exchanges by `CChain.transfers` (`routeTransfers_spec`). The
element after the exchanges is the corner projection of their composite applied to the actual state (`routeCoords`);
for the routing map of a placement, whose exchanges are at positions of pairs (`routePos_lt`), this gives the
coordinates of the corner projection of the routed state (`routeMor_coords`; Lemma 15.24: at most `O(N²)` exchanges
suffice for each sorting or repositioning).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace CombExt

variable {α : Type}

/-- The exchange at the position of a pair exchanges the pair. -/
theorem swapAt_append : ∀ (P : List α) (x y : α) (Q : List α), swapAt (P ++ x :: y :: Q) P.length = P ++ y :: x :: Q
  | [], _, _, _ => rfl
  | b :: P, x, y, Q => by
    show b :: swapAt (P ++ x :: y :: Q) P.length = b :: (P ++ y :: x :: Q)
    rw [swapAt_append P x y Q]

/-- A prefix of length `j + m + 2` is the prefix of length `j`, the pair at `j, j + 1` and the suffix. -/
theorem pfx_pair (a : ℕ → α) (j m : ℕ) : pfx a (j + (m + 2)) = pfx a j ++ a j :: a (j + 1) :: sfx a (j + 2) m := by
  rw [pfx_add, sfx_two]
  rfl

/-- Prefixes of sequences agreeing below `k` are equal. -/
theorem pfx_congr {a a' : ℕ → α} : ∀ k, (∀ i < k, a i = a' i) → pfx a k = pfx a' k
  | 0, _ => rfl
  | k + 1, h => by
    show pfx a k ++ [a k] = pfx a' k ++ [a' k]
    rw [pfx_congr k fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

/-- Segments of sequences agreeing on the segment are equal. -/
theorem sfx_congr {a a' : ℕ → α} (j : ℕ) : ∀ m, (∀ i < m, a (j + i) = a' (j + i)) → sfx a j m = sfx a' j m
  | 0, _ => rfl
  | m + 1, h => by
    show sfx a j m ++ [a (j + m)] = sfx a' j m ++ [a' (j + m)]
    rw [sfx_congr j m fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)]

/-- Equal prefixes of length `k` determine the sequences below `k`. -/
theorem eq_of_pfx_eq {a a' : ℕ → α} : ∀ k, pfx a k = pfx a' k → ∀ i < k, a i = a' i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_pfx, length_pfx])
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact eq_of_pfx_eq k h1 i hi
    · subst hi
      exact List.singleton_inj.mp h2

/-- Equal segments determine the sequences on the segment. -/
theorem eq_of_sfx_eq {a a' : ℕ → α} (j : ℕ) : ∀ m, sfx a j m = sfx a' j m → ∀ i < m, a (j + i) = a' (j + i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_sfx, length_sfx])
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact eq_of_sfx_eq j m h1 i hi
    · subst hi
      exact List.singleton_inj.mp h2

/-- **The words along a list of exchanges** given by letter functions: the word `t` is the word `0` after the exchanges
at `j 0, …, j (t - 1)`. -/
theorem swapsWord_range (a : ℕ → ℕ → α) (j : ℕ → ℕ) (N n : ℕ)
    (hT : ∀ t < n, swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) :
    ∀ t ≤ n, swapsWord (pfx (a 0) N) ((List.range t).map j) = pfx (a t) N
  | 0, _ => rfl
  | t + 1, ht => by
    rw [List.range_succ, List.map_append, swapsWord_append, swapsWord_range a j N n hT t (Nat.le_of_succ_le ht)]
    exact hT t (Nat.lt_of_succ_le ht)

/-- The positions moved by `mlPos q` are below `q`. -/
theorem mlPos_lt : ∀ q j, j ∈ mlPos q → j + 1 ≤ q
  | 0, _, h => by simp [mlPos] at h
  | q + 1, j, h => by
    simp only [mlPos, List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨j', hj', rfl⟩ | rfl
    · have := mlPos_lt q j' hj'
      omega
    · omega

/-- The prefix of the length of `w` of its reading is `w`. -/
theorem pfx_getD (w : List α) (d₀ : α) : pfx (fun i => w.getD i d₀) w.length = w := by
  apply List.ext_getElem (length_pfx _ _)
  intro i h1 h2
  rw [getElem_pfx, List.getD_eq_getElem _ _ h2]

/-- Performing `t + 1` swaps is performing `t` swaps and then the `t`-th. -/
theorem swapsWord_take_succ (w : List α) (js : List ℕ) (t : ℕ) (ht : t < js.length) :
    swapsWord w (js.take (t + 1)) = swapAt (swapsWord w (js.take t)) (js.getD t 0) := by
  rw [List.take_add_one, swapsWord_append, List.getElem?_eq_getElem ht, List.getD_eq_getElem _ _ ht]
  rfl

/-- Reading a list along its index range recovers it. -/
theorem map_range_getD (js : List ℕ) : (List.range js.length).map (fun t => js.getD t 0) = js := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]

/-- **The letters of the words along a list of exchanges**: the letter at `i` of the word `t`, the word `w` after the
exchanges at the first `t` positions of `js` (`d₀` beyond the end). -/
def routeLetters (w : List α) (js : List ℕ) (d₀ : α) (t i : ℕ) : α := (swapsWord w (js.take t)).getD i d₀

/-- The prefix of the routed letters at step `t` is the word after `t` swaps. -/
theorem pfx_routeLetters (w : List α) (js : List ℕ) (d₀ : α) (t : ℕ) :
    pfx (routeLetters w js d₀ t) w.length = swapsWord w (js.take t) := by
  have h := pfx_getD (swapsWord w (js.take t)) d₀
  rw [length_swapsWord] at h
  exact h

/-- Swapping the routed prefix at step `t` gives the routed prefix at step `t + 1`. -/
theorem swapAt_routeLetters (w : List α) (js : List ℕ) (d₀ : α) (t : ℕ) (ht : t < js.length) :
    swapAt (pfx (routeLetters w js d₀ t) w.length) (js.getD t 0) = pfx (routeLetters w js d₀ (t + 1)) w.length := by
  rw [pfx_routeLetters, pfx_routeLetters, swapsWord_take_succ w js t ht]

end CombExt

namespace CChain

/-- The terms of an exchange set the two exchanged positions of the monomial. -/
theorem exch_mem_set {K : Type} [CommRing K] (d : ℕ) (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (μ : List (Option ℕ))
    {x : K × List (Option ℕ)} (hx : x ∈ exch d E j μ) : ∃ v w, x.2 = (μ.set j v).set (j + 1) w := by
  unfold exch at hx
  split at hx
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx
    exact ⟨_, _, rfl⟩
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨_, _, rfl⟩

/-- Setting positions `j` and `j + 1` leaves other positions unchanged. -/
theorem getD_set_set_ne (μ : List (Option ℕ)) {j i : ℕ} (h1 : i ≠ j) (h2 : i ≠ j + 1) (v w : Option ℕ) :
    ((μ.set j v).set (j + 1) w).getD i none = μ.getD i none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1),
    ← List.getD_eq_getElem?_getD]

end CChain

namespace VerificationData
open VerShared (routePos)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-! ## The exchange of a pair as the cut of the neutral exchange -/

/-- Tensoring with the empty word projection on the left is heterogeneously the identity on left
linear maps. -/
theorem heq_projNil_otensor {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    HEq (otensor laws (projWord laws W.proj []) f) f := by
  rw [show otensor laws (projWord laws W.proj []) f = f from oid_nil_otensor laws f hf]
  exact HEq.rfl

/-- **The exchange at the position of a pair is the cut of the neutral exchange of the pair.** -/
theorem swapN_val_heq : ∀ (P : List (Fin W.pieces)) (α γ : Fin W.pieces) (Q : List (Fin W.pieces)),
    HEq (W.swapN (P ++ α :: γ :: Q) P.length).1 (ocut R W.comp (W.exchMap P α γ Q))
  | [], α, γ, Q => by
    show HEq ((NMor.symm W α γ).tensor (NMor.id W Q)).1 _
    simp only [NMor.tensor, NMor.symm, NMor.id]
    rw [W.cut_otensor_cast _ _ (W.neutral_symm α γ)]
    refine heq_ocut W.comp rfl rfl ?_
    unfold exchMap
    have hX := obimod_ocast (jflat_append W.base [α, γ] Q).symm (jflat_append W.base [γ, α] Q).symm
      (obimod_otensor (W.obimod_neutral (W.neutral_symm α γ)) (W.obimod_projWord0 Q))
    exact (W.heq_projNil_otensor _ hX.1).symm.trans (heq_ocast _ _ _).symm
  | b :: P, α, γ, Q => by
    have ih := swapN_val_heq P α γ Q
    show HEq ((NMor.id W [b]).tensor (W.swapN (P ++ α :: γ :: Q) P.length)).1 _
    simp only [NMor.tensor, NMor.id]
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl rfl rfl (congrArg (R.jflat W.base) (CombExt.swapAt_append P α γ Q)) HEq.rfl ih).trans ?_
    refine HEq.trans (heq_ocast (jflat_append W.base [b] (P ++ α :: γ :: Q)).symm
      (jflat_append W.base [b] (P ++ γ :: α :: Q)).symm _).symm ?_
    rw [W.cut_otensor_cast _ _ (W.neutral_id [b])]
    refine heq_ocut W.comp rfl rfl ?_
    refine (heq_ocast _ _ _).trans ?_
    unfold exchMap
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (heq_otensor rfl rfl (jflat_append W.base P (α :: γ :: Q)) (jflat_append W.base P (γ :: α :: Q))
      HEq.rfl (heq_ocast _ _ _)).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor (jflat_append W.base [b] P).symm (jflat_append W.base [b] P).symm rfl rfl
      (W.heq_projWord_append [b] P).symm HEq.rfl

/-! ## The exchange on elements -/

/-- **The exchange at the positions `i, i + 1` on the elements of a word**, transported to a word equal to the
exchanged word. -/
def swapL (w : List (Fin W.pieces)) (i : ℕ) {w' : List (Fin W.pieces)} (h : CombExt.swapAt w i = w') :
    W.St laws w →ₗ[L.K] W.St laws w' :=
  (W.castW h).comp (ocompL laws (W.swapN w i).1)

/-- The left swap applies the swap map and casts. -/
theorem swapL_apply (w : List (Fin W.pieces)) (i : ℕ) {w' : List (Fin W.pieces)} (h : CombExt.swapAt w i = w')
    (y : W.St laws w) : W.swapL w i h y = W.castW h (ocomp laws (W.swapN w i).1 y) := rfl

/-- **The exchanges are multiplicative** for the products of the neutral algebras of the words (the cabled symmetry of
two letter algebras is an isomorphism of algebras). -/
def SwapMul : Prop :=
  ∀ (w : List (Fin W.pieces)) (i : ℕ), (W.swapN w i).comp (NMor.wordMul W w) =
    (NMor.wordMul W (CombExt.swapAt w i)).comp ((W.swapN w i).tensor (W.swapN w i))

/-- Casting a cut state is the cut of the cast state. -/
theorem castW_ocut {K K' : List (Fin W.pieces)} (h : K = K') (y : W.St laws K) :
    W.castW h (ocut R W.comp y) = ocut R W.comp (W.castW h y) := by
  subst h
  rfl

/-- **The exchange of a product of open-end elements is the product of the exchanged elements.** -/
theorem swap_sMul (hmul : W.SwapMul) (w : List (Fin W.pieces)) (i : ℕ) {x y : W.St laws w} (hx : W.IsOE w x) :
    ocomp laws (W.swapN w i).1 (W.sMul w x y) =
      W.sMul (CombExt.swapAt w i) (ocomp laws (W.swapN w i).1 x) (ocomp laws (W.swapN w i).1 y) := by
  have hfb := W.obimod_actual (W.swapN w i).2
  have hfc : ocut R W.comp (W.swapN w i).1 = (W.swapN w i).1 := W.actual_cut _ _ _ (W.swapN w i).2
  have h1 : ocomp laws (W.swapN w i).1 (W.wordMul0 w) = ((W.swapN w i).comp (NMor.wordMul W w)).1 := by
    show _ = ocomp laws (W.swapN w i).1 (NMor.wordMul W w).1
    rw [W.wordMul_cut w, ocomp_ocut_right laws W.comp_central _ _ hfb.1 hfb.2.1, ocut_ocomp, hfc]
  have h2 : ((NMor.wordMul W (CombExt.swapAt w i)).comp ((W.swapN w i).tensor (W.swapN w i))).1 =
      ocut R W.comp (ocomp laws (W.wordMul0 (CombExt.swapAt w i))
        (ocast R (jflat_append W.base w w).symm (jflat_append W.base (CombExt.swapAt w i) (CombExt.swapAt w i)).symm
          (otensor laws (W.swapN w i).1 (W.swapN w i).1))) := by
    show ocomp laws (NMor.wordMul W (CombExt.swapAt w i)).1 _ = _
    rw [W.wordMul_cut, ← ocut_ocomp]
    rfl
  have hin : ocomp laws (ocast R (jflat_append W.base w w).symm
      (jflat_append W.base (CombExt.swapAt w i) (CombExt.swapAt w i)).symm
      (otensor laws (W.swapN w i).1 (W.swapN w i).1)) (W.sTen x y) =
      W.sTen (ocomp laws (W.swapN w i).1 x) (ocomp laws (W.swapN w i).1 y) := by
    unfold sTen
    rw [← ocast_ocomp, otensor_ocomp laws _ _ _ _ hx.2.1 hfb.2.1]
  have hcx : ocut R W.comp (ocomp laws (W.swapN w i).1 x) = ocomp laws (W.swapN w i).1 x := by
    rw [ocut_ocomp, hfc]
  rw [sMul, ocomp_assoc, h1, hmul w i, h2, ← ocut_ocomp, ← ocomp_assoc, hin]
  show ocut R W.comp (W.sMul (CombExt.swapAt w i) _ _) = _
  rw [← W.sMul_ocut_left, hcx]

/-- **The exchange of a corner projection is the corner projection by the exchanged corner.** -/
theorem swapL_cornerL (hmul : W.SwapMul) (w : List (Fin W.pieces)) (i : ℕ) {w' : List (Fin W.pieces)}
    (h : CombExt.swapAt w i = w') {D : W.St laws w} (hD : W.IsOE w D) {y : W.St laws w} (hy : W.IsOE w y) :
    W.swapL w i h (W.cornerL D y) = W.cornerL (W.swapL w i h D) (W.swapL w i h y) := by
  subst h
  show ocomp laws (W.swapN w i).1 (W.sMul w (W.sMul w D y) D) =
    W.sMul _ (W.sMul _ (ocomp laws (W.swapN w i).1 D) (ocomp laws (W.swapN w i).1 y)) (ocomp laws (W.swapN w i).1 D)
  rw [W.swap_sMul hmul w i (W.isOE_sMul w D y hD hy), W.swap_sMul hmul w i hD]

/-- **The exchange at the position of a pair on elements** is the cut of the neutral exchange of the pair. -/
theorem swapL_exch {w : List (Fin W.pieces)} {P Q : List (Fin W.pieces)} {α γ : Fin W.pieces}
    (hw : w = P ++ α :: γ :: Q) {i : ℕ} (hi : i = P.length) {w' : List (Fin W.pieces)}
    (h : CombExt.swapAt w i = w') (hw' : P ++ γ :: α :: Q = w') (y : W.St laws w) :
    W.swapL w i h y = W.castW hw' (ocut R W.comp (ocomp laws (W.exchMap P α γ Q) (W.castW hw y))) := by
  subst hw hi
  apply eq_of_heq
  rw [swapL_apply]
  refine (W.castW_heq _ _).trans ?_
  refine HEq.trans ?_ (W.castW_heq _ _).symm
  rw [ocut_ocomp]
  exact heq_ocomp rfl rfl (congrArg (R.jflat W.base) (CombExt.swapAt_append P α γ Q)) (W.swapN_val_heq P α γ Q)
    (W.castW_heq _ _).symm

/-! ## Open-end elements under actual maps -/

/-- The word projection of the target absorbs an actual map. -/
theorem projWord_ocomp_actual {U K : List (Fin W.pieces)} {f : R.OMap (R.jflat W.base U) (R.jflat W.base K)}
    (hf : f ∈ W.actual U K) : ocomp laws (projWord laws W.proj K) f = f := by
  have h := W.actual_proj _ _ f hf
  conv_lhs => rw [← h]
  unfold compress
  rw [ocomp_assoc, W.projWord_idem']
  exact h

/-- **An actual map sends open-end elements to open-end elements.** -/
theorem isOE_nmor_ocomp {K K' : List (Fin W.pieces)} (f : W.NMor K K') {x : W.St laws K} (hx : W.IsOE K x) :
    W.IsOE K' (ocomp laws f.1 x) := by
  have hb := W.obimod_actual f.2
  refine ⟨R.leftLinear_compNode laws hb.1 _, olin_ocomp hb.2.2 hx.2.1, ?_⟩
  rw [ocomp_assoc, W.projWord_ocomp_actual f.2]

/-- Left swaps keep opened elements opened. -/
theorem isOE_swapL (w : List (Fin W.pieces)) (i : ℕ) {w' : List (Fin W.pieces)} (h : CombExt.swapAt w i = w')
    {y : W.St laws w} (hy : W.IsOE w y) : W.IsOE w' (W.swapL w i h y) :=
  W.isOE_castW h (W.isOE_nmor_ocomp _ hy)

/-- Heterogeneously equal neutral maps have heterogeneously equal underlying maps. -/
theorem NMor.heq_val {U U' K K' : List (Fin W.pieces)} (hU : U = U') (hK : K = K') {f : W.NMor U K}
    {g : W.NMor U' K'} (h : HEq f g) : HEq f.1 g.1 := by
  subst hU hK
  cases h
  rfl

/-- The swaps of equal words are heterogeneously equal. -/
theorem swapN_heq_of_eq {w w' : List (Fin W.pieces)} (h : w = w') (i : ℕ) : HEq (W.swapN w i) (W.swapN w' i) := by
  subst h
  rfl

/-! ## Congruence of the tensors of monomials -/

variable {W} {xs : (b : Fin W.pieces) → ℕ → W.St laws [b]} {ue : Fin W.pieces → List L.K}

/-- The moved letters of equal pieces are heterogeneously equal. -/
theorem mLetter_heq {b b' : Fin W.pieces} (h : b = b') (y : Option ℕ) :
    HEq (W.mLetter xs ue b y) (W.mLetter xs ue b' y) := by
  subst h
  rfl

/-- The left tensors of agreeing data are heterogeneously equal. -/
theorem ltenM_congr {a a' : ℕ → Fin W.pieces} {μ μ' : List (Option ℕ)} {E₀ E₀' : W.St laws []} (hE : E₀ = E₀') :
    ∀ k, (∀ i < k, a i = a' i) → (∀ i < k, μ.getD i none = μ'.getD i none) →
      HEq (W.ltenM xs ue a μ E₀ k) (W.ltenM xs ue a' μ' E₀' k)
  | 0, _, _ => by
    subst hE
    rfl
  | k + 1, ha, hμ => by
    show HEq (W.sTen (W.ltenM xs ue a μ E₀ k) (W.mLetter xs ue (a k) (μ.getD k none)))
      (W.sTen (W.ltenM xs ue a' μ' E₀' k) (W.mLetter xs ue (a' k) (μ'.getD k none)))
    rw [hμ k (Nat.lt_succ_self k)]
    exact W.heq_sTen (CombExt.pfx_congr k fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (congrArg (fun b => [b]) (ha k (Nat.lt_succ_self k)))
      (ltenM_congr hE k (fun i hi => ha i (Nat.lt_succ_of_lt hi)) fun i hi => hμ i (Nat.lt_succ_of_lt hi))
      (mLetter_heq (ha k (Nat.lt_succ_self k)) _)

/-- The right tensors of agreeing data are heterogeneously equal. -/
theorem rtenS_congr {a a' : ℕ → Fin W.pieces} {μ μ' : List (Option ℕ)} (j : ℕ) :
    ∀ m, (∀ i < m, a (j + i) = a' (j + i)) → (∀ i < m, μ.getD (j + i) none = μ'.getD (j + i) none) →
      HEq (W.rtenS xs ue a μ j m) (W.rtenS xs ue a' μ' j m)
  | 0, _, _ => HEq.rfl
  | m + 1, ha, hμ => by
    show HEq (W.sTen (W.rtenS xs ue a μ j m) (W.mLetter xs ue (a (j + m)) (μ.getD (j + m) none)))
      (W.sTen (W.rtenS xs ue a' μ' j m) (W.mLetter xs ue (a' (j + m)) (μ'.getD (j + m) none)))
    rw [hμ m (Nat.lt_succ_self m)]
    exact W.heq_sTen (CombExt.sfx_congr j m fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (congrArg (fun b => [b]) (ha m (Nat.lt_succ_self m)))
      (rtenS_congr j m (fun i hi => ha i (Nat.lt_succ_of_lt hi)) fun i hi => hμ i (Nat.lt_succ_of_lt hi))
      (mLetter_heq (ha m (Nat.lt_succ_self m)) _)

/-! ## The exchange of a projected monomial -/

/-- **The exchange of a projected monomial is the bounded exchange** (Section 15): the exchange at the positions
`J, J + 1` of a word sends the projected monomial `μ` of the chain of its prefixes to the combination of the projected
monomials of the terms of `CChain.exch` in the chain of the prefixes of the exchanged word, by the exchange tables of
the pair of letters; the corner of the word is carried to the corner of the exchanged word. -/
theorem swapL_monoL (hmul : W.SwapMul) {a a' : ℕ → Fin W.pieces} {Dc : ∀ k, W.St laws (pfx a k)}
    {Dc' : ∀ k, W.St laws (pfx a' k)} (Λ : W.AbsorbLaw a Dc xs) (Λ' : W.AbsorbLaw a' Dc' xs)
    (hD₀ : Dc 0 = (NMor.id W []).1) (hD₀' : Dc' 0 = (NMor.id W []).1)
    {N J : ℕ} (hJ : J + 1 < N) (h : CombExt.swapAt (pfx a N) J = pfx a' N)
    (hDN : W.IsOE (pfx a N) (Dc N)) (hDN' : W.IsOE (pfx a' N) (Dc' N)) (hDc' : ocut R W.comp (Dc' N) = Dc' N)
    (hDsw : W.swapL (pfx a N) J h (Dc N) = Dc' N)
    (hU : ∀ b, W.mLetter xs ue b none = RecordDatum.unitState laws W.proj [b]) {d : ℕ}
    (Etab : Fin W.pieces → Fin W.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (W.symm0 α γ) (W.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • W.sTen (xs γ h') (xs α g')).sum)
    (μ : List (Option ℕ)) (hμ : CChain.ValidMono d μ) (hlen : μ.length = N) :
    W.swapL (pfx a N) J h (CChain.monoL (W.elemT a Dc xs) (W.elemOne a Dc) (W.ueAt ue a) μ N) =
      ((CChain.exch d (Etab (a J) (a (J + 1))) J μ).map fun x =>
        x.1 • CChain.monoL (W.elemT a' Dc' xs) (W.elemOne a' Dc') (W.ueAt ue a') x.2 N).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, N = J + (m + 2) := ⟨N - J - 2, by omega⟩
  have hxs := Λ.isOE_xs
  have hE₀ : W.IsOE (pfx a 0) (Dc 0) := by
    rw [hD₀]
    exact W.isOE_nmor (NMor.id W [])
  have hE₀' : W.IsOE (pfx a' 0) (Dc' 0) := by
    rw [hD₀']
    exact W.isOE_nmor (NMor.id W [])
  have hw : pfx a (J + (m + 2)) = pfx a J ++ a J :: a (J + 1) :: CombExt.sfx a (J + 2) m := CombExt.pfx_pair a J m
  have hw' : pfx a J ++ a (J + 1) :: a J :: CombExt.sfx a (J + 2) m = pfx a' (J + (m + 2)) := by
    have h0 := CombExt.swapAt_append (pfx a J) (a J) (a (J + 1)) (CombExt.sfx a (J + 2) m)
    rw [length_pfx] at h0
    rw [← h, hw, h0]
  obtain ⟨hP, hR⟩ := List.append_inj (hw'.trans (CombExt.pfx_pair a' J m)) (by rw [length_pfx, length_pfx])
  simp only [List.cons.injEq] at hR
  obtain ⟨h1, h2, hS⟩ := hR
  have hmono : CChain.monoL (W.elemT a Dc xs) (W.elemOne a Dc) (W.ueAt ue a) μ (J + (m + 2)) =
      W.cornerL (Dc (J + (m + 2))) (W.ltenM xs ue a μ (Dc 0) (J + (m + 2))) := monoL_eq_proj Λ hE₀ μ (J + m + 1)
  have hmono' : ∀ μ', CChain.monoL (W.elemT a' Dc' xs) (W.elemOne a' Dc') (W.ueAt ue a') μ' (J + (m + 2)) =
      W.cornerL (Dc' (J + (m + 2))) (W.ltenM xs ue a' μ' (Dc' 0) (J + (m + 2))) := fun μ' =>
    monoL_eq_proj Λ' hE₀' μ' (J + m + 1)
  rw [hmono, W.swapL_cornerL hmul _ _ h hDN (isOE_ltenM hxs a μ hE₀ _), hDsw,
    W.swapL_exch hw (length_pfx a J).symm h hw', exch_ltenM hxs a μ hE₀ J m hw, ← ctxMap_apply,
    exchPair_cut hxs hU (Etab (a J) (a (J + 1))) (a J) (a (J + 1)) (hE (a J) (a (J + 1)))
      (isOE_ltenM hxs a μ hE₀ J) _ μ hμ J (by omega), map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨v, v', hx2⟩ := CChain.exch_mem_set d _ J μ hx
  have hlow : ∀ i < J, x.2.getD i none = μ.getD i none := fun i hi => by
    rw [hx2, CChain.getD_set_set_ne μ (by omega) (by omega)]
  have hhigh : ∀ i < m, x.2.getD (J + 2 + i) none = μ.getD (J + 2 + i) none := fun i hi => by
    rw [hx2, CChain.getD_set_set_ne μ (by omega) (by omega)]
  have hel : W.castW hw' (W.sTen (W.ltenM xs ue a μ (Dc 0) J)
      (W.sTen (W.sTen (W.mLetter xs ue (a (J + 1)) (x.2.getD J none)) (W.mLetter xs ue (a J) (x.2.getD (J + 1) none)))
        (W.rtenS xs ue a μ (J + 2) m))) = W.ltenM xs ue a' x.2 (Dc' 0) (J + (m + 2)) := by
    apply eq_of_heq
    refine (W.castW_heq _ _).trans ?_
    refine HEq.trans ?_ (ltenM_split hxs a' x.2 hE₀' J (m + 2)).symm
    refine HEq.trans ?_ (W.heq_sTen rfl (CombExt.sfx_two a' J m).symm HEq.rfl (rtenS_two hxs a' x.2 J m).symm)
    refine W.heq_sTen hP (by rw [h1, h2, hS]; try rfl) ?_ ?_
    · exact ltenM_congr (by rw [hD₀, hD₀']) J (CombExt.eq_of_pfx_eq J hP) fun i hi => (hlow i hi).symm
    · refine W.heq_sTen (by rw [h1, h2]) hS ?_ ?_
      · exact W.heq_sTen (congrArg (fun b => [b]) h1) (congrArg (fun b => [b]) h2) (mLetter_heq h1 _)
          (mLetter_heq h2 _)
      · exact rtenS_congr (J + 2) m (CombExt.eq_of_sfx_eq (J + 2) m hS) fun i hi => (hhigh i hi).symm
  simp only [Function.comp_apply, map_smul]
  rw [hmono' x.2, ctxMap_apply, castW_ocut, W.cornerL_ocut _ hDN' hDc', hel]

/-! ## The unit relations of the chain of a word -/

/-- **The unit relation of the chain of a word** from the unit law of its corners: when the corner of each prefix
extended by a letter absorbs the corner of the prefix tensored with the unit of the letter,
`D_{k+1} (D_k ⊗ u) D_{k+1} = D_{k+1}`, the identity of the level `k + 1` is the projected tensor of the identity of the
level `k` with the unit of the letter expanded over its members. -/
theorem unitOK_of (hU : ∀ b, W.mLetter xs ue b none = RecordDatum.unitState laws W.proj [b]) {d : ℕ}
    (hue : ∀ b, (ue b).length = d) {a : ℕ → Fin W.pieces} {Dc : ∀ k, W.St laws (pfx a k)} (k : ℕ)
    (hcu : W.cornerL (Dc (k + 1)) (W.sTen (Dc k) (RecordDatum.unitState laws W.proj [a k])) = Dc (k + 1)) :
    CChain.UnitOK d (W.elemT a Dc xs) (W.elemOne a Dc) (W.ueAt ue a) k := by
  refine ⟨hue (a k), ?_⟩
  have h := Tu_eq_cornerL (W := W) (xs := xs) (ue := ue) (Dc := Dc) k none (Dc k)
  rw [hU, hcu] at h
  rw [← hue (a k)]
  exact h.symm

/-! ## The coordinates along a list of exchanges -/

variable (W) in
/-- **The exchange from the word `t` to the word `t + 1`** of a family of words given by letter functions, on elements:
the exchange at the positions `j t, j t + 1` (zero when the words do not differ by it). -/
def transferL (a : ℕ → ℕ → Fin W.pieces) (j : ℕ → ℕ) (N t : ℕ) :
    W.St laws (pfx (a t) N) →ₗ[L.K] W.St laws (pfx (a (t + 1)) N) :=
  if h : CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N then W.swapL (pfx (a t) N) (j t) h else 0

/-- The left transfer at step `t` is the left swap at the routed position. -/
theorem transferL_eq (a : ℕ → ℕ → Fin W.pieces) (j : ℕ → ℕ) (N t : ℕ)
    (h : CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) :
    W.transferL a j N t = W.swapL (pfx (a t) N) (j t) h :=
  dite_eq_left h

variable (W) in
/-- **The element after the exchanges** `0, …, t - 1` of a family of words, from an element `y₀` of the word `0`. -/
abbrev routeElem (a : ℕ → ℕ → Fin W.pieces) (j : ℕ → ℕ) (N : ℕ) (y₀ : W.St laws (pfx (a 0) N)) (t : ℕ) :
    W.St laws (pfx (a t) N) :=
  CChain.transfersElem (M := fun t k => W.St laws (pfx (a t) k)) N (W.transferL a j N) y₀ t

/-- The routed element at step `t + 1` is the left transfer of the routed element at `t`. -/
theorem routeElem_succ (a : ℕ → ℕ → Fin W.pieces) (j : ℕ → ℕ) (N : ℕ) (y₀ : W.St laws (pfx (a 0) N)) (t : ℕ) :
    W.routeElem a j N y₀ (t + 1) = W.transferL a j N t (W.routeElem a j N y₀ t) := rfl

/-- **The coordinates of an element along the exchanges of a routing** (Lemma 15.24, adjacent exchanges): for a family
of words, each obtained from the previous one by the exchange at the positions `j t, j t + 1`, with corners carried to
the next corners by the exchanges, the coordinates `CChain.transfers` (by the exchange tables of the exchanged pairs of
letters) give the element after every number of exchanges over the flagged members of its word. -/
theorem routeTransfers_spec (hmul : W.SwapMul) (a : ℕ → ℕ → Fin W.pieces) (Dc : ∀ t k, W.St laws (pfx (a t) k))
    (j : ℕ → ℕ) (N n : ℕ) (Λ : ∀ t ≤ n, W.AbsorbLaw (a t) (Dc t) xs)
    (hD₀ : ∀ t ≤ n, Dc t 0 = (NMor.id W []).1) (hj : ∀ t < n, j t + 1 < N)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N)
    (hDN : ∀ t ≤ n, W.IsOE (pfx (a t) N) (Dc t N) ∧ ocut R W.comp (Dc t N) = Dc t N)
    (hDsw : ∀ t (ht : t < n), W.swapL (pfx (a t) N) (j t) (hT t ht) (Dc t N) = Dc (t + 1) N)
    (hU : ∀ b, W.mLetter xs ue b none = RecordDatum.unitState laws W.proj [b]) {d : ℕ}
    (Etab : Fin W.pieces → Fin W.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (W.symm0 α γ) (W.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • W.sTen (xs γ h') (xs α g')).sum)
    (hist : ℕ → List (CChain.Entry L.K))
    (hu : ∀ t < n, ∀ k < N, CChain.UnitOK d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (W.ueAt ue (a t)) k)
    (hf : ∀ t < n, ∀ k < N, CChain.FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ n, ∀ k < N, CChain.LevelOK d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (hist t) k)
    (hue : ∀ b, (ue b).length = d) (hd : 0 < d) (ζ₀ : List L.K) (hζ₀ : ζ₀.length = CChain.nAt (hist 0) N)
    (y₀ : W.St laws (pfx (a 0) N))
    (hy₀ : y₀ = ∑ c ∈ Finset.range (CChain.nAt (hist 0) N),
      ζ₀.getD c 0 • CChain.zN d (W.elemT (a 0) (Dc 0) xs) (W.elemOne (a 0) (Dc 0)) (hist 0) N c) :
    ∀ t ≤ n, (CChain.transfers d (fun t => W.ueAt ue (a t)) hist (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀
        t).length = CChain.nAt (hist t) N ∧
      W.routeElem a j N y₀ t = ∑ c ∈ Finset.range (CChain.nAt (hist t) N),
        (CChain.transfers d (fun t => W.ueAt ue (a t)) hist (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀
          t).getD c 0 • CChain.zN d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (hist t) N c :=
  CChain.transfers_spec d (M := fun t k => W.St laws (pfx (a t) k)) (fun t => W.elemT (a t) (Dc t) xs)
    (fun t => W.elemOne (a t) (Dc t)) (fun t => W.ueAt ue (a t)) hist (fun t => Etab (a t (j t)) (a t (j t + 1))) j N
    (W.transferL a j N) n
    (fun t ht μ hμ hlen => by
      rw [W.transferL_eq a j N t (hT t ht)]
      exact swapL_monoL hmul (Λ t ht.le) (Λ (t + 1) ht) (hD₀ t ht.le) (hD₀ (t + 1) ht) (hj t ht) (hT t ht)
        (hDN t ht.le).1 (hDN (t + 1) ht).1 (hDN (t + 1) ht).2 (hDsw t ht) hU Etab hE μ hμ hlen)
    hu hf hlev (fun t _ k _ => hue (a t k)) hd ζ₀ hζ₀ y₀ hy₀

/-! ## The element after the exchanges -/

/-- **The exchanges carry corner projections to corner projections** along a list of exchanges. -/
theorem routeElem_cornerL (hmul : W.SwapMul) (a : ℕ → ℕ → Fin W.pieces) (Dc : ∀ t k, W.St laws (pfx (a t) k))
    (j : ℕ → ℕ) (N n : ℕ) (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N)
    (hDN : ∀ t ≤ n, W.IsOE (pfx (a t) N) (Dc t N))
    (hDsw : ∀ t (ht : t < n), W.swapL (pfx (a t) N) (j t) (hT t ht) (Dc t N) = Dc (t + 1) N)
    {Y₀ : W.St laws (pfx (a 0) N)} (hY₀ : W.IsOE (pfx (a 0) N) Y₀) :
    ∀ t ≤ n, W.IsOE (pfx (a t) N) (W.routeElem a j N Y₀ t) ∧
      W.routeElem a j N (W.cornerL (Dc 0 N) Y₀) t = W.cornerL (Dc t N) (W.routeElem a j N Y₀ t)
  | 0, _ => ⟨hY₀, rfl⟩
  | t + 1, ht => by
    obtain ⟨hoe, hel⟩ := routeElem_cornerL hmul a Dc j N n hT hDN hDsw hY₀ t (Nat.le_of_succ_le ht)
    have htn : t < n := Nat.lt_of_succ_le ht
    rw [routeElem_succ, routeElem_succ, W.transferL_eq a j N t (hT t htn)]
    refine ⟨W.isOE_swapL _ _ _ hoe, ?_⟩
    rw [hel, W.swapL_cornerL hmul _ _ _ (hDN t htn.le) hoe, hDsw t htn]

/-- **The element after a list of exchanges is the composite of the exchanges** applied to the actual state. -/
theorem routeElem_heq (a : ℕ → ℕ → Fin W.pieces) (j : ℕ → ℕ) (N n : ℕ)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) (m : W.NMor [] (pfx (a 0) N)) :
    ∀ t ≤ n, HEq (W.routeElem a j N m.1 t) ((W.swapsN (pfx (a 0) N) ((List.range t).map j)).comp m).1
  | 0, _ => by
    show HEq m.1 ((NMor.id W (pfx (a 0) N)).comp m).1
    rw [NMor.id_comp]
  | t + 1, ht => by
    have htn : t < n := Nat.lt_of_succ_le ht
    have ih := routeElem_heq a j N n hT m t htn.le
    have hw := CombExt.swapsWord_range a j N n hT t htn.le
    show HEq (W.transferL a j N t (W.routeElem a j N m.1 t)) _
    rw [W.transferL_eq a j N t (hT t htn), swapL_apply]
    refine (W.castW_heq _ _).trans ?_
    have e1 : HEq (ocomp laws (W.swapN (pfx (a t) N) (j t)).1 (W.routeElem a j N m.1 t))
        ((W.swapN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t)).comp
          ((W.swapsN (pfx (a 0) N) ((List.range t).map j)).comp m)).1 :=
      heq_ocomp rfl (congrArg (R.jflat W.base) hw.symm)
        (congrArg (fun w => R.jflat W.base (CombExt.swapAt w (j t))) hw.symm)
        (NMor.heq_val W hw.symm (congrArg (CombExt.swapAt · (j t)) hw.symm) (W.swapN_heq_of_eq hw.symm (j t))) ih
    refine e1.trans ?_
    have e2 : W.swapsN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) [j t] =
        W.swapN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t) :=
      NMor.id_comp W _ _ _
    have e3 : HEq ((W.swapsN (pfx (a 0) N) ((List.range t).map j ++ [j t])).comp m)
        ((W.swapN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t)).comp
          ((W.swapsN (pfx (a 0) N) ((List.range t).map j)).comp m)) := by
      refine (NMor.heq_comp rfl rfl (CombExt.swapsWord_append _ _ _) (W.swapsN_append_heq _ _ _) HEq.rfl).trans ?_
      rw [NMor.comp_assoc, e2]
      exact HEq.rfl
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    exact (NMor.heq_val W rfl (CombExt.swapsWord_append _ _ _) e3).symm

/-- **The coordinates of a routed corner element** (Lemma 15.24, adjacent exchanges): if the corner projection of an
actual state `m` of the word `0` has the coordinates `ζ₀` over the flagged members of its chain, the corner projection
of the composite of the exchanges with `m` has the coordinates `CChain.transfers` over the flagged members of the chain
of the last word. -/
theorem routeCoords (hmul : W.SwapMul) (a : ℕ → ℕ → Fin W.pieces) (Dc : ∀ t k, W.St laws (pfx (a t) k))
    (j : ℕ → ℕ) (N n : ℕ) (Λ : ∀ t ≤ n, W.AbsorbLaw (a t) (Dc t) xs)
    (hD₀ : ∀ t ≤ n, Dc t 0 = (NMor.id W []).1) (hj : ∀ t < n, j t + 1 < N)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N)
    (hDN : ∀ t ≤ n, W.IsOE (pfx (a t) N) (Dc t N) ∧ ocut R W.comp (Dc t N) = Dc t N)
    (hDsw : ∀ t (ht : t < n), W.swapL (pfx (a t) N) (j t) (hT t ht) (Dc t N) = Dc (t + 1) N)
    (hU : ∀ b, W.mLetter xs ue b none = RecordDatum.unitState laws W.proj [b]) {d : ℕ}
    (Etab : Fin W.pieces → Fin W.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (W.symm0 α γ) (W.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • W.sTen (xs γ h') (xs α g')).sum)
    (hist : ℕ → List (CChain.Entry L.K))
    (hu : ∀ t < n, ∀ k < N, CChain.UnitOK d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (W.ueAt ue (a t)) k)
    (hf : ∀ t < n, ∀ k < N, CChain.FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ n, ∀ k < N, CChain.LevelOK d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (hist t) k)
    (hue : ∀ b, (ue b).length = d) (hd : 0 < d) (ζ₀ : List L.K) (hζ₀ : ζ₀.length = CChain.nAt (hist 0) N)
    (m : W.NMor [] (pfx (a 0) N))
    (hy₀ : W.cornerL (Dc 0 N) m.1 = ∑ c ∈ Finset.range (CChain.nAt (hist 0) N),
      ζ₀.getD c 0 • CChain.zN d (W.elemT (a 0) (Dc 0) xs) (W.elemOne (a 0) (Dc 0)) (hist 0) N c) :
    (CChain.transfers d (fun t => W.ueAt ue (a t)) hist (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀
        n).length = CChain.nAt (hist n) N ∧
      W.cornerL (Dc n N) (W.castW (CombExt.swapsWord_range a j N n hT n le_rfl)
          ((W.swapsN (pfx (a 0) N) ((List.range n).map j)).comp m).1) =
        ∑ c ∈ Finset.range (CChain.nAt (hist n) N),
          (CChain.transfers d (fun t => W.ueAt ue (a t)) hist (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀
            n).getD c 0 • CChain.zN d (W.elemT (a n) (Dc n) xs) (W.elemOne (a n) (Dc n)) (hist n) N c := by
  obtain ⟨hlen, hel⟩ := routeTransfers_spec hmul a Dc j N n Λ hD₀ hj hT hDN hDsw hU Etab hE hist hu hf hlev hue hd
    ζ₀ hζ₀ (W.cornerL (Dc 0 N) m.1) hy₀ n le_rfl
  refine ⟨hlen, ?_⟩
  rw [← hel, (routeElem_cornerL hmul a Dc j N n hT (fun t ht => (hDN t ht).1) hDsw (W.isOE_nmor m) n le_rfl).2]
  congr 1
  exact eq_of_heq ((W.castW_heq _ _).trans (routeElem_heq a j N n hT m n le_rfl).symm)

/-! ## The routing of a placement -/

/-- **The exchanged corner** from the actual form of the exchange of corners. -/
theorem swapL_val_of_heq (w : List (Fin W.pieces)) (i : ℕ) {w' : List (Fin W.pieces)} (h : CombExt.swapAt w i = w')
    {D : W.NMor [] w} {D' : W.NMor [] w'} (hD : HEq ((W.swapN w i).comp D) D') : W.swapL w i h D.1 = D'.1 := by
  apply eq_of_heq
  show HEq (W.castW h (ocomp laws (W.swapN w i).1 D.1)) D'.1
  exact (W.castW_heq _ _).trans (NMor.heq_val W rfl h hD)

/-- **The positions of the exchanges of a routing map are positions of pairs** of the source word. -/
theorem routePos_lt : ∀ (W₀ U : List (Fin W.pieces)) (ord : List ℕ) (φ : W.NMor W₀ U),
    W.routeMor W₀ U ord = some φ → ∀ j ∈ routePos (V := W.toShared) W₀ U ord, j + 1 < W₀.length
  | W₀, [], [], _, _ => by
    intro j hj
    simp [routePos] at hj
  | W₀, u :: U, q :: ord, φ, h => by
    unfold routeMor at h
    split_ifs at h with hq
    change Option.map _ (W.routeMor (W₀.take q ++ W₀.drop (q + 1)) U
      (ord.map fun r => if r < q then r else r - 1)) = some φ at h
    obtain ⟨φ', hφ', -⟩ := Option.map_eq_some_iff.mp h
    have ih := routePos_lt _ U _ φ' hφ'
    have hlen : (W₀.take q ++ W₀.drop (q + 1)).length + 1 = W₀.length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    intro j hj
    simp only [routePos, List.mem_append, List.mem_map] at hj
    rcases hj with hj | ⟨j', hj', rfl⟩
    · have := CombExt.mlPos_lt q j hj
      omega
    · have := ih j' hj'
      omega
  | _, [], _ :: _, _, h => by simp [routeMor] at h
  | _, _ :: _, [], _, h => by simp [routeMor] at h

/-- Casting a neutral state is heterogeneously equal to it. -/
theorem castN_heq {K K' : List (Fin W.pieces)} (h : K = K') (f : W.NMor [] K) : HEq (W.castN h f) f := by
  subst h
  rfl

/-- The swap sequences of equal words and equal positions are heterogeneously equal. -/
theorem swapsN_heq_of_eq₂ {w w' : List (Fin W.pieces)} (hw : w = w') {js js' : List ℕ} (hjs : js = js') :
    HEq (W.swapsN w js) (W.swapsN w' js') := by
  subst hw hjs
  rfl

/-- **The coordinates of the routed corner element of a placement** (Section 15): for the routing map
`φ` of a placement from the word `W₀` to the word `U` and the words along its exchanges (`CombExt.routeLetters` of the
positions `routePos`), with their chains, if the corner projection of an actual state `m` of `W₀` has the coordinates
`ζ₀` over the flagged members of the chain of `W₀`, the corner projection of `φ ∘ m` has the coordinates
`CChain.transfers` over the flagged members of the chain of `U`. -/
theorem routeMor_coords (hmul : W.SwapMul) {W₀ U : List (Fin W.pieces)} {ord : List ℕ} {φ : W.NMor W₀ U}
    (hφ : W.routeMor W₀ U ord = some φ) {js : List ℕ} (hjs : routePos (V := W.toShared) W₀ U ord = js)
    {a : ℕ → ℕ → Fin W.pieces} (Dc : ∀ t k, W.St laws (pfx (a t) k))
    (Λ : ∀ t ≤ js.length, W.AbsorbLaw (a t) (Dc t) xs) (hD₀ : ∀ t ≤ js.length, Dc t 0 = (NMor.id W []).1)
    (hT : ∀ t < js.length, CombExt.swapAt (pfx (a t) W₀.length) (js.getD t 0) = pfx (a (t + 1)) W₀.length)
    (hDN : ∀ t ≤ js.length,
      W.IsOE (pfx (a t) W₀.length) (Dc t W₀.length) ∧ ocut R W.comp (Dc t W₀.length) = Dc t W₀.length)
    (hDsw : ∀ t (ht : t < js.length),
      W.swapL (pfx (a t) W₀.length) (js.getD t 0) (hT t ht) (Dc t W₀.length) = Dc (t + 1) W₀.length)
    (hU : ∀ b, W.mLetter xs ue b none = RecordDatum.unitState laws W.proj [b]) {d : ℕ}
    (Etab : Fin W.pieces → Fin W.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (W.symm0 α γ) (W.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • W.sTen (xs γ h') (xs α g')).sum)
    (hist : ℕ → List (CChain.Entry L.K))
    (hu : ∀ t < js.length, ∀ k < W₀.length,
      CChain.UnitOK d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (W.ueAt ue (a t)) k)
    (hf : ∀ t < js.length, ∀ k < W₀.length, CChain.FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ js.length, ∀ k < W₀.length,
      CChain.LevelOK d (W.elemT (a t) (Dc t) xs) (W.elemOne (a t) (Dc t)) (hist t) k)
    (hue : ∀ b, (ue b).length = d) (hd : 0 < d) (ζ₀ : List L.K)
    (hζ₀ : ζ₀.length = CChain.nAt (hist 0) W₀.length) (h0 : pfx (a 0) W₀.length = W₀)
    (hn : pfx (a js.length) W₀.length = U) (m : W.NMor [] W₀)
    (hy₀ : W.cornerL (Dc 0 W₀.length) (W.castW h0.symm m.1) = ∑ c ∈ Finset.range (CChain.nAt (hist 0) W₀.length),
      ζ₀.getD c 0 • CChain.zN d (W.elemT (a 0) (Dc 0) xs) (W.elemOne (a 0) (Dc 0)) (hist 0) W₀.length c) :
    (CChain.transfers d (fun t => W.ueAt ue (a t)) hist (fun t => Etab (a t (js.getD t 0)) (a t (js.getD t 0 + 1)))
        (fun t => js.getD t 0) W₀.length ζ₀ js.length).length = CChain.nAt (hist js.length) W₀.length ∧
      W.cornerL (Dc js.length W₀.length) (W.castW hn.symm (φ.comp m).1) =
        ∑ c ∈ Finset.range (CChain.nAt (hist js.length) W₀.length),
          (CChain.transfers d (fun t => W.ueAt ue (a t)) hist
            (fun t => Etab (a t (js.getD t 0)) (a t (js.getD t 0 + 1))) (fun t => js.getD t 0) W₀.length ζ₀
            js.length).getD c 0 •
          CChain.zN d (W.elemT (a js.length) (Dc js.length) xs) (W.elemOne (a js.length) (Dc js.length))
            (hist js.length) W₀.length c := by
  have hj : ∀ t < js.length, js.getD t 0 + 1 < W₀.length := by
    intro t ht
    have hmem : js.getD t 0 ∈ js := by
      rw [List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem ht
    have hpos := W.routePos_lt W₀ U ord φ hφ
    rw [hjs] at hpos
    exact hpos _ hmem
  obtain ⟨hlen, hel⟩ := routeCoords hmul a Dc (fun t => js.getD t 0) W₀.length js.length Λ hD₀ hj hT hDN hDsw hU
    Etab hE hist hu hf hlev hue hd ζ₀ hζ₀ (W.castN h0.symm m) (by rw [castN_val]; exact hy₀)
  refine ⟨hlen, ?_⟩
  rw [← hel]
  congr 1
  apply eq_of_heq
  refine (W.castW_heq _ _).trans (HEq.trans ?_ (W.castW_heq _ _).symm)
  obtain ⟨hU', hφ'⟩ := W.routeMor_heq_swapsN W₀ U ord φ hφ
  rw [hjs] at hU' hφ'
  have hmap := CombExt.map_range_getD js
  have hX : U = CombExt.swapsWord (pfx (a 0) W₀.length) ((List.range js.length).map fun t => js.getD t 0) := by
    rw [hmap, h0, hU']
  exact NMor.heq_val W rfl hX (NMor.heq_comp rfl h0.symm hX (hφ'.trans (W.swapsN_heq_of_eq₂ h0.symm hmap.symm))
    (W.castN_heq h0.symm m).symm)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
