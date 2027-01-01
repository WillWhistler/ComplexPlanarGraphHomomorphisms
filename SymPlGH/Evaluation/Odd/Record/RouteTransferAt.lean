module

public import SymPlGH.Evaluation.Odd.Record.RouteExchAt
public import SymPlGH.Evaluation.Odd.Record.RoutePlace

/-!
# The coordinates along the exchanges of a routing at a member

Lemma 15.24 (an adjacent exchange rebrackets with the two adjacent positions as siblings;
at most `O(N²)` exchanges suffice for each sorting or repositioning).

At a member `C` of the phase calculation over an abstract action, with the cut of the member passing the ranges of the
letter algebras (`PhaseComp.CompPasses`) and the units of the letters crossing the letter elements
(`PhaseComp.UnitCross`), on words of read pieces:

* `PhaseComp.RouteAt.routeMor_heq_swapsN`: **the routing map of a placement is the composite of the exchanges at the
  positions `routePos`**, which carry the source word to the target word.
* `PhaseComp.routeTransfers_spec`: **the coordinates of an element along the exchanges of a routing**, by
  `CChain.transfers` over the flagged members of the chains of the routed words.
* `PhaseComp.routeMor_coords`: **the coordinates of the routed corner element of a placement**: if the corner
  projection of an actual state `m` of the source word has the coordinates `ζ₀`, the corner projection of `φ ∘ m` has
  the coordinates `CChain.transfers` over the flagged members of the chain of the target word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators
open CombExt (pfx length_pfx)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}
  {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {ue : Fin V.pieces → List L.K}

/-! ## Words of read pieces along exchanges -/

/-- Swapping in a live word gives a live word. -/
theorem liveWord_swapAt {w : List (Fin V.pieces)} (hw : C.LiveWord w) (j : ℕ) : C.LiveWord (CombExt.swapAt w j) :=
  fun p hp => hw p ((CombExt.swapAt_perm w j).mem_iff.mp hp)

/-- A sequence of swaps of a live word gives a live word. -/
theorem liveWord_swapsWord {w : List (Fin V.pieces)} (hw : C.LiveWord w) (js : List ℕ) :
    C.LiveWord (CombExt.swapsWord w js) :=
  fun p hp => hw p ((CombExt.swapsWord_perm w js).mem_iff.mp hp)

/-- The words of a family obtained by exchanges from a word of read pieces are words of read pieces. -/
theorem liveWord_route (a : ℕ → ℕ → Fin V.pieces) (j : ℕ → ℕ) (N n : ℕ)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) (hlive : C.LiveWord (pfx (a 0) N)) :
    ∀ t ≤ n, C.LiveWord (pfx (a t) N)
  | 0, _ => hlive
  | t + 1, ht => by
    rw [← hT t (Nat.lt_of_succ_le ht)]
    exact liveWord_swapAt (liveWord_route a j N n hT hlive t (Nat.le_of_succ_le ht)) _

/-! ## The composites of exchanges -/

namespace RouteAt

/-- The swap sequences of equal words and equal positions are heterogeneously equal. -/
theorem swapsN_heq_of_eq₂ {w w' : List (Fin V.pieces)} (hw : w = w') {js js' : List ℕ} (hjs : js = js') :
    HEq (C.swapsN w js) (C.swapsN w' js') := by
  subst hw hjs
  rfl

/-- **The composite along a concatenation of position lists** is the composite of the composites, on a word of read
pieces. -/
theorem swapsN_append_heq : ∀ (w : List (Fin V.pieces)) (js₁ js₂ : List ℕ), C.LiveWord w →
    HEq (C.swapsN w (js₁ ++ js₂)) ((C.swapsN (CombExt.swapsWord w js₁) js₂).comp (C.swapsN w js₁))
  | w, [], js₂, hw => heq_of_eq (comp_id hw _).symm
  | w, j :: js₁, js₂, hw => by
    have ih := swapsN_append_heq (CombExt.swapAt w j) js₁ js₂ (liveWord_swapAt hw j)
    show HEq ((C.swapsN (CombExt.swapAt w j) (js₁ ++ js₂)).comp (C.swapN w j))
      ((C.swapsN (CombExt.swapsWord (CombExt.swapAt w j) js₁) js₂).comp
        ((C.swapsN (CombExt.swapAt w j) js₁).comp (C.swapN w j)))
    refine (heq_comp rfl rfl (CombExt.swapsWord_append _ js₁ js₂) ih HEq.rfl).trans ?_
    exact heq_of_eq (comp_assoc _ _ _)

/-- **The composite along positions shifted by one** is the composite of the tail tensored with the identity of the
first letter, on a word of read pieces. -/
theorem swapsN_cons_map_heq (b : Fin V.pieces) : ∀ (w : List (Fin V.pieces)) (js : List ℕ), C.LiveWord (b :: w) →
    HEq (C.swapsN (b :: w) (js.map (· + 1))) ((NMor.id C [b]).tensor (C.swapsN w js))
  | w, [], hw => heq_of_eq (id_tensor_id [b] w hw).symm
  | w, j :: js, hw => by
    have hb : C.LiveWord [b] := fun p hp => hw p (by
      rw [List.mem_singleton] at hp
      rw [hp]
      exact List.mem_cons_self)
    have ih := swapsN_cons_map_heq b (CombExt.swapAt w j) js (liveWord_swapAt hw (j + 1))
    show HEq ((C.swapsN (b :: CombExt.swapAt w j) (js.map (· + 1))).comp ((NMor.id C [b]).tensor (C.swapN w j)))
      ((NMor.id C [b]).tensor ((C.swapsN (CombExt.swapAt w j) js).comp (C.swapN w j)))
    refine (heq_comp rfl rfl (CombExt.swapsWord_cons_map b _ js) ih HEq.rfl).trans ?_
    exact heq_of_eq (id_tensor_comp [b] hb _ _).symm

/-- **`moveLeft` is the composite of the exchanges at the positions `q - 1, …, 1, 0`**, on a word of read pieces. -/
theorem moveLeft_heq_swapsN (a : Fin V.pieces) : ∀ (A₁ B : List (Fin V.pieces)), C.LiveWord (A₁ ++ a :: B) →
    HEq (NMor.moveLeft C a A₁ B) (C.swapsN (A₁ ++ a :: B) (CombExt.mlPos A₁.length))
  | [], B, _ => HEq.rfl
  | b :: A₁, B, hlive => by
    have ih := moveLeft_heq_swapsN a A₁ B fun p hp => hlive p (List.mem_cons_of_mem _ hp)
    have hlive' : C.LiveWord (a :: b :: (A₁ ++ B)) := fun p hp => hlive p (by
      simp only [List.mem_cons, List.mem_append] at hp ⊢
      tauto)
    have h1 : CombExt.swapsWord (b :: (A₁ ++ a :: B)) ((CombExt.mlPos A₁.length).map (· + 1)) =
        b :: a :: (A₁ ++ B) := by
      rw [CombExt.swapsWord_cons_map, CombExt.swapsWord_mlPos]
    have h2 : a :: b :: (A₁ ++ B) =
        CombExt.swapsWord (CombExt.swapsWord (b :: (A₁ ++ a :: B)) ((CombExt.mlPos A₁.length).map (· + 1))) [0] := by
      rw [h1]
      rfl
    show HEq (((NMor.symm C b a).tensor (NMor.id C (A₁ ++ B))).comp ((NMor.id C [b]).tensor (NMor.moveLeft C a A₁ B)))
      (C.swapsN (b :: (A₁ ++ a :: B)) ((CombExt.mlPos A₁.length).map (· + 1) ++ [0]))
    refine HEq.trans ?_ (swapsN_append_heq (b :: (A₁ ++ a :: B)) _ [0] hlive).symm
    refine heq_comp rfl h1.symm h2 ?_ ?_
    · have e : ∀ (P : List (Fin V.pieces)) (hP : P = b :: a :: (A₁ ++ B)),
          HEq ((NMor.symm C b a).tensor (NMor.id C (A₁ ++ B))) (C.swapsN P [0]) := by
        intro P hP
        subst hP
        exact heq_of_eq (id_comp hlive' _).symm
      exact e _ h1
    · exact (heq_tensor rfl rfl rfl (CombExt.swapsWord_mlPos a A₁ B).symm HEq.rfl ih).trans
        (swapsN_cons_map_heq b (A₁ ++ a :: B) (CombExt.mlPos A₁.length) hlive).symm

/-- **The routing map of a placement is the composite of the exchanges at the positions `routePos`** (Lemma 15.24: at
most `O(N²)` exchanges suffice for each sorting or repositioning), which carry the source word to the target word,
on a source word of read pieces. -/
theorem routeMor_heq_swapsN : ∀ (W U : List (Fin V.pieces)) (ord : List ℕ) (φ : C.NMor W U), C.LiveWord W →
    C.routeMor W U ord = some φ →
      CombExt.swapsWord W (VerShared.routePos (V := V) W U ord) = U ∧
        HEq φ (C.swapsN W (VerShared.routePos (V := V) W U ord))
  | W, [], [], φ, _, h => by
    unfold routeMor at h
    split_ifs at h with hW
    subst hW
    cases h
    exact ⟨rfl, heq_of_eq rfl⟩
  | W, u :: U, q :: ord, φ, hW, h => by
    unfold routeMor at h
    split_ifs at h with hq
    change Option.map _ (C.routeMor (W.take q ++ W.drop (q + 1)) U
      (ord.map fun r => if r < q then r else r - 1)) = some φ at h
    obtain ⟨φ', hφ', rfl⟩ := Option.map_eq_some_iff.mp h
    have hW' : C.LiveWord (W.take q ++ W.drop (q + 1)) := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact hW p (List.mem_of_mem_take hp)
      · exact hW p (List.mem_of_mem_drop hp)
    obtain ⟨hU', hφ''⟩ := routeMor_heq_swapsN _ U _ φ' hW' hφ'
    have hu : W[q] = u := by
      have h2 := hq.2
      rw [List.getElem?_eq_getElem hq.1] at h2
      exact Option.some.inj h2
    have hsplit : W = W.take q ++ u :: W.drop (q + 1) := VerShared.word_split W q u hq.1 hu
    have hlen : (W.take q).length = q := List.length_take_of_le (by omega)
    have hml : CombExt.swapsWord W (CombExt.mlPos q) = u :: (W.take q ++ W.drop (q + 1)) := by
      have h0 := CombExt.swapsWord_mlPos u (W.take q) (W.drop (q + 1))
      rw [hlen, ← hsplit] at h0
      exact h0
    have hfin : CombExt.swapsWord (CombExt.swapsWord W (CombExt.mlPos q))
        ((VerShared.routePos (V := V) (W.take q ++ W.drop (q + 1)) U
          (ord.map fun r => if r < q then r else r - 1)).map (· + 1)) = u :: U := by
      rw [hml, CombExt.swapsWord_cons_map, hU']
    refine ⟨?_, ?_⟩
    · show CombExt.swapsWord W (CombExt.mlPos q ++ _) = u :: U
      rw [CombExt.swapsWord_append, hfin]
    · show HEq _ (C.swapsN W (CombExt.mlPos q ++ _))
      refine HEq.trans ?_ (swapsN_append_heq W _ _ hW).symm
      refine heq_comp rfl hml.symm hfin.symm ?_ ?_
      · have hl2 : C.LiveWord (u :: (W.take q ++ W.drop (q + 1))) := by
          rw [← hml]
          exact liveWord_swapsWord hW _
        exact ((heq_tensor rfl rfl rfl hU'.symm HEq.rfl hφ'').trans (swapsN_cons_map_heq u _ _ hl2).symm).trans
          (swapsN_heq_of_eq₂ hml.symm rfl)
      · have e : ∀ (W₀ : List (Fin V.pieces)) (hW₀ : W₀ = W.take q ++ u :: W.drop (q + 1)),
            HEq (NMor.castSrc C hW₀ (NMor.moveLeft C u (W.take q) (W.drop (q + 1))))
              (C.swapsN W₀ (CombExt.mlPos q)) := by
          intro W₀ hW₀
          subst hW₀
          have hm := moveLeft_heq_swapsN (C := C) u (W.take q) (W.drop (q + 1)) (by rw [← hsplit]; exact hW)
          rw [hlen] at hm
          exact hm
        exact e W hsplit
  | _, [], _ :: _, φ, _, h => by unfold routeMor at h; cases h
  | _, _ :: _, [], φ, _, h => by unfold routeMor at h; cases h

end RouteAt

/-! ## The exchanges of a family of words -/

variable (C) in
/-- **The exchange from the word `t` to the word `t + 1`** of a family of words given by letter functions, on elements:
the exchange at the positions `j t, j t + 1` (zero when the words do not differ by it). -/
def transferL (a : ℕ → ℕ → Fin V.pieces) (j : ℕ → ℕ) (N t : ℕ) :
    A.St (pfx (a t) N) →ₗ[L.K] A.St (pfx (a (t + 1)) N) :=
  if h : CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N then C.swapL (pfx (a t) N) (j t) h else 0

/-- The left transfer at step `t` is the left swap at the routed position. -/
theorem transferL_eq (a : ℕ → ℕ → Fin V.pieces) (j : ℕ → ℕ) (N t : ℕ)
    (h : CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) :
    C.transferL a j N t = C.swapL (pfx (a t) N) (j t) h :=
  dite_eq_left h

variable (C) in
/-- **The element after the exchanges** `0, …, t - 1` of a family of words, from an element `y₀` of the word `0`. -/
abbrev routeElem (a : ℕ → ℕ → Fin V.pieces) (j : ℕ → ℕ) (N : ℕ) (y₀ : A.St (pfx (a 0) N)) (t : ℕ) :
    A.St (pfx (a t) N) :=
  CChain.transfersElem (M := fun t k => A.St (pfx (a t) k)) N (C.transferL a j N) y₀ t

/-- The routed element at step `t + 1` is the left transfer of the routed element at `t`. -/
theorem routeElem_succ (a : ℕ → ℕ → Fin V.pieces) (j : ℕ → ℕ) (N : ℕ) (y₀ : A.St (pfx (a 0) N)) (t : ℕ) :
    C.routeElem a j N y₀ (t + 1) = C.transferL a j N t (C.routeElem a j N y₀ t) := rfl

/-- **The coordinates of an element along the exchanges of a routing** (Lemma 15.24, adjacent exchanges): for a family
of words of read pieces, each obtained from the previous one by the exchange at the positions `j t, j t + 1`, with
corners carried to the next corners by the exchanges, the coordinates `CChain.transfers` (by the exchange tables of the
exchanged pairs of letters) give the element after every number of exchanges over the flagged members of its word. -/
theorem routeTransfers_spec (hA : A.Laws) (hpass : C.CompPasses) (hUC : C.UnitCross) (a : ℕ → ℕ → Fin V.pieces)
    (Dc : ∀ t k, A.St (pfx (a t) k)) (j : ℕ → ℕ) (N n : ℕ) (Λ : ∀ t ≤ n, C.AbsorbLaw (a t) (Dc t) xs)
    (hD₀ : ∀ t ≤ n, Dc t 0 = (NMor.id C []).1) (hj : ∀ t < n, j t + 1 < N)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) (hlive : C.LiveWord (pfx (a 0) N))
    (hDN : ∀ t ≤ n, A.IsOE (pfx (a t) N) (Dc t N))
    (hDsw : ∀ t (ht : t < n), C.swapL (pfx (a t) N) (j t) (hT t ht) (Dc t N) = Dc (t + 1) N)
    (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1) {d : ℕ}
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (hist : ℕ → List (CChain.Entry L.K))
    (hu : ∀ t < n, ∀ k < N, CChain.UnitOK d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t))
      (V.ueAt ue (a t)) k)
    (hf : ∀ t < n, ∀ k < N, CChain.FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ n, ∀ k < N, CChain.LevelOK d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t)) (hist t) k)
    (hue : ∀ b, (ue b).length = d) (hd : 0 < d) (ζ₀ : List L.K) (hζ₀ : ζ₀.length = CChain.nAt (hist 0) N)
    (y₀ : A.St (pfx (a 0) N))
    (hy₀ : y₀ = ∑ c ∈ Finset.range (CChain.nAt (hist 0) N),
      ζ₀.getD c 0 • CChain.zN d (C.elemT (a 0) (Dc 0) xs) (elemOne (a 0) (Dc 0)) (hist 0) N c) :
    ∀ t ≤ n, (CChain.transfers d (fun t => V.ueAt ue (a t)) hist
        (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀ t).length = CChain.nAt (hist t) N ∧
      C.routeElem a j N y₀ t = ∑ c ∈ Finset.range (CChain.nAt (hist t) N),
        (CChain.transfers d (fun t => V.ueAt ue (a t)) hist
          (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀ t).getD c 0 •
          CChain.zN d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t)) (hist t) N c :=
  CChain.transfers_spec d (M := fun t k => A.St (pfx (a t) k)) (fun t => C.elemT (a t) (Dc t) xs)
    (fun t => elemOne (a t) (Dc t)) (fun t => V.ueAt ue (a t)) hist
    (fun t => Etab (a t (j t)) (a t (j t + 1))) j N (C.transferL a j N) n
    (fun t ht μ hμ hlen => by
      rw [transferL_eq a j N t (hT t ht)]
      exact swapL_monoL hA hpass hUC (Λ t ht.le) (Λ (t + 1) ht) (hD₀ t ht.le) (hD₀ (t + 1) ht) (hj t ht) (hT t ht)
        (liveWord_route a j N n hT hlive t ht.le) (hDN t ht.le) (hDN (t + 1) ht) (hDsw t ht) hU Etab hE μ hμ hlen)
    hu hf hlev (fun t _ k _ => hue (a t k)) hd ζ₀ hζ₀ y₀ hy₀

/-! ## The element after the exchanges -/

/-- **The exchanges carry corner projections to corner projections** along a list of exchanges of words of read
pieces. -/
theorem routeElem_cornerL (hA : A.Laws) (a : ℕ → ℕ → Fin V.pieces) (Dc : ∀ t k, A.St (pfx (a t) k))
    (j : ℕ → ℕ) (N n : ℕ) (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N)
    (hlive : C.LiveWord (pfx (a 0) N)) (hDN : ∀ t ≤ n, A.IsOE (pfx (a t) N) (Dc t N))
    (hDsw : ∀ t (ht : t < n), C.swapL (pfx (a t) N) (j t) (hT t ht) (Dc t N) = Dc (t + 1) N)
    {Y₀ : A.St (pfx (a 0) N)} (hY₀ : A.IsOE (pfx (a 0) N) Y₀) :
    ∀ t ≤ n, A.IsOE (pfx (a t) N) (C.routeElem a j N Y₀ t) ∧
      C.routeElem a j N (C.cornerL (Dc 0 N) Y₀) t = C.cornerL (Dc t N) (C.routeElem a j N Y₀ t)
  | 0, _ => ⟨hY₀, rfl⟩
  | t + 1, ht => by
    obtain ⟨hoe, hel⟩ := routeElem_cornerL hA a Dc j N n hT hlive hDN hDsw hY₀ t (Nat.le_of_succ_le ht)
    have htn : t < n := Nat.lt_of_succ_le ht
    rw [routeElem_succ, routeElem_succ, transferL_eq a j N t (hT t htn)]
    refine ⟨isOE_swapL hA _ _ _ hoe, ?_⟩
    rw [hel, swapL_cornerL hA _ _ (liveWord_route a j N n hT hlive t htn.le) _ (hDN t htn.le) hoe, hDsw t htn]

/-- **The element after a list of exchanges is the composite of the exchanges** applied to the actual state, on words
of read pieces. -/
theorem routeElem_heq (a : ℕ → ℕ → Fin V.pieces) (j : ℕ → ℕ) (N n : ℕ)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) (hlive : C.LiveWord (pfx (a 0) N))
    (m : C.NMor [] (pfx (a 0) N)) :
    ∀ t ≤ n, HEq (C.routeElem a j N m.1 t) ((C.swapsN (pfx (a 0) N) ((List.range t).map j)).comp m).1
  | 0, _ => by
    show HEq m.1 ((NMor.id C (pfx (a 0) N)).comp m).1
    rw [RouteAt.id_comp hlive]
  | t + 1, ht => by
    have htn : t < n := Nat.lt_of_succ_le ht
    have ih := routeElem_heq a j N n hT hlive m t htn.le
    have hw := CombExt.swapsWord_range a j N n hT t htn.le
    show HEq (C.transferL a j N t (C.routeElem a j N m.1 t)) _
    rw [transferL_eq a j N t (hT t htn), swapL_apply]
    refine (A.castW_heq _ _).trans ?_
    have e1 : HEq (ocomp laws (C.swapN (pfx (a t) N) (j t)).1 (C.routeElem a j N m.1 t))
        ((C.swapN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t)).comp
          ((C.swapsN (pfx (a 0) N) ((List.range t).map j)).comp m)).1 :=
      heq_ocomp rfl (congrArg A.nw hw.symm) (congrArg (fun w => A.nw (CombExt.swapAt w (j t))) hw.symm)
        (RouteAt.heq_val hw.symm (congrArg (CombExt.swapAt · (j t)) hw.symm) (RouteAt.swapN_heq_of_eq hw.symm rfl))
        ih
    refine e1.trans ?_
    have hlw : C.LiveWord (CombExt.swapAt (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t)) :=
      liveWord_swapAt (liveWord_swapsWord hlive _) _
    have e2 : C.swapsN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) [j t] =
        C.swapN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t) :=
      RouteAt.id_comp hlw _
    have e3 : HEq ((C.swapsN (pfx (a 0) N) ((List.range t).map j ++ [j t])).comp m)
        ((C.swapN (CombExt.swapsWord (pfx (a 0) N) ((List.range t).map j)) (j t)).comp
          ((C.swapsN (pfx (a 0) N) ((List.range t).map j)).comp m)) := by
      refine (RouteAt.heq_comp rfl rfl (CombExt.swapsWord_append _ _ _)
        (RouteAt.swapsN_append_heq _ _ _ hlive) HEq.rfl).trans ?_
      rw [RouteAt.comp_assoc, e2]
      exact HEq.rfl
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    exact (RouteAt.heq_val rfl (CombExt.swapsWord_append _ _ _) e3).symm

/-- **The coordinates of a routed corner element** (Lemma 15.24, adjacent exchanges): if the corner projection of an
actual state `m` of the word `0` has the coordinates `ζ₀` over the flagged members of its chain, the corner projection
of the composite of the exchanges with `m` has the coordinates `CChain.transfers` over the flagged members of the chain
of the last word. -/
theorem routeCoords (hA : A.Laws) (hpass : C.CompPasses) (hUC : C.UnitCross) (a : ℕ → ℕ → Fin V.pieces)
    (Dc : ∀ t k, A.St (pfx (a t) k)) (j : ℕ → ℕ) (N n : ℕ) (Λ : ∀ t ≤ n, C.AbsorbLaw (a t) (Dc t) xs)
    (hD₀ : ∀ t ≤ n, Dc t 0 = (NMor.id C []).1) (hj : ∀ t < n, j t + 1 < N)
    (hT : ∀ t < n, CombExt.swapAt (pfx (a t) N) (j t) = pfx (a (t + 1)) N) (hlive : C.LiveWord (pfx (a 0) N))
    (hDN : ∀ t ≤ n, A.IsOE (pfx (a t) N) (Dc t N))
    (hDsw : ∀ t (ht : t < n), C.swapL (pfx (a t) N) (j t) (hT t ht) (Dc t N) = Dc (t + 1) N)
    (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1) {d : ℕ}
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (hist : ℕ → List (CChain.Entry L.K))
    (hu : ∀ t < n, ∀ k < N, CChain.UnitOK d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t))
      (V.ueAt ue (a t)) k)
    (hf : ∀ t < n, ∀ k < N, CChain.FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ n, ∀ k < N, CChain.LevelOK d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t)) (hist t) k)
    (hue : ∀ b, (ue b).length = d) (hd : 0 < d) (ζ₀ : List L.K) (hζ₀ : ζ₀.length = CChain.nAt (hist 0) N)
    (m : C.NMor [] (pfx (a 0) N))
    (hy₀ : C.cornerL (Dc 0 N) m.1 = ∑ c ∈ Finset.range (CChain.nAt (hist 0) N),
      ζ₀.getD c 0 • CChain.zN d (C.elemT (a 0) (Dc 0) xs) (elemOne (a 0) (Dc 0)) (hist 0) N c) :
    (CChain.transfers d (fun t => V.ueAt ue (a t)) hist
        (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀ n).length = CChain.nAt (hist n) N ∧
      C.cornerL (Dc n N) (A.castW (CombExt.swapsWord_range a j N n hT n le_rfl)
          ((C.swapsN (pfx (a 0) N) ((List.range n).map j)).comp m).1) =
        ∑ c ∈ Finset.range (CChain.nAt (hist n) N),
          (CChain.transfers d (fun t => V.ueAt ue (a t)) hist
            (fun t => Etab (a t (j t)) (a t (j t + 1))) j N ζ₀ n).getD c 0 •
            CChain.zN d (C.elemT (a n) (Dc n) xs) (elemOne (a n) (Dc n)) (hist n) N c := by
  obtain ⟨hlen, hel⟩ := routeTransfers_spec hA hpass hUC a Dc j N n Λ hD₀ hj hT hlive hDN hDsw hU Etab hE hist hu hf
    hlev hue hd ζ₀ hζ₀ (C.cornerL (Dc 0 N) m.1) hy₀ n le_rfl
  refine ⟨hlen, ?_⟩
  rw [← hel, (routeElem_cornerL hA a Dc j N n hT hlive hDN hDsw (isOE_nmor hA m) n le_rfl).2]
  congr 1
  exact eq_of_heq ((A.castW_heq _ _).trans (routeElem_heq a j N n hT hlive m n le_rfl).symm)

/-! ## The routing of a placement -/

/-- **The exchanged corner** from the actual form of the exchange of corners. -/
theorem swapL_val_of_heq (w : List (Fin V.pieces)) (i : ℕ) {w' : List (Fin V.pieces)} (h : CombExt.swapAt w i = w')
    {D : C.NMor [] w} {D' : C.NMor [] w'} (hD : HEq ((C.swapN w i).comp D) D') : C.swapL w i h D.1 = D'.1 := by
  apply eq_of_heq
  show HEq (A.castW h (ocomp laws (C.swapN w i).1 D.1)) D'.1
  exact (A.castW_heq _ _).trans (RouteAt.heq_val rfl h hD)

/-- **The positions of the exchanges of a routing map are positions of pairs** of the source word. -/
theorem routePos_lt : ∀ (W₀ U : List (Fin V.pieces)) (ord : List ℕ) (φ : C.NMor W₀ U),
    C.routeMor W₀ U ord = some φ → ∀ j ∈ VerShared.routePos (V := V) W₀ U ord, j + 1 < W₀.length
  | W₀, [], [], _, _ => by
    intro j hj
    simp [VerShared.routePos] at hj
  | W₀, u :: U, q :: ord, φ, h => by
    unfold routeMor at h
    split_ifs at h with hq
    change Option.map _ (C.routeMor (W₀.take q ++ W₀.drop (q + 1)) U
      (ord.map fun r => if r < q then r else r - 1)) = some φ at h
    obtain ⟨φ', hφ', -⟩ := Option.map_eq_some_iff.mp h
    have ih := routePos_lt _ U _ φ' hφ'
    have hlen : (W₀.take q ++ W₀.drop (q + 1)).length + 1 = W₀.length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    intro j hj
    simp only [VerShared.routePos, List.mem_append, List.mem_map] at hj
    rcases hj with hj | ⟨j', hj', rfl⟩
    · have := CombExt.mlPos_lt q j hj
      omega
    · have := ih j' hj'
      omega
  | _, [], _ :: _, _, h => by simp [routeMor] at h
  | _, _ :: _, [], _, h => by simp [routeMor] at h

/-- Casting a neutral state is heterogeneously equal to it. -/
theorem castN_heq {K K' : List (Fin V.pieces)} (h : K = K') (f : C.NMor [] K) : HEq (castN C h f) f := by
  subst h
  rfl

/-- **The coordinates of the routed corner element of a placement** (Section 15): for the routing map
`φ` of a placement from a word `W₀` of read pieces to the word `U` and the words along its exchanges (positions
`routePos`), with their chains, if the corner projection of an actual state `m` of `W₀` has the coordinates `ζ₀` over
the flagged members of the chain of `W₀`, the corner projection of `φ ∘ m` has the coordinates `CChain.transfers` over
the flagged members of the chain of `U`. -/
theorem routeMor_coords (hA : A.Laws) (hpass : C.CompPasses) (hUC : C.UnitCross) {W₀ U : List (Fin V.pieces)}
    {ord : List ℕ} {φ : C.NMor W₀ U} (hφ : C.routeMor W₀ U ord = some φ) (hW₀ : C.LiveWord W₀) {js : List ℕ}
    (hjs : VerShared.routePos (V := V) W₀ U ord = js) {a : ℕ → ℕ → Fin V.pieces}
    (Dc : ∀ t k, A.St (pfx (a t) k)) (Λ : ∀ t ≤ js.length, C.AbsorbLaw (a t) (Dc t) xs)
    (hD₀ : ∀ t ≤ js.length, Dc t 0 = (NMor.id C []).1)
    (hT : ∀ t < js.length, CombExt.swapAt (pfx (a t) W₀.length) (js.getD t 0) = pfx (a (t + 1)) W₀.length)
    (hDN : ∀ t ≤ js.length, A.IsOE (pfx (a t) W₀.length) (Dc t W₀.length))
    (hDsw : ∀ t (ht : t < js.length),
      C.swapL (pfx (a t) W₀.length) (js.getD t 0) (hT t ht) (Dc t W₀.length) = Dc (t + 1) W₀.length)
    (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1) {d : ℕ}
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (hist : ℕ → List (CChain.Entry L.K))
    (hu : ∀ t < js.length, ∀ k < W₀.length,
      CChain.UnitOK d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t)) (V.ueAt ue (a t)) k)
    (hf : ∀ t < js.length, ∀ k < W₀.length, CChain.FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ js.length, ∀ k < W₀.length,
      CChain.LevelOK d (C.elemT (a t) (Dc t) xs) (elemOne (a t) (Dc t)) (hist t) k)
    (hue : ∀ b, (ue b).length = d) (hd : 0 < d) (ζ₀ : List L.K)
    (hζ₀ : ζ₀.length = CChain.nAt (hist 0) W₀.length) (h0 : pfx (a 0) W₀.length = W₀)
    (hn : pfx (a js.length) W₀.length = U) (m : C.NMor [] W₀)
    (hy₀ : C.cornerL (Dc 0 W₀.length) (A.castW h0.symm m.1) = ∑ c ∈ Finset.range (CChain.nAt (hist 0) W₀.length),
      ζ₀.getD c 0 • CChain.zN d (C.elemT (a 0) (Dc 0) xs) (elemOne (a 0) (Dc 0)) (hist 0) W₀.length c) :
    (CChain.transfers d (fun t => V.ueAt ue (a t)) hist
        (fun t => Etab (a t (js.getD t 0)) (a t (js.getD t 0 + 1))) (fun t => js.getD t 0) W₀.length ζ₀
        js.length).length = CChain.nAt (hist js.length) W₀.length ∧
      C.cornerL (Dc js.length W₀.length) (A.castW hn.symm (φ.comp m).1) =
        ∑ c ∈ Finset.range (CChain.nAt (hist js.length) W₀.length),
          (CChain.transfers d (fun t => V.ueAt ue (a t)) hist
            (fun t => Etab (a t (js.getD t 0)) (a t (js.getD t 0 + 1))) (fun t => js.getD t 0) W₀.length ζ₀
            js.length).getD c 0 •
          CChain.zN d (C.elemT (a js.length) (Dc js.length) xs) (elemOne (a js.length) (Dc js.length))
            (hist js.length) W₀.length c := by
  have hj : ∀ t < js.length, js.getD t 0 + 1 < W₀.length := by
    intro t ht
    have hmem : js.getD t 0 ∈ js := by
      rw [List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem ht
    have hpos := routePos_lt W₀ U ord φ hφ
    rw [hjs] at hpos
    exact hpos _ hmem
  have hlive0 : C.LiveWord (pfx (a 0) W₀.length) := by
    rw [h0]
    exact hW₀
  obtain ⟨hlen, hel⟩ := routeCoords hA hpass hUC a Dc (fun t => js.getD t 0) W₀.length js.length Λ hD₀ hj hT hlive0
    hDN hDsw hU Etab hE hist hu hf hlev hue hd ζ₀ hζ₀ (castN C h0.symm m) (by rw [castN_val]; exact hy₀)
  refine ⟨hlen, ?_⟩
  rw [← hel]
  congr 1
  apply eq_of_heq
  refine (A.castW_heq _ _).trans (HEq.trans ?_ (A.castW_heq _ _).symm)
  obtain ⟨hU', hφ'⟩ := RouteAt.routeMor_heq_swapsN W₀ U ord φ hW₀ hφ
  rw [hjs] at hU' hφ'
  have hmap := CombExt.map_range_getD js
  have hX : U = CombExt.swapsWord (pfx (a 0) W₀.length) ((List.range js.length).map fun t => js.getD t 0) := by
    rw [hmap, h0, hU']
  exact RouteAt.heq_val rfl hX (RouteAt.heq_comp rfl h0.symm hX
    (hφ'.trans (RouteAt.swapsN_heq_of_eq₂ h0.symm hmap.symm)) (castN_heq h0.symm m).symm)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
