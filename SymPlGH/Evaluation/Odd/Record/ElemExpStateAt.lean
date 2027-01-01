module

public import SymPlGH.Evaluation.Odd.Record.ElemGenCoords
public import SymPlGH.Evaluation.Odd.Record.ElemCopiesAt

/-!
# The exponent product as joined generator copies, and its coordinates, at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action, the exponent product `b_1^{k_1} ⋯ b_t^{k_t}`
(`PhaseComp.expState`) is the tensor product of the states of the list of its generator copies
(`PhaseComp.copyList`), nested to the right and closed by the cut unit of the empty word (`PhaseComp.rfoldN`,
`PhaseComp.expState_heq_rfoldN`); joined one after the other from the cut unit of the empty word they give the same
product (`PhaseComp.copiesTenN_heq_rfoldN`). So on the comb over the word of an exponent list, read as the prefix of a
letter function, the corner projection of the exponent product has the coordinates `copiesCoords` over the flagged
members of the word (`PhaseComp.expState_coords`).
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

namespace PhaseComp

open VerShared (repWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
  {A : PhaseAction V} {C : PhaseComp A}

/-! ## Units of the empty word -/

/-- **The cut unit of the empty word on the left of an actual state** is neutral. -/
theorem sTen_idNil_left_nmor (hA : A.Laws) {K : List (Fin V.pieces)} (x : C.NMor [] K) :
    A.sTen (NMor.id C []).1 x.1 = x.1 := by
  have hb := C.actual_bimodule x.1 x.2
  have hc : ocut R C.comp x.1 = x.1 := C.actual_cut _ _ x.1 x.2
  have e : A.sTen (NMor.id C []).1 x.1 =
      ocast R (by rw [A.nw_nil]; rfl) (A.nw_append [] K).symm
        (otensor laws (ocut R C.comp (A.projWord [])) x.1) := rfl
  rw [e, otensor_ocut_left laws C.comp_central, hA.projWord_nil, otensor_ocast_left, oid_nil_otensor laws x.1 hb.1,
    ocut_ocast, hc, ocast_ocast]
  rfl

/-- **The cut unit of the empty word on the right of an actual state** is neutral. -/
theorem sTen_idNil_right_nmor (hA : A.Laws) {K : List (Fin V.pieces)} (x : C.NMor [] K) :
    HEq (A.sTen x.1 (NMor.id C []).1) x.1 := by
  have hb := C.actual_bimodule x.1 x.2
  have hc : ocut R C.comp x.1 = x.1 := C.actual_cut _ _ x.1 x.2
  have e : A.sTen x.1 (NMor.id C []).1 =
      ocast R (by rw [A.nw_nil]; rfl) (A.nw_append K []).symm
        (otensor laws x.1 (ocut R C.comp (A.projWord []))) := rfl
  rw [e, otensor_ocut_right laws C.comp_central (PhaseWire.passes_nw_nil _) _ _ hb.2.1, hA.projWord_nil,
    otensor_ocast_right, otensor_oid_nil laws x.1 hb.1, ocut_ocast, ocut_ocast, hc, ocast_ocast, ocast_ocast]
  exact heq_ocast _ _ _

/-! ## The copies of an exponent list -/

variable {Cl : Type} {letterOf : Cl → Fin V.pieces}

variable (C) in
/-- **The generator copies of an exponent list**, in order: `k_1` copies of `b_1`, …, `k_t` copies of `b_t`: the
generators repeated by their exponents. -/
abbrev copyList : List (C.ColouredGen Cl letterOf) → List ℕ → List (C.ColouredGen Cl letterOf) := repSeq

variable (C) in
/-- **The tensor product of the states of a list of copies**, nested to the right, closed by the cut unit of the empty
word. -/
def rfoldN : (cs : List (C.ColouredGen Cl letterOf)) → C.NMor [] (cs.flatMap fun g => g.word)
  | [] => NMor.id C []
  | g :: cs => g.state.tensor (rfoldN cs)

/-- The right fold of a list headed by a generator, at a member. -/
theorem rfoldN_cons (g : C.ColouredGen Cl letterOf) (cs : List (C.ColouredGen Cl letterOf)) :
    (rfoldN C (g :: cs)).1 = A.sTen g.state.1 (rfoldN C cs).1 := rfl

variable (C) in
/-- The states of a list of copies in front of an element, nested to the right. -/
def preS {K : List (Fin V.pieces)} : (cs : List (C.ColouredGen Cl letterOf)) → A.St K →
    A.St ((cs.flatMap fun g => g.word) ++ K)
  | [], X => X
  | g :: cs, X => A.castW (List.append_assoc _ _ _).symm (A.sTen g.state.1 (preS cs X))

/-- The prefix state respects transport along an equality of words, at a member. -/
theorem preS_heq {K K' : List (Fin V.pieces)} (hK : K = K') (cs : List (C.ColouredGen Cl letterOf))
    {X : A.St K} {X' : A.St K'} (hX : HEq X X') : HEq (preS C cs X) (preS C cs X') := by
  subst hK
  cases hX
  rfl

/-- The right fold of a concatenation, at a member, is the prefix state of the first part over the
    right fold of the second. -/
theorem rfoldN_append_heq : ∀ (cs ds : List (C.ColouredGen Cl letterOf)),
    HEq (rfoldN C (cs ++ ds)).1 (preS C cs (rfoldN C ds).1)
  | [], ds => HEq.rfl
  | g :: cs, ds => by
    rw [List.cons_append, rfoldN_cons]
    refine HEq.trans ?_ (PhaseAction.castW_heq A _ _).symm
    exact PhaseAction.heq_sTen A rfl (by rw [List.flatMap_append]; rfl) HEq.rfl (rfoldN_append_heq cs ds)

/-- The repeated word as a flattened list. -/
theorem repWord_eq_flatMap (g : C.ColouredGen Cl letterOf) :
    ∀ k, repWord g.word k = (List.replicate k g).flatMap fun g => g.word
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, ← repWord_eq_flatMap g k]
    rfl

/-- The `k`-fold repeated state tensored with `X`, at a member, is the prefix state of `k` copies
    of the generator over `X`. -/
theorem repState_heq_preS (hA : A.Laws) (g : C.ColouredGen Cl letterOf) {K : List (Fin V.pieces)}
    (X : C.NMor [] K) :
    ∀ k, HEq (A.sTen (repState C g.state k).1 X.1) (preS C (List.replicate k g) X.1)
  | 0 => heq_of_eq (sTen_idNil_left_nmor hA X)
  | k + 1 => by
    have e : (repState C g.state (k + 1)).1 = A.sTen g.state.1 (repState C g.state k).1 := rfl
    rw [e]
    refine (heq_of_eq (A.sTen_assoc g.state.1 (repState C g.state k).1 X.1)).trans ?_
    refine (PhaseAction.castW_heq A _ _).trans (HEq.trans ?_ (PhaseAction.castW_heq A _ _).symm)
    exact PhaseAction.heq_sTen A rfl (by rw [repWord_eq_flatMap g k]; rfl) HEq.rfl (repState_heq_preS hA g X k)

/-- The expanded word as a flattened list. -/
theorem expWord_eq_flatMap : ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    expWord gs ks = (copyList C gs ks).flatMap fun g => g.word
  | [], _ => rfl
  | _ :: _, [] => rfl
  | g :: gs, k :: ks => by
    show repWord g.word k ++ expWord gs ks = (List.replicate k g ++ copyList C gs ks).flatMap fun g => g.word
    rw [List.flatMap_append, repWord_eq_flatMap g k, expWord_eq_flatMap gs ks]

/-- **The exponent product is the product of the states of its copies** (Section 15). -/
theorem expState_heq_rfoldN (hA : A.Laws) :
    ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ), HEq (expState C gs ks).1 (rfoldN C (copyList C gs ks)).1
  | [], _ => HEq.rfl
  | _ :: _, [] => HEq.rfl
  | g :: gs, k :: ks => by
    have e : (expState C (g :: gs) (k :: ks)).1 = A.sTen (repState C g.state k).1 (expState C gs ks).1 := rfl
    rw [e]
    refine (repState_heq_preS hA g (expState C gs ks) k).trans ?_
    refine HEq.trans ?_ (rfoldN_append_heq (List.replicate k g) (copyList C gs ks)).symm
    exact preS_heq (expWord_eq_flatMap gs ks) _ (expState_heq_rfoldN hA gs ks)

/-! ## The copies joined one after the other -/

variable (C) in
/-- Transport of a state along an equality of words. -/
def castN {K K' : List (Fin V.pieces)} (h : K = K') (f : C.NMor [] K) : C.NMor [] K' := h ▸ f

/-- The underlying map of a cast neutral map, at a member. -/
theorem castN_val {K K' : List (Fin V.pieces)} (h : K = K') (f : C.NMor [] K) : (castN C h f).1 = A.castW h f.1 := by
  subst h
  rfl

variable (C) in
/-- **The states of the copies `0, …, i - 1` joined from the left to the cut unit of the empty word**, one after the
other, on the prefix of `a` reached after the copies. -/
def copiesTenN (a : ℕ → Fin V.pieces) (bs : ℕ → Fin V.pieces) (ws : ℕ → List (Fin V.pieces))
    (GN : (i : ℕ) → C.NMor [] (bs i :: ws i)) (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t]) :
    ∀ i, C.NMor [] (pfx a (CChain.lvl (fun i => (ws i).length + 1) 0 i))
  | 0 => NMor.id C []
  | i + 1 => castN C (V.pfx_add_eq a _ (bs i) (ws i) (hab i)).symm ((copiesTenN a bs ws GN hab i).tensor (GN i))

/-- The underlying map of the tensor of the copies, at a member. -/
theorem copiesTenN_val (a : ℕ → Fin V.pieces) (bs : ℕ → Fin V.pieces) (ws : ℕ → List (Fin V.pieces))
    (GN : (i : ℕ) → C.NMor [] (bs i :: ws i)) (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t]) :
    ∀ i, (copiesTenN C a bs ws GN hab i).1 = copiesTen A a bs ws (fun i => (GN i).1) 0 (NMor.id C []).1 hab i
  | 0 => rfl
  | i + 1 => (castN_val _ _).trans (congrArg (A.castW _) (congrArg₂ A.sTen (copiesTenN_val a bs ws GN hab i) rfl))

/-- **The copies joined one after the other give the product of the states of the copies** (Section 15): when the copy
`i` is the generator `cs[i]` on the word `bs i :: ws i`, the states of the copies joined from the left to the cut unit
of the empty word are the right-nested product of the states. -/
theorem copiesTenN_heq_rfoldN (hA : A.Laws) (a : ℕ → Fin V.pieces) (bs : ℕ → Fin V.pieces)
    (ws : ℕ → List (Fin V.pieces)) (GN : (i : ℕ) → C.NMor [] (bs i :: ws i))
    (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t])
    (cs : List (C.ColouredGen Cl letterOf)) (hbw : ∀ i (hi : i < cs.length), (cs[i]).word = bs i :: ws i)
    (hG : ∀ i (hi : i < cs.length), HEq (GN i).1 (cs[i]).state.1) :
    HEq (copiesTenN C a bs ws GN hab cs.length).1 (rfoldN C cs).1 := by
  have inv : ∀ i ≤ cs.length, HEq (A.sTen (copiesTenN C a bs ws GN hab i).1 (rfoldN C (cs.drop i)).1)
      (rfoldN C cs).1 := by
    intro i hi
    induction i with
    | zero => exact heq_of_eq (sTen_idNil_left_nmor hA (rfoldN C cs))
    | succ i ih =>
      have hi' : i < cs.length := by omega
      refine HEq.trans ?_ (ih (by omega))
      rw [List.drop_eq_getElem_cons hi']
      have hpw := V.pfx_add_eq a (CChain.lvl (fun i => (ws i).length + 1) 0 i) (bs i) (ws i) (hab i)
      have e1 : (copiesTenN C a bs ws GN hab (i + 1)).1 =
          A.castW hpw.symm (A.sTen (copiesTenN C a bs ws GN hab i).1 (GN i).1) := castN_val _ _
      rw [e1, rfoldN_cons]
      refine (PhaseAction.heq_sTen A hpw rfl (PhaseAction.castW_heq A _ _) HEq.rfl).trans ?_
      refine (heq_of_eq (A.sTen_assoc _ _ _)).trans ?_
      refine (PhaseAction.castW_heq A _ _).trans ?_
      refine PhaseAction.heq_sTen A rfl (by rw [List.flatMap_cons, hbw i hi']) HEq.rfl ?_
      exact PhaseAction.heq_sTen A (hbw i hi').symm rfl (hG i hi') HEq.rfl
  have h := inv cs.length le_rfl
  rw [List.drop_length] at h
  exact (sTen_idNil_right_nmor hA (copiesTenN C a bs ws GN hab cs.length)).symm.trans h

/-! ## The coordinates of the projected exponent product -/

/-- **The coordinates of the projected exponent product** at the member (Lemma 15.24): on the comb over
the word of an exponent list, read as the prefix of length `N` of a letter function `a`, whose record satisfies the
relations of its levels, when the copies of the exponent list are the generators on the words `bs i:: ws i` with
states `GN i` expanded with the coefficients `β i` in the letter elements, the chain starts at the cut unit of the
empty word, and the projected tensor absorbs the corners, the corner projection of the exponent product has the
coordinates `copiesCoords` over the flagged members of the word. -/
theorem expState_coords (hA : A.Laws) (a : ℕ → Fin V.pieces) (Dc : ∀ k, A.St (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (Λ : C.AbsorbLaw a Dc xs) (d : ℕ) (hd : 0 < d)
    (hist : List (CChain.Entry L.K)) (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ)
    (bs : ℕ → Fin V.pieces) (ws : ℕ → List (Fin V.pieces)) (GN : (i : ℕ) → C.NMor [] (bs i :: ws i))
    (β : ℕ → List L.K)
    (hbw : ∀ i (hi : i < (copyList C gs ks).length), ((copyList C gs ks)[i]).word = bs i :: ws i)
    (hG : ∀ i (hi : i < (copyList C gs ks).length), HEq (GN i).1 ((copyList C gs ks)[i]).state.1)
    (hexp : ∀ i, (GN i).1 = ((CChain.idxs d ((ws i).length + 1)).map fun h =>
      (β i).getD (CChain.codeOf d h) 0 • A.rten1 xs (bs i) (ws i) h).sum)
    (hβ : ∀ i, (β i).length = d ^ ((ws i).length + 1))
    (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t])
    (hW : expWord gs ks = pfx a (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList C gs ks).length))
    (hD0 : Dc 0 = (NMor.id C []).1)
    (hlev : ∀ k < CChain.lvl (fun i => (ws i).length + 1) 0 (copyList C gs ks).length,
      CChain.LevelOK d (C.elemT a Dc xs) (elemOne a Dc) hist k)
    (hn : 0 < (copyList C gs ks).length) :
    (CChain.copiesCoords d hist (fun i => (ws i).length + 1) β 0 [1] (copyList C gs ks).length).length =
        CChain.nAt hist (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList C gs ks).length) ∧
      C.cornerL (Dc (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList C gs ks).length))
          (A.castW hW (expState C gs ks).1) =
        ∑ c ∈ Finset.range (CChain.nAt hist (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList C gs ks).length)),
          (CChain.copiesCoords d hist (fun i => (ws i).length + 1) β 0 [1] (copyList C gs ks).length).getD c 0 •
            CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist
              (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList C gs ks).length) c := by
  have hE₀ : Dc 0 = ∑ c ∈ Finset.range (CChain.nAt hist 0), ([1] : List L.K).getD c 0 •
      CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist 0 c := by
    simp [CChain.nAt, CChain.zN, elemOne]
  obtain ⟨hlen, hel⟩ := CChain.copiesCoords_spec d (C.elemT a Dc xs) (elemOne a Dc) hist
    (fun i => (ws i).length + 1) β 0 (copyList C gs ks).length (fun k _ hk => hlev k hk) hd (fun i _ => hβ i) [1]
    rfl (Dc 0) hE₀ (copyList C gs ks).length le_rfl
  refine ⟨hlen, ?_⟩
  rw [← hel]
  obtain ⟨m, hm⟩ : ∃ m, (copyList C gs ks).length = m + 1 := ⟨(copyList C gs ks).length - 1, by omega⟩
  have hP := copiesElem_eq_proj hA Λ d bs ws (fun i => (GN i).1) 0 (Dc 0) β hexp hab
    (by rw [hD0]; exact isOE_nmor hA (NMor.id C [])) (fun i => isOE_nmor hA (GN i)) m
  rw [← hm] at hP
  rw [hP]
  congr 1
  have h1 : copiesTen A a bs ws (fun i => (GN i).1) 0 (Dc 0) hab (copyList C gs ks).length =
      copiesTen A a bs ws (fun i => (GN i).1) 0 (NMor.id C []).1 hab (copyList C gs ks).length := by rw [hD0]
  rw [h1, ← copiesTenN_val]
  refine eq_of_heq (HEq.symm ?_)
  refine (copiesTenN_heq_rfoldN hA a bs ws GN hab (copyList C gs ks) hbw hG).trans ?_
  exact ((expState_heq_rfoldN hA gs ks).symm.trans (PhaseAction.castW_heq A hW _).symm)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
