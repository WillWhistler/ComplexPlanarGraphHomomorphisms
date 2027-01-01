module

public import SymPlGH.Evaluation.Odd.Record.ElemCopies

/-!
# The exponent product as joined generator copies

See Section 15.

The exponent product `b_1^{k_1} ⋯ b_t^{k_t}` (`expState`) is the tensor product of the states of the list of its
generator copies (`copyList`), nested to the right and closed by the cut unit of the empty word (`rfoldN`,
`expState_heq_rfoldN`).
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

namespace VerificationData
open VerShared (repWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-! ## Units of the empty word -/

/-- Tensoring the cut unit on the left with a left linear map `x` gives the cut of `x`. -/
theorem otensor_cutUnit_left {u v : List (Fin R.letters)} (x : R.OMap u v) (hx : R.LeftLinear x) :
    otensor laws (ocut R W.comp (oid laws (R.jflat W.base []))) x = ocut R W.comp x := by
  rw [otensor_ocut_left laws W.comp_central]
  have h : otensor laws (oid laws (R.jflat W.base [])) x = x := oid_nil_otensor laws x hx
  exact congrArg (ocut R W.comp) h

/-- The underlying map of a tensor product of neutral maps. -/
theorem tensor_val {U U' K K' : List (Fin W.pieces)} (f : W.NMor U K) (g : W.NMor U' K') :
    (f.tensor g).1 = ocast R (jflat_append W.base U U').symm (jflat_append W.base K K').symm (otensor laws f.1 g.1) :=
  rfl

/-- **The cut unit of the empty word on the left of an actual state** is neutral. -/
theorem sTen_idNil_left_nmor {K : List (Fin W.pieces)} (x : W.NMor [] K) :
    W.sTen (NMor.id W []).1 x.1 = x.1 := by
  have hb := W.obimod_actual x.2
  have hc : ocut R W.comp x.1 = x.1 := W.actual_cut _ _ x.1 x.2
  have h := W.otensor_cutUnit_left x.1 hb.1
  rw [hc] at h
  exact (congrArg (ocast R rfl (jflat_append W.base [] K).symm) h).trans rfl

/-- **The cut unit of the empty word on the right of an actual state** is neutral. -/
theorem sTen_idNil_right_nmor {K : List (Fin W.pieces)} (x : W.NMor [] K) :
    HEq (W.sTen x.1 (NMor.id W []).1) x.1 := by
  obtain ⟨y, hy⟩ := x
  have hb := W.obimod_actual hy
  have hc : ocut R W.comp y = y := W.actual_cut _ _ y hy
  have h1 : otensor laws y (ocut R W.comp (oid laws (R.jflat W.base []))) =
      ocut R W.comp (otensor laws y (oid laws (R.jflat W.base []))) :=
    W.otensor_ocut_compressed y _ (W.actual_proj _ _ y hy) hb
  have h2 : otensor laws y (oid laws (R.jflat W.base [])) =
      ocast R (List.append_nil _).symm (List.append_nil _).symm y := otensor_oid_nil laws y hb.1
  have e : W.sTen y (NMor.id W []).1 =
      ocast R rfl (jflat_append W.base K []).symm (otensor laws y (ocut R W.comp (oid laws (R.jflat W.base [])))) :=
    rfl
  have key : ∀ {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v),
      HEq (ocut R W.comp (ocast R hu hv f)) (ocut R W.comp f) := by
    intro u v u' v' hu hv f
    subst hu hv
    rfl
  rw [e, h1, h2]
  exact (heq_ocast _ _ _).trans ((key _ _ y).trans (heq_of_eq hc))

/-! ## The copies of an exponent list -/

variable {W}
variable {C : Type} {letterOf : C → Fin W.pieces}

/-- **The generator copies of an exponent list**, in order: `k_1` copies of `b_1`, …, `k_t` copies of `b_t`: the
generators repeated by their exponents (`repSeq`). -/
abbrev copyList : List (W.ColouredGen C letterOf) → List ℕ → List (W.ColouredGen C letterOf) := repSeq

variable (W) in
/-- **The tensor product of the states of a list of copies**, nested to the right, closed by the cut unit of the empty
word. -/
def rfoldN : (cs : List (W.ColouredGen C letterOf)) → W.NMor [] (cs.flatMap fun g => g.word)
  | [] => NMor.id W []
  | g :: cs => g.state.tensor (rfoldN cs)

/-- The right fold of a list headed by a generator. -/
theorem rfoldN_cons (g : W.ColouredGen C letterOf) (cs : List (W.ColouredGen C letterOf)) :
    (W.rfoldN (g :: cs)).1 = W.sTen g.state.1 (W.rfoldN cs).1 := rfl

variable (W) in
/-- The states of a list of copies in front of an element, nested to the right. -/
def preS {K : List (Fin W.pieces)} : (cs : List (W.ColouredGen C letterOf)) → W.St laws K →
    W.St laws ((cs.flatMap fun g => g.word) ++ K)
  | [], X => X
  | g :: cs, X => W.castW (List.append_assoc _ _ _).symm (W.sTen g.state.1 (preS cs X))

/-- The prefix state respects transport along an equality of words. -/
theorem preS_heq {K K' : List (Fin W.pieces)} (hK : K = K') (cs : List (W.ColouredGen C letterOf)) {X : W.St laws K}
    {X' : W.St laws K'} (hX : HEq X X') : HEq (W.preS cs X) (W.preS cs X') := by
  subst hK
  cases hX
  rfl

/-- The right fold of a concatenation is the prefix state of the first part over the right fold of
    the second. -/
theorem rfoldN_append_heq : ∀ (cs ds : List (W.ColouredGen C letterOf)),
    HEq (W.rfoldN (cs ++ ds)).1 (W.preS cs (W.rfoldN ds).1)
  | [], ds => HEq.rfl
  | g :: cs, ds => by
    rw [List.cons_append, rfoldN_cons]
    refine HEq.trans ?_ (castW_heq W _ _).symm
    exact heq_sTen W rfl (by rw [List.flatMap_append]; rfl) HEq.rfl (rfoldN_append_heq cs ds)

/-- The repeated word as a flattened list. -/
theorem repWord_eq_flatMap (g : W.ColouredGen C letterOf) :
    ∀ k, repWord g.word k = (List.replicate k g).flatMap fun g => g.word
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, ← repWord_eq_flatMap g k]
    rfl

/-- The `k`-fold repeated state tensored with `X` is the prefix state of `k` copies of the
    generator over `X`. -/
theorem repState_heq_preS (g : W.ColouredGen C letterOf) {K : List (Fin W.pieces)} (X : W.NMor [] K) :
    ∀ k, HEq (W.sTen (W.repState g.state k).1 X.1) (W.preS (List.replicate k g) X.1)
  | 0 => by
    exact heq_of_eq (sTen_idNil_left_nmor W X)
  | k + 1 => by
    have e : (W.repState g.state (k + 1)).1 = W.sTen g.state.1 (W.repState g.state k).1 := rfl
    rw [e]
    refine (heq_of_eq (W.sTen_assoc g.state.1 (W.repState g.state k).1 X.1)).trans ?_
    refine (castW_heq W _ _).trans (HEq.trans ?_ (castW_heq W _ _).symm)
    exact heq_sTen W rfl (by rw [repWord_eq_flatMap g k]; rfl) HEq.rfl (repState_heq_preS g X k)

/-- The expanded word as a flattened list. -/
theorem expWord_eq_flatMap : ∀ (gs : List (W.ColouredGen C letterOf)) (ks : List ℕ),
    expWord gs ks = (copyList gs ks).flatMap fun g => g.word
  | [], _ => rfl
  | _ :: _, [] => rfl
  | g :: gs, k :: ks => by
    show repWord g.word k ++ expWord gs ks = (List.replicate k g ++ copyList gs ks).flatMap fun g => g.word
    rw [List.flatMap_append, repWord_eq_flatMap g k, expWord_eq_flatMap gs ks]

/-- **The exponent product is the product of the states of its copies** (Section 15). -/
theorem expState_heq_rfoldN :
    ∀ (gs : List (W.ColouredGen C letterOf)) (ks : List ℕ), HEq (W.expState gs ks).1 (W.rfoldN (copyList gs ks)).1
  | [], _ => HEq.rfl
  | _ :: _, [] => HEq.rfl
  | g :: gs, k :: ks => by
    have e : (W.expState (g :: gs) (k :: ks)).1 = W.sTen (W.repState g.state k).1 (W.expState gs ks).1 := rfl
    rw [e]
    refine (repState_heq_preS g (W.expState gs ks) k).trans ?_
    refine HEq.trans ?_ (rfoldN_append_heq (List.replicate k g) (copyList gs ks)).symm
    exact preS_heq (expWord_eq_flatMap gs ks) _ (expState_heq_rfoldN gs ks)

/-! ## The copies joined one after the other -/

variable (W) in
/-- Transport of a state along an equality of words. -/
def castN {K K' : List (Fin W.pieces)} (h : K = K') (f : W.NMor [] K) : W.NMor [] K' := h ▸ f

/-- The underlying map of a cast neutral map. -/
theorem castN_val {K K' : List (Fin W.pieces)} (h : K = K') (f : W.NMor [] K) : (W.castN h f).1 = W.castW h f.1 := by
  subst h
  rfl

variable (a : ℕ → Fin W.pieces) (bs : ℕ → Fin W.pieces) (ws : ℕ → List (Fin W.pieces))
  (GN : (i : ℕ) → W.NMor [] (bs i :: ws i))

/-- **The states of the copies `0, …, i - 1` joined from the left to the cut unit of the empty word**, one after the
other, on the prefix of `a` reached after the copies. -/
def copiesTenN (hab : ∀ i t (ht : t < (ws i).length + 1),
    a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t]) :
    ∀ i, W.NMor [] (pfx a (CChain.lvl (fun i => (ws i).length + 1) 0 i))
  | 0 => NMor.id W []
  | i + 1 => W.castN (W.pfx_add_eq a _ (bs i) (ws i) (hab i)).symm ((copiesTenN hab i).tensor (GN i))

/-- The underlying map of the tensor of the copies. -/
theorem copiesTenN_val (hab : ∀ i t (ht : t < (ws i).length + 1),
    a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t]) :
    ∀ i, (W.copiesTenN a bs ws GN hab i).1 =
      W.copiesTen bs ws (fun i => (GN i).1) 0 (NMor.id W []).1 hab i
  | 0 => rfl
  | i + 1 => (castN_val _ _).trans (congrArg (W.castW _) (congrArg₂ W.sTen (copiesTenN_val hab i) rfl))

/-- **The copies joined one after the other give the product of the states of the copies** (Section 15): when the copy
`i` is the generator `cs[i]` on the word `bs i :: ws i`, the states of the copies joined from the left to the cut unit
of the empty word are the right-nested product of the states. -/
theorem copiesTenN_heq_rfoldN (hab : ∀ i t (ht : t < (ws i).length + 1),
    a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t])
    (cs : List (W.ColouredGen C letterOf)) (hbw : ∀ i (hi : i < cs.length), (cs[i]).word = bs i :: ws i)
    (hG : ∀ i (hi : i < cs.length), HEq (GN i).1 (cs[i]).state.1) :
    HEq (W.copiesTenN a bs ws GN hab cs.length).1 (W.rfoldN cs).1 := by
  have inv : ∀ i ≤ cs.length, HEq (W.sTen (W.copiesTenN a bs ws GN hab i).1 (W.rfoldN (cs.drop i)).1)
      (W.rfoldN cs).1 := by
    intro i hi
    induction i with
    | zero => exact heq_of_eq (sTen_idNil_left_nmor W (W.rfoldN cs))
    | succ i ih =>
      have hi' : i < cs.length := by omega
      refine HEq.trans ?_ (ih (by omega))
      rw [List.drop_eq_getElem_cons hi']
      have hpw := W.pfx_add_eq a (CChain.lvl (fun i => (ws i).length + 1) 0 i) (bs i) (ws i) (hab i)
      have e1 : (W.copiesTenN a bs ws GN hab (i + 1)).1 =
          W.castW hpw.symm (W.sTen (W.copiesTenN a bs ws GN hab i).1 (GN i).1) := castN_val _ _
      rw [e1, rfoldN_cons]
      refine (heq_sTen W hpw rfl (castW_heq W _ _) HEq.rfl).trans ?_
      refine (heq_of_eq (W.sTen_assoc _ _ _)).trans ?_
      refine (castW_heq W _ _).trans ?_
      refine heq_sTen W rfl (by rw [List.flatMap_cons, hbw i hi']) HEq.rfl ?_
      exact heq_sTen W (hbw i hi').symm rfl (hG i hi') HEq.rfl
  have h := inv cs.length le_rfl
  rw [List.drop_length] at h
  exact (sTen_idNil_right_nmor W (W.copiesTenN a bs ws GN hab cs.length)).symm.trans h

end VerificationData

end SymPlGH.Evaluation.Odd.Record
