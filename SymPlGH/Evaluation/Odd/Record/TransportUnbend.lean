module

public import SymPlGH.Evaluation.Odd.Record.TransportBend
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.SelectedComplete
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands

/-!
# The unbent transport read at its ends

Lemma 14.37 (bending or unbending multiplies by the nonzero scalar of the cup or cap of `U` on its line
pair), Lemma 14.23 with Lemma 13.23 (the diagonal law of the caps), Lemma 14.36.

The bent transport is read at its whole output (`readsOn`), and the unbending closes the cap of `Y` read at its input
(`unbendRead`): the identity of `Y` beside the read bent transport, then the read cap of `Y` against `Yᵛ` beside the
identity of `N' Y`, the letters read relative to the currents (Lemma 13.25). Every node of this composite keeps the
selected parts. On the input selected at `Y` and at the current, it has the value at the unit of the forced unbending
read at the output (`unitOf_unbendRead_sel`), when the readers of `Yᵛ` are the mirror of the selection of `Y`. The
steps, as opened maps:

* the skeleton of an unbending (`oskel`) takes the readers of its input, of its output and of the middle word `Yᵛ`
  to its two parts (`oskel_input`, `oskel_out`, `oskel_mid`);
* the read cap of `Y` against `Yᵛ` vanishes off its diagonal when the read caps of its letters do
  (`readCapTS_eq_zero`): it is nested from the caps of the letters, the last letter innermost;
* the cap read at `Y` alone is the cap read at the mirror of `Y` on `Yᵛ` as well (`ocap_read_transfer`): the readers
  of `Yᵛ` sum to the identity and the cap vanishes off its diagonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Read

variable {n : ℕ} {S : CouponSignature n} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ)
  (capG : ∀ (N : ℕ) (y : Letter), OExpr S [lo N y, lo (tr y N) (dualLetter y)] []) (cl : ℕ → Fin n)

/-- **The unbending read at the ends of its parts** (Lemma 14.37): the identity of `Y` beside the map `T`
read at its output, then the cap of `Y` against `Yᵛ` read at its input, beside the identity of `N' Y`. -/
def unbendRead (Y : Word) (N : ℕ)
    (T : SymPlGH.Evaluation.Odd.Record.Expr S [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))) :
    SymPlGH.Evaluation.Odd.Record.Expr S (foldWord lo tr Y N ++ [cl N]) (cl (trW tr Y N) :: foldWord lo tr Y N) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr Y N))
      (SymPlGH.Evaluation.Odd.Record.Expr.comp T (readsOn _)))
    (castSource (List.append_assoc _ _ _)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn _) (unbendCap lo tr capG Y N))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))))

end Read

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable (laws : R.Laws)

/-! ## Retyped opened maps -/

/-- Composing transported maps is transporting the composite. -/
theorem ocomp_ocast_ocast {u u' v v' w : List (Fin R.letters)} (hu : u = u') (hv : v = v') (g : R.OMap v w)
    (f : R.OMap u v) : ocomp laws (ocast R hv rfl g) (ocast R hu hv f) = ocast R hu rfl (ocomp laws g f) := by
  subst hu hv
  rfl

/-- Composing with a map transported on its source is transporting the composite. -/
theorem ocomp_ocast_src {u u' v w : List (Fin R.letters)} (hu : u = u') (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws g (ocast R hu rfl f) = ocast R hu rfl (ocomp laws g f) := by
  subst hu
  rfl

/-- Transporting back and forth is the identity. -/
theorem ocast_ocast_symm {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (F : R.OMap u' v') :
    ocast R hu hv (ocast R hu.symm hv.symm F) = F := by
  subst hu hv
  rfl

/-- **The tensor product, reassociated to the left.** -/
theorem otensor_assoc_cast {u v u' v' u'' v'' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (h : R.OMap u'' v'') :
    otensor laws f (otensor laws g h) =
      ocast R (List.append_assoc u u' u'') (List.append_assoc v v' v'') (otensor laws (otensor laws f g) h) := by
  rw [otensor_assoc, ocast_ocast_symm]

/-- **The tensor product with the identity of a concatenation, reassociated.** -/
theorem otensor_oid_append (a b : List (Fin R.letters)) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    otensor laws (oid laws a) (otensor laws (oid laws b) f) =
      ocast R (List.append_assoc a b u) (List.append_assoc a b v) (otensor laws (oid laws (a ++ b)) f) := by
  rw [otensor_assoc_cast, otensor_oid_oid]

/-! ## The skeleton of an unbending -/

/-- **The skeleton of an unbending**: the map `D` beside the identity of `a`, then `C` on `a b` beside the identity of
`x`. -/
def oskel {a b x m : List (Fin R.letters)} (C : R.OMap (a ++ b) []) (D : R.OMap m (b ++ x)) : R.OMap (a ++ m) x :=
  ocomp laws (ocast R (List.append_assoc a b x) rfl (otensor laws C (oid laws x))) (otensor laws (oid laws a) D)

variable {laws}

/-- **The readers of the input of a skeleton**: those of `a` go to the cap, those of the rest to the map. -/
theorem oskel_input {a b x m a' m' : List (Fin R.letters)} (C : R.OMap (a ++ b) []) (D : R.OMap m (b ++ x))
    (F : R.OMap a' a) (E : R.OMap m' m) (hD : R.OBimod laws D) (hF : R.OBimod laws F) :
    ocomp laws (oskel laws C D) (otensor laws F E) =
      oskel laws (ocomp laws C (otensor laws F (oid laws b))) (ocomp laws D E) := by
  have hDE : R.LeftLinear (ocomp laws D E) := R.leftLinear_compNode laws hD.1 E
  -- the map beside the reader of `a`
  have e1 : ocomp laws (otensor laws (oid laws a) D) (otensor laws F E) =
      ocomp laws (otensor laws F (oid laws (b ++ x))) (otensor laws (oid laws a') (ocomp laws D E)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hF hD, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_oid laws _), ocomp_oid_left laws F hF.1, ocomp_oid_right, ocomp_oid_left laws _ hDE]
  -- the reader of `a` beside the identity of `b x`, reassociated
  have e2 : otensor laws F (oid laws (b ++ x)) =
      ocast R (List.append_assoc a' b x) (List.append_assoc a b x)
        (otensor laws (otensor laws F (oid laws b)) (oid laws x)) := by
    rw [← otensor_oid_oid laws b x]
    exact otensor_assoc_cast laws F (oid laws b) (oid laws x)
  unfold oskel
  rw [← ocomp_assoc, e1, ocomp_assoc, e2, ocomp_ocast_ocast,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hF (obimod_oid laws b)) (obimod_oid laws x),
    ocomp_oid_left laws _ (obimod_oid laws x).1]

/-- **A reader of the output of a skeleton comes out of its map.** -/
theorem oskel_out {a b x m : List (Fin R.letters)} (C : R.OMap (a ++ b) []) (D : R.OMap m (b ++ x))
    (RX : R.OMap x x) (hC : R.OBimod laws C) (hRX : R.OBimod laws RX) :
    oskel laws C (ocomp laws (otensor laws (oid laws b) RX) D) = ocomp laws RX (oskel laws C D) := by
  have hG : R.OBimod laws (otensor laws (oid laws b) RX) := obimod_otensor (obimod_oid laws b) hRX
  -- the reader beside the identity of `a b`
  have e1 : otensor laws (oid laws a) (ocomp laws (otensor laws (oid laws b) RX) D) =
      ocomp laws (otensor laws (oid laws a) (otensor laws (oid laws b) RX)) (otensor laws (oid laws a) D) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws a) hG, ocomp_oid_right]
  -- the cap beside the reader
  have e2 : ocomp laws (otensor laws C (oid laws x)) (otensor laws (oid laws (a ++ b)) RX) =
      ocomp laws (otensor laws (oid laws []) RX) (otensor laws C (oid laws x)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws x),
      otensor_ocomp_obimod laws _ _ _ _ hC hRX, ocomp_oid_right, ocomp_oid_left laws _ hRX.1,
      ocomp_oid_left laws _ hC.1, ocomp_oid_right]
  unfold oskel
  rw [e1, ocomp_assoc, otensor_oid_append laws a b RX, ocomp_ocast_ocast, e2, oid_nil_otensor laws _ hRX.1,
    ← ocomp_ocast_src, ← ocomp_assoc]

/-- **A reader of the middle word of a skeleton moves from its map to its cap.** -/
theorem oskel_mid {a b x m : List (Fin R.letters)} (C : R.OMap (a ++ b) []) (D : R.OMap m (b ++ x))
    (Rb : R.OMap b b) (hRb : R.OBimod laws Rb) :
    oskel laws C (ocomp laws (otensor laws Rb (oid laws x)) D) =
      oskel laws (ocomp laws C (otensor laws (oid laws a) Rb)) D := by
  have hG : R.OBimod laws (otensor laws Rb (oid laws x)) := obimod_otensor hRb (obimod_oid laws x)
  have e1 : otensor laws (oid laws a) (ocomp laws (otensor laws Rb (oid laws x)) D) =
      ocomp laws (otensor laws (oid laws a) (otensor laws Rb (oid laws x))) (otensor laws (oid laws a) D) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws a) hG, ocomp_oid_right]
  unfold oskel
  rw [e1, ocomp_assoc, otensor_assoc_cast laws (oid laws a) Rb (oid laws x), ocomp_ocast_ocast,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws a) hRb) (obimod_oid laws x),
    ocomp_oid_right]

end RecordDatum

open RecordDatum
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr Forced readsOn readsPos castSource capRep MapRep trW
  transportFoldS foldWord foldWordR foldDualR foldDual length_foldWord length_foldWordR length_foldDualR length_foldDual
  foldCapR foldCapR_eq foldCapR_mid forced_foldCapR unbend unbendCap unbendCap_words unbendRead)

/-! ## Sums of opened maps -/

section Sums

variable (laws : R.Laws)

/-- **The opened readers of a word sum to the identity** (Lemma 15.17 letter by letter). -/
theorem oid_eq_sum_oreadsAt (u : List (Fin R.letters)) :
    oid laws u = ∑ c : R.SlotChoice u, oreadsAt laws u c.pos := by
  have h1 : oid laws u = leftExtendL laws (∑ c : R.SlotChoice u, R.selAt laws u c.pos) := by
    rw [R.sum_selAt laws u, oid_eq_leftExtend]
    rfl
  rw [h1, map_sum]
  rfl

/-- Transporting the reading at positions along a word equality is the reading at the new word. -/
theorem ocast_oreadsAt {u u' : List (Fin R.letters)} (h : u = u') (p : ℕ → ℕ) :
    ocast R h h (oreadsAt laws u p) = oreadsAt laws u' p := by
  subst h
  rfl

end Sums

/-! ## The diagonal law of the cap of a word against its dual word -/

section Diagonal

variable (laws : R.Laws) (lo : ℕ → Letter → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] [])
  (hFcap : ∀ N y, Forced R laws (capG N y))

/-- **The term of the cap of a letter at its current, read at the positions `p`.** -/
def pieceCapT (N : ℕ) (y : Letter) (p : ℕ → ℕ) : R.OMap [lo N y, lo (tr y N) (dualLetter y)] [] :=
  ocomp laws (R.termOf laws (capG N y) (exists_consistent_forced (laws := laws) _ (hFcap N y)).choose)
    (oreadsAt laws _ p)

/-- **The term of the cap of a word against its dual word**, the word given from its right end. -/
def capTS (W : Word) (N : ℕ) : R.OMap ((foldWordR lo tr W N).reverse ++ foldDualR lo tr W N) [] :=
  R.termOf laws (foldCapR lo tr capG W N)
    (exists_consistent_forced (laws := laws) _ (forced_foldCapR hFcap W N)).choose

/-- **The term of the read cap of a word against its dual word at the positions `p`.** -/
def readCapTS (W : Word) (N : ℕ) (p : ℕ → ℕ) : R.OMap ((foldWordR lo tr W N).reverse ++ foldDualR lo tr W N) [] :=
  ocomp laws (capTS laws lo tr capG hFcap W N) (oreadsAt laws _ p)

/-- **The diagonal law of the read cap of a word against its dual word** (Lemma 14.23 with Lemma 13.23): off the
diagonal its term vanishes, when the read caps of the letters at their currents do. The cap is
nested from the caps of the
letters, so a slot off the diagonal is off the diagonal of the innermost letter or of the rest. -/
theorem readCapTS_eq_zero (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0) :
    ∀ (W : Word) (N : ℕ) (p : ℕ → ℕ), ¬ TurnDiag W.length p → readCapTS laws lo tr capG hFcap W N p = 0
  | [], _, _, hn => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) hn
  | y :: W, N, p, hn => by
    have hw : (foldWordR lo tr W (tr y N)).reverse.length = W.length := by
      rw [List.length_reverse, length_foldWordR]
    let px : ℕ → ℕ := fun k => p (k + W.length)
    let Py : ℕ → ℕ := fun k => if k < W.length then p k else p (k + 2)
    have hz : (px 0 ≠ px 1) ∨ ¬ TurnDiag W.length Py := by
      by_contra hc
      push Not at hc
      apply hn
      intro k hk
      simp only [List.length_cons] at hk ⊢
      by_cases hkw : k < W.length
      · have := hc.2 k hkw
        simp only [Py, hkw, ↓reduceIte, show ¬ (W.length + W.length - 1 - k < W.length) by omega] at this
        rw [this]
        congr 1
        omega
      · have hk' : k = W.length := by omega
        subst hk'
        have := hc.1
        simp only [px] at this
        rw [show 0 + W.length = W.length by omega] at this
        rw [this]
        congr 1
        omega
    refine RecordDatum.readCap_split_zero laws (foldCapR_eq lo tr y W N) (foldCapR_mid lo tr W (tr y N)).symm
      (foldCapR lo tr capG (y :: W) N) (capG N y) (foldCapR lo tr capG W (tr y N))
      (forced_foldCapR hFcap _ _) (hFcap N y) (forced_foldCapR hFcap _ _) (by rw [foldCapR]) _ _ _
      (exists_consistent_forced (laws := laws) _ (forced_foldCapR hFcap (y :: W) N)).choose_spec
      (exists_consistent_forced (laws := laws) _ (hFcap N y)).choose_spec
      (exists_consistent_forced (laws := laws) _ (forced_foldCapR hFcap W (tr y N))).choose_spec p Py px ?_ ?_
    · intro k hk
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, length_foldWordR,
        length_foldDualR, px, Py] at hk ⊢
      split_ifs with h1 h2 h3 <;> first | rfl | (congr 1; omega)
    · rcases hz with h | h
      · exact Or.inl (hcapT N y px h)
      · exact Or.inr (readCapTS_eq_zero hcapT W (tr y N) Py h)

/-- **The cap read at its first half alone is the cap read on its diagonal** (Lemma 14.23 with Lemma 13.23): the readers
of the second half sum to the identity, and off the diagonal the read cap vanishes. -/
theorem ocap_read_transfer (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (W : Word) (N : ℕ) {a b : List (Fin R.letters)}
    (h : (foldWordR lo tr W N).reverse ++ foldDualR lo tr W N = a ++ b) (ha : a.length = W.length)
    (p q : ℕ → ℕ) (hdiag : TurnDiag W.length (R.appendPos a p q))
    (hq : ∀ k : Fin b.length, q k < R.readerCount (b.get k)) :
    ocomp laws (ocast R h rfl (capTS laws lo tr capG hFcap W N)) (otensor laws (oreadsAt laws a p) (oid laws b)) =
      ocomp laws (ocast R h rfl (capTS laws lo tr capG hFcap W N))
        (otensor laws (oreadsAt laws a p) (oreadsAt laws b q)) := by
  classical
  have hb : b.length = W.length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_reverse, length_foldWordR, length_foldDualR] at this
    omega
  -- every term is a read cap, retyped
  have hterm : ∀ r : ℕ → ℕ, ocomp laws (ocast R h rfl (capTS laws lo tr capG hFcap W N))
      (otensor laws (oreadsAt laws a p) (oreadsAt laws b r)) =
      ocast R h rfl (readCapTS laws lo tr capG hFcap W N (R.appendPos a p r)) := by
    intro r
    rw [← oreadsAt_append, ← ocast_oreadsAt laws h, ocomp_ocast_ocast]
    rfl
  -- the slot choice of `q`
  let c₀ : R.SlotChoice b := fun k => ⟨q k, hq k⟩
  have hc₀ : ∀ k, k < b.length → c₀.pos k = q k := fun k hk => by
    simp only [RecordDatum.SlotChoice.pos, hk, ↓reduceDIte, c₀]
  rw [oid_eq_sum_oreadsAt laws b, otensor_sum_right, ocomp_sum_right, Finset.sum_eq_single c₀]
  · rw [hterm, hterm]
    have hag : R.Agree ((foldWordR lo tr W N).reverse ++ foldDualR lo tr W N) (R.appendPos a p c₀.pos)
        (R.appendPos a p q) :=
      fun k hk => by
        unfold RecordDatum.appendPos
        split_ifs with hk'
        · rfl
        · exact hc₀ _ (by
            have := congrArg List.length h
            simp only [List.length_append] at this hk
            omega)
    have e : readCapTS laws lo tr capG hFcap W N (R.appendPos a p c₀.pos) =
        readCapTS laws lo tr capG hFcap W N (R.appendPos a p q) := by
      unfold readCapTS
      rw [oreadsAt_congr laws _ hag]
    rw [e]
  · intro c _ hc
    rw [hterm]
    have hnd : ¬ TurnDiag W.length (R.appendPos a p c.pos) := by
      intro hd
      apply hc
      funext k
      apply Fin.ext
      have hk : k.val < W.length := hb ▸ k.isLt
      have e1 := hd (W.length - 1 - k.val) (by omega)
      have e2 := hdiag (W.length - 1 - k.val) (by omega)
      have i1 : W.length + W.length - 1 - (W.length - 1 - k.val) = a.length + k.val := by omega
      have i2 : ¬ (a.length + k.val < a.length) := by omega
      have i3 : W.length - 1 - k.val < a.length := by omega
      rw [i1] at e1 e2
      simp only [RecordDatum.appendPos, i2, i3, ↓reduceIte, Nat.add_sub_cancel_left] at e1 e2
      have e3 : c.pos k.val = q k.val := e1.symm.trans e2
      simp only [RecordDatum.SlotChoice.pos, k.isLt, ↓reduceDIte] at e3
      rw [e3]
    rw [readCapTS_eq_zero laws lo tr capG hFcap hcapT W N _ hnd, ocast_zero]
  · intro h0
    exact absurd (Finset.mem_univ c₀) h0

end Diagonal

/-! ## The unbending read at the ends of its parts -/

section Core

variable {laws : R.Laws} {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}

/-- The term of a forced expression is the same at all consistent labellings. -/
theorem termOf_forced_eq {u v : List (Fin R.letters)} {e : OExpr R.signature u v} (hF : Forced R laws e)
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e} (hc : R.ConsistentNode laws e ℓ)
    (hc' : R.ConsistentNode laws e ℓ') : R.termOf laws e ℓ = R.termOf laws e ℓ' := by
  rw [SymPlGH.Record.Direct.forced_unique e hF ℓ ℓ' hc hc']

/-- The term of a forced expression is a bimodule map. -/
theorem obimod_termOf_forced {u v : List (Fin R.letters)} {e : OExpr R.signature u v} (hF : Forced R laws e)
    {ℓ : Expr.Labels R.Perms R.readerCount e} (hc : R.ConsistentNode laws e ℓ) : R.OBimod laws (R.termOf laws e ℓ) :=
  obimod_termOf laws (leftComm_termOf_forced laws e ℓ hF hc)

/-- Unbending caps is forced when the letter caps are. -/
theorem forced_unbendCap (hFcap : ∀ N y, Forced R laws (capG N y)) (Y : Word) (N : ℕ) :
    Forced R laws (unbendCap lo tr capG Y N) :=
  SymPlGH.Record.Direct.forced_unbendCap hFcap Y N

/-- **The term of the cap of `Y` against `Yᵛ`** is the term of the nested cap of the letters, retyped. -/
theorem termOf_unbendCap (hFcap : ∀ N y, Forced R laws (capG N y)) (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (unbendCap lo tr capG Y N))
    (hc : R.ConsistentNode laws (unbendCap lo tr capG Y N) ℓ) :
    R.termOf laws (unbendCap lo tr capG Y N) ℓ =
      ocast R (unbendCap_words lo tr Y N) rfl (capTS laws lo tr capG hFcap Y.reverse N) := by
  obtain ⟨ℓ', hq, -, hci, -⟩ := castSource_labels (laws := laws) (couponOut := fun _ _ s => s)
    (unbendCap_words lo tr Y N) (foldCapR lo tr capG Y.reverse N) ℓ
  change R.termOf laws (castSource (unbendCap_words lo tr Y N) (foldCapR lo tr capG Y.reverse N)) ℓ = _
  rw [termOf_castSource laws _ _ ℓ ℓ' hq]
  unfold capTS
  rw [termOf_forced_eq (forced_foldCapR hFcap _ _) (hci.mp hc)
    (exists_consistent_forced (laws := laws) _ (forced_foldCapR hFcap Y.reverse N)).choose_spec]

/-- **The unbending read at the ends of its parts has the value of the forced unbending** on the input selected at
`Y` and at the current, read at its output (Lemma 14.37): when the readers of `Yᵛ` are the mirror of the
selection of `Y`, the readers of `N' Y` at the output are moved out, those of `Yᵛ` are passed to the cap, and the cap
read at `Y` alone is the cap read on its diagonal. -/
theorem unitOf_unbendRead_sel (hFcap : ∀ N y, Forced R laws (capG N y))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (Y : Word) (N : ℕ)
    (T : Expr R.signature [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)))
    (hFT : Forced R laws T)
    (ℓU : Expr.Labels R.Perms R.readerCount (unbendRead lo tr capG cl Y N T))
    (hcU : R.ConsistentNode laws (unbendRead lo tr capG cl Y N T) ℓU)
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (unbend lo tr capG cl Y N T))
    (hc₀ : R.ConsistentNode laws (unbend lo tr capG cl Y N T) ℓ₀)
    (p q pX pi : ℕ → ℕ) (hdiag : TurnDiag Y.length (R.appendPos (foldWord lo tr Y N) p q))
    (hq : ∀ k : Fin (foldDual lo tr Y N).length, q k < R.readerCount ((foldDual lo tr Y N).get k))
    (hout : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (readsPos _ ℓU.2.1.2.2.2.2)
      (R.appendPos (foldDual lo tr Y N) q pX))
    (hcap : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
        (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
        (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.appendPos (foldWord lo tr Y N) p q)) :
    R.unitOf laws (unbendRead lo tr capG cl Y N T) ℓU *
        R.selAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi) =
      R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) pX *
        (R.unitOf laws (unbend lo tr capG cl Y N T) ℓ₀ *
          R.selAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi)) := by
  classical
  have hFcapY := forced_unbendCap (laws := laws) hFcap Y N
  -- the labels of the second arms
  obtain ⟨ℓ2, hℓ2, -, hc2i, -⟩ := castSource_labels (laws := laws) (couponOut := fun _ _ s => s)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N)) _ ℓU.2.2
  have hc2 := hc2i.mp hcU.2.1
  obtain ⟨ℓ2₀, hℓ2₀, -, hc2i₀, -⟩ := castSource_labels (laws := laws) (couponOut := fun _ _ s => s)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N)) _ ℓ₀.2.2
  have hc2₀ := hc2i₀.mp hc₀.2.1
  -- the terms of the two unbendings
  have hTU : R.termOf laws (unbendRead lo tr capG cl Y N T) ℓU =
      oskel laws (ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2.2.1.2.2)
          (oreadsAt laws _ (readsPos _ ℓ2.2.1.2.1)))
        (ocomp laws (oreadsAt laws _ (readsPos _ ℓU.2.1.2.2.2.2)) (R.termOf laws T ℓU.2.1.2.2.2.1)) := by
    show R.termOf laws (Expr.comp _ _) ℓU = _
    rw [termOf_comp_of laws _ _ ℓU hcU, termOf_tensor_of laws _ _ _ hcU.1, termOf_id_of laws _ _ hcU.1.1,
      termOf_comp_of laws _ _ _ hcU.1.2.1, termOf_readsOn_of laws _ _ hcU.1.2.1.2.1,
      termOf_castSource laws _ _ ℓU.2.2 ℓ2 hℓ2, termOf_tensor_of laws _ _ _ hc2, termOf_id_of laws _ _ hc2.2.1,
      termOf_comp_of laws _ _ _ hc2.1, termOf_readsOn_of laws _ _ hc2.1.1]
    rfl
  have hT0 : R.termOf laws (unbend lo tr capG cl Y N T) ℓ₀ =
      oskel laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1) (R.termOf laws T ℓ₀.2.1.2.2) := by
    show R.termOf laws (Expr.comp _ _) ℓ₀ = _
    rw [termOf_comp_of laws _ _ ℓ₀ hc₀, termOf_tensor_of laws _ _ _ hc₀.1, termOf_id_of laws _ _ hc₀.1.1,
      termOf_castSource laws _ _ ℓ₀.2.2 ℓ2₀ hℓ2₀, termOf_tensor_of laws _ _ _ hc2₀, termOf_id_of laws _ _ hc2₀.2.1]
    rfl
  have hTT : R.termOf laws T ℓU.2.1.2.2.2.1 = R.termOf laws T ℓ₀.2.1.2.2 :=
    termOf_forced_eq hFT hcU.1.2.1.1 hc₀.1.2.1
  have hCC : R.termOf laws (unbendCap lo tr capG Y N) ℓ2.2.1.2.2 =
      R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1 :=
    termOf_forced_eq hFcapY hc2.1.2.1 hc2₀.1
  -- the readers
  have hRout : oreadsAt laws (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))
      (readsPos _ ℓU.2.1.2.2.2.2) =
      ocomp laws (otensor laws (oid laws (foldDual lo tr Y N)) (oreadsAt laws _ pX))
        (otensor laws (oreadsAt laws (foldDual lo tr Y N) q) (oid laws (cl (trW tr Y N) :: foldWord lo tr Y N))) := by
    rw [oreadsAt_congr laws _ hout, oreadsAt_append, otensor_ocomp_obimod laws _ _ _ _ (obimod_oreadsAt laws _ _)
      (obimod_oreadsAt laws _ _), ocomp_oid_left laws _ (obimod_oreadsAt laws _ _).1, ocomp_oid_right]
  have hRcap : oreadsAt laws (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1) =
      otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q) := by
    rw [oreadsAt_congr laws _ (hcap ℓ2 hℓ2), oreadsAt_append]
  have hRP : oreadsAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi) =
      otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws [cl N] pi) := oreadsAt_append laws _ _ _ _
  -- bimodule maps
  have hCo := obimod_termOf_forced hFcapY hc2₀.1
  have hTo := obimod_termOf_forced hFT hc₀.1.2.1
  have hRp := obimod_oreadsAt laws (foldWord lo tr Y N) p
  have hRq := obimod_oreadsAt laws (foldDual lo tr Y N) q
  have hRX := obimod_oreadsAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) pX
  have hC : R.OBimod laws (ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
      (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q))) :=
    obimod_ocomp hCo (obimod_otensor hRp hRq)
  -- the readers of `Yᵛ` and of `Y` on the cap are idempotent
  have s4 : ocomp laws (ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q)))
        (otensor laws (oid laws (foldWord lo tr Y N)) (oreadsAt laws (foldDual lo tr Y N) q)) =
      ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q)) := by
    rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hRq, ocomp_oid_right,
      ocomp_oreadsAt_agree laws _ (fun _ _ => rfl)]
  have s6 : ocomp laws (ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q)))
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oid laws (foldDual lo tr Y N))) =
      ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q)) := by
    rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hRp hRq, ocomp_oid_right,
      ocomp_oreadsAt_agree laws _ (fun _ _ => rfl)]
  -- the cap read at `Y` alone
  have htr : ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oid laws (foldDual lo tr Y N))) =
      ocomp laws (R.termOf laws (unbendCap lo tr capG Y N) ℓ2₀.2.1)
        (otensor laws (oreadsAt laws (foldWord lo tr Y N) p) (oreadsAt laws (foldDual lo tr Y N) q)) := by
    rw [termOf_unbendCap hFcap Y N _ hc2₀.1]
    refine ocap_read_transfer laws lo tr capG hFcap hcapT Y.reverse N (unbendCap_words lo tr Y N)
      (by rw [length_foldWord, List.length_reverse]) p q ?_ hq
    rw [List.length_reverse]
    exact hdiag
  -- the opened maps
  have key : ocomp laws (R.termOf laws (unbendRead lo tr capG cl Y N T) ℓU)
        (oreadsAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi)) =
      ocomp laws (oreadsAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) pX)
        (ocomp laws (R.termOf laws (unbend lo tr capG cl Y N T) ℓ₀)
          (oreadsAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi))) := by
    rw [hTU, hT0, hTT, hCC, hRout, hRcap, hRP, ← ocomp_assoc, oskel_out _ _ _ hC hRX, ← ocomp_assoc,
      oskel_mid _ _ _ hRq, s4, oskel_input _ _ _ _ hTo hRp, s6, ← htr, oskel_input _ _ _ _ hTo hRp]
  have := congrArg (atUnit (R.regAlgebra laws)) key
  simp only [ocomp, atUnit_compNode, atUnit_oreadsAt] at this
  rw [atUnit_oreadsAt] at this
  exact this

/-- **The unbending read at the ends of its parts has the value of the transport** (Lemma 14.37) on the input
selected at `Y` and at the current, read at its output, when the map unbent has the bent values of the transport; the
letters of `Y` satisfy `Q`, at which the letter transports are natural. -/
theorem unitOf_unbendRead_fold {tp : Letter → ℕ → Fin R.signature.coupons}
    {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
    (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (caps : ∀ N y, MapRep R.letterDim R.signatureMat (capG N y) (capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (T : Expr R.signature [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)))
    (hFT : Forced R laws T) {GF : List ℕ → List ℕ → L.K}
    (hF : MapRep R.letterDim R.signatureMat (transportFoldS lo cl tr tp tin tout Y N) GF)
    (hT : MapRep R.letterDim R.signatureMat T (fun o i => GF (o.drop Y.length) ((o.take Y.length).reverse ++ i)))
    (ℓU : Expr.Labels R.Perms R.readerCount (unbendRead lo tr capG cl Y N T))
    (hcU : R.ConsistentNode laws (unbendRead lo tr capG cl Y N T) ℓU)
    (ℓF : Expr.Labels R.Perms R.readerCount (transportFoldS lo cl tr tp tin tout Y N))
    (hcF : R.ConsistentNode laws (transportFoldS lo cl tr tp tin tout Y N) ℓF)
    (p q pX pi : ℕ → ℕ) (hdiag : TurnDiag Y.length (R.appendPos (foldWord lo tr Y N) p q))
    (hq : ∀ k : Fin (foldDual lo tr Y N).length, q k < R.readerCount ((foldDual lo tr Y N).get k))
    (hout : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (readsPos _ ℓU.2.1.2.2.2.2)
      (R.appendPos (foldDual lo tr Y N) q pX))
    (hcap : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
        (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
        (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.appendPos (foldWord lo tr Y N) p q)) :
    R.unitOf laws (unbendRead lo tr capG cl Y N T) ℓU *
        R.selAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi) =
      R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) pX *
        (R.unitOf laws (transportFoldS lo cl tr tp tin tout Y N) ℓF *
          R.selAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi)) := by
  have hF0 := SymPlGH.Record.Direct.forced_unbend (laws := laws) (cl := cl) hFcap Y N hFT
  obtain ⟨ℓ₀, hc₀⟩ := exists_consistent_forced (laws := laws) _ hF0
  rw [unitOf_unbendRead_sel hFcap hcapT Y N T hFT ℓU hcU ℓ₀ hc₀ p q pX pi hdiag hq hout hcap,
    unitOf_eq_of_value hF0 (forced_transportFoldS_of natural Y N hY) hc₀ hcF
      (SymPlGH.Record.Direct.value_unbend caps hdual Y N T hF hT)]

end Core

end SymPlGH.Evaluation.Odd.Record
