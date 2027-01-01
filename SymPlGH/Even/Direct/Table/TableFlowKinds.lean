module

public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Even.Direct.Route.RouteTablesFlow
public import SymPlGH.Even.Direct.Typed.TypedCoreVanish
public import SymPlGH.Even.Direct.Typed.TypedWordKeeps
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable
public import SymPlGH.Even.Direct.TD.TDStripOutputs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.ReadLayers
public import SymPlGH.Even.Direct.Table.TableFlowTransport
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.LetterFitEntries

/-!
# The table rule at the tables with no reader, at the read gates and at the transports relative to their currents

Lemmas 14.24, 14.34 and 14.37. The table rule (`TableFlow`) at three kinds of table, over any datum.
* **No reader.** An entry with no reader slot, no read block and no occurrence read at its output
  (`Expr.NoOccReads`) is compatible at every labelling and every selection (`exprCompat_of_noReads`), and the typed
  image of such an entry is again such an entry (`noOccReads_typedImage`, with `noReadBlocks_typedImage` and
  `readSlots_typedImage`). So a table with such an entry onto summed letters satisfies the table rule with the empty
  value (`tableFlow_noReads`). The unit and the split of the enlarged COPY and the closures of the charts are such
  entries (`RouteCoupons.coreAt_cu_noReads`, `RouteCoupons.coreAt_dp_noReads`, `RouteCoupons.clAtOf_noReads`).
* **Read gates.** The read gate of a word is compatible where the reader of every far letter and the reader of its
  dual letter read one slot (`exprCompat_readFold`). The value of a strip, the far segments under their members and
  the dual far segments under theirs, reads the far letters and their duals in reverse order (`letters_stripVal`), and
  is on the diagonal when the dual far segments carry, mirrored, the members of the far segments (`turnDiag_stripVal`).
  So a table whose entry is a read gate, whose target segments are the far segments, the source segments and the dual
  far segments, satisfies the table rule with that value, the source letters being summed (`tableFlow_readFold`).
* **Transports relative to their currents.** The transport read of a word relative to its running current
  (`transportReadS`) has one reader slot, reads no strand when its letter transports carry no positions and its word
  is not empty (`exprCompat_transportReadS`), and outputs the new current at the slot of its bounded read before the
  travelling letters (`outSel_transportReadS_slot`). So a table whose entry is such a read satisfies the table rule
  with the value of its new current under its member (`tableFlow_transportS`), as `tableFlow_transport` for the
  transport read with constant letters.

Through a reading of the members (`MemberReading`), every port read from its lift and the oracle value read by the
reader of the table, the three rules hold under hypotheses on what the reader reads (`tableFlowR_noReads`,
`tableFlowR_readFold`, `tableFlowR_transportS`); at one datum, with one lift, they give the rules above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Entries with no occurrence read at its output -/

section NoOccReads

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool)

/-- **No occurrence read at its output**: at no composite of the expression is the first factor an occurrence and
the second a reader layer. -/
def Expr.NoOccReads : ∀ {u v : List (Fin n)}, OExpr S u v → Prop
  | _, _, .comp f g => ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g) ∧ Expr.NoOccReads f ∧ Expr.NoOccReads g
  | _, _, .tensor f g => Expr.NoOccReads f ∧ Expr.NoOccReads g
  | _, _, _ => True

/-- Casting an expression does not change whether it has occurrence reads. -/
theorem noOccReads_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Expr.NoOccReads carries (Bend.castExpr hu hv e) ↔ Expr.NoOccReads carries e := by
  subst hu hv
  exact Iff.rfl

/-- Casting the source does not change whether an expression has occurrence reads. -/
theorem noOccReads_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    Expr.NoOccReads carries (castSource h e) ↔ Expr.NoOccReads carries e := by
  subst h
  exact Iff.rfl

/-- Casting the target does not change whether an expression has occurrence reads. -/
theorem noOccReads_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    Expr.NoOccReads carries (castTarget h e) ↔ Expr.NoOccReads carries e := by
  subst h
  exact Iff.rfl

end NoOccReads

section TypedNoOccReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  {carries : Fin R.signature.coupons → Bool} {carries₀ : Fin S.coupons → Bool}

/-- **The typed image of an entry with no occurrence read at its output has none**, when the typed coupons carry as
their coupons. -/
theorem noOccReads_typedImage (hc : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
      Expr.NoOccReads carries₀ e → Expr.NoOccReads carries (LiftedLetters.typedImage I ρ e h)
  | ρ, _, _, .coupon k, _, _ => by
      show Expr.NoOccReads carries (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))
      rw [noOccReads_castExpr]
      trivial
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, _ => trivial
  | ρ, _, _, .comp f g, h, ho => by
      refine ⟨?_, noOccReads_typedImage hc ρ f h.1 ho.2.1, noOccReads_typedImage hc ρ g h.2 ho.2.2⟩
      rw [occHead_typedImage I hc, isReads_typedImage_iff]
      exact ho.1
  | ρ, _, _, .tensor (v' := v') f g, h, ho => by
      show Expr.NoOccReads carries (Bend.castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2)))
      rw [noOccReads_castExpr]
      exact ⟨noOccReads_typedImage hc _ f h.1 ho.1, noOccReads_typedImage hc ρ g h.2 ho.2⟩

end TypedNoOccReads

/-! ## The compatibility of an entry with no reader -/

section Compat

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}

/-- **An entry with no reader slot, no read block and no occurrence read at its output is compatible at every
labelling and every selection** (Lemma 14.34): its compatibility asks nothing. -/
theorem exprCompat_of_noReads : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), readSlots e = [] →
    Expr.NoReadBlocks e → Expr.NoOccReads carries e →
      ∀ ℓ σ, ExprCompat laws couponOut carries e ℓ σ
  | _, _, .coupon _, _, _, _, _, _ => trivial
  | _, _, .id _, _, _, _, _, _ => trivial
  | _, _, .read _, h, _, _, _, _ => by simp [readSlots] at h
  | _, _, .comp f g, h, hb, ho, ℓ, σ => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      exact exprCompat_comp_of ho.1 hb.1 hb.2.1 (exprCompat_of_noReads f h.1 hb.2.2.1 ho.2.1 _ _)
        (exprCompat_of_noReads g h.2 hb.2.2.2 ho.2.2 _ _)
  | _, _, .tensor f g, h, hb, ho, _, _ => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      exact ⟨exprCompat_of_noReads f h.1 hb.1 ho.1 _ _, exprCompat_of_noReads g h.2 hb.2 ho.2 _ _⟩

end Compat

/-! ## The table rule at a table with no reader -/

section NoReadsRule

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

variable {R₀ : RecordDatum L} {rd : MemberReading R₀ R} {PW : ℕ → DecoWord} {lw : ℕ × Bool → rd.Lift}

end NoReadsRule

/-! ## The unit, the split and the closures of the island cores read no slot -/

section CastCoupon

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (k : Fin S.coupons)
  {u v : List (Fin n)} (h₂ : S.input k = u) (h₁ : S.output k = v)

/-- A cast coupon has no read blocks. -/
theorem noReadBlocks_castCoupon :
    Expr.NoReadBlocks (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) := by
  subst h₁ h₂
  trivial

/-- A cast coupon has no occurrence reads. -/
theorem noOccReads_castCoupon :
    Expr.NoOccReads carries (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) := by
  subst h₁ h₂
  trivial

/-- A cast coupon is not a read. -/
theorem not_isReads_castCoupon :
    ¬ Expr.IsReads (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) := by
  subst h₁ h₂
  exact id

/-- A tensor with a cast coupon in the middle is not a gate read. -/
theorem not_isGateReads_castCoupon {u₁ v₁ u₃ v₃ : List (Fin n)} (g₁ : OExpr S u₁ v₁) (g₃ : OExpr S u₃ v₃) :
    ¬ Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor g₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) g₃)) := by
  subst h₁ h₂
  exact id

end CastCoupon

section CoreEntries

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {nodup : κ.names.Nodup}
  {slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
    ((enlargedLegWord (T.L.strand s)).map C.lo)
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo))}
  {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
  {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  (carries : Fin (C.datum f conj).signature.coupons → Bool)

/-- **The unit of the enlarged COPY reads no slot and has no read block and no occurrence read at its output**
(Lemma 14.37): the two rails pass beside the unit state of COPY on the leg. -/
theorem coreAt_cu_noReads {s : Bool} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.cu s) u v = some e) :
    readSlots e = [] ∧ Expr.NoReadBlocks e ∧ Expr.NoOccReads carries e := by
  simp only [coreAt] at he
  split_ifs at he with h hj
  cases he
  rw [readSlots_castSource, readSlots_castTarget, noReadBlocks_castSource, noReadBlocks_castTarget,
    noOccReads_castSource, noOccReads_castTarget]
  refine ⟨?_, ⟨trivial, noReadBlocks_castCoupon _ _ _, trivial⟩, ⟨trivial, noOccReads_castCoupon _ _ _ _, trivial⟩⟩
  simp only [cuEntry, legOne, readSlots, List.map_nil, List.nil_append, List.append_nil, List.map_eq_nil_iff]
  exact (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)

/-- **The split of the enlarged COPY reads no slot and has no read block and no occurrence read at its output**
(Lemma 14.37): the left rail passes beside the duplication of the leg, whose copy is bent by the cup of the strand. -/
theorem coreAt_dp_noReads {s : Bool} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.dp s) u v = some e) :
    readSlots e = [] ∧ Expr.NoReadBlocks e ∧ Expr.NoOccReads carries e := by
  simp only [coreAt] at he
  split_ifs at he with h hj
  cases he
  rw [readSlots_castSource, readSlots_castTarget, noReadBlocks_castSource, noReadBlocks_castTarget,
    noOccReads_castSource, noOccReads_castTarget]
  refine ⟨?_, ⟨trivial, ⟨⟨fun h => not_isReads_castCoupon _ _ _ h.1, fun h => not_isGateReads_castCoupon _ _ _ _ _ h.2,
    noReadBlocks_castCoupon _ _ _, trivial, noReadBlocks_castCoupon _ _ _, trivial⟩, trivial⟩⟩,
    ⟨trivial, ⟨⟨fun h => by simp [Expr.IsReads] at h, noOccReads_castCoupon _ _ _ _,
      trivial, noOccReads_castCoupon _ _ _ _, trivial⟩, trivial⟩⟩⟩
  simp only [dpEntry, legDup, letterCupOf, readSlots, List.map_nil, List.nil_append, List.append_nil,
    List.map_eq_nil_iff, List.append_eq_nil_iff]
  exact ⟨(readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl),
    (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)⟩

/-- **A closure entry reads no slot and has no read block and no occurrence read at its output** (Lemma 14.37): the bare
coupon of the catalogue at its closure type. -/
theorem clAtOf_noReads {lab : IslandShape → ℕ} {s : Bool} {ch : ℕ} {u v : Word}
    {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)} (he : H.clAtOf f conj lab s ch u v = some e) :
    readSlots e = [] ∧ Expr.NoReadBlocks e ∧ Expr.NoOccReads carries e := by
  unfold clAtOf at he
  split_ifs at he with h
  cases he
  exact ⟨readSlots_castCoupon _ _ _, noReadBlocks_castCoupon _ _ _, noOccReads_castCoupon _ _ _ _⟩

end RouteCoupons

end CoreEntries

section StripRule

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    OExpr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- A gate fold is no occurrence. -/
theorem occHead_gateFold : ∀ (W Q : List (Fin R.letters)),
    Expr.occHead carries (gateFold far dualL nextPort gate W Q) = false
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- **A read gate is compatible where its slots are on the diagonal** (Lemma 14.37): the reader of every far letter and
the reader of its dual letter read one slot. -/
theorem exprCompat_readFold (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readFold far dualL nextPort gate W Q)) (σ : SelWord R)
    (hdiag : TurnDiag W.length (fun k => (readVals (readFold far dualL nextPort gate W Q) ℓ).getD k 0)) :
    ExprCompat laws couponOut carries (readFold far dualL nextPort gate W Q) ℓ σ := by
  have hf : readSlots (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = [] := by
    rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  have h₁ : ¬ (Expr.occHead carries (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = true ∧
      Expr.IsReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (S := R.signature) (W.map far))
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (innerPort nextPort W Q))
          (readsOn (S := R.signature) (W.map dualL).reverse)))) := by
    rw [occHead_castTarget', occHead_gateFold]
    exact fun h => absurd h.1 (by decide)
  have h₂ : ¬ (Expr.IsReads (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) ∧
      Expr.IsCoupon (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (S := R.signature) (W.map far))
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (innerPort nextPort W Q))
          (readsOn (S := R.signature) (W.map dualL).reverse)))) := fun h => h.2
  have h₃ : readSlots (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = [] ∧
      Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (S := R.signature) (W.map far))
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (innerPort nextPort W Q))
          (readsOn (S := R.signature) (W.map dualL).reverse))) :=
    ⟨hf, isReads_readsOn _, isReads_readsOn _⟩
  unfold readFold
  simp only [ExprCompat, h₁, h₂, h₃, and_self, ↓reduceIte]
  unfold ReadGateDiag
  have hv : readVals (readFold far dualL nextPort gate W Q) ℓ = readVals _ ℓ.2.2 := by
    show readVals _ ℓ.2.1 ++ readVals _ ℓ.2.2 = _
    rw [readVals_of_readSlots_nil hf, List.nil_append]
  have hl : (readVals _ ℓ.2.2).length / 2 = W.length := by
    rw [← hv, length_readVals, length_readSlots_readFold far dualL nextPort gate hgR]
    omega
  rw [hl]
  rw [hv] at hdiag
  exact hdiag

/-! ### Entries equal to a read gate with their words -/

section SigmaReadFold

variable (hgR : ∀ a Q, readSlots (gate a Q) = []) {W Q : List (Fin R.letters)} {u v : List (Fin R.letters)}
  {e : OExpr R.signature u v}
  (he : (⟨u, v, e⟩ : Σ a b, OExpr R.signature a b) = ⟨_, _, readFold far dualL nextPort gate W Q⟩)

include he in
/-- The target of a read fold is the far letters, the inner port and the reversed dual letters. -/
theorem target_eq_of_readFold : v = W.map far ++ (innerPort nextPort W Q ++ (W.map dualL).reverse) := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp he
  exact (Sigma.mk.inj_iff.mp (eq_of_heq h₂)).1

include hgR he in
/-- The read letters of a read fold are the far letters and the reversed dual letters. -/
theorem readLetters_of_readFold :
    SymPlGH.Evaluation.Odd.Record.Expr.readLetters e = W.map far ++ (W.map dualL).reverse := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact readLetters_readFold far dualL nextPort gate hgR _ _

include hgR he in
/-- A read fold has two read slots per letter. -/
theorem length_readSlots_of_readFold : (readSlots e).length = 2 * W.length := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact length_readSlots_readFold far dualL nextPort gate hgR _ _

include hgR he in
/-- A read fold with a turn diagonal is compatible. -/
theorem exprCompat_of_readFold (ℓ : Expr.Labels R.Perms R.readerCount e) (σ : SelWord R)
    (hdiag : TurnDiag W.length (fun k => (readVals e ℓ).getD k 0)) :
    ExprCompat laws couponOut carries e ℓ σ := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact exprCompat_readFold far dualL nextPort gate hgR _ _ ℓ σ hdiag

include hgR he in
/-- The output selection of a consistent read fold, in closed form. -/
theorem outSel_of_readFold (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (hc : R.ConsistentNode laws e ℓ) (s : SelWord R) (hs : s.letters = u)
    (sw : SelWord R) (hsw : sw.letters = W.map far ++ (W.map dualL).reverse)
    (hv : readVals e ℓ = sw.map (fun x => x.2.val)) :
    ∃ m : SelWord R, m.length = (innerPort nextPort W Q).length ∧
      outSel couponOut e ℓ s = sw.take W.length ++ (m ++ sw.drop W.length) := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact outSel_readFold_ends couponOut far dualL nextPort gate couponLetters hgR _ _ ℓ hc s hs sw hsw hv

end SigmaReadFold

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- The decorated word of segments of one letter is the list of their letters. -/
theorem segDecoWord_of_single : ∀ {l : List (ℕ × Bool × Bool × ℕ)}, (∀ s ∈ l, P.len s.1 = 1) →
    segDecoWord P l = l.map (segDecoLetter P)
  | [], _ => rfl
  | s :: l, h => by
      rw [segDecoWord_cons, decoWordAt_segDecoLetter (h s (by simp)),
        segDecoWord_of_single (fun s' hs' => h s' (List.mem_cons_of_mem s hs'))]
      rfl

section ReadFoldReading

variable {R₀ : RecordDatum L} {rd : MemberReading R₀ R} {PW : ℕ → DecoWord} {lw : ℕ × Bool → rd.Lift}

end ReadFoldReading

end StripRule


/-! ## The transport read relative to its current -/

section ReadS

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))

/-- **The compatibility of a transport read relative to its current reads no strand** (Lemma 14.37): when
its letter transports carry no positions and its travelling word is not empty, its bounded read of the new current
comes after occurrences only. -/
theorem exprCompat_transportReadS (carries : Fin R.signature.coupons → Bool)
    (hcar : ∀ x M, carries (tp x M) = false) (Y : Word) (N : ℕ) (hY : Y ≠ [])
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N)) (σ : SelWord R) :
    ExprCompat laws couponOut carries (transportReadS lo cl tr tp tin tout Y N) ℓ σ := by
  simp only [transportReadS, ExprCompat]
  split_ifs with h1 h2 h3 h4
  · exact (show False from h1.2.1).elim
  · exact (show False from h2.2).elim
  · exact (show False from h3.2).elim
  · exact absurd ⟨⟨trivial, trivial⟩, occInputs_transportFoldS_cover lo cl tr tp tin tout carries hcar Y N hY⟩ h4

end ReadS

/-! ## A table node whose entry is a transport read relative to its current -/

section NodeS

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))

variable {d : ℕ} (code : R.Perms ↪ Fin d)

end NodeS

/-! ## The table rule at a transport read relative to its current -/

section RuleS

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

variable {R₀ : RecordDatum L} {rd : MemberReading R₀ R} {PW : ℕ → DecoWord} {lw : ℕ × Bool → rd.Lift}

end RuleS

end SymPlGH.Record.Direct
