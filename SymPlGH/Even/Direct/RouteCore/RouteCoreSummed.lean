module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Evaluation.Odd.Record.SummedOutputs
public import SymPlGH.Evaluation.Odd.Record.RowsSummed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Even.Direct.Route.RouteSelections

/-!
# The entries of the island cores under the summed letters

Lemmas 14.36 and 14.37 (the physical rails and the leg of an island core are summed,
never selected), Lemma 14.37 (the read gate of a word subdivision).

The letters of the physical strands of an island core are summed. Every entry of the core table is blind to the summed
letters when its closure entries are (`coreAt_sumBlind`): the unit and the split have no reader and no occurrence, a
read gate is blind to every letter (`sumBlind_readFold`), and the leaf reads only the letters of its word and their
duals (`dlAtOf_sumBlind`).

So are the transport reads whose travelling letters and running currents are not summed, whatever the coupons carrying
positions (`sumBlind_transportRead`): the inputs of the letter transports are these letters and currents
(`occInputs_transportFold_mem`). So is every entry of the core table of the route off the strips and off COPY
(`routeCoreTable_sumBlind`): its transport entries are guarded, their words old and their running currents off the
rails, and old letters and currents off the rails are not summed. A compressed expression is then blind to
the summed letters when it has no table node at COPY, its readers, selections and caps reading slots read no summed
letter, and the legs of its decoders pass summed letters (`sumBlindC_of_tables`). The COPY entries of the table read
the rails; a compiled record whose retired owners are enlarged, their COPY being the unit and the split, has no table
node at COPY.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Reader layers -/

section Reads

variable {n : ℕ} {S : CouponSignature n}

theorem readLetters_readsOn : ∀ w : List (Fin n), Expr.readLetters (readsOn (S := S) w) = w
  | [] => rfl
  | a :: w => by
      rw [readsOn, readLetters_castSource]
      simp [Expr.readLetters, readLetters_readsOn w]

theorem occInputs_readsOn (carries : Fin S.coupons → Bool) :
    ∀ w : List (Fin n), Expr.occInputs carries (readsOn (S := S) w) = []
  | [] => rfl
  | a :: w => by
      rw [readsOn, occInputs_castSource]
      simp [Expr.occInputs, occInputs_readsOn carries w]

end Reads

/-! ## Read cups, caps and read gates -/

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

theorem readLetters_letterCupOf (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (a : Letter) : Expr.readLetters (letterCupOf lo hdual a) = [] := by
  unfold letterCupOf
  exact (readLetters_castTarget _ _).trans (readLetters_castSource _ _)

theorem occInputs_letterCupOf (carries : Fin R.signature.coupons → Bool) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    Expr.occInputs carries (letterCupOf lo hdual a) = [] := by
  unfold letterCupOf
  refine (occInputs_castTarget carries _ _).trans ((occInputs_castSource carries _ _).trans ?_)
  simp [Expr.occInputs, datumCup_input]

theorem readLetters_letterCapOf (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (a : Letter) : Expr.readLetters (letterCapOf lo hdual a) = [] := by
  unfold letterCapOf
  exact (readLetters_castTarget _ _).trans (readLetters_castSource _ _)

theorem occInputs_letterCapOf (carries : Fin R.signature.coupons → Bool) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) (hk : carries (datumCap R (lo a)) = true) :
    Expr.occInputs carries (letterCapOf lo hdual a) = [] := by
  unfold letterCapOf
  refine (occInputs_castTarget carries _ _).trans ((occInputs_castSource carries _ _).trans ?_)
  simp [Expr.occInputs, hk]

theorem readLetters_letterCupRead (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (a : Letter) : Expr.readLetters (letterCupRead lo hdual a) = [lo a, lo (dualLetter a)] := by
  show Expr.readLetters (letterCupOf lo hdual a) ++ Expr.readLetters (readsOn [lo a, lo (dualLetter a)]) = _
  rw [readLetters_letterCupOf, readLetters_readsOn, List.nil_append]

theorem occInputs_letterCupRead (carries : Fin R.signature.coupons → Bool) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    Expr.occInputs carries (letterCupRead lo hdual a) = [] := by
  show Expr.occInputs carries (letterCupOf lo hdual a) ++ Expr.occInputs carries (readsOn [lo a, lo (dualLetter a)]) = _
  rw [occInputs_letterCupOf, occInputs_readsOn, List.nil_append]

/-- **A read gate is blind to every letter** (Lemma 14.37): a gate fold without readers followed by the reader layer
of a read gate. -/
theorem sumBlind_readFold (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool)
    (far dualL : Fin R.letters → Fin R.letters)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
      OExpr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R.letters)) :
    Expr.SumBlind sm carries (readFold far dualL nextPort gate W Q) := by
  have h1 : Expr.occHead carries (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = false := by
    rw [occHead_castTarget']
    cases W <;> rfl
  have h3 : readSlots (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = [] := by
    rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  unfold readFold
  simp only [Expr.SumBlind, h1, h3, Bool.false_eq_true, false_and, ↓reduceIte, Expr.IsCoupon, and_false,
    Expr.IsGateReads, isReads_readsOn, and_self]

end Generic

/-! ## The leaf fold -/

section Leaf

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (A : ℕ)
  {rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)]}
  {cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] []}
  (carries : Fin S.coupons → Bool)

/-- **The letters read in the enlarged leaf are not summed** when those read by its cups, caps, rail coupons at the
letters of its word and by the cap of the rail are not. -/
theorem readLetters_leafFold_unsummed (sm : Fin n → Bool) (railCap : OExpr S [lo (A, true), lo (A, false)] [])
    (hrail : ∀ a ∈ Expr.readLetters railCap, sm a = false) :
    ∀ Z : Word, (∀ y ∈ Z, (∀ a ∈ Expr.readLetters (cup y), sm a = false) ∧
      (∀ a ∈ Expr.readLetters (cap y), sm a = false) ∧ ∀ a ∈ Expr.readLetters (rot (dualLetter y)), sm a = false) →
      ∀ a ∈ Expr.readLetters (leafFold lo A rot cup cap railCap Z), sm a = false
  | [], _, a, ha => hrail a ha
  | y :: Z, hZ, a, ha => by
      obtain ⟨hc, hp, hr⟩ := hZ y List.mem_cons_self
      have ih := readLetters_leafFold_unsummed sm railCap hrail Z fun y' hy' => hZ y' (List.mem_cons_of_mem y hy')
      simp only [leafFold, leftPass, Expr.readLetters, List.mem_append, List.nil_append, List.append_nil,
        or_assoc] at ha
      rcases ha with h | h | h | h <;> first | exact hc a h | exact hr a h | exact hp a h | exact ih a h

/-- **The inputs of the occurrences of the enlarged leaf are not summed** when those of its cups, caps, rail coupons
at the letters of its word and of the cap of the rail are not. -/
theorem occInputs_leafFold_unsummed (sm : Fin n → Bool)
    (railCap : OExpr S [lo (A, true), lo (A, false)] []) (hrail : ∀ a ∈ Expr.occInputs carries railCap, sm a = false) :
    ∀ Z : Word, (∀ y ∈ Z, (∀ a ∈ Expr.occInputs carries (cup y), sm a = false) ∧
      (∀ a ∈ Expr.occInputs carries (cap y), sm a = false) ∧
      ∀ a ∈ Expr.occInputs carries (rot (dualLetter y)), sm a = false) →
      ∀ a ∈ Expr.occInputs carries (leafFold lo A rot cup cap railCap Z), sm a = false
  | [], _, a, ha => hrail a ha
  | y :: Z, hZ, a, ha => by
      obtain ⟨hc, hp, hr⟩ := hZ y List.mem_cons_self
      have ih := occInputs_leafFold_unsummed sm railCap hrail Z
        fun y' hy' => hZ y' (List.mem_cons_of_mem y hy')
      simp only [leafFold, leftPass, Expr.occInputs, List.mem_append, List.nil_append, List.append_nil,
        or_assoc] at ha
      rcases ha with h | h | h | h <;> first | exact hc a h | exact hr a h | exact hp a h | exact ih a h

end Leaf

/-! ## The transport reads -/

section Transport

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])

theorem readLetters_transportFold :
    ∀ (X : Word) (M : ℕ), Expr.readLetters (transportFold lo cl tr tp tin tout X M) = []
  | [], _ => rfl
  | x :: X, M => by
      simp only [transportFold, Expr.readLetters, readLetters_transportFold X M, transportLeaf_eq,
        readLetters_castTarget, readLetters_castSource, List.append_nil]

/-- **The occurrence inputs of a transport fold** (Section 14) are among its travelling letters and its running
currents: the letter transport at `x` reads `[lo x, cl N]`, `N` the current through the suffix after `x`. -/
theorem occInputs_transportFold_mem (carries : Fin R.signature.coupons → Bool) :
    ∀ (X : Word) (M : ℕ), ∀ a ∈ Expr.occInputs carries (transportFold lo cl tr tp tin tout X M),
      (∃ x ∈ X, a = lo x) ∨ ∃ X₁ X₂, X = X₁ ++ X₂ ∧ a = cl (trW tr X₂ M)
  | [], _, a, ha => by simp [transportFold, Expr.occInputs] at ha
  | x :: X, M, a, ha => by
      simp only [transportFold, Expr.occInputs, transportLeaf_eq, occInputs_castTarget, occInputs_castSource,
        List.nil_append, List.append_nil, List.mem_append] at ha
      rcases ha with ha | ha
      · rcases occInputs_transportFold_mem carries X M a ha with ⟨y, hy, rfl⟩ | ⟨X₁, X₂, rfl, rfl⟩
        · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
        · exact Or.inr ⟨x :: X₁, X₂, rfl, rfl⟩
      · split_ifs at ha
        · simp at ha
        · rw [tin] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact Or.inl ⟨x, List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨[x], X, rfl, rfl⟩

/-- **A transport read is blind to the summed letters** (Lemma 14.37): when its travelling letters and its running
currents, through every suffix of the word, the entering current and the new current included, are not summed.
The transports need not carry positions: whatever the coupons carrying positions, the inputs of the letter transports
are these letters and currents, and the bounded read reads the new current. -/
theorem sumBlind_transportRead (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool) (X : Word)
    (M : ℕ) (hX : ∀ x ∈ X, sm (lo x) = false)
    (hcur : ∀ X₁ X₂, X = X₁ ++ X₂ → sm (cl (trW tr X₂ M)) = false) :
    Expr.SumBlind sm carries (transportRead lo cl tr tp tin tout X M) := by
  refine sumBlind_of_letters carries _ (fun a ha => ?_) (fun a ha => ?_)
  · simp only [transportRead, boundedRead, Expr.readLetters, readLetters_transportFold, List.nil_append,
      List.append_nil, List.mem_singleton] at ha
    rw [ha]
    exact hcur [] X rfl
  · simp only [transportRead, boundedRead, Expr.occInputs, List.append_nil] at ha
    rcases occInputs_transportFold_mem lo cl tr tp tin tout carries X M a ha with ⟨x, hx, rfl⟩ | ⟨X₁, X₂, h, rfl⟩
    · exact hX x hx
    · exact hcur X₁ X₂ h

end Transport

/-! ## The core entries of the route -/

section Route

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

theorem readLetters_legOne (A : ℕ) (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    Expr.readLetters (H.legOne f conj nodup A hj) = [] :=
  (readLetters_castTarget (H.oneIdx_output (f := f) (conj := conj) nodup _ hj.1) _).trans
    (readLetters_castSource (H.oneIdx_input (f := f) (conj := conj) _ hj.1) _)

theorem occInputs_legOne {carries : Fin (C.datum f conj).signature.coupons → Bool}
    (hone : ∀ j (hj : IsRail (κ := κ) j), carries (C.tableCoupon f conj (H.oneIdx j hj)) = true) (A : ℕ)
    (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    Expr.occInputs carries (H.legOne f conj nodup A hj) = [] := by
  refine (occInputs_castTarget carries (H.oneIdx_output (f := f) (conj := conj) nodup _ hj.1) _).trans
    ((occInputs_castSource carries (H.oneIdx_input (f := f) (conj := conj) _ hj.1) _).trans ?_)
  simp [Expr.occInputs, hone]

theorem readLetters_legDup (A : ℕ) (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    Expr.readLetters (H.legDup f conj nodup A hj) = [] :=
  (readLetters_castTarget (H.dupIdx_output (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl) _).trans
    (readLetters_castSource (H.dupIdx_input (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl) _)

theorem occInputs_legDup {carries : Fin (C.datum f conj).signature.coupons → Bool}
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      carries (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = true) (A : ℕ)
    (hj : IsRailOn (κ := κ) A (C.lo (A, true))) :
    Expr.occInputs carries (H.legDup f conj nodup A hj) = [] := by
  refine (occInputs_castTarget carries (H.dupIdx_output (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl) _).trans
    ((occInputs_castSource carries (H.dupIdx_input (f := f) (conj := conj) nodup _ _ hj.1 hj.1 rfl) _).trans ?_)
  simp [Expr.occInputs, hdup]

end RouteCoupons

end Route

/-! ## The compiled record -/

section Compiled

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (sm : Fin R.letters → Bool)

/-- A compressed expression has no table node at the label `l₀`. -/
def CExpr.NoTableAt (l₀ : ℕ) : CExpr R.signature → Prop
  | .table l _ _ => l ≠ l₀
  | .comp f g => CExpr.NoTableAt l₀ f ∧ CExpr.NoTableAt l₀ g
  | .tensor f g => CExpr.NoTableAt l₀ f ∧ CExpr.NoTableAt l₀ g
  | _ => True

/-- The readers, the selections and the caps reading slots of a compressed expression read letters that are not
summed, and the leg of each decoder passes summed letters; a cap whose expansion reads no slot (the genuine cap of a
rail word, Lemmas 14.36 and 14.37) reads no letter. -/
def CExpr.ReadsUnsummed : CExpr R.signature → Prop
  | .read a => sm a = false
  | .select ls => ∀ a ∈ ls, sm a = false
  | .cap q => ∀ e, X.cap (portWordAt ws q) = some e → readSlots e ≠ [] →
      ∀ a ∈ (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf, sm a = false
  | .comp f g => CExpr.ReadsUnsummed f ∧ CExpr.ReadsUnsummed g ∧
      ∀ k ls w, f = .occ k → g = .tensor (.select ls) (.identity w) →
        ∀ a ∈ (portWordAt ws w).map X.letterOf, sm a = true
  | .tensor f g => CExpr.ReadsUnsummed f ∧ CExpr.ReadsUnsummed g
  | _ => True

/-- **A compressed expression is blind to the summed letters** (Lemmas 14.36 and 14.37) when it has no table node at
the label `l₀`, its readers, selections and caps reading slots read no summed letter, the legs of its decoders pass
summed letters, and the entries of its tables at the other labels off the strips are blind to them. -/
theorem sumBlindC_of_tables (l₀ : ℕ)
    (htab : ∀ l u v e, isStrip l = false → l ≠ l₀ → X.table l u v = some e → Expr.SumBlind sm carries e) :
    ∀ c : CExpr R.signature, CExpr.NoTableAt l₀ c → CExpr.ReadsUnsummed X ws sm c →
      CExpr.SumBlindC X ws carries isStrip sm c
  | .occ _, _, _ => trivial
  | .read _, _, h => h
  | .select _, _, h => h
  | .identity _, _, _ => trivial
  | .table l s t, hn, _ => fun hs E ps hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE
      obtain ⟨e, he, heq⟩ := hE
      cases heq
      exact htab l _ _ e hs hn he
  | .cup _, _, _ => trivial
  | .cap _, _, h => h
  | .comp f g, hn, h => ⟨sumBlindC_of_tables l₀ htab f hn.1 h.1, sumBlindC_of_tables l₀ htab g hn.2 h.2.1, h.2.2⟩
  | .tensor f g, hn, h => ⟨sumBlindC_of_tables l₀ htab f hn.1 h.1, sumBlindC_of_tables l₀ htab g hn.2 h.2⟩

end Compiled

/-! ## The strip and leaf entries of the route -/

section Families

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}
  (laws : (C.datum f conj).Laws) {sm : Fin (C.datum f conj).letters → Bool}

/-- **The enlarged leaves are blind to the summed letters** (Lemmas 14.36 and 14.37): they read only the letters of
their word and their duals, which are not summed, and their rail coupons and caps carry positions. -/
theorem dlAtOf_sumBlind {carries : Fin (C.datum f conj).signature.coupons → Bool}
    (hrot : ∀ s z, carries (C.tableCoupon f conj (rotIdx s z)) = true)
    (hcap : ∀ b, carries (datumCap (C.datum f conj) b) = true) (s : Bool) (Z : Word)
    (hZ : ∀ y ∈ Z, sm (C.lo y) = false ∧ sm (C.lo (dualLetter y)) = false)
    (e : OExpr (C.datum f conj).signature (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo)
      (Z.map C.lo))
    (he : dlAtOf C f conj T rotIdx rotIn rotOut s Z = some e) :
    Expr.SumBlind sm carries e := by
  unfold dlAtOf at he
  by_cases h : ∀ y ∈ Z, y.1 ∈ κ.names
  · rw [ite_eq_left h] at he
    cases he
    unfold dlEntry
    refine (sumBlind_castSource carries _ _).mpr (sumBlind_of_letters carries _ ?_ ?_)
    · refine readLetters_leafFold_unsummed _ _ sm _ (fun a ha => ?_) Z fun y hy => ⟨fun a ha => ?_, fun a ha => ?_,
        fun a ha => ?_⟩
      · rw [capL, readLetters_letterCapOf] at ha
        cases ha
      · rw [cupLR, readLetters_letterCupRead] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [(hZ y hy).1, (hZ y hy).2]
      · have hr : Expr.readLetters (capLR C f conj y) = [loD C f conj (dualLetter y), loD C f conj y] := by
          show Expr.readLetters (readsOn [loD C f conj (dualLetter y), loD C f conj y]) ++
            Expr.readLetters (capL C f conj y) = _
          rw [readLetters_readsOn, capL, readLetters_letterCapOf, List.append_nil]
        rw [hr] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [(hZ y hy).2, (hZ y hy).1]
      · have hr : Expr.readLetters (rotC C f conj T s (rotIdx s) (rotIn s) (rotOut s) (dualLetter y)) = [] :=
          (readLetters_castTarget _ _).trans (readLetters_castSource _ _)
        rw [hr] at ha
        cases ha
    · refine occInputs_leafFold_unsummed _ _ carries sm _ (fun a ha => ?_) Z fun y hy => ⟨fun a ha => ?_,
        fun a ha => ?_, fun a ha => ?_⟩
      · rw [capL, occInputs_letterCapOf carries _ _ _ (hcap _)] at ha
        cases ha
      · rw [cupLR, occInputs_letterCupRead] at ha
        cases ha
      · have ho : Expr.occInputs carries (capLR C f conj y) = [] := by
          show Expr.occInputs carries (readsOn [loD C f conj (dualLetter y), loD C f conj y]) ++
            Expr.occInputs carries (capL C f conj y) = _
          rw [occInputs_readsOn, capL, occInputs_letterCapOf carries _ _ _ (hcap _), List.append_nil]
        rw [ho] at ha
        cases ha
      · have ho : Expr.occInputs carries (rotC C f conj T s (rotIdx s) (rotIn s) (rotOut s) (dualLetter y)) = [] := by
          refine (occInputs_castTarget carries _ _).trans ((occInputs_castSource carries _ _).trans ?_)
          simp [Expr.occInputs, hrot]
        rw [ho] at ha
        cases ha
  · rw [ite_eq_right h] at he
    cases he

end Families

end SymPlGH.Record.Direct
