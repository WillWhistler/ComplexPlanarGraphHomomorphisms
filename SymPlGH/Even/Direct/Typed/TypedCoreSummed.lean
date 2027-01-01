module

public import SymPlGH.Even.Direct.Typed.TypedWordKeeps
public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.Typed.TypedCoreNodes

/-!
# The typed network is blind to the summed letters

Lemma 14.37 (the read gates), Lemma 14.37 (the physical rails and the leg of an
island core are summed, never selected); Lemma 13.25 (the typed images of the entries at a right lift,
by recursion on the expression).

At the typed datum the summed letters are the typed copies of the rail letters (`typedSm`). The typed network of an
expression of the route is blind to them, with no strip labels, when the expression has no table node at COPY, its
readers, selections and caps reading slots read no summed letter and the legs of its decoders pass summed letters
(`RouteIslandC.sumBlindC_tdX`; over the core table of the route, `sumBlindC_tdX_route`):

* the typed image of an entry reads and takes typed letters of the letters its entry reads and takes
  (`mem_readLetters_typedImage`, `mem_occInputs_typedImage`), so it is blind to the summed letters when its entry reads
  and takes none (`sumBlind_typedImage_of_letters`), and the typed image of a read gate is blind to every letter, its
  gates reading no slot (`sumBlind_typedReadFold`);
* the typed node of an expression has no table node at a label, reads no summed letter and passes summed letters at the
  legs of its decoders when the expression does (`noTableAt_typedCExpr`, `readsUnsummed_typedCExpr`): the letters of
  the typed ports are typed letters of the letters of the ports, and a typed cap reads slots only where its cap does
  (`typedCap_readSlots`);
* the typed images of the entries of the core table of the route off COPY are blind to the summed letters
  (`sumBlind_typedRouteEntry`): the unit and the split of COPY read no letter and take none
  (`RouteCoupons.coreAt_cu_letters`, `RouteCoupons.coreAt_dp_letters`), a closure entry is a coupon, a strip is a read
  gate, a leaf reads and takes the letters of its word and their duals (`dlAtOf_letters`) and a transport its
  travelling letters and its running currents (`transportRead_letters`), at the carrying coupons pulled back from the
  typed datum (`pullCarries`);
* the typed table reads the typed images of the kept entries (`RouteIslandC.tdX_sumBlind`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed images of the entries -/

section Coupons

variable {n : ℕ} {S : CouponSignature n}

/-- The coupons of an expression, in the order of its nodes. -/
def Expr.couponsT : ∀ {u v : List (Fin n)}, OExpr S u v → List (Fin S.coupons)
  | _, _, .coupon k => [k]
  | _, _, .id _ => []
  | _, _, .read _ => []
  | _, _, .comp f g => Expr.couponsT f ++ Expr.couponsT g
  | _, _, .tensor f g => Expr.couponsT f ++ Expr.couponsT g

/-- Casting the bend keeps the read letters. -/
theorem readLetters_bendCast {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Expr.readLetters (Bend.castExpr hu hv e) = Expr.readLetters e := by
  subst hu hv
  rfl

/-- Casting the bend keeps the occurrence inputs. -/
theorem occInputs_bendCast (carries : Fin S.coupons → Bool) {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : OExpr S u v) : Expr.occInputs carries (Bend.castExpr hu hv e) = Expr.occInputs carries e := by
  subst hu hv
  rfl

end Coupons

section Typed

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The letters read by the typed image of an entry are typed letters of the letters it reads.** -/
theorem mem_readLetters_typedImage : ∀ (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) {a' : Fin R.letters}, a' ∈ Expr.readLetters (LiftedLetters.typedImage I ρ e h) →
      ∃ l a, a ∈ Expr.readLetters e ∧ a' = T.lo l a
  | ρ, _, _, .coupon k, _, a', ha => by
      change a' ∈ Expr.readLetters (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) at ha
      rw [readLetters_bendCast] at ha
      exact absurd ha List.not_mem_nil
  | _, _, _, .id _, _, _, ha => absurd ha List.not_mem_nil
  | ρ, _, _, .read a, _, a', ha => by
      change a' ∈ [T.lo (leftLift T.σ [a] ρ) a] at ha
      rw [List.mem_singleton.mp ha]
      exact ⟨_, a, List.mem_singleton_self a, rfl⟩
  | ρ, _, _, .comp f g, h, a', ha => by
      change a' ∈ Expr.readLetters (LiftedLetters.typedImage I ρ f h.1) ++
        Expr.readLetters (LiftedLetters.typedImage I ρ g h.2) at ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, a, hm, rfl⟩ := mem_readLetters_typedImage ρ f h.1 ha
        exact ⟨l, a, List.mem_append_left _ hm, rfl⟩
      · obtain ⟨l, a, hm, rfl⟩ := mem_readLetters_typedImage ρ g h.2 ha
        exact ⟨l, a, List.mem_append_right _ hm, rfl⟩
  | ρ, _, _, .tensor (v' := v') f g, h, a', ha => by
      unfold LiftedLetters.typedImage at ha
      rw [readLetters_bendCast] at ha
      change a' ∈ Expr.readLetters (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) ++
        Expr.readLetters (LiftedLetters.typedImage I ρ g h.2) at ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, a, hm, rfl⟩ := mem_readLetters_typedImage _ f h.1 ha
        exact ⟨l, a, List.mem_append_left _ hm, rfl⟩
      · obtain ⟨l, a, hm, rfl⟩ := mem_readLetters_typedImage ρ g h.2 ha
        exact ⟨l, a, List.mem_append_right _ hm, rfl⟩

/-- **The inputs of the occurrences of the typed image of an entry are typed letters of the inputs of its
occurrences**, when its typed coupons carry positions exactly when its coupons do. -/
theorem mem_occInputs_typedImage (carries : Fin R₀.signature.coupons → Bool)
    (carries' : Fin R.signature.coupons → Bool) : ∀ (ρ : H) {u v : List (Fin R₀.letters)}
    (e : OExpr R₀.signature u v) (h : Expr.Untwisted T.σ e),
    (∀ k ∈ Expr.couponsT e, ∀ ρ' : H, carries' (I.coupon ρ' k) = carries k) → ∀ {a' : Fin R.letters},
      a' ∈ Expr.occInputs carries' (LiftedLetters.typedImage I ρ e h) →
      ∃ l b, b ∈ Expr.occInputs carries e ∧ a' = T.lo l b
  | ρ, _, _, .coupon k, _, hk, a', ha => by
      change a' ∈ Expr.occInputs carries' (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) at ha
      rw [occInputs_bendCast] at ha
      simp only [Expr.occInputs, hk k List.mem_cons_self ρ] at ha
      split_ifs at ha with hc
      · exact absurd ha List.not_mem_nil
      · rw [I.input ρ k] at ha
        obtain ⟨b, hb, l, rfl⟩ := mem_liftedWord T ha
        exact ⟨l, b, by simp [Expr.occInputs, hc, hb], rfl⟩
  | _, _, _, .id _, _, _, _, ha => absurd ha List.not_mem_nil
  | _, _, _, .read _, _, _, _, ha => absurd ha List.not_mem_nil
  | ρ, _, _, .comp f g, h, hk, a', ha => by
      change a' ∈ Expr.occInputs carries' (LiftedLetters.typedImage I ρ f h.1) ++
        Expr.occInputs carries' (LiftedLetters.typedImage I ρ g h.2) at ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, b, hm, rfl⟩ := mem_occInputs_typedImage carries carries' ρ f h.1
          (fun k hk' => hk k (List.mem_append_left _ hk')) ha
        exact ⟨l, b, List.mem_append_left _ hm, rfl⟩
      · obtain ⟨l, b, hm, rfl⟩ := mem_occInputs_typedImage carries carries' ρ g h.2
          (fun k hk' => hk k (List.mem_append_right _ hk')) ha
        exact ⟨l, b, List.mem_append_right _ hm, rfl⟩
  | ρ, _, _, .tensor (v' := v') f g, h, hk, a', ha => by
      unfold LiftedLetters.typedImage at ha
      rw [occInputs_bendCast] at ha
      change a' ∈ Expr.occInputs carries' (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) ++
        Expr.occInputs carries' (LiftedLetters.typedImage I ρ g h.2) at ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, b, hm, rfl⟩ := mem_occInputs_typedImage carries carries' _ f h.1
          (fun k hk' => hk k (List.mem_append_left _ hk')) ha
        exact ⟨l, b, List.mem_append_left _ hm, rfl⟩
      · obtain ⟨l, b, hm, rfl⟩ := mem_occInputs_typedImage carries carries' ρ g h.2
          (fun k hk' => hk k (List.mem_append_right _ hk')) ha
        exact ⟨l, b, List.mem_append_right _ hm, rfl⟩

/-- **The typed image of an entry whose readers and occurrences read and take no summed letter is blind to the
summed letters** (Lemmas 13.25 and 14.37), when a typed letter is summed exactly when its letter is and the typed
coupons of the entry carry positions exactly when its coupons do. -/
theorem sumBlind_typedImage_of_letters (sm : Fin R₀.letters → Bool) (sm' : Fin R.letters → Bool)
    (hsm : ∀ l a, sm' (T.lo l a) = sm a) (carries : Fin R₀.signature.coupons → Bool)
    (carries' : Fin R.signature.coupons → Bool) (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (hk : ∀ k ∈ Expr.couponsT e, ∀ ρ' : H, carries' (I.coupon ρ' k) = carries k)
    (hr : ∀ a ∈ Expr.readLetters e, sm a = false) (ho : ∀ a ∈ Expr.occInputs carries e, sm a = false) :
    Expr.SumBlind sm' carries' (LiftedLetters.typedImage I ρ e h) := by
  refine sumBlind_of_letters carries' _ (fun a' ha' => ?_) (fun a' ha' => ?_)
  · obtain ⟨l, a, ha, rfl⟩ := mem_readLetters_typedImage I ρ e h ha'
    rw [hsm]
    exact hr a ha
  · obtain ⟨l, b, hb, rfl⟩ := mem_occInputs_typedImage I carries carries' ρ e h hk ha'
    rw [hsm]
    exact ho b hb

end Typed

section TypedWords

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (lo : Letter → Fin n) (tl : Letter → H → Letter)

end TypedWords

/-! ## The read gates -/

section Gates

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A read gate is blind to every letter** (Lemma 14.37), in the form of its typed images: a fold without readers
that is
no occurrence, followed by reader layers beside the identity of the middle word. -/
theorem sumBlind_readGate (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool)
    {Q uf ud I U₂ U₂' G₁ G₂ : List (Fin R.letters)} {F : OExpr R.signature Q G₁}
    {Rf : OExpr R.signature uf uf} {Rd : OExpr R.signature ud ud}
    (c : I ++ ud = U₂) (d : I ++ ud = U₂') (a : uf ++ U₂ = G₁) (b : uf ++ U₂' = G₂)
    (hFR : readSlots F = []) (hFocc : Expr.occHead carries F = false) (hRf : Expr.IsReads Rf)
    (hRd : Expr.IsReads Rd) :
    Expr.SumBlind sm carries (SymPlGH.Evaluation.Odd.Record.Expr.comp F
      (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
        (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd))))) := by
  have h3 : Expr.IsGateReads (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
      (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd)))) := by
    rw [isGateReads_castExpr, isGateReads_tensor_castExpr]
    exact ⟨hRf, hRd⟩
  have h2 : ¬ Expr.IsCoupon (Bend.castExpr a b (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf
      (Bend.castExpr c d (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd)))) := by
    rw [isCoupon_castExpr]
    exact id
  simp only [Expr.SumBlind, hFocc, Bool.false_eq_true, false_and, ↓reduceIte, h2, and_false, hFR, h3, and_self]

end Gates

section TypedReadGate

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R'.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R'.signature.output k)) (WordIdx T.dim (R'.signature.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The typed read gate of a word is blind to every letter** (Lemmas 13.25 and 14.37): its gates have no readers. -/
theorem sumBlind_typedReadFold (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool)
    {far dualL : Fin R'.letters → Fin R'.letters}
    {nextPort : Fin R'.letters → List (Fin R'.letters) → List (Fin R'.letters)}
    {gate : ∀ (a : Fin R'.letters) (Q : List (Fin R'.letters)),
      OExpr R'.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R'.letters)) (ρ : H)
    (h : Expr.Untwisted T.σ (readFold far dualL nextPort gate W Q)) :
    Expr.SumBlind sm carries (LiftedLetters.typedImage I ρ (readFold far dualL nextPort gate W Q) h) := by
  refine sumBlind_readGate sm carries _ _ _ _ ?_ ?_ ?_ ?_
  · rw [readSlots_typedImage, readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  · rw [typedImage_castTarget, occHead_castTarget']
    cases W <;> rfl
  · rw [typedImage_readsOn]
    exact isReads_readsOn _
  · rw [typedImage_readsOn]
    exact isReads_readsOn _

end TypedReadGate

/-! ## The typed nodes -/

section CExprs

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {lo' : Letter → Fin R.letters} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hX : X.letterOf = lo) (hX' : X'.letterOf = lo')

end CExprs

/-! ## The letters of the entries of the route -/

section TransportLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])

/-- **A transport read reads and takes only its travelling letters and its running currents** (Lemmas 14.13 and 14.37):
it reads the new current, and its letter transports take the travelling letters and the currents through the
suffixes, whatever the coupons carrying positions. -/
theorem transportRead_letters (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool) (X : Word)
    (M : ℕ) (hX : ∀ x ∈ X, sm (lo x) = false)
    (hcur : ∀ X₁ X₂, X = X₁ ++ X₂ → sm (cl (trW tr X₂ M)) = false) :
    (∀ a ∈ Expr.readLetters (transportRead lo cl tr tp tin tout X M), sm a = false) ∧
      ∀ a ∈ Expr.occInputs carries (transportRead lo cl tr tp tin tout X M), sm a = false := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp only [transportRead, boundedRead, Expr.readLetters, readLetters_transportFold, List.nil_append,
      List.append_nil, List.mem_singleton] at ha
    rw [ha]
    exact hcur [] X rfl
  · simp only [transportRead, boundedRead, Expr.occInputs, List.append_nil] at ha
    rcases occInputs_transportFold_mem lo cl tr tp tin tout carries X M a ha with ⟨x, hx, rfl⟩ | ⟨X₁, X₂, h, rfl⟩
    · exact hX x hx
    · exact hcur X₁ X₂ h

end TransportLetters

section CoreLetters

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
  {carries : Fin (C.datum f conj).signature.coupons → Bool}

/-- **The unit of a rail reads no letter and takes none at an occurrence** (Lemma 14.37) when the COPY coupons of
the rails carry positions: a genuine cup has no input. -/
theorem coreAt_cu_letters
    (hone : ∀ j (hj : IsRail (κ := κ) j), carries (C.tableCoupon f conj (H.oneIdx j hj)) = true) {s : Bool}
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.cu s) u v = some e) :
    Expr.readLetters e = [] ∧ Expr.occInputs carries e = [] := by
  simp only [coreAt] at he
  by_cases h : u = [(T.L.strand s, true), (T.L.strand s, false)] ∧ v = enlargedLegWord (T.L.strand s)
  · rw [dite_eq_left h] at he
    by_cases hj : nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
        (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s
    · rw [dite_eq_left hj] at he
      cases he
      rw [readLetters_castSource, readLetters_castTarget, occInputs_castSource, occInputs_castTarget]
      refine ⟨?_, ?_⟩
      · show [] ++ (Expr.readLetters (H.legOne f conj nodup (T.L.strand s) hj) ++ []) = []
        rw [readLetters_legOne H _ hj]
        rfl
      · show [] ++ (Expr.occInputs carries (H.legOne f conj nodup (T.L.strand s) hj) ++ []) = []
        rw [occInputs_legOne H hone _ hj]
        rfl
    · rw [dite_eq_right hj] at he
      cases he
  · rw [dite_eq_right h] at he
    cases he

/-- **The split of a rail reads no letter and takes none at an occurrence** (Lemma 14.37) when the COPY coupons of
the rails carry positions. -/
theorem coreAt_dp_letters
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      carries (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = true) {s : Bool}
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.dp s) u v = some e) :
    Expr.readLetters e = [] ∧ Expr.occInputs carries e = [] := by
  simp only [coreAt] at he
  by_cases h : u = enlargedLegWord (T.L.strand s) ∧
      v = enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s)
  · rw [dite_eq_left h] at he
    by_cases hj : nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
        (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s
    · rw [dite_eq_left hj] at he
      cases he
      rw [readLetters_castSource, readLetters_castTarget, occInputs_castSource, occInputs_castTarget]
      have hX : Expr.readLetters (H.legDup f conj nodup (T.L.strand s) hj) = [] := readLetters_legDup H _ hj
      have hY : Expr.readLetters (letterCupOf (R := C.datum f conj) C.lo
          (C.lo_dualLetter (f := f) (conj := conj)) (T.L.strand s, false)) = [] := readLetters_letterCupOf _ _ _
      have hX' : Expr.occInputs carries (H.legDup f conj nodup (T.L.strand s) hj) = [] :=
        occInputs_legDup H hdup _ hj
      have hY' : Expr.occInputs carries (letterCupOf (R := C.datum f conj) C.lo
          (C.lo_dualLetter (f := f) (conj := conj)) (T.L.strand s, false)) = [] := occInputs_letterCupOf _ _ _ _
      refine ⟨?_, ?_⟩
      · show [] ++ ((Expr.readLetters (H.legDup f conj nodup (T.L.strand s) hj) ++ ([] ++
          (Expr.readLetters (letterCupOf (R := C.datum f conj) C.lo (C.lo_dualLetter (f := f) (conj := conj))
            (T.L.strand s, false)) ++ []))) ++ []) = []
        rw [hX, hY]
        rfl
      · show [] ++ ((Expr.occInputs carries (H.legDup f conj nodup (T.L.strand s) hj) ++ ([] ++
          (Expr.occInputs carries (letterCupOf (R := C.datum f conj) C.lo
            (C.lo_dualLetter (f := f) (conj := conj)) (T.L.strand s, false)) ++ []))) ++ []) = []
        rw [hX', hY']
        rfl
    · rw [dite_eq_right hj] at he
      cases he
  · rw [dite_eq_right h] at he
    cases he

end RouteCoupons

end CoreLetters

section CastLetters

variable {n : ℕ} {S : CouponSignature n} {sm : Fin n → Bool} {carries : Fin S.coupons → Bool}

/-- An expression retyped at its source reads and takes the letters of the expression. -/
theorem letters_castSource {u u' v : List (Fin n)} (h : u = u') {e : OExpr S u v}
    (he : (∀ a ∈ Expr.readLetters e, sm a = false) ∧ ∀ a ∈ Expr.occInputs carries e, sm a = false) :
    (∀ a ∈ Expr.readLetters (castSource h e), sm a = false) ∧
      ∀ a ∈ Expr.occInputs carries (castSource h e), sm a = false := by
  subst h
  exact he

end CastLetters

section LeafLetters

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {sm : Fin (C.datum f conj).letters → Bool}

/-- **The enlarged leaves read and take only the letters of their word and their duals** (Lemma 14.37) when their
rail coupons and caps carry positions. -/
theorem dlAtOf_letters {carries : Fin (C.datum f conj).signature.coupons → Bool}
    (hrot : ∀ s z, carries (C.tableCoupon f conj (rotIdx s z)) = true)
    (hcap : ∀ b, carries (datumCap (C.datum f conj) b) = true) (s : Bool) (Z : Word)
    (hZ : ∀ y ∈ Z, sm (C.lo y) = false ∧ sm (C.lo (dualLetter y)) = false)
    (e : OExpr (C.datum f conj).signature (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo)
      (Z.map C.lo))
    (he : dlAtOf C f conj T rotIdx rotIn rotOut s Z = some e) :
    (∀ a ∈ Expr.readLetters e, sm a = false) ∧ ∀ a ∈ Expr.occInputs carries e, sm a = false := by
  unfold dlAtOf at he
  by_cases h : ∀ y ∈ Z, y.1 ∈ κ.names
  · rw [ite_eq_left h] at he
    cases he
    refine letters_castSource _ ⟨?_, ?_⟩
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

end LeafLetters

/-! ## The caps reading slots -/

section CapSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L} {lo : Letter → Fin R.letters}
  {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
  (h : ∀ a, readSlots (letterCap a) = []) {rail : Letter → Bool}

include h in
/-- **A cap reading slots is the read cap of a nonempty word that is not a rail word** (Lemma 14.37). -/
theorem railWord_of_readSlots_wordCapAt {w : Word} (hs : readSlots (wordCapAt lo letterCap rail w) ≠ []) :
    railWord rail w = false ∧ w ≠ [] := by
  cases hr : railWord rail w
  · refine ⟨rfl, fun hw => hs ?_⟩
    subst hw
    rw [wordCapAt_of_not_railWord hr, readSlots_readCap_of h]
    rfl
  · rw [wordCapAt_of_railWord hr, readSlots_wordCap_of h] at hs
    exact absurd rfl hs

end CapSlots

/-! ## The typed entries of the route -/

section TypedCarrying

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (hTC : TypedCouponsOf TD s C)

/-- A coupon of the table of the route carries positions at the typed datum exactly when its key does. -/
theorem pullCarries_table (k₀ : Fin C.coupons) :
    pullCarries TD f conj H hTC (C.tableCoupon f conj k₀) = (H.idxKey k₀).IsCarrying := by
  unfold pullCarries
  rw [routeTypedCoupon_table, typedCarries_table]

/-- The unit of COPY at a rail letter carries positions at the typed datum. -/
theorem pullCarries_one (j : Fin (2 * κ.names.length)) (hj : RouteCoupons.IsRail (κ := κ) j) :
    pullCarries TD f conj H hTC (C.tableCoupon f conj (H.oneIdx j hj)) = true := by
  rw [pullCarries_table, RouteCoupons.oneIdx, H.idxKey_idx]
  rfl

/-- The duplication of COPY at two rail letters of one strand carries positions at the typed datum. -/
theorem pullCarries_dup (j j' : Fin (2 * κ.names.length)) (hj : RouteCoupons.IsRail (κ := κ) j)
    (hj' : RouteCoupons.IsRail (κ := κ) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1) :
    pullCarries TD f conj H hTC (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = true := by
  rw [pullCarries_table, RouteCoupons.dupIdx, H.idxKey_idx]
  rfl

end TypedCarrying

section TypedCasts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool)

/-- **The typed image of a coupon retyped along its words is blind to every letter.** -/
theorem sumBlind_typedImage_castCoupon (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (h₂ : S.input k = u)
    (h₁ : S.output k = v)
    (h : Expr.Untwisted T.σ (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))) :
    Expr.SumBlind sm carries (LiftedLetters.typedImage I ρ
      (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) h) := by
  subst h₁ h₂
  show Expr.SumBlind sm carries (Bend.castExpr (I.input ρ k) (I.output ρ k)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))
  rw [castExpr_eq_cast, sumBlind_castTarget, sumBlind_castSource]
  trivial

/-- The typed image of an expression retyped at its target is blind to the summed letters when the typed images of the
expression are. -/
theorem sumBlind_typedImage_castTarget (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castTarget hv e))
    (hb : ∀ h' : Expr.Untwisted T.σ e, Expr.SumBlind sm carries (LiftedLetters.typedImage I ρ e h')) :
    Expr.SumBlind sm carries (LiftedLetters.typedImage I ρ (castTarget hv e) h) := by
  subst hv
  exact hb h

end TypedCasts

section TypedEntries

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)

include hI in
/-- **The typed image of an entry of the route reading and taking no summed letter is blind to the summed letters at
the typed datum** (Lemmas 13.25 and 14.37). -/
theorem sumBlind_typedImage_route {u v : List (Fin (C.datum f conj).letters)}
    (e : OExpr (C.datum f conj).signature u v) (h : Expr.Untwisted (routeLifted TD f conj s).σ e) (ρ : Equiv.Perm V)
    (hr : ∀ a ∈ Expr.readLetters e, RouteCoupons.routeSm κ a = false)
    (ho : ∀ a ∈ Expr.occInputs (pullCarries TD f conj H hTC) e, RouteCoupons.routeSm κ a = false) :
    Expr.SumBlind (typedSm κ V) (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h) :=
  sumBlind_typedImage_of_letters I (RouteCoupons.routeSm κ) (typedSm κ V)
    (fun l a => typedSm_routeLifted TD f conj a l) (pullCarries TD f conj H hTC) (typedCarries TD f conj H hTC) ρ e h
    (fun k _ ρ' => typedCarries_coupon TD f conj H hTC hI ρ' k) hr ho

include hI in
/-- **The typed images of the entries of the core table of the route off COPY are blind to the summed letters at the
typed datum** (Lemmas 13.25 and 14.37), at every right lift: the unit and the split read no letter and
take none, their COPY coupons carrying positions; a closure entry is a coupon; a strip is a read gate, whose gates
read no slot; a leaf reads and takes the letters of its word and their duals, old letters when the leaf is kept; a
transport reads and takes its travelling letters, which are old, and its running currents, which are off the rails;
the charts and the plain strips when their typed images are. -/
theorem sumBlind_typedRouteEntry {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
    {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
    {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
    {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}
    {chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {rail : Letter → Bool} {transportLabel : ℕ}
    {stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {coreOf : ℕ → Option CoreKind}
    (hrotK : ∀ sh z, (H.idxKey (rotIdx sh z)).IsCarrying = true)
    (hsmOld : ∀ x : Letter, x.1 ∈ T.oldLetters → RouteCoupons.routeSm κ (C.lo x) = false)
    (hsmRail : ∀ N : ℕ, rail (N, false) = false → RouteCoupons.routeSm κ (C.lo (N, false)) = false)
    (chartBlind : ∀ l u v e, chartAt l u v = some e → ∀ ρ h,
      Expr.SumBlind (typedSm κ V) (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (stripBlind : ∀ sh u v e, stripAt sh u v = some e → ∀ ρ h,
      Expr.SumBlind (typedSm κ V) (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    {l : ℕ} (hcopy : l ≠ T.L.copy) {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e)
    (hZ : ∀ sh, coreOf l = some (.dl sh) → ∀ y ∈ v, y.1 ∈ T.oldLetters)
    (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ e) :
    Expr.SumBlind (typedSm κ V) (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h) := by
  cases hk : coreOf l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk] at he
      cases k with
      | cu sh =>
          obtain ⟨hr, ho⟩ := H.coreAt_cu_letters (carries := pullCarries TD f conj H hTC)
            (pullCarries_one TD f conj H hTC) he
          exact sumBlind_typedImage_route H hI e h ρ (by simp [hr]) (by simp [ho])
      | dp sh =>
          obtain ⟨hr, ho⟩ := H.coreAt_dp_letters (carries := pullCarries TD f conj H hTC)
            (pullCarries_dup TD f conj H hTC) he
          exact sumBlind_typedImage_route H hI e h ρ (by simp [hr]) (by simp [ho])
      | cl sh ch =>
          change H.clAtOf f conj lab sh ch u v = some e at he
          unfold RouteCoupons.clAtOf at he
          split_ifs at he with hc
          cases he
          exact sumBlind_typedImage_castCoupon I _ _ ρ _ _ _ h
      | sl sh =>
          obtain ⟨-, hv, rfl⟩ := coreAt_sl_readFold H rotIn rotOut he
          have hR : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (e' : OExpr (C.datum f conj).signature u' v'),
              ForcedBy (fun _ => True) e' → readSlots e' = [] := by
            intro u' v' e' he'
            induction e' with
            | coupon _ => rfl
            | id _ => rfl
            | read _ => exact he'.elim
            | comp a b iha ihb => simp [readSlots, iha he'.1, ihb he'.2]
            | tensor a b iha ihb => simp [readSlots, iha he'.1, ihb he'.2]
          refine sumBlind_typedImage_castTarget I _ _ ρ hv _ h fun h' => ?_
          exact sumBlind_typedReadFold I _ _ (fun a Q => hR _ (forcedBy_stripGate (good := fun _ => True)
            (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) a Q)) _ _ ρ h'
      | dl sh =>
          simp only [RouteCoupons.coreAt] at he
          by_cases hu : u = [(T.L.strand sh, true)] ++ (v ++ [(T.L.strand sh, false)])
          · rw [dite_eq_left hu] at he
            obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
            have hZ' : ∀ y ∈ v, RouteCoupons.routeSm κ (C.lo y) = false ∧
                RouteCoupons.routeSm κ (C.lo (dualLetter y)) = false :=
              fun y hy => ⟨hsmOld y (hZ sh hk y hy), hsmOld (dualLetter y) (hZ sh hk y hy)⟩
            have hL := letters_castSource (congrArg (List.map C.lo) hu).symm
              (dlAtOf_letters (fun sh z => by rw [pullCarries_table]; exact hrotK sh z)
                (fun b => pullCarries_cap TD f conj H hTC b) sh v hZ' e' he')
            exact sumBlind_typedImage_route H hI _ h ρ hL.1 hL.2
          · rw [dite_eq_right hu] at he
            cases he
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk] at he
      by_cases hch : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hch] at he
        exact chartBlind l u v e he ρ h
      · rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hch] at he
        by_cases ht : l = transportLabel
        · subst ht
          obtain ⟨Y, N, rfl, rfl, hg, hE⟩ := H.routeTable_transportGuard f conj nodup rail l stripAt he
          have key : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (hu : u' = Y.map C.lo ++ [C.lo (N, false)])
              (hv : v' = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo)
              (e' : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u' v')
              (h' : Expr.Untwisted (routeLifted TD f conj s).σ e'), HEq e' (H.trRead f conj Y N) →
              Expr.SumBlind (typedSm κ V) (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e' h') := by
            intro u' v' hu hv e' h' hh
            subst hu hv
            cases hh
            obtain ⟨hr, ho⟩ := transportRead_letters C.lo (fun M => C.lo (M, false)) (routeTr κ) (H.tp f conj)
              (H.tp_input f conj) (H.tp_output f conj) (RouteCoupons.routeSm κ) (pullCarries TD f conj H hTC) Y N
              (fun x hx => hsmOld x (hg.1 x hx))
              (fun Y₁ Y₂ hY => hsmRail _ (RouteKeyData.rail_eq_false_of_transportRail (hg.2 Y₁ Y₂ hY)))
            exact sumBlind_typedImage_route H hI _ h' ρ hr ho
          exact key (by exact List.map_append) rfl e h hE
        · simp only [RouteCoupons.routeTable, ht, hcopy, ↓reduceIte] at he
          split_ifs at he
          · exact stripBlind false u v e he ρ h
          · exact stripBlind true u v e he ρ h

end TypedEntries

/-! ## The typed table and the typed network -/

section Sigma

variable {L : ExactFieldPresentation} {R : RecordDatum L} {sm : Fin R.letters → Bool}
  {carries : Fin R.signature.coupons → Bool}

end Sigma

section TypedCaps

end TypedCaps

section Island

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e') (railT : Letter → Bool)

end RouteIslandC

end Island

section IslandRoute

end IslandRoute

end SymPlGH.Record.Direct
