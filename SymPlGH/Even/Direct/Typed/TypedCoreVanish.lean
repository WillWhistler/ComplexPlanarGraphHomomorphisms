module

public import SymPlGH.Even.Direct.Typed.TypedCoreSummed
public import SymPlGH.Even.Direct.Route.RouteTurnDiag
public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.StateTransportFold
public import SymPlGH.Even.Direct.RecordSelectLayers
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Evaluation.Odd.Record.SummedOutputs

/-!
# The typed core entries of the route vanish off their strands

Lemmas 13.25, 14.23, 14.34 and 14.37 (the
typed images of the entries at a right lift).

The island evaluation of the route at the typed datum asks of every entry of its typed table that it vanish off its
strands at every node (`Expr.VanishNodes`, the clause `hselAll` with no strip labels). The typed table reads the typed
images of the kept entries of the core table at the right lifts (`RouteIslandC.tdX_vanishNodes`), and those vanish:

* an entry without readers whose coupons carry positions or are read at their output vanishes at every node
  (`vanishNodes_of_selNodes_readSlots`): so do the unit and the split of the enlarged COPY at the carrying coupons
  pulled back from the typed datum (`coreAt_cu_slots`, `coreAt_dp_slots`), and the entries COPY, which have no read
  blocks (`copyAt_blocks`, `noReadBlocks_typedImage`);
* a closure entry is a coupon;
* a leaf on old letters vanishes passage by passage (`vanishNodes_typedLeaf`): its typed read cups are occurrences read
  at their output and its typed read caps vanish off their diagonal (`vanishNodes_typedCapLR`, `vanishNodes_readCapOf`);
* a transport of a current of the class is a bounded read after occurrences (`vanishNodes_typedTrRead`);
* the strips of the island cores, the charts and the plain strips vanish when their typed images do.

So the typed table of the route vanishes off the strands at every entry (`vanishNodes_tdX_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## Rewritten expressions -/

section Casts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (carries : Fin R.signature.coupons → Bool)

/-- Casting the bend keeps the vanishing of the nodes. -/
theorem vanishNodes_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (e : OExpr R.signature u v) :
    Expr.VanishNodes laws carries (Bend.castExpr hu hv e) ↔ Expr.VanishNodes laws carries e := by
  subst hu hv
  exact Iff.rfl

/-- An expression equal with its words to one vanishing off its strands vanishes off its strands. -/
theorem vanishNodes_of_sigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (h : (⟨u, v, e⟩ : Σ a b, OExpr R.signature a b) = ⟨u', v', e'⟩)
    (hb : Expr.VanishNodes laws carries e) : Expr.VanishNodes laws carries e' := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact hb

/-- Two expressions equal across equalities of their words vanish off their strands together. -/
theorem vanishNodes_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (h : HEq e e')
    (hb : Expr.VanishNodes laws carries e) : Expr.VanishNodes laws carries e' := by
  subst hu hv
  obtain rfl := eq_of_heq h
  exact hb

end Casts

/-! ## Entries without readers -/

section NoSlots

variable {n : ℕ} {S : CouponSignature n}

/-- A reader layer without slots has no input letter. -/
theorem eq_nil_of_isReads_of_readSlots : ∀ {u v : List (Fin n)} (f : OExpr S u v), Expr.IsReads f →
    readSlots f = [] → u = []
  | _, _, .coupon _, h, _ => h.elim
  | _, _, .id _, h, _ => h
  | _, _, .read _, _, h => absurd h (by simp [readSlots])
  | _, _, .comp _ _, h, _ => h.elim
  | _, _, .tensor f g, h, hs => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at hs
      rw [eq_nil_of_isReads_of_readSlots f h.1 hs.1, eq_nil_of_isReads_of_readSlots g h.2 hs.2]
      rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (carries : Fin R.signature.coupons → Bool)

/-- **An entry without readers whose coupons carry positions or are read at their output vanishes off its strands**:
its read blocks have no slot, so their diagonals hold at every labelling. -/
theorem vanishNodes_of_selNodes_readSlots : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    readSlots e = [] → Expr.SelNodes carries e → Expr.VanishNodes laws carries e
  | _, _, .coupon _, _, _ => trivial
  | _, _, .id _, _, _ => trivial
  | _, _, .read _, _, _ => trivial
  | _, _, .comp (u := u) f g, hr, hs => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at hr
      by_cases hocc : Expr.occHead carries f = true ∧ Expr.IsReads g
      · simp only [Expr.VanishNodes, hocc, and_self, ↓reduceIte]
      by_cases hcap : Expr.IsReads f ∧ Expr.IsCoupon g
      · simp only [Expr.VanishNodes, hocc, hcap, and_self, ↓reduceIte]
        intro ℓ σ _ _ hn
        have hu : u = [] := eq_nil_of_isReads_of_readSlots f hcap.1 hr.1
        subst hu
        exact absurd ⟨fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp)⟩ hn
      by_cases hgate : readSlots f = [] ∧ Expr.IsGateReads g
      · simp only [Expr.VanishNodes, hocc, hcap, hgate, and_self, ↓reduceIte]
        intro ℓ σ _ _ hn
        refine absurd (fun k hk => ?_) hn
        rw [length_readVals, hr.2] at hk
        exact absurd hk (by simp)
      by_cases hbd : Expr.BoundedAfter carries f g
      · simp only [Expr.VanishNodes, hocc, hcap, hgate, hbd, ↓reduceIte]
      simp only [Expr.VanishNodes, hocc, hcap, hgate, hbd, ↓reduceIte]
      rcases hs with h | ⟨hsf, hsg⟩
      · exact absurd h hocc
      · exact ⟨hsf, vanishNodes_of_selNodes_readSlots f hr.1 hsf, vanishNodes_of_selNodes_readSlots g hr.2 hsg⟩
  | _, _, .tensor f g, hr, hs => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at hr
      exact ⟨vanishNodes_of_selNodes_readSlots f hr.1 hs.1, vanishNodes_of_selNodes_readSlots g hr.2 hs.2⟩

end NoSlots

/-! ## The read caps -/

section ReadCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The values of the slots of a reader layer are its positions. -/
theorem getD_readVals_readsOn : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (k : ℕ),
    (readVals (readsOn ls) ℓ).getD k 0 = readsPos ls ℓ k
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | a :: ls, ℓ, k + 1 => by
      change ([ℓ.2.1.2.val] ++ readVals (readsOn ls) ℓ.2.2).getD (k + 1) 0 = readsPos ls ℓ.2.2 k
      rw [List.singleton_append, List.getD_cons_succ]
      exact getD_readVals_readsOn ls ℓ.2.2 k

variable (laws : R.Laws) (carries : Fin R.signature.coupons → Bool) (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (genuine : CapsGenuine R)
  (capDiagR : ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
    ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cap b p q)) *
      R.selAt laws [R.dual b, b] (fun k => if k = 0 then i else j) = 0)

include genuine capDiagR in
/-- **The read cap of a letter vanishes off its diagonal** (Lemma 14.23 and Section 13): off the positions of its input
its
readers vanish on the selection, and off the diagonal the genuine cap does. -/
theorem vanishNodes_readCapOf (a : Letter) :
    Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (readsOn [lo (dualLetter a), lo a]) (letterCapOf lo hdual a)) := by
  have h₁ : ¬ (Expr.occHead carries (readsOn (S := R.signature) [lo (dualLetter a), lo a]) = true ∧
      Expr.IsReads (letterCapOf lo hdual a)) := fun h => by
    have h0 : Expr.occHead carries (readsOn (S := R.signature) [lo (dualLetter a), lo a]) = false := rfl
    rw [h0] at h
    exact absurd h.1 (by simp)
  have h₂ : Expr.IsReads (readsOn (S := R.signature) [lo (dualLetter a), lo a]) ∧
      Expr.IsCoupon (letterCapOf lo hdual a) := by
    refine ⟨isReads_readsOn _, ?_⟩
    unfold letterCapOf
    rw [isCoupon_castTarget, isCoupon_castSource]
    trivial
  simp only [Expr.VanishNodes, h₁, h₂, and_self, ↓reduceIte]
  intro ℓ σ _ hc hn
  rw [R.unitOf_comp laws _ _ ℓ hc, unitOf_readsOn laws _ ℓ.2.1 hc.1, Matrix.mul_assoc, R.selAt_mul laws]
  by_cases hA : R.Agree [lo (dualLetter a), lo a] (readsPos _ ℓ.2.1) (R.posOf σ)
  · simp only [hA, ↓reduceIte]
    have hD : readsPos [lo (dualLetter a), lo a] ℓ.2.1 0 ≠ readsPos [lo (dualLetter a), lo a] ℓ.2.1 1 := by
      intro h0
      refine hn ⟨fun k hk => ?_, fun k hk => ?_⟩
      · dsimp only
        rw [getD_readVals_readsOn]
        exact (hA k hk).symm
      · have hk0 : k = 0 := by simpa using hk
        subst hk0
        dsimp only
        rw [getD_readVals_readsOn, getD_readVals_readsOn]
        simpa using h0
    rw [unitOf_forced _ ℓ.2.2 (forced_letterCapOf (laws := laws) lo hdual a) hc.2.1]
    exact cap_letter_core genuine capDiagR (lo a) (lo (dualLetter a)) (hdual a) _
      (mapRep_letterCapOf lo hdual genuine a) _ hD
  · simp only [hA, ↓reduceIte, Matrix.mul_zero]

end ReadCaps

/-! ## The transport reads -/

section Transport

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (carries : Fin R.signature.coupons → Bool) (hnc : ∀ x M, carries (tp x M) = false)

include hnc in
/-- **The letter transports of a fold take every letter and the entering current** when they carry no position. -/
theorem occInputs_transportFoldS_cover : ∀ (X : Word) (M : ℕ), X ≠ [] →
    ∀ a ∈ foldWord lo tr X M ++ [cl M], a ∈ Expr.occInputs carries (transportFoldS lo cl tr tp tin tout X M)
  | [], _, h => absurd rfl h
  | x :: X, M, _ => by
      intro a ha
      have hleaf : Expr.occInputs carries (transportLeafS lo cl tr tp tin tout x (trW tr X M)) =
          [lo (trW tr X M) x, cl (trW tr X M)] := by
        rw [transportLeafS_eq, occInputs_castTarget, occInputs_castSource]
        simp [Expr.occInputs, hnc, tin]
      change a ∈ ([] ++ Expr.occInputs carries (transportFoldS lo cl tr tp tin tout X M)) ++
        (Expr.occInputs carries (transportLeafS lo cl tr tp tin tout x (trW tr X M)) ++ [])
      rw [hleaf]
      simp only [foldWord_cons, List.cons_append, List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp
      · by_cases hX : X = []
        · subst hX
          simp only [foldWord_nil, List.nil_append, List.mem_singleton] at ha
          subst ha
          simp [trW]
        · exact List.mem_append_left _ (List.mem_append_right _
            (occInputs_transportFoldS_cover X M hX a ha))

include hnc in
/-- **A transport read vanishes off its strands** (Lemma 14.37) when its letter transports carry no position: it is a
bounded read after occurrences taking every input letter, or, through the empty word, a bounded read. -/
theorem vanishNodes_transportReadS (laws : R.Laws) (X : Word) (M : ℕ) :
    Expr.VanishNodes laws carries (transportReadS lo cl tr tp tin tout X M) := by
  cases X with
  | nil =>
      have hb : Expr.VanishNodes laws carries (boundedRead (S := R.signature) (cl (trW tr [] M))) := by
        simp [boundedRead, Expr.VanishNodes, Expr.occHead, Expr.IsReads, Expr.IsGateReads, Expr.BoundedAfter,
          Expr.IsBoundedLayer, Expr.SelNodes]
      simp [transportReadS, transportFoldS, Expr.VanishNodes, Expr.occHead, Expr.IsReads, Expr.IsGateReads,
        Expr.BoundedAfter, Expr.IsBoundedLayer, Expr.occInputs, Expr.SelNodes, hb]
  | cons x X =>
      have hbd : Expr.BoundedAfter carries (transportFoldS lo cl tr tp tin tout (x :: X) M)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (boundedRead (S := R.signature) (cl (trW tr (x :: X) M)))
            (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr (x :: X) M))) :=
        ⟨⟨trivial, trivial⟩, occInputs_transportFoldS_cover lo cl tr tp tin tout carries hnc (x :: X) M
          (List.cons_ne_nil x X)⟩
      have h₁ : ¬ (Expr.occHead carries (transportFoldS lo cl tr tp tin tout (x :: X) M) = true ∧
          Expr.IsReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (boundedRead (S := R.signature) (cl (trW tr (x :: X) M)))
            (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr (x :: X) M)))) := fun h => by
        simp [transportFoldS, Expr.occHead] at h
      have h₂ : ¬ (Expr.IsReads (transportFoldS lo cl tr tp tin tout (x :: X) M) ∧
          Expr.IsCoupon (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (boundedRead (S := R.signature) (cl (trW tr (x :: X) M)))
            (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr (x :: X) M)))) := fun h => h.2
      have h₃ : ¬ (readSlots (transportFoldS lo cl tr tp tin tout (x :: X) M) = [] ∧
          Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (boundedRead (S := R.signature) (cl (trW tr (x :: X) M)))
            (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr (x :: X) M)))) := fun h => h.2
      unfold transportReadS
      simp only [Expr.VanishNodes, h₁, h₂, h₃, ↓reduceIte]
      split_ifs
      trivial

end Transport

/-! ## The shapes of the leaves -/

section Shapes

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (carries : Fin R.signature.coupons → Bool)

/-- An occurrence read at its output by a reader layer asks nothing. -/
theorem vanishNodes_comp_occ {u v w : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    (hf : Expr.occHead carries f = true) (hg : Expr.IsReads g) :
    Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) := by
  have h : Expr.occHead carries f = true ∧ Expr.IsReads g := ⟨hf, hg⟩
  simp only [Expr.VanishNodes, h, and_self, ↓reduceIte]

/-- **A composite whose first arm keeps the selected parts vanishes off its strands with its arms** when it is no
occurrence read at its output, no read coupon, no read gate and no bounded read. -/
theorem vanishNodes_comp_of {u v w : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    (h₁ : Expr.occHead carries f = false ∨ ¬ Expr.IsReads g) (h₂ : ¬ Expr.IsCoupon g)
    (h₃ : readSlots f ≠ [] ∨ ¬ Expr.IsGateReads g) (h₄ : ¬ Expr.IsBoundedLayer g)
    (hs : Expr.SelNodes carries f) (hf : Expr.VanishNodes laws carries f) (hg : Expr.VanishNodes laws carries g) :
    Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) := by
  have c₁ : ¬ (Expr.occHead carries f = true ∧ Expr.IsReads g) := by
    rintro ⟨a, b⟩
    rcases h₁ with h | h
    · rw [h] at a
      exact Bool.false_ne_true a
    · exact h b
  have c₂ : ¬ (Expr.IsReads f ∧ Expr.IsCoupon g) := fun h => h₂ h.2
  have c₃ : ¬ (readSlots f = [] ∧ Expr.IsGateReads g) := by
    rintro ⟨a, b⟩
    rcases h₃ with h | h
    · exact h a
    · exact h b
  have c₄ : ¬ Expr.BoundedAfter carries f g := fun h => h₄ h.1
  simp only [Expr.VanishNodes, c₁, c₂, c₃, c₄, ↓reduceIte]
  exact ⟨hs, hf, hg⟩

/-- **The passage of a rail through a letter bent along its read cup and read cap vanishes off its strands**
(Lemma 14.37) when its read cup, the passage and its read cap do, the read cup and the passage beside identities
keeping
the selected parts at every node. -/
theorem vanishNodes_passShape {vC W₁ W₂ W₃ W₄ uR vR uK X₁ Y₁ Y₂ Y₃ Z₃ Z₃' : List (Fin R.letters)}
    {Cr : OExpr R.signature [] vC} {Rt : OExpr R.signature uR vR} {Kr : OExpr R.signature uK []}
    (a₁ : [] ++ W₁ = X₁) (b₁ : vC ++ W₁ = Y₁) (a₃ : uR ++ W₃ = Z₃) (b₃ : vR ++ W₃ = Z₃')
    (a₂ : W₂ ++ Z₃ = Y₁) (b₂ : W₂ ++ Z₃' = Y₂) (a₄ : W₄ ++ uK = Y₂) (b₄ : W₄ ++ [] = Y₃)
    (hKG : ¬ Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W₄) Kr))
    (hsC : Expr.SelNodes carries (Bend.castExpr a₁ b₁
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁))))
    (hsR : Expr.SelNodes carries (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
        (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))))))
    (hC : Expr.VanishNodes laws carries Cr) (hR : Expr.VanishNodes laws carries Rt)
    (hK : Expr.VanishNodes laws carries Kr) :
    Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
          (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
            (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
        (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
          Kr)))) := by
  refine vanishNodes_comp_of laws carries (Or.inl (occHead_castTensor _ _ _ _ _)) (fun h => h) (Or.inr fun h => h)
    (fun h => h) hsC ((vanishNodes_castExpr laws carries _ _ _).mpr ⟨hC, trivial⟩) ?_
  refine vanishNodes_comp_of laws carries (Or.inl (occHead_castTensor _ _ _ _ _)) (not_isCoupon_castTensor _ _ _ _)
    (Or.inr fun h => hKG ((isGateReads_castExpr _ _ _).mp h)) (not_isBoundedLayer_castTensor_id _ _ _) hsR ?_ ?_
  · exact (vanishNodes_castExpr laws carries _ _ _).mpr
      ⟨trivial, (vanishNodes_castExpr laws carries _ _ _).mpr ⟨hR, trivial⟩⟩
  · exact (vanishNodes_castExpr laws carries _ _ _).mpr ⟨trivial, hK⟩

/-- **A step of a leaf vanishes off its strands** (Lemma 14.37) when the passage of its first letter and the rest of
the
leaf do, the passage reading slots and keeping the selected parts at every node. -/
theorem vanishNodes_leafStep {uP vP W B uL vL U M V : List (Fin R.letters)} {P : OExpr R.signature uP vP}
    {Lf : OExpr R.signature uL vL} (hu₁ : uP ++ W = U) (hv₁ : vP ++ W = M) (hu₂ : B ++ uL = M) (hv₂ : B ++ vL = V)
    (hPR : readSlots P ≠ [])
    (hsP : Expr.SelNodes carries (Bend.castExpr hu₁ hv₁
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W))))
    (hP : Expr.VanishNodes laws carries P) (hL : Expr.VanishNodes laws carries Lf) :
    Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
      (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
        Lf))) := by
  have hPR' : readSlots (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P
      (SymPlGH.Evaluation.Odd.Record.Expr.id W))) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_readSlots_castTensor] at this
    have h' : readSlots P = [] ∧ readSlots (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W) = [] := by
      simpa using this
    exact hPR h'.1
  exact vanishNodes_comp_of laws carries (Or.inl (occHead_castTensor _ _ _ _ _)) (not_isCoupon_castTensor _ _ _ _)
    (Or.inl hPR') (not_isBoundedLayer_castTensor_id _ _ _) hsP
    ((vanishNodes_castExpr laws carries _ _ _).mpr ⟨hP, trivial⟩)
    ((vanishNodes_castExpr laws carries _ _ _).mpr ⟨trivial, hL⟩)

end Shapes

/-! ## Read blocks of the typed images -/

section TypedBlocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)

/-- **The typed image of an entry is a reader layer exactly when the entry is.** -/
theorem isReads_typedImage_iff : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    Expr.IsReads (LiftedLetters.typedImage I ρ e h) ↔ Expr.IsReads e
  | ρ, _, _, .coupon k, _ => by
      show Expr.IsReads (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) ↔ _
      rw [isReads_castExpr]
      exact Iff.rfl
  | ρ, _, _, .id w, _ => by
      show T.word w (leftLift T.σ w ρ) = [] ↔ w = []
      rw [← List.length_eq_zero_iff, LiftedLetters.length_word, List.length_eq_zero_iff]
  | _, _, _, .read _, _ => Iff.rfl
  | _, _, _, .comp _ _, _ => Iff.rfl
  | ρ, _, _, .tensor (v' := v') f g, h => by
      unfold LiftedLetters.typedImage
      rw [isReads_castExpr]
      show Expr.IsReads (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) ∧
        Expr.IsReads (LiftedLetters.typedImage I ρ g h.2) ↔ Expr.IsReads f ∧ Expr.IsReads g
      rw [isReads_typedImage_iff _ f h.1, isReads_typedImage_iff ρ g h.2]

/-- **The typed image of an entry is a coupon exactly when the entry is.** -/
theorem isCoupon_typedImage (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e) :
    Expr.IsCoupon (LiftedLetters.typedImage I ρ e h) ↔ Expr.IsCoupon e := by
  cases e with
  | coupon k =>
      show Expr.IsCoupon (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) ↔ _
      rw [isCoupon_castExpr]
      exact Iff.rfl
  | id _ => exact Iff.rfl
  | read _ => exact Iff.rfl
  | comp _ _ => exact Iff.rfl
  | tensor f g =>
      unfold LiftedLetters.typedImage
      rw [isCoupon_castExpr]
      exact Iff.rfl

omit [Group H] in
/-- A reader layer of a read gate whose middle arm is rewritten along equalities of its words. -/
theorem isGateReads_tensor_tensor_castExpr {n' : ℕ} {S' : CouponSignature n'} {u₁ v₁ u v u' v' u₃ v₃ : List (Fin n')}
    (g₁ : OExpr S' u₁ v₁) (hu : u = u') (hv : v = v') (e : OExpr S' u v) (g₃ : OExpr S' u₃ v₃) :
    Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor g₁
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (Bend.castExpr hu hv e) g₃)) ↔
      Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor g₁
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor e g₃)) := by
  subst hu hv
  exact Iff.rfl

/-- **A typed image is the reader layer of a read gate only if its entry is.** -/
theorem isGateReads_of_typedImage (ρ : H) {u v : List (Fin n)} (g : OExpr S u v) (h : Expr.Untwisted T.σ g)
    (hg : Expr.IsGateReads (LiftedLetters.typedImage I ρ g h)) : Expr.IsGateReads g := by
  cases g with
  | coupon k =>
      have h' := (isGateReads_castExpr (I.input ρ k) (I.output ρ k) _).mp hg
      exact (h' : False).elim
  | id _ => exact hg
  | read _ => exact hg
  | comp _ _ => exact hg
  | tensor g₁ g₂ =>
      change Expr.IsGateReads (Bend.castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (LiftedLetters.typedImage I (leftLift T.σ _ ρ) g₁ h.1) (LiftedLetters.typedImage I ρ g₂ h.2))) at hg
      rw [isGateReads_castExpr] at hg
      cases g₂ with
      | coupon k =>
          have h' := (isGateReads_tensor_castExpr _ (I.input ρ k) (I.output ρ k) _).mp hg
          exact (h' : False).elim
      | id _ => exact hg
      | read _ => exact hg
      | comp _ _ => exact hg
      | tensor g₂₁ g₂₂ =>
          change Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (LiftedLetters.typedImage I (leftLift T.σ _ ρ) g₁ h.1) (Bend.castExpr _ _
              (SymPlGH.Evaluation.Odd.Record.Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ _ ρ) g₂₁ h.2.1)
                (LiftedLetters.typedImage I ρ g₂₂ h.2.2)))) at hg
          rw [isGateReads_tensor_castExpr] at hg
          cases g₂₁ with
          | coupon k =>
              have h' := (isGateReads_tensor_tensor_castExpr _ (I.input _ k) (I.output _ k) _ _).mp hg
              exact (h' : False).elim
          | id w =>
              obtain ⟨h₁, h₃⟩ := hg
              exact ⟨(isReads_typedImage_iff I _ _ _).mp h₁, (isReads_typedImage_iff I _ _ _).mp h₃⟩
          | read _ => exact hg
          | comp _ _ => exact hg
          | tensor _ _ =>
              have h' := (isGateReads_tensor_tensor_castExpr _ _ _ _ _).mp hg
              exact (h' : False).elim

/-- Casting the bend keeps the absence of read blocks. -/
theorem noReadBlocks_castExpr {n' : ℕ} {S' : CouponSignature n'} {u v u' v' : List (Fin n')} (hu : u = u')
    (hv : v = v') (e : OExpr S' u v) :
    Expr.NoReadBlocks (Bend.castExpr hu hv e) ↔ Expr.NoReadBlocks e := by
  subst hu hv
  exact Iff.rfl

/-- **The typed image of an entry without read blocks has none.** -/
theorem noReadBlocks_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    Expr.NoReadBlocks e → Expr.NoReadBlocks (LiftedLetters.typedImage I ρ e h)
  | ρ, _, _, .coupon k, _, _ => by
      show Expr.NoReadBlocks (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))
      rw [noReadBlocks_castExpr]
      trivial
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, _ => trivial
  | ρ, _, _, .comp f g, h, hb => by
      refine ⟨fun hc => hb.1 ⟨(isReads_typedImage_iff I ρ f h.1).mp hc.1, (isCoupon_typedImage I ρ g h.2).mp hc.2⟩,
        fun hc => hb.2.1 ⟨(readSlots_typedImage I ρ f h.1).symm.trans hc.1,
          isGateReads_of_typedImage I ρ g h.2 hc.2⟩,
        noReadBlocks_typedImage ρ f h.1 hb.2.2.1, noReadBlocks_typedImage ρ g h.2 hb.2.2.2⟩
  | ρ, _, _, .tensor (v' := v') f g, h, hb => by
      unfold LiftedLetters.typedImage
      rw [noReadBlocks_castExpr]
      exact ⟨noReadBlocks_typedImage _ f h.1 hb.1, noReadBlocks_typedImage ρ g h.2 hb.2⟩

end TypedBlocks

/-! ## COPY -/

section CopyBlocks

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Casting the source keeps the absence of read blocks. -/
theorem noReadBlocks_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v) :
    Expr.NoReadBlocks (castSource h e) ↔ Expr.NoReadBlocks e := by
  subst h
  exact Iff.rfl

/-- Casting the target keeps the absence of read blocks. -/
theorem noReadBlocks_castTarget {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v) :
    Expr.NoReadBlocks (castTarget h e) ↔ Expr.NoReadBlocks e := by
  subst h
  exact Iff.rfl

/-- A reader layer has no read block. -/
theorem noReadBlocks_readsOn : ∀ ls : List (Fin R.letters), Expr.NoReadBlocks (readsOn (S := R.signature) ls)
  | [] => trivial
  | _ :: ls => ⟨trivial, noReadBlocks_readsOn ls⟩

/-- A reader layer is no coupon. -/
theorem not_isCoupon_readsOn : ∀ ls : List (Fin R.letters), ¬ Expr.IsCoupon (readsOn (S := R.signature) ls)
  | [] => fun h => h
  | _ :: _ => fun h => h

/-- **A coupon read at its output has no read block.** -/
theorem noReadBlocks_couponRead (c : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (hin : R.signature.input c = u) (hout : R.signature.output c = v) :
    Expr.NoReadBlocks (couponRead c hin hout) :=
  ⟨fun h => not_isCoupon_readsOn v h.2, fun h => not_isGateReads_readsOn v h.2,
    (noReadBlocks_castTarget hout _).mpr ((noReadBlocks_castSource hin _).mpr trivial), noReadBlocks_readsOn v⟩

variable (P : Fin R.letters → Prop) (oneE : ∀ a : Fin R.letters, P a → OExpr R.signature [] [a])
  (dupE : ∀ a b : Fin R.letters, P a → P b → OExpr R.signature [a] [a, b])

/-- **COPY on letters satisfying `P` has no read block when its leaves have none.** -/
theorem noReadBlocks_copyFoldOn (hone : ∀ a ha, Expr.NoReadBlocks (oneE a ha))
    (hdup : ∀ a b ha hb, Expr.NoReadBlocks (dupE a b ha hb)) :
    ∀ (W : List (Fin R.letters)) (hW : ∀ a ∈ W, P a), Expr.NoReadBlocks (copyFoldOn P oneE dupE W hW)
  | [], _ => trivial
  | a :: W, hW => by
      have ha : P a := hW a List.mem_cons_self
      have aux : ∀ (W : List (Fin R.letters)) (hW : ∀ b ∈ W, P b),
          Expr.NoReadBlocks (copyFoldAuxOn P oneE dupE a ha W hW) := by
        intro W
        induction W with
        | nil => exact fun _ => hone a ha
        | cons b W ih => exact fun hW => ⟨fun h => h.2, fun h => h.2, ih _, hdup a b ha _, trivial⟩
      exact aux W _

end CopyBlocks

/-! ## The unit and the split of COPY -/

section CoreSlots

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

/-- **The unit of a rail reads no slot and keeps the selected parts at every node** when the COPY coupons of the rails
carry positions. -/
theorem coreAt_cu_slots
    (hone : ∀ j (hj : IsRail (κ := κ) j), carries (C.tableCoupon f conj (H.oneIdx j hj)) = true) {s : Bool}
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.cu s) u v = some e) :
    readSlots e = [] ∧ Expr.SelNodes carries e := by
  simp only [coreAt] at he
  by_cases h : u = [(T.L.strand s, true), (T.L.strand s, false)] ∧ v = enlargedLegWord (T.L.strand s)
  · rw [dite_eq_left h] at he
    by_cases hj : nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
        (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s
    · rw [dite_eq_left hj] at he
      cases he
      rw [readSlots_castSource, readSlots_castTarget, selNodes_castSource, selNodes_castTarget']
      refine ⟨?_, trivial, (selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr (hone _ hj.1)), trivial⟩
      simp only [cuEntry, legOne, readSlots, List.map_nil, List.nil_append, List.append_nil, List.map_eq_nil_iff]
      exact (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)
    · rw [dite_eq_right hj] at he
      cases he
  · rw [dite_eq_right h] at he
    cases he

/-- **The split of a rail reads no slot and keeps the selected parts at every node** when the COPY coupons of the rails
and the genuine cups of the strand carry positions. -/
theorem coreAt_dp_slots
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      carries (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = true)
    (hcup : ∀ sh, carries (datumCup (C.datum f conj) (C.lo (T.L.strand sh, false))) = true) {s : Bool}
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.dp s) u v = some e) :
    readSlots e = [] ∧ Expr.SelNodes carries e := by
  simp only [coreAt] at he
  by_cases h : u = enlargedLegWord (T.L.strand s) ∧
      v = enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s)
  · rw [dite_eq_left h] at he
    by_cases hj : nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
        (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s
    · rw [dite_eq_left hj] at he
      cases he
      rw [readSlots_castSource, readSlots_castTarget, selNodes_castSource, selNodes_castTarget']
      refine ⟨?_, trivial, ⟨Or.inr ⟨(selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr
        (hdup _ _ hj.1 hj.1 rfl)), trivial, (selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr
        (hcup s)), trivial⟩, trivial⟩⟩
      simp only [dpEntry, legDup, letterCupOf, readSlots, List.map_nil, List.nil_append, List.append_nil,
        List.map_eq_nil_iff, List.append_eq_nil_iff]
      exact ⟨(readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl),
        (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)⟩
    · rw [dite_eq_right hj] at he
      cases he
  · rw [dite_eq_right h] at he
    cases he

/-- **COPY of a rail word keeps the selected parts at every node and has no read block** (Lemma 14.34) when the
COPY coupons of the rails carry positions. -/
theorem copyAt_blocks
    (hone : ∀ j (hj : IsRail (κ := κ) j), carries (C.tableCoupon f conj (H.oneIdx j hj)) = true)
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      carries (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = true) {rail : Letter → Bool}
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.copyAt f conj nodup rail u v = some e) : Expr.SelNodes carries e ∧ Expr.NoReadBlocks e := by
  unfold copyAt at he
  split_ifs at he with hc
  cases he
  refine ⟨(selNodes_castSource _ _ _).mpr (selNodes_copyFoldOn _ _ _ _
    (fun j hj => selNodes_couponRead_of_carries _ _ _ _ (hone j hj.1))
    (fun j j' hj hj' => selNodes_couponRead_of_carries _ _ _ _ (hdup _ _ _ _ _)) _ _),
    (noReadBlocks_castSource _ _).mpr (noReadBlocks_copyFoldOn _ _ _ (fun _ _ => noReadBlocks_couponRead _ _ _)
      (fun _ _ _ _ => noReadBlocks_couponRead _ _ _) _ _)⟩

end RouteCoupons

end CoreSlots

/-! ## The typed leaves -/

section TypedLeaves

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (laws : (TD.datum f conj).Laws)

/-- The genuine cup of a letter of the route carries positions at the typed datum exactly at a rail letter. -/
theorem pullCarries_cup (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
    (f : ℂ → L.K) (conj : L.K →+* L.K) (hTC : TypedCouponsOf TD s C) (b : Fin (2 * κ.names.length)) :
    pullCarries TD f conj H hTC (datumCup (C.datum f conj) b) = RouteCoupons.routeSm κ b := by
  unfold pullCarries
  rw [routeTypedCoupon_cup, routeCupAt, typedCarries_cup, typedSm_routeLifted]

include hI in
/-- **The typed read cup of a letter off the rails is an occurrence read at its output.** -/
theorem vanishNodes_typedCupLR (y : Letter) (hy : RouteCoupons.routeSm κ (C.lo y) = false) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (cupLR C f conj y)) :
    Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ (cupLR C f conj y) h) := by
  have h0 : Expr.occHead (pullCarries TD f conj H hTC) (cupL C f conj y) = true := by
    unfold cupL letterCupOf
    rw [occHead_castTarget', occHead_castSource']
    simp [Expr.occHead, pullCarries_cup H TD f conj hTC, loD, hy]
  refine vanishNodes_comp_occ laws _ ?_ ?_
  · exact (occHead_typedImage I (typedCarries_coupon TD f conj H hTC hI) ρ _ h.1).trans h0
  · exact isReads_typedImage I ρ _ _ (isReads_readsOn _)

omit [StarRing L.K] in
/-- **The typed image of a coupon carrying positions vanishes off its strands.** -/
theorem vanishNodes_typedImage_castCoupon {R₀ : RecordDatum L} {T' : LiftedLetters (TD.datum f conj) R₀.letters
      (Equiv.Perm V)}
    {mat : ∀ k, Matrix (WordIdx T'.dim (R₀.signature.output k)) (WordIdx T'.dim (R₀.signature.input k)) L.K}
    (I' : T'.CouponImage mat) (carries' : Fin (TD.datum f conj).signature.coupons → Bool) (ρ : Equiv.Perm V)
    (k : Fin R₀.signature.coupons) {u v : List (Fin R₀.letters)} (h₂ : R₀.signature.input k = u)
    (h₁ : R₀.signature.output k = v)
    (h : Expr.Untwisted T'.σ (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))) :
    Expr.VanishNodes laws carries' (LiftedLetters.typedImage I' ρ
      (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) h) := by
  subst h₁ h₂
  show Expr.VanishNodes laws carries' (Bend.castExpr (I'.input ρ k) (I'.output ρ k)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I'.coupon ρ k)))
  rw [vanishNodes_castExpr]
  trivial

omit [StarRing L.K] in
/-- The typed image of an expression retyped at its source vanishes off its strands when the typed images of the
expression do. -/
theorem vanishNodes_typedImage_castSource' {R₀ : RecordDatum L}
    {T' : LiftedLetters (TD.datum f conj) R₀.letters (Equiv.Perm V)}
    {mat : ∀ k, Matrix (WordIdx T'.dim (R₀.signature.output k)) (WordIdx T'.dim (R₀.signature.input k)) L.K}
    (I' : T'.CouponImage mat) (carries' : Fin (TD.datum f conj).signature.coupons → Bool) (ρ : Equiv.Perm V)
    {u u' v : List (Fin R₀.letters)} (hu : u = u') (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T'.σ (castSource hu e))
    (hb : ∀ h' : Expr.Untwisted T'.σ e, Expr.VanishNodes laws carries' (LiftedLetters.typedImage I' ρ e h')) :
    Expr.VanishNodes laws carries' (LiftedLetters.typedImage I' ρ (castSource hu e) h) := by
  subst hu
  exact hb h

variable (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

include hI hfT hc mate in
/-- **The typed read cap of a letter vanishes off its diagonal** (Lemma 14.23 and Section 13): it is the read cap of
the typed
letter at the lift before the letter. -/
theorem vanishNodes_typedCapLR (y : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (capLR C f conj y)) :
    Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ (capLR C f conj y) h) := by
  have hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) = datumCap (TD.datum f conj)
      (TD.lo (routeTypedLetter κ.names s a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))) := fun ρ a => by
    rw [hI]
    exact routeTypedCoupon_cap_lo hTC mate ρ a
  have hg := typedImage_letterCap (R₀ := C.datum f conj) (R := TD.datum f conj) (T := routeLifted TD f conj s)
    (lo := C.lo) (lo' := TD.lo)
    (tl := routeTypedLetter κ.names s) I (C.lo_dual_datum (f := f) (conj := conj))
    (TD.lo_dual_datum (f := f) (conj := conj)) hcap y ρ h.2
  have hw := congrArg Sigma.fst hg
  have hf := (congrArg (fun x => (⟨_, _, x⟩ : Σ u v, OExpr (TD.datum f conj).signature u v))
    (typedImage_readsOn I ρ [C.lo (dualLetter y), C.lo y] h.1)).trans (sigma_readsOn hw)
  exact vanishNodes_of_sigma laws _ (sigma_comp hf hg).symm
    (vanishNodes_readCapOf laws _ TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (TD.capsGenuine hfT)
      (fun b i j hij => TD.capDiag_ne hfT hc laws b i j hij) _)

variable {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  (hrotK : ∀ sh z, (H.idxKey (rotIdx sh z)).IsCarrying = true)

/-- The typed passage of a rail through a letter is a coupon, so it vanishes off its strands. -/
theorem vanishNodes_typedRotC (sh : Bool) (z : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z)) :
    Expr.VanishNodes laws (typedCarries TD f conj H hTC)
      (LiftedLetters.typedImage I ρ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) h) :=
  vanishNodes_typedImage_castCoupon laws I (typedCarries TD f conj H hTC) ρ (C.tableCoupon f conj (rotIdx sh z)) _ _ h

include hrotK in
/-- A rail passage carries positions at the carrying coupons pulled back from the typed datum. -/
theorem selNodes_rotC (sh : Bool) (z : Letter) :
    Expr.SelNodes (pullCarries TD f conj H hTC) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) :=
  (selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr
    ((pullCarries_table TD f conj H hTC _).trans (hrotK sh z)))

/-- A read cap keeps the selected parts at every node at the carrying coupons pulled back from the typed datum. -/
theorem selNodes_capLR (y : Letter) : Expr.SelNodes (pullCarries TD f conj H hTC) (capLR C f conj y) :=
  Or.inr ⟨selNodes_of_isReads _ _ (isReads_readsOn _),
    selNodes_letterCapOf (loD C f conj) (loD_dualLetter C f conj) (pullCarries_cap TD f conj H hTC) y⟩

include hrotK in
/-- **The passage of the left rail through a letter keeps the selected parts at every node** at the carrying coupons
pulled back from the typed datum. -/
theorem selNodes_leftPass (sh : Bool) (y : Letter) :
    Expr.SelNodes (pullCarries TD f conj H hTC) (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) :=
  Or.inr ⟨⟨selNodes_letterCupRead_any _ _ _ y, trivial⟩,
    Or.inr ⟨⟨trivial, selNodes_rotC H hrotK sh _, trivial⟩, ⟨trivial, selNodes_capLR H y⟩⟩⟩

include hI hfT hc mate hrotK in
/-- **The typed passage of the left rail through a letter off the rails vanishes off its strands** (Lemma 14.37): its
typed read cup is an occurrence read at its output, its typed rail coupon carries positions and its typed read cap
vanishes off its diagonal. -/
theorem vanishNodes_typedLeftPass (sh : Bool) (y : Letter) (hy : RouteCoupons.routeSm κ (C.lo y) = false)
    (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ (leftPass (loD C f conj)
      (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)
      h) := by
  refine vanishNodes_passShape laws _ _ _ _ _ _ _ _ _ (fun h => h) ?_ ?_ ?_ ?_ ?_
  · exact selNodes_typedImage I (typedCarries_coupon TD f conj H hTC hI) _ _ h.1
      ⟨selNodes_letterCupRead_any _ _ _ y, trivial⟩
  · exact selNodes_typedImage I (typedCarries_coupon TD f conj H hTC hI) _ _ h.2.1
      ⟨trivial, selNodes_rotC H hrotK sh _, trivial⟩
  · exact vanishNodes_typedCupLR H hI laws y hy _ _
  · exact vanishNodes_typedRotC H laws sh _ _ _
  · exact vanishNodes_typedCapLR H hI laws hfT hc mate y _ _

/-- The typed passage of the left rail reads slots. -/
theorem readSlots_typedLeftPass_ne_nil (sh : Bool) (y : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    readSlots (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ≠ [] := by
  intro h0
  have hl := (length_readSlots_typedImage I ρ _ h).trans (length_readSlots_leftPass (lo := loD C f conj)
    (A := T.L.strand sh) (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
    (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
    (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
    (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) y)
  rw [h0] at hl
  exact absurd hl (by simp)

include hI hfT hc mate hrotK in
/-- **The typed leaves vanish off their strands** (Lemma 14.37): at every right lift, on a word of letters off the
rails,
passage by passage, the rail cap carrying positions. -/
theorem vanishNodes_typedLeaf (sh : Bool) :
    ∀ (Z : Word) (ρ : Equiv.Perm V)
      (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z)),
      (∀ y ∈ Z, RouteCoupons.routeSm κ (C.lo y) = false) →
      Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ (leafFold (loD C f conj)
        (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z) h)
  | [], ρ, h, _ => by
      show Expr.VanishNodes laws _ (LiftedLetters.typedImage I ρ (capL C f conj (T.L.strand sh, false)) h)
      exact vanishNodes_typedImage_castCoupon (R₀ := C.datum f conj) laws I (typedCarries TD f conj H hTC) ρ
        (datumCap (C.datum f conj) (C.lo (T.L.strand sh, false))) _ _ h
  | y :: Z, ρ, h, hZ => by
      refine vanishNodes_leafStep laws _ _ _ _ _ ?_ ?_ ?_ ?_
      · exact readSlots_typedLeftPass_ne_nil (I := I) sh y _ _
      · exact selNodes_typedImage I (typedCarries_coupon TD f conj H hTC hI) _ _ h.1
          ⟨selNodes_leftPass H hrotK sh y, trivial⟩
      · exact vanishNodes_typedLeftPass H hI laws hfT hc mate hrotK sh y (hZ y List.mem_cons_self) _ _
      · exact vanishNodes_typedLeaf sh Z _ _ fun b hb => hZ b (List.mem_cons_of_mem y hb)

end TypedLeaves

/-! ## The typed entries of the route -/

section TypedEntries

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (laws : (TD.datum f conj).Laws)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

/-- The typed letter transports carry no position. -/
theorem typedCarries_stateTp (x : Letter) (M : ℕ) :
    typedCarries TD f conj H hTC (stateTp TD H s hTC f conj cur m₀ x M) = false := by
  unfold stateTp
  rw [typedCarries_table, RouteCoupons.transIdx, H.idxKey_idx]
  rfl

include hI hcs hct hm₀ in
/-- **The typed transport read of a current of the class vanishes off its strands** (Lemma 14.37): it is the
transport read of its state, a bounded read after typed letter transports carrying no position. -/
theorem vanishNodes_typedTrRead (Y : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (H.trRead f conj Y N)) :
    Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ (H.trRead f conj Y N) h) :=
  vanishNodes_of_heq laws _ (word_routeFoldIn TD s f conj hcs hct (m₀ := m₀) Y N hN ρ).symm
    (word_routeFoldOut TD s f conj hcs hct (m₀ := m₀) Y N hN ρ).symm
    (typedImage_routeRead TD H s hTC f conj hcs hct hm₀ I hI Y N hN ρ h).symm
    (vanishNodes_transportReadS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
      (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
      (stateTp_output TD H s hTC f conj hcs hct hm₀) (typedCarries TD f conj H hTC) (typedCarries_stateTp H)
      laws Y (typedName V N ρ))

variable (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  (hrotK : ∀ sh z, (H.idxKey (rotIdx sh z)).IsCarrying = true)

include hI hfT hc mate hrotK hcs hct hm₀ in
/-- **The typed images of the entries of the core table of the route vanish off their strands at the typed datum**
(Lemmas 13.25, 14.34 and 14.37), at every right lift: the unit and the split of COPY and COPY of a rail
word keep the selected parts at every node without read blocks; a closure entry is a coupon; a leaf on old letters
vanishes passage by passage; a transport of a current of the class is a bounded read after occurrences; the strips of
the island cores, the charts and the plain strips when their typed images do. -/
theorem vanishNodes_typedRouteEntry {nodup : κ.names.Nodup} {line : Fin (C.datum f conj).letters → Bool}
    {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}
    {chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {rail : Letter → Bool} {transportLabel : ℕ}
    {stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {coreOf : ℕ → Option CoreKind}
    (hsmOld : ∀ x : Letter, x.1 ∈ T.oldLetters → RouteCoupons.routeSm κ (C.lo x) = false)
    (hsmStrand : ∀ sh, RouteCoupons.routeSm κ (C.lo (T.L.strand sh, false)) = true)
    (slV : ∀ sh us vs e, H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) (.sl sh) us vs = some e → ∀ ρ h,
        Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (chartV : ∀ l u v e, chartAt l u v = some e → ∀ ρ h,
      Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (stripV : ∀ sh u v e, stripAt sh u v = some e → ∀ ρ h,
      Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    {l : ℕ} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e)
    (hZ : ∀ sh, coreOf l = some (.dl sh) → ∀ y ∈ v, y.1 ∈ T.oldLetters)
    (hcur : l = transportLabel → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
    (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ e) :
    Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h) := by
  have hcar := typedCarries_coupon TD f conj H hTC hI
  cases hk : coreOf l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk] at he
      cases k with
      | cu sh =>
          obtain ⟨hr, hs⟩ := H.coreAt_cu_slots (carries := pullCarries TD f conj H hTC)
            (pullCarries_one TD f conj H hTC) he
          exact vanishNodes_of_selNodes_readSlots laws _ _ ((readSlots_typedImage I ρ e h).trans hr)
            (selNodes_typedImage I hcar ρ e h hs)
      | dp sh =>
          obtain ⟨hr, hs⟩ := H.coreAt_dp_slots (carries := pullCarries TD f conj H hTC)
            (pullCarries_dup TD f conj H hTC) (fun sh => (pullCarries_cup H TD f conj hTC _).trans (hsmStrand sh)) he
          exact vanishNodes_of_selNodes_readSlots laws _ _ ((readSlots_typedImage I ρ e h).trans hr)
            (selNodes_typedImage I hcar ρ e h hs)
      | cl sh ch =>
          change H.clAtOf f conj lab sh ch u v = some e at he
          unfold RouteCoupons.clAtOf at he
          split_ifs at he with hcl
          cases he
          exact vanishNodes_typedImage_castCoupon (R₀ := C.datum f conj) laws I _ ρ _ _ _ h
      | sl sh => exact slV sh u v e he ρ h
      | dl sh =>
          simp only [RouteCoupons.coreAt] at he
          by_cases hu : u = [(T.L.strand sh, true)] ++ (v ++ [(T.L.strand sh, false)])
          · rw [dite_eq_left hu] at he
            obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
            refine vanishNodes_typedImage_castSource' (R₀ := C.datum f conj) laws I _ ρ _ e' h fun h' => ?_
            unfold dlAtOf at he'
            by_cases hn : ∀ y ∈ v, y.1 ∈ κ.names
            · rw [ite_eq_left hn] at he'
              cases he'
              refine vanishNodes_typedImage_castSource' (R₀ := C.datum f conj) laws I _ ρ _ _ h' fun h'' => ?_
              exact vanishNodes_typedLeaf H hI laws hfT hc mate hrotK sh v ρ h''
                fun y hy => hsmOld y (hZ sh hk y hy)
            · rw [ite_eq_right hn] at he'
              cases he'
          · rw [dite_eq_right hu] at he
            cases he
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk] at he
      by_cases hch : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hch] at he
        exact chartV l u v e he ρ h
      · rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hch] at he
        by_cases ht : l = transportLabel
        · subst ht
          obtain ⟨Y, N, rfl, rfl, hg, hE⟩ := H.routeTable_transportGuard f conj nodup rail l stripAt he
          have hN := hcur rfl Y N rfl
          have key : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (hu : u' = Y.map C.lo ++ [C.lo (N, false)])
              (hv : v' = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo)
              (e' : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u' v')
              (h' : Expr.Untwisted (routeLifted TD f conj s).σ e'), HEq e' (H.trRead f conj Y N) →
              Expr.VanishNodes laws (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e' h') := by
            intro u' v' hu hv e' h' hh
            subst hu hv
            cases hh
            exact vanishNodes_typedTrRead H hI laws hcs hct hm₀ Y N hN ρ h'
          exact key (by exact List.map_append) rfl e h hE
        · simp only [RouteCoupons.routeTable, ht, ↓reduceIte] at he
          split_ifs at he with hcp h₁ h₂
          · obtain ⟨hs, hb⟩ := H.copyAt_blocks (carries := pullCarries TD f conj H hTC)
              (pullCarries_one TD f conj H hTC) (pullCarries_dup TD f conj H hTC) he
            exact vanishNodes_of_selNodes (laws := laws) (typedCarries TD f conj H hTC) _
              (selNodes_typedImage I hcar ρ e h hs) (noReadBlocks_typedImage I ρ e h hb)
          · exact stripV false u v e he ρ h
          · exact stripV true u v e he ρ h

end TypedEntries

/-! ## The typed table -/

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

/-- **The entries of the typed table vanish off their strands** when the typed images of the kept entries of the
table do, at every right lift (Lemma 13.25): `hselAll` with no strip labels. -/
theorem tdX_vanishNodes (lawsV : (TD.datum f conj).Laws) {carries : Fin (TD.datum f conj).signature.coupons → Bool}
    (hvanish : ∀ l us vs (e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
      (he : table l us vs = some e₀), D.Keep l us vs → ∀ ρ,
        Expr.VanishNodes lawsV carries (LiftedLetters.typedImage I ρ e₀ (hU _ _ _ _ he))) :
    ∀ l u v e, (fun _ : ℕ => false) l = false → (D.tdX I hU railT).table l u v = some e →
      Expr.VanishNodes lawsV carries e := by
  intro l u v e _ he
  change D.tdTable I hU l u v = some e at he
  obtain ⟨hx, hσ⟩ := tdTable_some he
  exact vanishNodes_of_sigma lawsV carries hσ.symm
    (hvanish _ _ _ _ hx.choose_spec.choose_spec.1 hx.choose_spec.choose_spec.2.1 _)

end RouteIslandC

end Island

section IslandRoute

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (lawsV : (TD.datum f conj).Laws)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  (hrotK : ∀ sh z, (H.idxKey (rotIdx sh z)).IsCarrying = true)

include hI hfT hc mate hrotK hcs hct hm₀ in
/-- **The typed table of the route vanishes off the strands at every entry** (Lemmas 13.25, 14.34 and 14.37), with no
strip labels (`hselAll` at the typed datum): the old letters off the rails, the strand letters
summed, the leaves kept on words of old letters, the transports at currents of the class, and the typed strips of the
island cores, the charts and the plain strips vanishing off their strands. -/
theorem vanishNodes_tdX_route {nodup : κ.names.Nodup} {line : Fin (C.datum f conj).letters → Bool}
    {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}
    {chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {transportLabel : ℕ}
    {stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {coreOf : ℕ → Option CoreKind}
    (D : RouteIslandC C TD f conj s laws B M rail (H.routeCoreTable f conj nodup chartAt
      (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt coreOf) T NT states)
    (hU : ∀ l u v e', H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e' →
        Expr.Untwisted (routeLifted TD f conj s).σ e')
    (railT : Letter → Bool)
    (hsmOld : ∀ x : Letter, x.1 ∈ T.oldLetters → RouteCoupons.routeSm κ (C.lo x) = false)
    (hsmStrand : ∀ sh, RouteCoupons.routeSm κ (C.lo (T.L.strand sh, false)) = true)
    (slV : ∀ sh us vs e, H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) (.sl sh) us vs = some e → ∀ ρ h,
        Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (chartV : ∀ l u v e, chartAt l u v = some e → ∀ ρ h,
      Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (stripV : ∀ sh u v e, stripAt sh u v = some e → ∀ ρ h,
      Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (hleafL : ∀ l sh, coreOf l = some (.dl sh) → D.leafL l = true) (hZs : ∀ Z ∈ D.Zs, ∀ y ∈ Z, y.1 ∈ T.oldLetters)
    (hcurT : ∀ (Y : Word) (N : ℕ) (vs : Word) e, H.routeCoreTable f conj nodup chartAt
      (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt coreOf transportLabel (Y ++ [(N, false)]) vs = some e → cur N) :
    ∀ l u v e, (fun _ : ℕ => false) l = false → (D.tdX I hU railT).table l u v = some e →
      Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) e :=
  D.tdX_vanishNodes I hU railT lawsV fun l us vs e₀ he hkeep ρ => vanishNodes_typedRouteEntry H hI lawsV hcs hct hm₀
    hfT hc mate hrotK hsmOld hsmStrand slV chartV stripV he
    (fun sh hk y hy => hZs vs (hkeep (hleafL l sh hk)) y hy)
    (fun ht Y N hu => by
      subst ht hu
      exact hcurT Y N vs e₀ he) ρ _

end IslandRoute

end SymPlGH.Record.Direct
