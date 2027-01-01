module

public import SymPlGH.Even.Direct.TermRouteVisit
public import SymPlGH.Even.Direct.TermCombRoot
public import SymPlGH.Even.Direct.Route.RouteLegSegment

/-!
# The reader layers of the visited word nodes

Lemmas 14.34, 14.36 and 14.37, at the typed datum, read in the labelled frame of Lemmas 13.25, 13.27, 13.28 and 14.37.

When the word nodes of the term tables are the leaves reached from the root at the tokens of their roots, every word
node has the facts of its visit (`termNodeFacts_visit`), and at those facts the codes of the reader layers of its input
and output selected words combine as soon as they do at the selections of the walk (`termNodes_reads_of_visits`, the
hypothesis of `termTabs_preserved_route`; at the route `routeVisit_posCodeIn` and `routeVisit_posCodeOut`). The terms of
the word nodes are the terms of the selections, which denote them (`Par4SelAlg.den_tm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The combining of reader layers depends only on the selected words on the domain**, when the domain is
preserved. -/
theorem ReadsCombine.congr (S : CouponSignature n) {readers : Fin n → ℕ}
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a) {N q : ℕ}
    (hq : R.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} {D : (Fin N → Fin q) → Prop}
    (hD : PreservesRelation op D) {tu tu' : (Fin N → Fin q) → TSel readers} (htu : ∀ z, D z → tu z = tu' z)
    {E : List (Fin n)} {l : H} (h : ReadsCombine T S hreaders hpos hq op D tu E l) :
    ReadsCombine T S hreaders hpos hq op D tu' E l := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j
  have e := h z₁ z₂ z₃ d₁ d₂ d₃ j
  simp only [htu _ (hD _ _ _ d₁ d₂ d₃), htu z₁ d₁, htu z₂ d₂, htu z₃ d₃] at e
  exact e

end Congr

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ x i u, TypesNode T lo (st x) (tw x) (P x) i u → TypesNode T lo (st x) (tw x) (P x) i (κ x i))
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : Context → CExpr R₀.signature → H)
  {X : Context → CompressedExpansion R₀.signature} (ws : Context → WordProgram)
  (hinP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → inProgram x c = wordPerm T.σ E.1)
  (houtP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → outP x c = wordPerm T.σ E.2.1)
  (hleafU : ∀ x (c : CExpr R₀.signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ}, CExpr.expandVars (X x) (ws x) c = some (E, qs) →
      wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (carries : Context → Fin R₀.signature.coupons → Bool) (island : Context → CExpr R₀.signature → Bool)
  (𝒜 : (x : Context) → Par4SelAlg lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) untyped hcount (κ x)
    hun)

set_option quotPrecheck false in
/-- The representation of the selected words at the reading of a tuple. -/
local notation "ALX" x:max z:max => (𝒜 x).A z

include hlo hdual hmate hunlo hpos hsd hκ hinj hinP houtP hleafU in
/-- **Every word node has the facts of its visit, at which the reader layers of its two selected words combine**
(for Lemma 12.4): `termNodes_of_visits` with the facts of the node at the visit of the leaf at the token of its
root (`termNodeFacts_visit`), when at every leaf reached from the root the codes of the reader layers of the input
selection and of the output, typed from the left lifts of the input and the output words, combine. -/
theorem termNodes_reads_of_visits [RT.PrincipalReaders] (S : CouponSignature R₀.letters) (rangeTP : Program Context
    (List ℕ) bits
      (listBitEncoding NB))
    (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
    (HoutL : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H →
      (ALX x z).Sel → (ALX x z).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ →
      Prop)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, 𝔻 x (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs (HoutL x) (J x zs) (v₀ x))
    (hvisW : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
          (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
            encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))))
    (hvisTok : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
        RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' ∧
          IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node)
    (hposV : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
          CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => (ALX x z).den (v.σ z)) E.1 (leftLift T.σ E.1 v.ρ) ∧
            ReadsCombine T S hreaders hpos hq op (𝔻 x)
              (fun z => (ALX x z).den (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z))) E.2.1 (leftLift T.σ E.2.1 v.ρ))
    (z₀ : (x : Context) → Fin (arity x) → Fin q) (hD0 : ∀ x, 𝔻 x (z₀ x)) :
    ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
      TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd ∧
      ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z))) nd.E.1 (leftLift T.σ nd.E.1 nd.ρ) ∧
        ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z))) nd.E.2.1 (leftLift T.σ nd.E.2.1 nd.ρ) := by
  intro x p hp hw
  obtain ⟨v, q', hv, hleaf, rfl⟩ := hvisTok x p hp hw
  have hop3 : ∀ i, (fun _ : Fin 4 => z₀ x) 3 i = op ((fun _ : Fin 4 => z₀ x) 0 i) ((fun _ : Fin 4 => z₀ x) 1 i)
      ((fun _ : Fin 4 => z₀ x) 2 i) := fun i => (hop.malTsev.2 (z₀ x i) (z₀ x i)).symm
  obtain ⟨⟨E, ps, hE⟩, -⟩ := termWalk_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 hlo hdual
    hmate hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x (HoutL x) (J x _) (v₀ x)
    (hlet x) (fun _ => hD0 x) (hP4 x _ (fun _ => hD0 x) hop3) hv
  have hr := hposV x v q' hv hleaf hE
  have e₁ : (fun z => untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
      (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) ((𝒜 x).tm z (v.σ z)))) =
      fun z => (ALX x z).den (v.σ z) := funext fun z => ((𝒜 x).den_tm z (v.σ z)).symm
  have e₂ : (fun z => untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
      (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x))
        ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z))))) =
      fun z => (ALX x z).den (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)) :=
    funext fun z => ((𝒜 x).den_tm z _).symm
  refine ⟨_, termNodeFacts_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP hlo hdual
    hmate hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x (HoutL x) (J x) (v₀ x)
    (hlet x) (hP4 x) hv hleaf hE (fun z hz => hvisW x v q' hv hleaf z hz), ?_, ?_⟩
  · dsimp only
    rw [e₁]
    exact hr.1
  · dsimp only
    rw [e₂]
    exact hr.2

omit [Fintype H] in
/-- The output of the handle at a node read at an equal selection algebra denotes the output of the equal handle. -/
theorem den_houtL_recastAL {Z : Type}
    {AL₁ AL₂ : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders)}
    (h : AL₁ = AL₂) {HoutL₁ : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL₁ z).Sel → (AL₁ z).Sel}
    {HoutL₂ : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL₂ z).Sel → (AL₂ z).Sel}
    (hH : HEq HoutL₁ HoutL₂) (v : RowVisit R₀.signature H Z (fun z => (AL₁ z).Sel) d) (z : Z) :
    (AL₂ z).den (HoutL₂ z (v.recastAL h).node ((v.recastAL h).y z) (v.recastAL h).off (v.recastAL h).ρ
      ((v.recastAL h).σ z)) = (AL₁ z).den (HoutL₁ z v.node (v.y z) v.off v.ρ (v.σ z)) := by
  subst h
  obtain rfl := eq_of_heq hH
  rfl

/-- **The reader layers of the leaves reached at the selections of the terms, from those at an equal selection
algebra** (`RowVisitsAt.recastAL`): the hypothesis `hposV` of `termNodes_reads_of_visits` from the combining of the
reader layers at the walk read at the representation. -/
theorem readsCombine_visits_recast (S : CouponSignature R₀.letters)
    (HoutL : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H →
      (ALX x z).Sel → (ALX x z).Sel)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (AL' : (x : Context) → (Fin (arity x) → Fin q) →
      LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (hA : ∀ x, AL' x = fun z => (𝒜 x).A z)
    (HoutL' : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H →
      (AL' x z).Sel → (AL' x z).Sel) (hH : ∀ x, HEq (HoutL' x) (HoutL x))
    (v₀' : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (AL' x z).Sel) d)
    (hv₀ : ∀ x, (v₀' x).recastAL (hA x) = v₀ x)
    (hposV' : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (AL' x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (AL' x) (HoutL' x) (carries x) (island x) (v₀' x) v q' →
        IsLeafC v.node → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
          CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => (AL' x z).den (v.σ z)) E.1 (leftLift T.σ E.1 v.ρ) ∧
            ReadsCombine T S hreaders hpos hq op (𝔻 x)
              (fun z => (AL' x z).den (HoutL' x z v.node (v.y z) v.off v.ρ (v.σ z))) E.2.1
              (leftLift T.σ E.2.1 v.ρ)) :
    ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
          CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => (ALX x z).den (v.σ z)) E.1 (leftLift T.σ E.1 v.ρ) ∧
            ReadsCombine T S hreaders hpos hq op (𝔻 x)
              (fun z => (ALX x z).den (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z))) E.2.1 (leftLift T.σ E.2.1 v.ρ) := by
  intro x v q' hv hleaf E ps hE
  have hv' := RowVisitsAt.recastAL (hA x).symm (hH x).symm rfl rfl rfl hv
  rw [← hv₀ x, RowVisit.recastAL_symm] at hv'
  obtain ⟨h₁, h₂⟩ := hposV' x _ q' hv' hleaf hE
  refine ⟨?_, ?_⟩
  · have e : (fun z => (AL' x z).den ((v.recastAL (hA x).symm).σ z)) = fun z => (ALX x z).den (v.σ z) :=
      funext fun z => RowVisit.den_recastAL (hA x).symm v z
    rw [e] at h₁
    exact h₁
  · have e : (fun z => (AL' x z).den (HoutL' x z (v.recastAL (hA x).symm).node ((v.recastAL (hA x).symm).y z)
        (v.recastAL (hA x).symm).off (v.recastAL (hA x).symm).ρ ((v.recastAL (hA x).symm).σ z))) =
        fun z => (ALX x z).den (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)) :=
      funext fun z => den_houtL_recastAL (hA x).symm (hH x).symm v z
    rw [e] at h₂
    exact h₂

end Visits

end SymPlGH.Record.Direct
